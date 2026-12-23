import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory Limits Simplicial SSet

variable {X Z : SSet.{u}} {ι : Type*} (U : ι → X.Subcomplex)

/-- A union of subcomplexes is a multicoequalizer diagram with the pairwise intersections. -/
lemma multicoequalizerDiagram_iSup :
    Subcomplex.MulticoequalizerDiagram (⨆ k, U k) U (fun k l => U k ⊓ U l) where
  iSup_eq := rfl
  eq_inf _ _ := rfl

/-- The map out of `⨆ k, U k` glued from maps `f k` out of the `U k` that agree on the
pairwise intersections. -/
noncomputable def glue (f : ∀ k, (U k : SSet.{u}) ⟶ Z)
    (hf : ∀ k l, Subcomplex.homOfLE (inf_le_left : U k ⊓ U l ≤ U k) ≫ f k =
      Subcomplex.homOfLE (inf_le_right : U k ⊓ U l ≤ U l) ≫ f l) :
    ((⨆ k, U k : X.Subcomplex) : SSet.{u}) ⟶ Z :=
  (multicoequalizerDiagram_iSup U).isColimit.desc
    (Multicofork.ofπ _ Z f (fun p => hf p.1 p.2))

/-- The glued map restricts to `f k` on `U k`. -/
@[reassoc]
lemma homOfLE_glue (f : ∀ k, (U k : SSet.{u}) ⟶ Z)
    (hf : ∀ k l, Subcomplex.homOfLE (inf_le_left : U k ⊓ U l ≤ U k) ≫ f k =
      Subcomplex.homOfLE (inf_le_right : U k ⊓ U l ≤ U l) ≫ f l) (k : ι) :
    Subcomplex.homOfLE (le_iSup U k) ≫ glue U f hf = f k :=
  (multicoequalizerDiagram_iSup U).isColimit.fac
    (Multicofork.ofπ _ Z f (fun p => hf p.1 p.2)) (WalkingMultispan.right k)

/-- Maps out of the `U k` that agree on every simplex of `U k ⊓ U l` agree on `U k ⊓ U l`. -/
lemma agree_of_apply (f : ∀ k, (U k : SSet.{u}) ⟶ Z)
    (hf : ∀ k l (m : ℕ) (x : X _⦋m⦌) (hk : x ∈ (U k).obj _) (hl : x ∈ (U l).obj _),
      (f k).app _ ⟨x, hk⟩ = (f l).app _ ⟨x, hl⟩) (k l : ι) :
    Subcomplex.homOfLE (inf_le_left : U k ⊓ U l ≤ U k) ≫ f k =
      Subcomplex.homOfLE (inf_le_right : U k ⊓ U l ≤ U l) ≫ f l := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ m => exact hf k l m x.1 x.2.1 x.2.2

/-- Two maps out of `⨆ k, U k` are equal once they agree on every `U k`. -/
lemma hom_ext_iSup {g g' : ((⨆ k, U k : X.Subcomplex) : SSet.{u}) ⟶ Z}
    (h : ∀ k, Subcomplex.homOfLE (le_iSup U k) ≫ g = Subcomplex.homOfLE (le_iSup U k) ≫ g') :
    g = g' :=
  Multicofork.IsColimit.hom_ext (multicoequalizerDiagram_iSup U).isColimit h

/-- Two maps out of a subcomplex are equal once they agree on every simplex. -/
lemma subcomplex_hom_ext {A : X.Subcomplex} {g g' : (A : SSet.{u}) ⟶ Z}
    (h : ∀ (m : ℕ) (x : A.obj (Opposite.op ⦋m⦌)), g.app _ x = g'.app _ x) : g = g' := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ m => exact h m x

end Canon.Models.CoherentNerve
