import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.SatakeTheory.OneLabel.EvaluationFibre

/-!
# Triples over a marked point whose ends are unique

Let `P` be a set of points of the base that contains `s` and the ends with a point of `N` of all
arrows out of its points, and over which maps to `N` exist and are unique.  Then the triples out
of `s` grow out of the constant one, whose inclusion is therefore left anodyne.

## Main results

* `SatakeTheory.OneLabel.leftAnodyne_markedTriple`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction
open SSet (ι₀ ι₁)

noncomputable section

namespace SatakeTheory.OneLabel

variable {S : SSet.{u}} {N : Over S} {s : S _⦋0⦌} {z : N.left _⦋0⦌} (hz : N.hom.app _ z = s)

/-- **The marked triple is left anodyne.** -/
theorem leftAnodyne_markedTriple (P : Set (S _⦋0⦌)) (hs : s ∈ P)
    (hP : ∀ {a b : S _⦋0⦌}, SSet.Edge a b → a ∈ P → (∃ y, N.hom.app _ y = b) → b ∈ P)
    (hlift : ∀ {M : SSet.{u}} (t : M ⟶ S), (∀ m, t.app _ m ∈ P) →
      ∃ ν : M ⟶ N.left, ν ≫ N.hom = t)
    (hext : ∀ {M : SSet.{u}} (f g : M ⟶ N.left), f ≫ N.hom = g ≫ N.hom →
      (∀ m, (f ≫ N.hom).app _ m ∈ P) → f = g) :
    SSet.leftAnodyne (markedPair hz ≫ constTriple (SSet.const s : Δ[0] ⟶ S) N.hom) := by
  let q : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let T := arrowTriples q N.hom
  let g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S := tripleArrow q N.hom
  let G : T ⊗ (Δ[1] : SSet.{u}) ⟶ S := toHomotopy g
  let v : (Δ[0] : SSet.{u}) ⟶ T := markedPair hz ≫ constTriple q N.hom
  have hsource : g ≫ source S = SSet.const s :=
    (triplePoint_comp q N.hom).symm.trans (SSet.comp_const _ _)
  have h₀ : ι₀ ≫ G = SSet.const s := (comp_source g).symm.trans hsource
  have h₁ : ι₁ ≫ G = tripleEnd q N.hom ≫ N.hom :=
    (comp_target g).symm.trans (tripleArrow_comp q N.hom)
  have hm₀ : ∀ m : T _⦋0⦌, (ι₀ ≫ G).app _ m ∈ P := fun m => by
    rw [h₀]
    simpa using hs
  have hG : ∀ m, G.app _ m ∈ P := fun m => by
    obtain hv | hv := prod_stdSimplex_one_vertex m
    · rw [hv]
      exact hm₀ m.1
    · rw [hv]
      exact hP (homotopyEdge G m.1) (hm₀ m.1) ⟨(tripleEnd q N.hom).app _ m.1,
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) m.1).symm⟩
  obtain ⟨ν, hν⟩ := hlift G hG
  have hend : v ≫ tripleEnd q N.hom = SSet.const z := by
    simp only [v, Category.assoc, constTriple_end, markedPair, q]
    exact pullback.lift_snd _ _ _
  have hvg : v ≫ g = q ≫ constArrow S := by
    have e : markedPair hz ≫ pullback.fst q N.hom = 𝟙 _ := pullback.lift_fst _ _ _
    simp only [v, g, Category.assoc, constTriple_arrow]
    rw [reassoc_of% e]
  let H : T ⊗ (Δ[1] : SSet.{u}) ⟶ T :=
    triplesLift q N.hom (SSet.stdSimplex.isTerminalObj₀.from _) (grow g) ν
      (by rw [grow_source, hsource, SSet.comp_const, SSet.comp_const])
      (by rw [grow_target]; exact hν.symm)
  have : Mono v := by
    have : ∀ m, Mono (v.app m) := fun m => (mono_iff_injective _).2
      fun a b _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  refine SSet.leftAnodyne_of_deformation v (SSet.stdSimplex.isTerminalObj₀.from _) H (fst _ _)
    ?_ ?_ ?_
  · refine triples_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    · rw [Category.assoc, triplesLift_arrow, ι₀_grow, hsource, Category.assoc, hvg,
        ← Category.assoc, SSet.comp_const]
    · rw [Category.assoc, triplesLift_end, Category.assoc, hend, SSet.comp_const]
      refine hext _ _ ?_ fun m => ?_
      · rw [Category.assoc, hν, h₀, const_comp_hom hz]
      · rw [Category.assoc, hν]
        exact hm₀ m
  · refine triples_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    · rw [Category.assoc, triplesLift_arrow, ι₁_grow, Category.id_comp]
    · rw [Category.assoc, triplesLift_end, Category.id_comp]
      refine hext _ _ ?_ fun m => ?_
      · rw [Category.assoc, hν, h₁]
      · rw [Category.assoc, hν]
        exact hG _
  · refine triples_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [triplesLift_arrow, grow_comp, show v ≫ tripleArrow q N.hom = q ≫ constArrow S from hvg,
        grow_constArrow, Category.assoc]
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [triplesLift_end, hend, SSet.comp_const]
      refine (hext _ _ ?_ fun m => ?_).symm
      · rw [Category.assoc, hν, const_comp_hom hz]
        refine (toHomotopy_comp v g).symm.trans ((congrArg toHomotopy hvg).trans ?_)
        rw [toHomotopy_comp_constArrow, SSet.comp_const]
      · rw [Category.assoc, hν]
        exact hG _

end SatakeTheory.OneLabel

end
