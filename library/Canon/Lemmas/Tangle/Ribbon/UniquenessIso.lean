import Canon.Lemmas.Tangle.Ribbon.Eval
import Canon.Lemmas.Tangle.Ribbon.Uniqueness

/-!
# Natural isomorphisms of monoidal functors on the presented ribbon category from an isomorphism at the generating object

Let two monoidal functors from the ribbon category presented by crossings, cups and caps to a
braided monoidal category send the crossings to the braiding. An isomorphism between their
values at the strand `[true]` which intertwines their values at the positive curl of that strand
extends to a natural isomorphism between the functors (`TangleB.RibbonCat.isoNatIso`). Its
component at the strand `[false]` is the mate of the given isomorphism, and its component at a
word is the tensor product of the components at the letters. For the evaluation functors of a
ribbon category at two objects every isomorphism at the strand `[true]` extends
(`TangleB.RibbonCat.evalNatIso`); in particular every automorphism of the value of one
evaluation functor at the strand `[true]` extends to a natural automorphism of the functor.

This generalises the construction of `Canon.Lemmas.Tangle.Ribbon.Uniqueness`, where the
isomorphism at the strand `[true]` is an equality of objects; the proof is the same. Everything
here is a helper for proofs; no notion of the library is defined in this file.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TangleB

namespace RibbonCat

open Autonomous.WordCat Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (F G : RibbonCat ⥤ C) [F.Monoidal] [G.Monoidal]

variable {F G} (e : F.obj (pt true) ≅ G.obj (pt true))

/-- The isomorphisms between the values of two monoidal functors at the one-strand objects: the
given isomorphism at the strand `[true]`, and its mate at the strand `[false]`. -/
def isoStrand : ∀ x : sig.Label, (proj ⋙ F).obj (Obj.mk [x]) ≅ (proj ⋙ G).obj (Obj.mk [x])
  | true => e
  | false => @ExactPairing.rightMateIso C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
      (imagePairing (proj ⋙ G)) e

/-- The family of isomorphisms on all objects which extends `isoStrand`: on a word it is the
tensor product of the isomorphisms at its letters, up to the comparison maps of the functors. -/
def isoFamily (X : Diag) : (proj ⋙ F).obj X ⟶ (proj ⋙ G).obj X :=
  (extendIso (proj ⋙ F) (proj ⋙ G) (isoStrand e) X.as).hom

/-- The family which extends `isoStrand` is compatible with the tensor product. -/
theorem isoFamily_isMonoidalFamily :
    IsMonoidalFamily (F := proj ⋙ F) (G := proj ⋙ G) (isoFamily e) :=
  extendIso_isMonoidalFamily (isoStrand e)

/-- The isomorphisms at the two strands carry the coevaluation of the image under the first
functor of the pairing of the strands `[true]` and `[false]` to that of its image under the
second. -/
theorem isoStrand_coevaluation :
    @ExactPairing.coevaluation C _ _ _ _ (imagePairing (proj ⋙ F)) ≫
        ((isoStrand e true).hom ⊗ₘ (isoStrand e false).hom) =
      @ExactPairing.coevaluation C _ _ _ _ (imagePairing (proj ⋙ G)) :=
  @ExactPairing.coevaluation_comp_rightMateIso C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) e

/-- The isomorphisms at the two strands carry the evaluation of the image under the second
functor of the pairing of the strands `[true]` and `[false]` to that of its image under the
first. -/
theorem isoStrand_evaluation :
    ((isoStrand e false).hom ⊗ₘ (isoStrand e true).hom) ≫
        @ExactPairing.evaluation C _ _ _ _ (imagePairing (proj ⋙ G)) =
      @ExactPairing.evaluation C _ _ _ _ (imagePairing (proj ⋙ F)) :=
  @ExactPairing.rightMateIso_comp_evaluation C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) e

variable [BraidedCategory C]
  (hF : ∀ s t : Bool, F.map (X s t).hom =
    δ F (pt s) (pt t) ≫ (β_ (F.obj (pt s)) (F.obj (pt t))).hom ≫ μ F (pt t) (pt s))
  (hG : ∀ s t : Bool, G.map (X s t).hom =
    δ G (pt s) (pt t) ≫ (β_ (G.obj (pt s)) (G.obj (pt t))).hom ≫ μ G (pt t) (pt s))

include hF hG in
/-- The family is natural at the positive crossings. -/
theorem isoFamily_natural_cross_true (s t : Bool) :
    (proj ⋙ F).map (Diag.cross true s t) ≫ isoFamily e (Diag.pt t ⊗ Diag.pt s) =
      isoFamily e (Diag.pt s ⊗ Diag.pt t) ≫ (proj ⋙ G).map (Diag.cross true s t) :=
  (isoFamily_isMonoidalFamily e).natural_of_map_eq_braiding _ (map_cross_true hF s t)
    (map_cross_true hG s t)

include hF hG in
/-- The family is natural at the negative crossings. -/
theorem isoFamily_natural_cross_false (s t : Bool) :
    (proj ⋙ F).map (Diag.cross false s t) ≫ isoFamily e (Diag.pt t ⊗ Diag.pt s) =
      isoFamily e (Diag.pt s ⊗ Diag.pt t) ≫ (proj ⋙ G).map (Diag.cross false s t) :=
  Functor.family_natural_inv (F := F) (G := G) (fun Y : RibbonCat => isoFamily e Y.as) (X t s)
    (isoFamily_natural_cross_true e hF hG t s)

variable (hθ : F.map (proj.map (Diag.curlR true true)) ≫ e.hom =
    e.hom ≫ G.map (proj.map (Diag.curlR true true)))

include hF hG hθ in
/-- The isomorphisms at the two strands carry the image under the second functor of the cap of
sign `false` to its image under the first. -/
theorem isoStrand_cap_false :
    ((isoStrand e true).hom ⊗ₘ (isoStrand e false).hom) ≫
        (μ (proj ⋙ G) (Obj.mk [true]) (Obj.mk [false]) ≫ (proj ⋙ G).map (Diag.cap' true) ≫
          η (proj ⋙ G)) =
      μ (proj ⋙ F) (Obj.mk [true]) (Obj.mk [false]) ≫ (proj ⋙ F).map (Diag.cap' true) ≫
        η (proj ⋙ F) := by
  have h1 := @Functor.Monoidal.map_curl C _ _ _ Diag _ _ (proj ⋙ F) _ (Obj.mk [true])
    (Obj.mk [false]) strandPairing (Diag.cross true true true) (Diag.cap' true)
    (map_cross_true hF true true)
  have h2 := @Functor.Monoidal.map_curl C _ _ _ Diag _ _ (proj ⋙ G) _ (Obj.mk [true])
    (Obj.mk [false]) strandPairing (Diag.cross true true true) (Diag.cap' true)
    (map_cross_true hG true true)
  have : IsIso (isoStrand e true).hom := inferInstance
  refine @ExactPairing.tensorHom_comp_eq_of_curl C _ _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) (isoStrand e true).hom _ (isoStrand e false).hom
    (isoStrand_coevaluation e) _ _ ?_
  exact (congrArg (fun k => k ≫ (isoStrand e true).hom) h1.symm).trans
    (hθ.trans (congrArg (fun k => (isoStrand e true).hom ≫ k) h2))

include hF hG hθ in
/-- The isomorphisms at the two strands carry the image under the first functor of the cup of
sign `false` to its image under the second. -/
theorem isoStrand_cup_false :
    @ExactPairing.coevaluation C _ _ _ _ (imagePairing' (proj ⋙ F)) ≫
        ((isoStrand e false).hom ⊗ₘ (isoStrand e true).hom) =
      @ExactPairing.coevaluation C _ _ _ _ (imagePairing' (proj ⋙ G)) := by
  have h := @ExactPairing.eq_mateIso_hom C _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
    (imagePairing' (proj ⋙ G)) (isoStrand e true) (isoStrand e false).hom
    (isoStrand_cap_false e hF hG hθ)
  rw [h]
  exact @ExactPairing.coevaluation_comp_mateIso C _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
    (imagePairing' (proj ⋙ G)) (isoStrand e true)

include hF hG hθ in
/-- The family is natural at every generator. -/
theorem isoFamily_natural_genHom (g : Gen sig) :
    (proj ⋙ F).map (genHom g) ≫ (extendIso (proj ⋙ F) (proj ⋙ G) (isoStrand e) g.cod).hom =
      (extendIso (proj ⋙ F) (proj ⋙ G) (isoStrand e) g.dom).hom ≫ (proj ⋙ G).map (genHom g) := by
  cases g with
  | box b =>
    obtain ⟨p, s, t⟩ := b
    cases p
    · exact isoFamily_natural_cross_false e hF hG s t
    · exact isoFamily_natural_cross_true e hF hG s t
  | cup x =>
    refine (extendIso_natural_cup_iff (isoStrand e) x).mpr ?_
    revert x
    intro (x : Bool)
    cases x
    · exact isoStrand_cup_false e hF hG hθ
    · exact isoStrand_coevaluation e
  | cap x =>
    refine (extendIso_natural_cap_iff (isoStrand e) x).mpr ?_
    revert x
    intro (x : Bool)
    cases x
    · exact isoStrand_cap_false e hF hG hθ
    · exact isoStrand_evaluation e

include hF hG hθ in
/-- The family is natural at every morphism of the presented ribbon category. -/
theorem isoFamily_natural {Y Z : RibbonCat} (f : Y ⟶ Z) :
    F.map f ≫ isoFamily e Z.as = isoFamily e Y.as ≫ G.map f := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  exact natural_of_genHom (isoFamily_isMonoidalFamily e)
    (isoFamily_natural_genHom e hF hG hθ) f

/-- The natural isomorphism between two monoidal functors on the presented ribbon category which
send the crossings to the braiding, from an isomorphism between their values at the strand
`[true]` which intertwines their values at the positive curl of this strand: its component at
the strand `[true]` is the given isomorphism, and its component at the strand `[false]` is the
mate of this isomorphism. -/
def isoNatIso : F ≅ G :=
  NatIso.ofComponents
    (fun Y : RibbonCat => extendIso (proj ⋙ F) (proj ⋙ G) (isoStrand e) Y.as.as)
    (fun f => isoFamily_natural e hF hG hθ f)

/-- The natural isomorphism from an isomorphism at the strand `[true]` is monoidal. -/
theorem isoNatIso_isMonoidal : NatTrans.IsMonoidal (isoNatIso e hF hG hθ).hom where
  unit := by
    have h := (isoFamily_isMonoidalFamily e).unit
    rw [ε_proj_comp, ε_proj_comp] at h
    exact h
  tensor Y Z := by
    have h := (isoFamily_isMonoidalFamily e).tensor Y.as Z.as
    rw [μ_proj_comp, μ_proj_comp] at h
    exact h

end

section Eval

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The evaluation functor of a ribbon category at an object sends the crossings to the
braiding. -/
theorem eval_map_X (hθ : TensorCat.IsRibbon θ) (X : C) (s t : Bool) :
    (eval hθ X).map (RibbonCat.X s t).hom =
      δ (eval hθ X) (pt s) (pt t) ≫ (β_ ((eval hθ X).obj (pt s)) ((eval hθ X).obj (pt t))).hom ≫
        μ (eval hθ X) (pt t) (pt s) := by
  rw [← μ_comp_eval_map_X, Functor.Monoidal.δ_μ_assoc]

/-- An isomorphism between the values at the strand `[true]` of two evaluation functors of a
ribbon category intertwines their values at the positive curl of this strand, which are
components of the twist. -/
theorem eval_map_curlR_comp_iso (hθ : TensorCat.IsRibbon θ) (X Y : C)
    (e : (eval hθ X).obj (pt true) ≅ (eval hθ Y).obj (pt true)) :
    (eval hθ X).map (proj.map (Diag.curlR true true)) ≫ e.hom =
      e.hom ≫ (eval hθ Y).map (proj.map (Diag.curlR true true)) :=
  (congrArg (fun k => k ≫ e.hom) (eval_map_curlR hθ X true)).trans
    ((θ.hom.naturality e.hom).symm.trans
      (congrArg (fun k => e.hom ≫ k) (eval_map_curlR hθ Y true).symm))

/-- The natural isomorphism between the evaluation functors of a ribbon category at two objects
which extends an isomorphism `e` between their values at the strand `[true]`. -/
def evalNatIso (hθ : TensorCat.IsRibbon θ) (X Y : C)
    (e : (eval hθ X).obj (pt true) ≅ (eval hθ Y).obj (pt true)) : eval hθ X ≅ eval hθ Y :=
  isoNatIso e (eval_map_X hθ X) (eval_map_X hθ Y) (eval_map_curlR_comp_iso hθ X Y e)

end Eval

end RibbonCat

end TangleB
