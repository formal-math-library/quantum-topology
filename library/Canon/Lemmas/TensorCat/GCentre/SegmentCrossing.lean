/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.GCentre.Segment
import Canon.Lemmas.TensorCat.GCentre.Structure

/-!
# The crossings between induced objects of all degrees

The crossing of degree `g` of the induction is `I_g⁻¹`.  Under these isomorphisms the crossing of
degree `α` of a crossed induction, followed by the composition isomorphism of the action, is the
inverse push of `I_(α b)⁻¹` to `I_b⁻¹`.

## Main results

* `Grading.GCentre.segInv_tensor`: the inverse push by a tensor product.
* `Grading.GCentre.inducedCrossingIso`: a crossed induction as an induced object, below the centre.
* `Grading.GCentre.e_compObjIso_inducedCrossingIso`: a crossing of a crossed induction.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}

section Tensor

variable {a b c g g' g'' : G} {n m p : ℕ} {S : Fin n → C} {S' : Fin m → C} {S'' : Fin p → C}
  (hS : γ.IsRepresentativeSimples k a S) (hS' : γ.IsRepresentativeSimples k b S')
  (hS'' : γ.IsRepresentativeSimples k c S'') (V : C)
  [HasBiproduct (summand S (duals S) V)] [HasBiproduct (summand S' (duals S') V)]
  [HasBiproduct (summand S'' (duals S'') V)]

/-- The inverse push by a tensor product is the composite of those by the factors. -/
theorem segInv_tensor (U W : C) (hU : γ.component g U) (he : a * g = b) (hW : γ.component g' W)
    (he' : b * g' = c) (hUW : γ.component g'' (U ⊗ W)) (he'' : a * g'' = c) :
    segInv hS hS'' V (U ⊗ W) hUW he'' =
      (α_ U W (indObj S'' (duals S'') V)).hom ≫ U ◁ segInv hS' hS'' V W hW he' ≫
        (α_ U (indObj S' (duals S') V) W).inv ≫ segInv hS hS' V U hU he ▷ W ≫
          (α_ (indObj S (duals S) V) U W).hom := by
  have e : segIso hS hS'' V (U ⊗ W) hUW he'' = (α_ _ U W).symm ≪≫
      whiskerRightIso (segIso hS hS' V U hU he) W ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso U (segIso hS' hS'' V W hW he') ≪≫ (α_ _ _ _).symm :=
    Iso.ext (segHom_comp hS hS' hS'' V U (Uᘁ : C) W (Wᘁ : C) ((U ⊗ W)ᘁ : C) hU he hW he' hUW
      he'')
  exact (congrArg Iso.inv e).trans (by simp)

end Tensor

variable {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

/-- The crossing of degree `g` of the induction of `V`, as the object `I_g⁻¹` below the centre. -/
def inducedCrossingIso (g : G) (V : C) :
    (cr g (induced (hR 1) V)).pt.1 ≅ indObj (R g⁻¹) (duals (R g⁻¹)) V :=
  let i := crossingIsoInducedAt (hR g⁻¹) (hR 1) V (an g) (cr g (induced (hR 1) V))
  ⟨i.hom.f, i.inv.f, iso_hom_inv_f i, iso_inv_hom_f i⟩

theorem e_inducedCrossingIso (g : G) (V W : C) (hW : γ.component g W) :
    ((cr g (induced (hR 1) V)).e W hW).hom ≫ (inducedCrossingIso hR an cr g V).hom ▷ W =
      segInv (hR g⁻¹) (hR 1) V W hW (inv_mul_cancel g) :=
  (e_crossingIsoInducedAt (hR g⁻¹) (hR 1) V (an g) (cr g (induced (hR 1) V)) W hW).trans
    (segIso_inv _ _ _ _ _ _)

/-- **The crossing of a crossed induction**, followed by the composition isomorphism, is an
inverse push. -/
theorem e_compObjIso_inducedCrossingIso (α b : G) (V U : C) (hU : γ.component α U)
    (he : (α * b)⁻¹ * α = b⁻¹) :
    ((cr α (cr b (induced (hR 1) V)).pt).e U hU).hom ≫
        ((Crossing.compObjIso an cr α b (induced (hR 1) V)).hom.f ≫
          (inducedCrossingIso hR an cr (α * b) V).hom) ▷ U =
      U ◁ (inducedCrossingIso hR an cr b V).hom ≫
        segInv (hR (α * b)⁻¹) (hR b⁻¹) V U hU he := by
  set A := induced (hR 1) V
  have hW := (an b).mem
  have hUW : γ.component (α * b) (U ⊗ (an b).V) := γ.tensor_mem hU hW
  refine (an b).eq_of_whiskerRight ?_
  have h0 : ((cr (α * b) A).e _ hUW).hom =
      (Crossing.pairE (cr b A) (cr α _) U (an b).V hU hW).hom ≫
        (Crossing.compObjIso an cr α b A).hom.f ▷ (U ⊗ (an b).V) := by
    rw [← Crossing.comp_e_tensor (cr b A) (cr α _) (an α) _ _ hU hW hUW]
    exact ((Crossing.isOver_compObjIso an cr α b A _ hUW).trans
      (Crossing.whiskerLeft_id_f_comp _ A _)).symm
  have h1 := e_inducedCrossingIso hR an cr (α * b) V (U ⊗ (an b).V) hUW
  have h2 := e_inducedCrossingIso hR an cr b V (an b).V hW
  rw [h0, segInv_tensor (hR (α * b)⁻¹) (hR b⁻¹) (hR 1) V U (an b).V hU he hW
    (inv_mul_cancel b) hUW, ← h2] at h1
  simp only [Crossing.pairE_hom] at h1
  refine (cancel_epi (U ◁ ((cr b A).e (an b).V hW).hom ≫
    (α_ U (cr b A).pt.1 (an b).V).inv)).1 ?_
  refine (cancel_mono (α_ (indObj (R (α * b)⁻¹) (duals (R (α * b)⁻¹)) V) U (an b).V).hom).1 ?_
  refine (cancel_epi (α_ U (an b).V A.1).hom).1 ?_
  calc _ = ((α_ U (an b).V A.1).hom ≫ U ◁ ((cr b A).e (an b).V hW).hom ≫
        (α_ U (cr b A).pt.1 (an b).V).inv ≫
          ((cr α (cr b A).pt).e U hU).hom ▷ (an b).V ≫
            (α_ (cr α (cr b A).pt).pt.1 U (an b).V).hom) ≫
          (Crossing.compObjIso an cr α b A).hom.f ▷ (U ⊗ (an b).V) ≫
            (inducedCrossingIso hR an cr (α * b) V).hom ▷ (U ⊗ (an b).V) := by monoidal
    _ = _ := by
      refine Eq.trans ?_ (h1.trans ?_)
      · exact (Category.assoc _ _ _).symm
      · monoidal

end TensorCat.Grading.GCentre
