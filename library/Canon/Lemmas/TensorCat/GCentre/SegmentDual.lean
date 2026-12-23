/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.InductionDual
import Canon.Lemmas.TensorCat.GCentre.Segment

/-!
# The duals of the pushes of induced objects

For representative families `S` and `S'` of degrees `a` and `b = a * g` the weighted evaluations
of `I_a V'` with `I_a V` and of `I_b V'` with `I_b V`, the weights being inverse right dimensions,
commute with the pushes by an object of degree `g`.  So the mate of such a push is the push of the
dual object on the dual induced objects.

## Main results

* `Grading.GCentre.segHom_segHom_biprodEv`: the pushes commute with the weighted evaluations.
* `Grading.GCentre.segHom_congr`: a push does not depend on the dual of the pushing object.
* `Grading.GCentre.rightMate_segHom`, `Grading.GCentre.rightMate_segInv`: the mates of the pushes
  and of their inverses.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {γ : Grading G C}
  {a b g : G} {n m : ℕ} {S : Fin n → C} {S' : Fin m → C}
  (hS : γ.IsRepresentativeSimples k a S) (hS' : γ.IsRepresentativeSimples k b S')

section Congr

variable (V : C) [HasBiproduct (summand S (duals S) V)] [HasBiproduct (summand S' (duals S') V)]

/-- The push does not depend on the dual of the pushing object. -/
theorem segHom_congr (U U' U'' : C) (hU : γ.component g U) (he : a * g = b) [ExactPairing U U']
    [ExactPairing U U''] : segHom hS hS' V U U' hU he = segHom hS hS' V U U'' hU he := by
  simpa using (segHom_natural hS hS' V U U' U U'' hU he hU he (𝟙 U)).symm

end Congr

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

section Pairing

omit [MonoidalLinear k C] in
include hS in
/-- A member has no nonzero pairing with the dual of another member. -/
theorem pairing_eq_zero {i j : Fin n} (hij : i ≠ j) (f : S i ⊗ ((S j)ᘁ : C) ⟶ 𝟙_ C) : f = 0 := by
  obtain ⟨t, rfl⟩ := exists_whiskerRight_comp_evaluation (B := S j) f
  rw [hS.eq_zero i j hij t, MonoidalPreadditive.zero_whiskerRight, zero_comp]

include hS in
/-- A pairing of a member with its dual is a multiple of the evaluation. -/
theorem pairing_eq_smul (i : Fin n) (f : S i ⊗ ((S i)ᘁ : C) ⟶ 𝟙_ C) :
    ∃ c : k, f = c • ε_ ((S i)ᘁ : C) (S i) := by
  obtain ⟨t, rfl⟩ := exists_whiskerRight_comp_evaluation (B := S i) f
  obtain ⟨c, rfl⟩ := exists_eq_smul hS i t
  exact ⟨c, by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, id_whiskerRight,
    Category.id_comp]⟩

variable {d : Fin n → k} {d' : Fin m → k}
  (hd : ∀ i, rightTrace (S i) ((S i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0)
  (hd' : ∀ l, rightTrace (S' l) ((S' l)ᘁ : C) (𝟙 _) = d' l • 𝟙 _)

include hS hd hd0 hd' in
/-- The pairing of `S i` with its dual from `p : S i ⊗ U ⟶ S' l` and the mate of `q` by a
coevaluation of `U`, when `q ≫ p` is the scalar `e`. -/
theorem capRed_rightMate (U U' : C) [ExactPairing U U'] (i : Fin n) (l : Fin m)
    (p : S i ⊗ U ⟶ S' l) (q : S' l ⟶ S i ⊗ U) (e : k) (hqp : q ≫ p = e • 𝟙 _) :
    capRed U U' ((p ⊗ₘ rightMate (S' l) ((S' l)ᘁ : C) (S i ⊗ U) (U' ⊗ ((S i)ᘁ : C)) q) ≫
        ε_ ((S' l)ᘁ : C) (S' l)) = (e * d' l * (d i)⁻¹) • ε_ ((S i)ᘁ : C) (S i) := by
  obtain ⟨c, hc⟩ := pairing_eq_smul hS i
    (capRed U U' ((p ⊗ₘ rightMate (S' l) ((S' l)ᘁ : C) (S i ⊗ U) (U' ⊗ ((S i)ᘁ : C)) q) ≫
      ε_ ((S' l)ᘁ : C) (S' l)))
  have key := coevaluation_capRed U U' (S i) ((S i)ᘁ : C) (S' l) ((S' l)ᘁ : C) p q
  have hi : η_ (S i) ((S i)ᘁ : C) ≫ ε_ ((S i)ᘁ : C) (S i) = d i • 𝟙 _ := by
    rw [← hd i]; simp [rightTrace]
  rw [hc, Linear.comp_smul, hi, hqp, rightTrace_smul, hd' l, smul_smul, smul_smul] at key
  rw [hc]
  have h2 := smul_eq_smul_of_unit key (ε_ ((S i)ᘁ : C) (S i))
  calc c • ε_ ((S i)ᘁ : C) (S i) = (d i)⁻¹ • (c * d i) • ε_ ((S i)ᘁ : C) (S i) := by
        rw [smul_smul, ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ (hd0 i), mul_one]
    _ = _ := by rw [h2, smul_smul]; congr 1; ring

end Pairing

section Evaluation

variable (V V' : C) [HasBiproduct (summand S (duals S) V)] [HasBiproduct (summand S' (duals S') V)]
  [HasBiproduct (summand S (duals S) V')] [HasBiproduct (summand S' (duals S') V')]
  [ExactPairing V V'] {d : Fin n → k} {d' : Fin m → k}
  (hd : ∀ i, rightTrace (S i) ((S i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0)
  (hd' : ∀ l, rightTrace (S' l) ((S' l)ᘁ : C) (𝟙 _) = d' l • 𝟙 _) (hd0' : ∀ l, d' l ≠ 0)

omit [MonoidalLinear k C] [PivotalCategoryB C] [ExactPairing V V'] in
/-- Two pushes in a row, on a pair of summands. -/
theorem inj_tensor_inj_segHom_segHom (U U' : C) (hU : γ.component g U) (he : a * g = b)
    [ExactPairing U U'] {T : C} (i j : Fin n)
    (f : indObj S' (duals S') V' ⊗ indObj S' (duals S') V ⟶ T) :
    (inj S (duals S) V' i ⊗ₘ inj S (duals S) V j) ▷ U ≫
        (α_ (indObj S (duals S) V') (indObj S (duals S) V) U).hom ≫
        indObj S (duals S) V' ◁ segHom hS hS' V U U' hU he ≫
          (α_ (indObj S (duals S) V') U (indObj S' (duals S') V)).inv ≫
            segHom hS hS' V' U U' hU he ▷ indObj S' (duals S') V ≫
              (α_ U (indObj S' (duals S') V') (indObj S' (duals S') V)).hom ≫ U ◁ f =
      crossPair V V' U U'
        ((segIota hS' V' (S i ⊗ U) (mem_mul he (hS.mem i) hU) (U' ⊗ ((S i)ᘁ : C)) ⊗ₘ
          segIota hS' V (S j ⊗ U) (mem_mul he (hS.mem j) hU) (U' ⊗ ((S j)ᘁ : C))) ≫ f) := by
  have f1 := inj_segHom hS hS' V U U' hU he j
  have f2 := inj_segHom hS hS' V' U U' hU he i
  dsimp only [segComp] at f1 f2
  dsimp only [crossPair]
  rw [tensorHom_def', tensorHom_def']
  calc
    _ = (α_ _ _ U).hom ≫ summand S (duals S) V' i ◁ (inj S (duals S) V j ▷ U) ≫
          (inj S (duals S) V' i ▷ (indObj S (duals S) V ⊗ U) ≫
            indObj S (duals S) V' ◁ segHom hS hS' V U U' hU he) ≫
            (α_ _ U _).inv ≫ segHom hS hS' V' U U' hU he ▷ indObj S' (duals S') V ≫
              (α_ U _ _).hom ≫ U ◁ f := by
      monoidal
    _ = (α_ _ _ U).hom ≫ summand S (duals S) V' i ◁
          (inj S (duals S) V j ▷ U ≫ segHom hS hS' V U U' hU he) ≫
          (α_ _ U _).inv ≫ (inj S (duals S) V' i ▷ U ≫ segHom hS hS' V' U U' hU he) ▷
            indObj S' (duals S') V ≫ (α_ U _ _).hom ≫ U ◁ f := by
      rw [← whisker_exchange]; monoidal
    _ = (α_ _ _ U).hom ≫ summand S (duals S) V' i ◁ pushR V U U' ((S j)ᘁ : C) (S j) U ≫
          (α_ _ U _).inv ≫
          ((summand S (duals S) V' i ⊗ U) ◁
              segIota hS' V (S j ⊗ U) (mem_mul he (hS.mem j) hU) (U' ⊗ ((S j)ᘁ : C)) ≫
            pushR V' U U' ((S i)ᘁ : C) (S i) U ▷ indObj S' (duals S') V) ≫
              (U ◁ segIota hS' V' (S i ⊗ U) (mem_mul he (hS.mem i) hU) (U' ⊗ ((S i)ᘁ : C))) ▷
                indObj S' (duals S') V ≫ (α_ U _ _).hom ≫ U ◁ f := by
      rw [f1, f2]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

include hd hd0 hd' hd0' in
/-- **The pushes commute with the weighted evaluations** of the induced objects. -/
theorem segHom_segHom_biprodEv (U U' : C) (hU : γ.component g U) (he : a * g = b)
    [ExactPairing U U'] :
    (α_ (indObj S (duals S) V') (indObj S (duals S) V) U).hom ≫
        indObj S (duals S) V' ◁ segHom hS hS' V U U' hU he ≫
          (α_ (indObj S (duals S) V') U (indObj S' (duals S') V)).inv ≫
            segHom hS hS' V' U U' hU he ▷ indObj S' (duals S') V ≫
              (α_ U (indObj S' (duals S') V') (indObj S' (duals S') V)).hom ≫
                U ◁ biprodEv (summand S' (duals S') V) (summand S' (duals S') V')
                  (fun l => (d' l)⁻¹) =
      biprodEv (summand S (duals S) V) (summand S (duals S) V') (fun i => (d i)⁻¹) ▷ U ≫
        (λ_ U).hom ≫ (ρ_ U).inv := by
  classical
  apply indObj_tensor_indObj_hom_ext (duals S) V V'
  intro i j
  rw [inj_tensor_inj_segHom_segHom hS hS' V V' U U' hU he i j, ← comp_whiskerRight_assoc]
  have term : ∀ {A' Z B' W : C} (l : Fin m) (x : U' ⊗ A' ⟶ ((S' l)ᘁ : C)) (p : Z ⊗ U ⟶ S' l)
      (x' : U' ⊗ B' ⟶ ((S' l)ᘁ : C)) (y : W ⊗ U ⟶ S' l),
      crossPair V V' U U' (((dmap V' x p ≫ inj S' (duals S') V' l) ⊗ₘ
          (dmap V x' y ≫ inj S' (duals S') V l)) ≫
          biprodEv (summand S' (duals S') V) (summand S' (duals S') V') (fun l => (d' l)⁻¹)) =
        (d' l)⁻¹ • (capMid V V' A' W (capRed U U' ((p ⊗ₘ x') ≫ ε_ ((S' l)ᘁ : C) (S' l))) ▷ U ≫
          capOut U U' ((x ⊗ₘ y) ≫ ε_ (S' l) ((S' l)ᘁ : C))) := by
    intro A' Z B' W l x p x' y
    rw [dmap_inj_tensor_biprodEv (duals S') V V', crossPair_smul]
    congr 1
    exact pushR_pushR_capMid U U' V V' _ _
  have off : ∀ {A' Z B' W : C} {l l' : Fin m} (_ : l ≠ l') (x : U' ⊗ A' ⟶ ((S' l)ᘁ : C))
      (p : Z ⊗ U ⟶ S' l) (x' : U' ⊗ B' ⟶ ((S' l')ᘁ : C)) (y : W ⊗ U ⟶ S' l'),
      crossPair V V' U U' (((dmap V' x p ≫ inj S' (duals S') V' l) ⊗ₘ
          (dmap V x' y ≫ inj S' (duals S') V l')) ≫
          biprodEv (summand S' (duals S') V) (summand S' (duals S') V') (fun l => (d' l)⁻¹)) = 0 := by
    intro A' Z B' W l l' h x p x' y
    rw [ι_tensor_ι_biprodEv_ne (summand S' (duals S') V) (summand S' (duals S') V') _ h,
      crossPair_zero]
  obtain ⟨D⟩ := hS'.nonempty_decomposition (mem_mul he (hS.mem i) hU)
  by_cases hij : i = j
  · subst hij
    have zero : ∀ (l l' : Fin m) (hl : l = l') (x : U' ⊗ ((S i)ᘁ : C) ⟶ ((S' l)ᘁ : C))
        (p : S i ⊗ U ⟶ S' l) (q : S' l' ⟶ S i ⊗ U) (y : S i ⊗ U ⟶ S' l'),
        q ≫ p ≫ eqToHom (congrArg S' hl) = 0 →
        crossPair V V' U U' (((dmap V' x p ≫ inj S' (duals S') V' l) ⊗ₘ
            (dmap V (rightMate (S' l') ((S' l')ᘁ : C) (S i ⊗ U) (U' ⊗ ((S i)ᘁ : C)) q) y ≫
              inj S' (duals S') V l')) ≫
            biprodEv (summand S' (duals S') V) (summand S' (duals S') V') (fun l => (d' l)⁻¹)) =
          0 := by
      rintro l _ rfl x p q y hqp
      rw [eqToHom_refl, Category.comp_id] at hqp
      rw [term, capRed_rightMate hS hd hd0 hd' U U' i _ _ _ 0 (by rw [hqp, zero_smul]),
        zero_mul, zero_mul, zero_smul, capMid_zero, MonoidalPreadditive.zero_whiskerRight,
        zero_comp, smul_zero]
    have hs : ∀ s, crossPair V V' U U'
        (((dmap V' (rightMate (S' (D.idx s)) ((S' (D.idx s))ᘁ : C) (S i ⊗ U)
              (U' ⊗ ((S i)ᘁ : C)) (D.ι s)) (D.π s) ≫ inj S' (duals S') V' (D.idx s)) ⊗ₘ
            ∑ t, dmap V (rightMate (S' (D.idx t)) ((S' (D.idx t))ᘁ : C) (S i ⊗ U)
              (U' ⊗ ((S i)ᘁ : C)) (D.ι t)) (D.π t) ≫ inj S' (duals S') V (D.idx t)) ≫
          biprodEv (summand S' (duals S') V) (summand S' (duals S') V') (fun l => (d' l)⁻¹)) =
        (d i)⁻¹ • (capMid V V' ((S i)ᘁ : C) (S i) (ε_ ((S i)ᘁ : C) (S i)) ▷ U ≫
          capOut U U' ((U' ⊗ ((S i)ᘁ : C)) ◁ (D.π s ≫ D.ι s) ≫
            ε_ (S i ⊗ U) (U' ⊗ ((S i)ᘁ : C)))) := by
      intro s
      rw [tensor_sum, Preadditive.sum_comp, crossPair_sum, Finset.sum_eq_single s]
      · rw [term, capRed_rightMate hS hd hd0 hd' U U' i _ _ _ 1 (by rw [D.ι_π, one_smul]),
          capMid_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, smul_smul, one_mul,
          ← mul_assoc, inv_mul_cancel₀ (hd0' _), one_mul, tensorHom_def', Category.assoc,
          rightMate_evaluation, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      · intro t _ hts
        by_cases hl : D.idx s = D.idx t
        · refine zero _ _ hl _ _ _ _ ?_
          rw [← Category.assoc, D.ι_π_ne t s hts, zero_comp]
        · exact off hl _ _ _ _
      · exact fun hs => absurd (Finset.mem_univ s) hs
    have hr : (inj S (duals S) V' i ⊗ₘ inj S (duals S) V i) ≫
        biprodEv (summand S (duals S) V) (summand S (duals S) V') (fun i => (d i)⁻¹) =
          (d i)⁻¹ • (capMid V V' ((S i)ᘁ : C) (S i) (ε_ ((S i)ᘁ : C) (S i)) ≫
            ε_ (S i) ((S i)ᘁ : C)) := by
      have := ι_tensor_ι_biprodEv (summand S (duals S) V) (summand S (duals S) V')
        (fun i => (d i)⁻¹) i (𝟙 _) (𝟙 _)
      rw [Category.id_comp, Category.id_comp, tensorHom_id, id_whiskerRight, Category.id_comp,
        summandPairing_evaluation] at this
      exact this
    rw [segIota_eq hS' V' _ D, segIota_eq hS' V _ D]
    unfold iotaOf
    rw [sum_tensor, Preadditive.sum_comp, crossPair_sum, Finset.sum_congr rfl fun s _ => hs s,
      ← Finset.smul_sum, ← Preadditive.comp_sum, ← capOut_sum, ← Preadditive.sum_comp,
      ← whiskerLeft_sum, D.total, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      capOut_tensor_evaluation, hr, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      comp_whiskerRight, Category.assoc]
  · obtain ⟨E⟩ := hS'.nonempty_decomposition (mem_mul he (hS.mem j) hU)
    have hz : crossPair V V' U U'
        ((iotaOf (duals S') V' D (U' ⊗ ((S i)ᘁ : C)) ⊗ₘ
          iotaOf (duals S') V E (U' ⊗ ((S j)ᘁ : C))) ≫
        biprodEv (summand S' (duals S') V) (summand S' (duals S') V') (fun l => (d' l)⁻¹)) = 0 := by
      unfold iotaOf
      rw [sum_tensor, Preadditive.sum_comp, crossPair_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [tensor_sum, Preadditive.sum_comp, crossPair_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hl : D.idx s = E.idx t
      · have zero : ∀ (l l' : Fin m) (_ : l = l') (x : U' ⊗ ((S i)ᘁ : C) ⟶ ((S' l)ᘁ : C))
            (p : S i ⊗ U ⟶ S' l) (x' : U' ⊗ ((S j)ᘁ : C) ⟶ ((S' l')ᘁ : C))
            (y : S j ⊗ U ⟶ S' l'),
            crossPair V V' U U' (((dmap V' x p ≫ inj S' (duals S') V' l) ⊗ₘ
                (dmap V x' y ≫ inj S' (duals S') V l')) ≫
                biprodEv (summand S' (duals S') V) (summand S' (duals S') V')
                  (fun l => (d' l)⁻¹)) = 0 := by
          rintro l _ rfl x p x' y
          rw [term, pairing_eq_zero hS hij (capRed U U' _), capMid_zero,
            MonoidalPreadditive.zero_whiskerRight, zero_comp, smul_zero]
        exact zero _ _ hl _ _ _ _
      · exact off hl _ _ _ _
    have hr : (inj S (duals S) V' i ⊗ₘ inj S (duals S) V j) ≫
        biprodEv (summand S (duals S) V) (summand S (duals S) V') (fun i => (d i)⁻¹) = 0 := by
      have := ι_tensor_ι_biprodEv_ne (summand S (duals S) V) (summand S (duals S) V')
        (fun i => (d i)⁻¹) hij (𝟙 _) (𝟙 _)
      rwa [Category.id_comp, Category.id_comp] at this
    rw [segIota_eq hS' V' _ D, segIota_eq hS' V _ E, hz, hr,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]

end Evaluation

section Mate

variable (V V' : C) [HasBiproduct (summand S (duals S) V)] [HasBiproduct (summand S' (duals S') V)]
  [HasBiproduct (summand S (duals S) V')] [HasBiproduct (summand S' (duals S') V')]
  [ExactPairing V V'] {d : Fin n → k} {d' : Fin m → k}
  (hd : ∀ i, rightTrace (S i) ((S i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0)
  (hd' : ∀ l, rightTrace (S' l) ((S' l)ᘁ : C) (𝟙 _) = d' l • 𝟙 _) (hd0' : ∀ l, d' l ≠ 0)

include hd hd' in
/-- **The mate of a push** for the weighted pairings of the induced objects is the push by the
dual object on the dual induced objects. -/
theorem rightMate_segHom (U U' U'' : C) (hU : γ.component g U) (he : a * g = b)
    {g' : G} (hU' : γ.component g' U') (he' : b * g' = a)
    [ExactPairing U U'] [ExactPairing U' U''] :
    letI := biprodPairing (summand S (duals S) V) (summand S (duals S) V') (fun i => (d i)⁻¹)
      (fun i => inv_ne_zero (hd0 i))
    letI := biprodPairing (summand S' (duals S') V) (summand S' (duals S') V')
      (fun i => (d' i)⁻¹) (fun i => inv_ne_zero (hd0' i))
    rightMate (indObj S (duals S) V ⊗ U) (U' ⊗ indObj S (duals S) V')
        (U ⊗ indObj S' (duals S') V) (indObj S' (duals S') V' ⊗ U')
        (segHom hS hS' V U U' hU he) = segHom hS' hS V' U' U'' hU' he' := by
  let pa : ExactPairing (indObj S (duals S) V) (indObj S (duals S) V') :=
    biprodPairing (summand S (duals S) V) (summand S (duals S) V') (fun i => (d i)⁻¹)
      (fun i => inv_ne_zero (hd0 i))
  let pb : ExactPairing (indObj S' (duals S') V) (indObj S' (duals S') V') :=
    biprodPairing (summand S' (duals S') V) (summand S' (duals S') V')
      (fun i => (d' i)⁻¹) (fun i => inv_ne_zero (hd0' i))
  symm
  apply eq_rightMate_of_evaluation
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  have key : (α_ _ _ _).hom ≫ indObj S (duals S) V' ◁ segHom hS hS' V U U' hU he ≫
        (α_ _ _ _).inv ≫ segHom hS hS' V' U U' hU he ▷ indObj S' (duals S') V ≫ (α_ _ _ _).hom ≫
          U ◁ ε_ (indObj S' (duals S') V) (indObj S' (duals S') V') =
      ε_ (indObj S (duals S) V) (indObj S (duals S) V') ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv :=
    segHom_segHom_biprodEv hS hS' V V' hd hd0 hd' hd0' U U' hU he
  have hUU : γ.component (g' * g) (U' ⊗ U) := γ.tensor_mem hU' hU
  have e1 : b * (g' * g) = b := by rw [← mul_assoc, he', he]
  have nat := segHom_natural hS' hS' V' (U' ⊗ U) (U' ⊗ U'') (𝟙_ C) (𝟙_ C) hUU e1 γ.unit_mem
    (mul_one b) (ε_ U U')
  rw [segHom_unit hS' V', segHom_tensor hS' hS hS' V' U' U'' U U' hU' he' hU he hUU e1] at nat
  calc
    _ = 𝟙 _ ⊗≫ segHom hS' hS V' U' U'' hU' he' ▷ (indObj S (duals S) V ⊗ U) ⊗≫
          U' ◁ (ε_ (indObj S (duals S) V) (indObj S (duals S) V') ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv)
            ⊗≫ ε_ U U' := by monoidal
    _ = 𝟙 _ ⊗≫ (segHom hS' hS V' U' U'' hU' he' ▷ (indObj S (duals S) V ⊗ U) ≫
          (U' ⊗ indObj S (duals S) V') ◁ segHom hS hS' V U U' hU he) ⊗≫
            U' ◁ segHom hS hS' V' U U' hU he ▷ indObj S' (duals S') V ⊗≫
              ((U' ⊗ U) ◁ ε_ (indObj S' (duals S') V) (indObj S' (duals S') V') ≫
                ε_ U U' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← key]; monoidal
    _ = 𝟙 _ ⊗≫ (indObj S' (duals S') V' ⊗ U') ◁ segHom hS hS' V U U' hU he ⊗≫
          (((α_ _ U' U).inv ≫ segHom hS' hS V' U' U'' hU' he' ▷ U ≫ (α_ U' _ U).hom ≫
            U' ◁ segHom hS hS' V' U U' hU he ≫ (α_ U' U _).inv) ≫
              ε_ U U' ▷ indObj S' (duals S') V') ▷ indObj S' (duals S') V ⊗≫
            ε_ (indObj S' (duals S') V) (indObj S' (duals S') V') := by
      rw [← whisker_exchange, whisker_exchange (ε_ U U')]; monoidal
    _ = _ := by
      rw [← nat]; monoidal

include hd hd' in
/-- **The mate of the inverse of a push** is the inverse push on the dual induced objects. -/
theorem rightMate_segInv (U U' : C) (hU : γ.component g U) (he : a * g = b)
    {g' : G} (hU' : γ.component g' U') (he' : b * g' = a) [ExactPairing U U'] :
    letI := biprodPairing (summand S (duals S) V) (summand S (duals S) V') (fun i => (d i)⁻¹)
      (fun i => inv_ne_zero (hd0 i))
    letI := biprodPairing (summand S' (duals S') V) (summand S' (duals S') V')
      (fun i => (d' i)⁻¹) (fun i => inv_ne_zero (hd0' i))
    rightMate (U ⊗ indObj S' (duals S') V) (indObj S' (duals S') V' ⊗ U')
        (indObj S (duals S) V ⊗ U) (U' ⊗ indObj S (duals S) V')
        (segInv hS hS' V U hU he) = segInv hS' hS V' U' hU' he' := by
  let pa : ExactPairing (indObj S (duals S) V) (indObj S (duals S) V') :=
    biprodPairing (summand S (duals S) V) (summand S (duals S) V') (fun i => (d i)⁻¹)
      (fun i => inv_ne_zero (hd0 i))
  let pb : ExactPairing (indObj S' (duals S') V) (indObj S' (duals S') V') :=
    biprodPairing (summand S' (duals S') V) (summand S' (duals S') V')
      (fun i => (d' i)⁻¹) (fun i => inv_ne_zero (hd0' i))
  have h : segHom hS' hS V' U' (U'ᘁ : C) hU' he' ≫ rightMate (U ⊗ indObj S' (duals S') V)
      (indObj S' (duals S') V' ⊗ U') (indObj S (duals S) V ⊗ U) (U' ⊗ indObj S (duals S) V')
      (segInv hS hS' V U hU he) = 𝟙 _ := by
    rw [← rightMate_segHom hS hS' V V' hd hd0 hd' hd0' U U' (U'ᘁ : C) hU he hU' he',
      ← rightMate_comp, segHom_congr hS hS' V U U' (Uᘁ : C) hU he, segInv_segHom, rightMate_id]
  rw [← Category.comp_id (segInv hS' hS V' U' hU' he'), ← h, ← Category.assoc, segInv_segHom,
    Category.id_comp]

end Mate

end TensorCat.Grading.GCentre
