import Canon.Lemmas.StatementNotions.CompleteHopf.TensorFiltration
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum

/-!
# Properties of complete Hopf algebras

The counit and the antipode of a complete Hopf algebra are determined by the comultiplication, and
they have the usual values on group-like and on primitive elements.

## Main results

* `StatementNotions.CompleteHopfAlgebra.eq`
* `StatementNotions.CompleteHopfAlgebra.isUnit_one_sub`
* `StatementNotions.CompleteHopfAlgebra.antipode_mul_self`,
  `StatementNotions.CompleteHopfAlgebra.antipode_of_primitive`
-/

open GoldmanTuraev
open scoped TensorProduct

namespace StatementNotions.CompleteHopfAlgebra

variable {k A A₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}
  (H : CompleteHopfAlgebra F F₂ l r Δ)

include H

/-- A complete Hopf algebra is its own completion. -/
theorem isCompletion : IsCompletion F F LinearMap.id :=
  isCompletion_id_iff.2 H.complete

/-- The completed tensor square is the completion of the tensor square. -/
theorem isCompletion_square : IsCompletion (tensorFiltration F F) F₂ (tensorLift l r) :=
  H.square

/-- An element of every step vanishes. -/
theorem eq_zero {x : A} (hx : ∀ m, x ∈ F m) : x = 0 :=
  H.isCompletion.eq_zero hx

/-- The steps are left ideals. -/
theorem mul_mem_left (m : ℕ) (x : A) {y : A} (hy : y ∈ F m) : x * y ∈ F m :=
  zero_add m ▸ H.mul_mem (i := 0) (H.filtration_zero ▸ Submodule.mem_top) hy

/-- The steps are right ideals. -/
theorem mul_mem_right (m : ℕ) {x : A} (y : A) (hx : x ∈ F m) : x * y ∈ F m :=
  H.mul_mem (j := 0) hx (H.filtration_zero ▸ Submodule.mem_top)

/-- **The geometric series.** -/
theorem isUnit_one_sub {x : A} (hx : x ∈ F 1) : IsUnit (1 - x) := by
  have hpow : ∀ m, x ^ m ∈ F m := fun m => by
    induction m with
    | zero => exact H.filtration_zero ▸ Submodule.mem_top
    | succ m ih => exact pow_succ x m ▸ H.mul_mem ih hx
  obtain ⟨y, hy⟩ := H.isCompletion.exists_limit (a := fun m => ∑ i ∈ Finset.range m, x ^ i)
    fun m m' hm => by
      rw [← Finset.sum_Ico_eq_sub _ hm]
      exact sum_mem fun i hi => H.antitone (Finset.mem_Ico.1 hi).1 (hpow i)
  have h1 : (1 - x) * y = 1 := sub_eq_zero.1 (H.eq_zero fun m => by
    have h := sub_mem (H.mul_mem_left m (1 - x) (hy m)) (hpow m)
    rwa [LinearMap.id_apply, mul_sub, mul_neg_geom_sum, sub_sub, sub_add_cancel] at h)
  have h2 : y * (1 - x) = 1 := sub_eq_zero.1 (H.eq_zero fun m => by
    have h := sub_mem (H.mul_mem_right m (1 - x) (hy m)) (hpow m)
    rwa [LinearMap.id_apply, sub_mul, geom_sum_mul_neg, sub_sub, sub_add_cancel] at h)
  exact ⟨⟨1 - x, y, h1, h2⟩, rfl⟩

/-- The antipode of a group-like element is its inverse. -/
theorem antipode_mul_self {g : A} (hg : Δ g = l g * r g) (hε : H.counit g = 1) :
    H.antipode g * g = 1 ∧ g * H.antipode g = 1 := by
  have h : ∀ m, Δ g - tensorLift l r (g ⊗ₜ g) ∈ F₂ m := fun m => by
    rw [hg]
    exact (sub_self (l g * r g)).symm ▸ zero_mem _
  refine ⟨sub_eq_zero.1 (H.eq_zero fun m => ?_), sub_eq_zero.1 (H.eq_zero fun m => ?_)⟩
  · have h1 := H.antipode_left m g _ (h m)
    rwa [hε, map_one] at h1
  · have h1 := H.antipode_right m g _ (h m)
    rwa [hε, map_one] at h1

/-- The antipode fixes the unit. -/
theorem antipode_one : H.antipode 1 = 1 := by
  have h := (H.antipode_mul_self (g := 1) (by rw [map_one, map_one, map_one, mul_one])
    (map_one _)).1
  rwa [mul_one] at h

/-- On a primitive element the counit vanishes and the antipode is the negative. -/
theorem antipode_of_primitive {x : A} (hx : Δ x = l x + r x) :
    H.counit x = 0 ∧ H.antipode x = -x := by
  have h : ∀ m, Δ x - tensorLift l r (x ⊗ₜ 1 + 1 ⊗ₜ x) ∈ F₂ m := fun m => by
    have e : tensorLift l r (x ⊗ₜ 1 + 1 ⊗ₜ x) = l x + r x := by simp [tensorLift]
    rw [hx, e, sub_self]
    exact zero_mem _
  have h1 : algebraMap k A (H.counit x) = 0 := H.eq_zero fun m => by
    have h2 := H.counit_left m x _ (h m)
    rw [map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, one_smul,
      add_sub_cancel_right] at h2
    rwa [Algebra.algebraMap_eq_smul_one]
  refine ⟨by simpa using congrArg H.counit h1, eq_neg_of_add_eq_zero_left (H.eq_zero fun m => ?_)⟩
  have h2 := H.antipode_left m x _ (h m)
  rwa [h1, sub_zero, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, LinearMap.mul'_apply, H.antipode_one, mul_one, one_mul] at h2

/-- The counit is determined by the comultiplication. -/
theorem counit_eq (H' : CompleteHopfAlgebra F F₂ l r Δ) : H.counit = H'.counit := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨t, ht⟩ := H.isCompletion_square.exists_sub_mem 1 (Δ x)
  have h1 := H'.counit_eq_zero (H.counit_left 1 x t ht)
  have h2 := H.counit_eq_zero (H'.counit_right 1 x t ht)
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [← h1, ← h2]
  clear ht h1 h2
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => simp [mul_comm]

/-- The antipode is determined by the comultiplication. -/
theorem antipode_eq (H' : CompleteHopfAlgebra F F₂ l r Δ) : H.antipode = H'.antipode := by
  have hε := H.counit_eq H'
  let P : A ⊗[k] (A ⊗[k] A) →ₗ[k] A := LinearMap.mul' k A ∘ₗ
    TensorProduct.map H.antipode (LinearMap.mul' k A ∘ₗ H'.antipode.lTensor A)
  let Q : (A ⊗[k] A) ⊗[k] A →ₗ[k] A := LinearMap.mul' k A ∘ₗ
    TensorProduct.map (LinearMap.mul' k A ∘ₗ H.antipode.rTensor A) H'.antipode
  have hPQ : ∀ s, P s = Q ((TensorProduct.assoc k A A A).symm s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
      | tmul b c => exact (mul_assoc _ _ _).symm
  have hP : ∀ m t, ∃ s, Δ.toLinearMap.lTensor A t - (tensorLift l r).lTensor A s ∈
      tensorFiltration F F₂ m ∧
        P s - H.antipode (TensorProduct.rid k A (H.counit.toLinearMap.lTensor A t)) ∈ F m :=
    fun m t => by
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp, by simp⟩
      | add t t' ht ht' =>
        obtain ⟨s, h1, h2⟩ := ht
        obtain ⟨s', h1', h2'⟩ := ht'
        refine ⟨s + s', ?_, ?_⟩
        · rw [map_add, map_add, add_sub_add_comm]
          exact add_mem h1 h1'
        · rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
          exact add_mem h2 h2'
      | tmul a b =>
        obtain ⟨u, hu⟩ := H.isCompletion_square.exists_sub_mem m (Δ b)
        refine ⟨a ⊗ₜ u, ?_, ?_⟩
        · rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← TensorProduct.tmul_sub]
          exact tmul_mem_tensorFiltration (zero_add m) (H.filtration_zero ▸ Submodule.mem_top) hu
        · have h := H.mul_mem_left m (H.antipode a) (H'.antipode_right m b u hu)
          rw [← hε, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, ← map_smul] at h
          exact h
  have hQ : ∀ m t, ∃ s, Δ.toLinearMap.rTensor A t - (tensorLift l r).rTensor A s ∈
      tensorFiltration F₂ F m ∧
        Q s - H'.antipode (TensorProduct.lid k A (H.counit.toLinearMap.rTensor A t)) ∈ F m :=
    fun m t => by
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp, by simp⟩
      | add t t' ht ht' =>
        obtain ⟨s, h1, h2⟩ := ht
        obtain ⟨s', h1', h2'⟩ := ht'
        refine ⟨s + s', ?_, ?_⟩
        · rw [map_add, map_add, add_sub_add_comm]
          exact add_mem h1 h1'
        · rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
          exact add_mem h2 h2'
      | tmul a b =>
        obtain ⟨u, hu⟩ := H.isCompletion_square.exists_sub_mem m (Δ a)
        refine ⟨u ⊗ₜ b, ?_, ?_⟩
        · rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul]
          exact tmul_mem_tensorFiltration (add_zero m) hu (H.filtration_zero ▸ Submodule.mem_top)
        · have h := H.mul_mem_right m (H'.antipode b) (H.antipode_left m a u hu)
          rw [sub_mul, ← Algebra.smul_def, ← map_smul] at h
          exact h
  have hQ' : ∀ m, tensorFiltration (tensorFiltration F F) F m ≤ (F m).comap Q := fun m =>
    tensorFiltration_le.2 fun i j hij x hx y hy => hij ▸ H.mul_mem
      ((tensorFiltration_le (m := i)
        (S := (F i).comap (LinearMap.mul' k A ∘ₗ H.antipode.rTensor A))).2
          (fun a b hab x hx y hy => hab ▸ H.mul_mem (H.antipode_mem hx) hy) hx) (H'.antipode_mem hy)
  refine LinearMap.ext fun x => sub_eq_zero.1 (H.eq_zero fun m => ?_)
  obtain ⟨t, ht⟩ := H.isCompletion_square.exists_sub_mem m (Δ x)
  obtain ⟨s, hs, hs'⟩ := hP m t
  obtain ⟨s', hs₁, hs₁'⟩ := hQ m t
  have h1 := sub_mem hs₁ (H.coassoc m x t s ht hs)
  rw [sub_sub_sub_cancel_left, ← map_sub, rTensor_mem_tensorFiltration_iff H.isCompletion_square
    H.filtration_zero (antitone_tensorFiltration H.antitone H.antitone)] at h1
  have h2 := Submodule.mem_comap.1 (hQ' m h1)
  rw [map_sub, ← hPQ] at h2
  have h3 := H.antipode_mem (H.counit_right m x t ht)
  have h4 := H'.antipode_mem (H.counit_left m x t ht)
  rw [map_sub] at h3 h4
  have h5 := sub_mem (add_mem (add_mem h2 hs₁') h4) (add_mem hs' h3)
  rwa [sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel, sub_sub_sub_cancel_left] at h5

/-- The structure of a complete Hopf algebra is determined by the comultiplication. -/
theorem eq (H' : CompleteHopfAlgebra F F₂ l r Δ) : H = H' := by
  have h1 := H.counit_eq H'
  have h2 := H.antipode_eq H'
  cases H
  cases H'
  congr

end StatementNotions.CompleteHopfAlgebra
