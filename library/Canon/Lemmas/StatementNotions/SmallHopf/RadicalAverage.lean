/-
The averages of the maps that lower the radical filtration of a representation.
-/
import Canon.ChainFactorization.MatrixGenerators
import Canon.Lemmas.StatementNotions.SmallHopf.IdealImage
import Canon.Lemmas.StatementNotions.TwistedTrace.Reflection
import Mathlib.LinearAlgebra.Trace

/-!
# Averages and the radical filtration

Let `J` be a nilpotent ideal of a Hopf algebra that is stable under the square of the antipode, and
`V` a finite-dimensional representation, filtered by the subspaces `J ^ i V`.  An endomorphism that
lowers the filtration has average `0` under a left integral: its products with the transposed
averages of the endomorphisms are nilpotent, so that the average is orthogonal to all of them in the
trace form.

* `StatementNotions.SmallHopf.conjMap_eq_zero_of_lowers`.
-/

open Coalgebra TensorProduct ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

variable {k H V : Type*} [Field k] [Ring H] [AddCommGroup V] [Module k V]

open HopfAlgebra (antipode)

/-- The transpose of the average in the trace form, `b ↦ b' = ∑ t₂ b S(t₁)`, has values that commute
with the action up to the square of the antipode. -/
theorem exists_transpose [HopfAlgebra k H] [Module.Finite k V] (ρ : H →ₐ[k] Module.End k V)
    {t : H} (ht : Hopf.IsLeftIntegral k t) (b : Module.End k V) : ∃ b' : Module.End k V,
      (∀ y, LinearMap.trace k V (conjMap ρ t y * b) = LinearMap.trace k V (y * b')) ∧
      ∀ h, b' * ρ (antipode k (antipode k h)) = ρ h * b' := by
  let Φ : H ⊗[k] H →ₗ[k] Module.End k V := TensorProduct.lift (LinearMap.mk₂ k
    (fun x z => ρ z * b * ρ (antipode k x)) (fun x x' z => by simp [mul_add])
    (fun c x z => by simp) (fun x z z' => by simp [add_mul]) (fun c x z => by simp))
  have hΦ (x z : H) : Φ (x ⊗ₜ z) = ρ z * b * ρ (antipode k x) := rfl
  have hL (h : H) (X : H ⊗[k] H) : Φ (1 ⊗ₜ h * X) = ρ h * Φ X := by
    induction X with
    | zero => simp
    | tmul x z => simp [hΦ, mul_assoc]
    | add X Y hX hY => simp only [mul_add, map_add, hX, hY]
  have hR (h : H) (X : H ⊗[k] H) :
      Φ (antipode k h ⊗ₜ 1 * X) = Φ X * ρ (antipode k (antipode k h)) := by
    induction X with
    | zero => simp
    | tmul x z => simp [hΦ, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
    | add X Y hX hY => simp only [mul_add, add_mul, map_add, hX, hY]
  refine ⟨Φ (Coalgebra.comul t), fun y => ?_, fun h => ?_⟩
  · rw [conjMap_apply ρ _ _ _ (ℛ k t).eq, ← (ℛ k t).eq, map_sum, Finset.sum_mul, Finset.mul_sum,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ, mul_assoc, mul_assoc, LinearMap.trace_mul_comm]
    simp only [mul_assoc]
  · rw [← hR, ← hL]
    exact congrArg Φ (TwistedTrace.map_one_tmul_mul (AlgHom.id k (H ⊗[k] H))
      (fun h => by rw [AlgHom.id_apply, ← Bialgebra.comul_mul, ht h, map_smul]) h).symm

/-- **The average of a lowering map is zero**: for a nilpotent ideal `J` that is stable under the
square of the antipode, the average of a map that takes each `J ^ i V` to `J ^ (i + 1) V` is `0`. -/
theorem conjMap_eq_zero_of_lowers [HopfAlgebra k H] [Module.Finite k V] (ρ : H →ₐ[k] Module.End k V)
    {t : H} (ht : Hopf.IsLeftIntegral k t) {J : Ideal H} [J.IsTwoSided] (hJ : IsNilpotent J)
    (hS : ∀ h ∈ J, ∃ h' ∈ J, HopfAlgebra.antipode k (HopfAlgebra.antipode k h') = h)
    {y : Module.End k V}
    (hy : ∀ i, ∀ w ∈ idealImage ρ (J ^ i), y w ∈ idealImage ρ (J ^ (i + 1))) :
    conjMap ρ t y = 0 := by
  have hS' (i : ℕ) : ∀ h ∈ J ^ (i + 1), ∃ h' ∈ J ^ (i + 1), antipode k (antipode k h') = h := by
    induction i with
    | zero => rwa [zero_add, Submodule.pow_one]
    | succ i ih =>
      intro h hh
      rw [Submodule.pow_succ] at hh ⊢
      refine Submodule.smul_induction_on hh (fun a ha b hb => ?_) fun a b ha hb => ?_
      · obtain ⟨a', ha', rfl⟩ := ih a ha
        obtain ⟨b', hb', rfl⟩ := hS b hb
        exact ⟨a' * b', Ideal.mul_mem_mul ha' hb', by
          simp [HopfAlgebra.antipode_mul_antidistrib]⟩
      · obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact ⟨a' + b', add_mem ha' hb', by simp⟩
  obtain ⟨n, hn⟩ := hJ
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ψ
  obtain ⟨b', hb, hc⟩ := exists_transpose ρ ht (ψ.smulRight v)
  have h1 : ψ (conjMap ρ t y v) = LinearMap.trace k V (y * b') := by
    rw [← hb, ← LinearMap.trace_smulRight]
    exact congrArg _ (LinearMap.ext fun w => by simp)
  have h2 (i : ℕ) (w : V) (hw : w ∈ idealImage ρ (J ^ i)) : b' w ∈ idealImage ρ (J ^ i) := by
    cases i with
    | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top, idealImage_top]
      exact Submodule.mem_top
    | succ i =>
      suffices h : idealImage ρ (J ^ (i + 1)) ≤ (idealImage ρ (J ^ (i + 1))).comap b' from h hw
      refine idealImage_le.2 fun h hh v => ?_
      obtain ⟨h', hh', rfl⟩ := hS' i h hh
      rw [Submodule.mem_comap, ← Module.End.mul_apply, hc, Module.End.mul_apply]
      exact apply_mem_idealImage hh' _
  have h3 (i : ℕ) (w : V) : ((y * b') ^ i) w ∈ idealImage ρ (J ^ i) := by
    induction i with
    | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top, idealImage_top]
      exact Submodule.mem_top
    | succ i ih =>
      rw [pow_succ' (y * b'), Module.End.mul_apply]
      exact hy i _ (h2 i _ ih)
  have h4 : IsNilpotent (y * b') := ⟨n, LinearMap.ext fun w => by
    refine (Submodule.mem_bot k).1 (idealImage_le.2 (fun h hh v => ?_) (h3 n w))
    rw [hn] at hh
    simp [(Submodule.mem_bot H).1 hh]⟩
  rw [h1]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent h4).eq_zero

end StatementNotions.SmallHopf

end
