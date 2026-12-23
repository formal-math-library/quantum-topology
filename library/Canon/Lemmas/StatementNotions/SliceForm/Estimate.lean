/-
An estimate for an alternating expression in logarithmic derivatives.
-/
import Canon.Lemmas.StatementNotions.SliceForm.Integral
import Canon.Lemmas.StatementNotions.SliceForm.IntegralPart
import Canon.Lemmas.StatementNotions.SliceForm.Invariance

/-!
# An estimate for logarithmic derivatives

Let `M` be an automorphism of a Lie algebra `L` over a field `K` with a valuation ring, and let `a`
and `a'` be its logarithmic derivatives along two derivations of `K` that preserve the valuation.
Let `M` send an element of degree at most one, whose part of degree one is constant, to a multiple
of an integral element.  Then an alternating expression in `a` and `a'` is divisible by the same
factor.

## Main results

* `StatementNotions.derive_lieEquiv`: the derivative of a value of `M`.
* `StatementNotions.IsGradedEigenbasis.exists_killingForm_sub_eq`: the estimate.
-/

open LieAlgebra Module TensorProduct

namespace StatementNotions

variable {k K L ι : Type*} [Field k] [Field K] [Algebra k K] [LieRing L] [LieAlgebra k L]
  {D D' : Derivation k K K} {M : K ⊗[k] L ≃ₗ⁅K⁆ K ⊗[k] L} {a a' : K ⊗[k] L}
  (ha : ∀ x : L, derive L D (M (1 ⊗ₜ x)) = ⁅a, M (1 ⊗ₜ x)⁆)

include ha

/-- The derivative of a value of an automorphism with logarithmic derivative `a`. -/
theorem derive_lieEquiv (m : K ⊗[k] L) :
    derive L D (M m) = ⁅a, M m⁆ + M (derive L D m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => rw [map_add, map_add, h, h', map_add, map_add, lie_add]; abel
  | tmul p x =>
    have h (q : K) : q ⊗ₜ[k] x = q • (1 ⊗ₜ x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [derive_tmul, h p, h (D p), map_smul M, map_smul M, derive_smul, ha, lie_smul, add_comm]

namespace IsGradedEigenbasis

variable [CharZero k] [IsKilling k L] [Fintype ι] {b : Basis ι k L} {d : ι → ℤ} {w : ι → k} {y : L}
  (hb : IsGradedEigenbasis b d w y) {O : ValuationSubring K} (hO : ∀ x : k, algebraMap k K x ∈ O)
  (hD : ∀ x, ∃ u ∈ O, D x = u * x) (hD' : ∀ x, ∃ u ∈ O, D' x = u * x)
  (ha' : ∀ x : L, derive L D' (M (1 ⊗ₜ x)) = ⁅a', M (1 ⊗ₜ x)⁆)

include hb hO hD hD' ha'

/-- **The estimate for the logarithmic derivatives of an automorphism.** -/
theorem exists_killingForm_sub_eq {e : L} (he : ∀ i, b.repr e i ≠ 0 → d i = 1) {v s : K ⊗[k] L}
    (hv : ∀ i, 0 < d i → (b.baseChange K).repr v i = 0) {c : K}
    (hs : ∀ i, (b.baseChange K).repr s i ∈ O) (h : M (1 ⊗ₜ e + v) = c • s) :
    ∃ u ∈ O, killingForm K _ a (derive L D' (c • s)) - killingForm K _ (derive L D (c • s)) a' -
      killingForm K _ (c • s) ⁅a, a'⁆ = c * u := by
  obtain ⟨n, hn, hk⟩ := exists_repr_sub_mem hb hO hD ha
  obtain ⟨n', hn', hk'⟩ := exists_repr_sub_mem hb hO hD' ha'
  have hM (m m' : K ⊗[k] L) : killingForm K _ (M m) (M m') = killingForm K _ m m' :=
    killingForm_of_equiv_apply M m m'
  -- the derivative of `v` has degrees at most zero
  have hv' (E : Derivation k K K) {i : ι} (hi : (b.baseChange K).repr (derive L E v) i ≠ 0) :
      d i ≤ 0 := not_lt.1 fun h0 ↦ hi (by rw [repr_derive, hv i h0, map_zero])
  have hneg {m : K ⊗[k] L} (hm : ∀ i, 0 ≤ d i → (b.baseChange K).repr m i = 0) {i : ι}
      (hi : (b.baseChange K).repr m i ≠ 0) : d i < 0 := not_le.1 fun h0 ↦ hi (hm i h0)
  have h0 (E : Derivation k K K) {m : K ⊗[k] L}
      (hm : ∀ i, 0 ≤ d i → (b.baseChange K).repr m i = 0) :
      killingForm K _ (M m) (M (derive L E v)) = 0 := by
    rw [hM]
    exact hb.killingForm_eq_zero fun i j hi hj ↦
      (add_neg_of_neg_of_nonpos (hneg hm hi) (hv' E hj)).ne
  have h1 : killingForm K _ (M (1 ⊗ₜ e + v)) ⁅M n, M n'⁆ = 0 := by
    rw [← LieEquiv.map_lie, hM]
    refine hb.killingForm_eq_zero fun i j hi hj ↦ ?_
    obtain ⟨l, l', hl, hl', hd⟩ := hb.degree_of_repr_lie hj
    have h2 := hneg hn hl
    have h3 := hneg hn' hl'
    have h4 : d i ≤ 1 := by
      by_contra h5
      refine hi ?_
      rw [map_add, Finsupp.add_apply, hv i (by omega), Basis.baseChange_repr_tmul, add_zero,
        not_ne_iff.1 fun h6 ↦ h5 (he i h6).le, zero_smul]
    omega
  have hder (E : Derivation k K K) {p : K ⊗[k] L}
      (hp : ∀ x : L, derive L E (M (1 ⊗ₜ x)) = ⁅p, M (1 ⊗ₜ x)⁆) (m : K ⊗[k] L) :
      derive L E (M (1 ⊗ₜ e + v)) = ⁅p - M m + M m, M (1 ⊗ₜ e + v)⁆ + M (derive L E v) := by
    rw [sub_add_cancel, derive_lieEquiv hp, map_add (derive L E), derive_tmul,
      E.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
  have key := killingForm_sub_sub_eq (hder D ha n) (hder D' ha' n') (h0 D' hn) (h0 D hn') h1
  rw [sub_add_cancel, sub_add_cancel, h] at key
  -- the derivatives of a multiple of an integral element
  have hint (E : Derivation k K K) (hE : ∀ x, ∃ u ∈ O, E x = u * x) :
      ∃ s', (∀ i, (b.baseChange K).repr s' i ∈ O) ∧ derive L E (c • s) = c • s' := by
    obtain ⟨u, hu, hc⟩ := hE c
    refine ⟨u • s + derive L E s, fun i ↦ ?_, ?_⟩
    · obtain ⟨u', hu', h'⟩ := hE ((b.baseChange K).repr s i)
      rw [map_add, map_smul, Finsupp.add_apply, repr_derive, h']
      exact add_mem (mul_mem hu (hs i)) (mul_mem hu' (hs i))
    · rw [derive_smul, hc, smul_add, smul_smul, mul_comm]
  obtain ⟨s₁, hs₁, h₁⟩ := hint D hD
  obtain ⟨s₂, hs₂, h₂⟩ := hint D' hD'
  rw [key, h₁, h₂]
  refine ⟨killingForm K _ (a - M n) s₂ - killingForm K _ s₁ (a' - M n') -
    killingForm K _ s ⁅a - M n, a' - M n'⁆, sub_mem (sub_mem
      (killingForm_mem_of_repr_mem hO hk hs₂) (killingForm_mem_of_repr_mem hO hs₁ hk'))
      (killingForm_mem_of_repr_mem hO hs (repr_lie_mem hO hk hk')), ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end IsGradedEigenbasis

end StatementNotions
