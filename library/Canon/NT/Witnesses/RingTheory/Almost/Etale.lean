import Canon.RingTheory.Almost.Etale
import Canon.RingTheory.Almost.Etale.Sanity
import Mathlib.NumberTheory.Padics.PadicIntegers

open TensorProduct

namespace NT.Witnesses.RingTheory.Almost.Etale

/-- The trace form `t_{B/A}` of `B = ℤ_2 × ℤ_2` over `A = ℤ_2`, almost with respect to the
maximal ideal of `ℤ_2`: `t_ε(x) = ε · tr_{B/A}(μ(x))`, from the finite free case
`AlmostEtaleSanity.exists_almostTraceForm_of_free`.
See more: Scholze, *Perfectoid spaces*, Definition 4.14 (`B` finite free, hence finite projective). -/
noncomputable def padicProdTrace :
    Algebra.AlmostTraceForm (IsLocalRing.maximalIdeal ℤ_[2]) (ℤ_[2] × ℤ_[2]) :=
  (AlmostEtaleSanity.exists_almostTraceForm_of_free _ _).choose

/-- The witness is the classical trace form scaled by `ε`: `t_ε(x) = ε · tr(μ(x))`. -/
theorem padicProdTrace_apply (ε : IsLocalRing.maximalIdeal ℤ_[2])
    (x : (ℤ_[2] × ℤ_[2]) ⊗[ℤ_[2]] (ℤ_[2] × ℤ_[2])) :
    padicProdTrace.toLinearMap ε x = ε * LinearMap.trace ℤ_[2] (ℤ_[2] × ℤ_[2])
      (LinearMap.mulLeft ℤ_[2] (Algebra.TensorProduct.lmul' ℤ_[2] x)) :=
  (AlmostEtaleSanity.exists_almostTraceForm_of_free _ _).choose_spec ε x

/-- Non-degeneracy: at `ε = 2 ∈ 𝔪` the witness sends `1 ⊗ 1` to `2 · rank = 4 ≠ 0`. -/
theorem padicProdTrace_two_one :
    padicProdTrace.toLinearMap
      ⟨2, by
        rw [PadicInt.maximalIdeal_eq_span_p]; exact_mod_cast Ideal.mem_span_singleton_self _⟩
      (1 ⊗ₜ 1) = 4 := by
  rw [padicProdTrace_apply]
  simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  rw [show LinearMap.mulLeft ℤ_[2] (1 : ℤ_[2] × ℤ_[2]) = LinearMap.id from
    LinearMap.ext fun y => one_mul y, LinearMap.trace_id, Module.finrank_prod,
    Module.finrank_self]
  norm_num

end NT.Witnesses.RingTheory.Almost.Etale
