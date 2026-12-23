import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UnitFrame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Evaluation

/-!
# Sections that vanish to high order at infinity

A section of a twist of an associated bundle on a curve is zero when it vanishes to high order at
the points at infinity.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.eq_zero_of_mk_snd_eq_zero`
-/

open TensorProduct ClassicalLanglands.Picard HopfAlgebra SatakeTheory.CoarseFunctor

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n a : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R} {m : ℤ}

/-- **A section that vanishes to high order at infinity is zero.** -/
theorem eq_zero_of_mk_snd_eq_zero {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) (hT : Function.Surjective (T.cech c (m - 1)))
    {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v) {d : ℕ} (hd : 2 * m < d)
    {x : T.P₀.rows c × T.P₁.rows c} (hx : x ∈ T.sections c m)
    (h : EvalModule.mk T.P₁ c (Ideal.span {C.s ^ d}) x.2 = 0) : x = 0 := by
  obtain ⟨p, hp⟩ := EvalModule.mk_span_singleton_eq_zero.1 h
  have h₀ : T.ι₀.mapRows x.1 = (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows x.2 :=
    sub_eq_zero.1 (LinearMap.mem_ker.1 hx)
  have h₁ : T.ι₁.mapRows x.2 = (↑(C.coord R ^ d)⁻¹ : R ⊗[k] C.A) • T.ι₁.mapRows p := by
    rw [← hp]
    refine (T.ι₁.mapRows_smul _ p).trans (congrArg (· • T.ι₁.mapRows p) ?_)
    rw [← one_pow (M := R) d, ← Algebra.TensorProduct.tmul_pow, map_pow,
      show (C.res₁ R).restrictScalars k (1 ⊗ₜ[k] C.s) = _ from C.res₁_tmul_s R, ← inv_pow,
      Units.val_pow_eq_pow_val]
  have hy : (((1 : R) ⊗ₜ[k] C.t) ^ d • x.1, p) ∈ T.sections c m := by
    refine LinearMap.mem_ker.2 (sub_eq_zero.2 ?_)
    refine (T.ι₀.mapRows_smul _ x.1).trans ?_
    rw [map_pow, show (C.res₀ R).restrictScalars k (1 ⊗ₜ[k] C.t) = _ from C.res₀_tmul_t R, h₀, h₁,
      smul_smul, smul_smul, mul_right_comm, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_mul]
  have hp₀ : p = 0 := congrArg Prod.snd
    (eq_zero_of_fst_eq_smul hσ hc hv.mem (isGenerating_of_isFrame hc hT hv) le_rfl hy hd rfl)
  have hx₂ : x.2 = 0 := by rw [← hp, hp₀, smul_zero]
  obtain ⟨_, _, -, -, hι⟩ := T.chart₀ hc
  refine Prod.ext (hι.injective ?_) hx₂
  refine (h₀.trans ?_).trans (map_zero (T.ι₀.rowsRestrict c)).symm
  rw [hx₂, map_zero, smul_zero]

end ClassicalLanglands.BunG.TwoChartTorsor
