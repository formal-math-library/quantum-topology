/-
Local injectivity of maps with injective strict derivative.
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local injectivity

A map between normed spaces whose strict derivative at a point is injective is injective on a
neighbourhood of the point (`SelfLinkingOrder.exists_injOn_of_hasStrictFDerivAt`).  The form used
for curves that are pushed by `s` times a field is
`SelfLinkingOrder.exists_forall_eq_of_add_smul_eq`: the map `(s, x) ↦ (Φ x + s • Ψ x, ρ (s, x))`
is injective near `(0, x₀)` as soon as its derivative there, `(c, v) ↦ (Φ' v + c • Ψ x₀, ρ (c, v))`,
is.
-/

open Filter Topology Set

namespace SelfLinkingOrder

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A map whose strict derivative at `a` is injective is injective on a neighbourhood of `a`. -/
theorem exists_injOn_of_hasStrictFDerivAt {f : E → F} {f' : E →L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hinj : Function.Injective f') : ∃ U ∈ 𝓝 a, InjOn f U := by
  obtain ⟨K, hK, hanti⟩ := (f' : E →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  have hc : (0 : ℝ) < 1 / (2 * K) := by positivity
  have hev := hf.isLittleO.def hc
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
  refine ⟨U ∩ V, inter_mem hU hV, fun x hx y hy hxy => ?_⟩
  have h1 : ‖f x - f y - f' (x - y)‖ ≤ 1 / (2 * K) * ‖x - y‖ :=
    hUV (mk_mem_prod hx.1 hy.2)
  rw [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 : ‖x - y‖ ≤ K * ‖f' (x - y)‖ := by
    have := hanti.le_mul_dist (x - y) 0
    simpa [dist_eq_norm] using this
  have h3 : ‖x - y‖ ≤ ‖x - y‖ / 2 := by
    calc ‖x - y‖ ≤ K * ‖f' (x - y)‖ := h2
      _ ≤ K * (1 / (2 * K) * ‖x - y‖) := by gcongr
      _ = ‖x - y‖ / 2 := by field_simp
  have h4 : ‖x - y‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

/-- Let `Φ`, `Ψ` be strictly differentiable at `x₀` and `ρ` a continuous linear map.  If
`(c, v) ↦ (Φ' v + c • Ψ x₀, ρ (c, v))` is injective, then `(s, x) ↦ (Φ x + s • Ψ x, ρ (s, x))` is
injective on a neighbourhood of `(0, x₀)`. -/
theorem exists_forall_eq_of_add_smul_eq {Φ Ψ : E → F} {Φ' Ψ' : E →L[ℝ] F} {x₀ : E}
    (hΦ : HasStrictFDerivAt Φ Φ' x₀) (hΨ : HasStrictFDerivAt Ψ Ψ' x₀) (ρ : ℝ × E →L[ℝ] Y)
    (hinj : ∀ (c : ℝ) (v : E), Φ' v + c • Ψ x₀ = 0 → ρ (c, v) = 0 → c = 0 ∧ v = 0) :
    ∃ U ∈ 𝓝 ((0 : ℝ), x₀), ∀ p ∈ U, ∀ q ∈ U,
      Φ p.2 + p.1 • Ψ p.2 = Φ q.2 + q.1 • Ψ q.2 → ρ p = ρ q → p = q := by
  have h1 : HasStrictFDerivAt (fun p : ℝ × E => Φ p.2) (Φ'.comp (ContinuousLinearMap.snd ℝ ℝ E))
      ((0 : ℝ), x₀) := hΦ.comp (x := ((0 : ℝ), x₀)) hasStrictFDerivAt_snd
  have h2 : HasStrictFDerivAt (fun p : ℝ × E => Ψ p.2) (Ψ'.comp (ContinuousLinearMap.snd ℝ ℝ E))
      ((0 : ℝ), x₀) := hΨ.comp (x := ((0 : ℝ), x₀)) hasStrictFDerivAt_snd
  have h3 : HasStrictFDerivAt (fun p : ℝ × E => p.1) (ContinuousLinearMap.fst ℝ ℝ E)
      ((0 : ℝ), x₀) := hasStrictFDerivAt_fst
  have h4 := (h1.add (h3.smul h2)).prodMk ρ.hasStrictFDerivAt
  obtain ⟨U, hU, hinjU⟩ := exists_injOn_of_hasStrictFDerivAt h4 (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, v⟩ h
    have h5 := congrArg Prod.fst h
    have h6 := congrArg Prod.snd h
    simp only [ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', zero_smul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', zero_add,
      Prod.fst_zero, Prod.snd_zero] at h5 h6
    obtain ⟨hc, hv⟩ := hinj c v h5 h6
    rw [hc, hv]
    rfl)
  exact ⟨U, hU, fun p hp q hq h hρ => hinjU hp hq (Prod.ext h hρ)⟩

end SelfLinkingOrder
