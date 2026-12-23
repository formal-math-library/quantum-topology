import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField

/-!
# The flow with linear zeros of a gradient-like field

The flow of a gradient-like field of a Morse function on a closed three-manifold has linear zeros,
the critical points, and all its orbits run between them.

## Main definitions

* `IsGradientLike.linearZeroFlow`: this flow as a `LinearZeroFlow`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.IsGradientLike

variable {M : ClosedOrientedManifold 3} {f : M.carrier → ℝ}
  {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M.carrier → M.carrier}

/-- The flow of a gradient-like field of a Morse function, with its critical points as zeros. -/
def linearZeroFlow (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 3) f) (hφ : IsFlowOf φ X) :
    LinearZeroFlow M where
  field := X
  flow := φ
  zeros i := (hf.finite_setOf_isCriticalPoint.subset
    (fun _ hp => hp.1 : {p | IsCriticalPoint (𝓡 3) f p ∧ IsLinearZero X p i} ⊆
      {p | IsCriticalPoint (𝓡 3) f p})).toFinset
  isFlow := hφ
  contMDiff_field := h.1
  isLinearZero i p hp := ((Set.Finite.mem_toFinset _).1 hp).2
  exists_mem_zeros x hx := by
    have hc := h.isCriticalPoint_of_field_eq_zero hx
    obtain ⟨i, hi⟩ := h.exists_isLinearZero hc
    exact ⟨i, (Set.Finite.mem_toFinset _).2 ⟨hc, hi⟩⟩
  exists_tendsto_atBot x :=
    let ⟨p, hp, hlim⟩ := h.exists_tendsto_atBot hφ hf x
    ⟨p, h.field_eq_zero hp, hlim⟩
  exists_tendsto_atTop x :=
    let ⟨p, hp, hlim⟩ := h.exists_tendsto_atTop hφ hf x
    ⟨p, h.field_eq_zero hp, hlim⟩

/-- Its zeros of an index are the linear zeros of that index. -/
theorem mem_linearZeroFlow_zeros (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 3) f)
    (hφ : IsFlowOf φ X) {i : ℕ} {p : M.carrier} :
    p ∈ (h.linearZeroFlow hf hφ).zeros i ↔ IsLinearZero X p i := by
  refine (Set.Finite.mem_toFinset _).trans ⟨fun hp => hp.2, fun hp => ⟨?_, hp⟩⟩
  refine h.isCriticalPoint_of_field_eq_zero ?_
  obtain ⟨χ, hc⟩ := hp.exists_chart
  refine ((hc.mdifferentiable.mfderiv_bijective hc.mem_source).1 :
    Function.Injective (differential (𝓡 3) (𝓡 3) χ p)) ?_
  refine PiLp.ext fun l => ?_
  change differential (𝓡 3) (𝓡 3) χ p (X p) l = differential (𝓡 3) (𝓡 3) χ p 0 l
  rw [hc.differential_apply p hc.mem_source l, hc.map_center, map_zero]
  simp

end Canon.IsGradientLike
