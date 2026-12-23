/-
Openness and saturation of the classes with a forward map.
-/
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Topology.CirclePower

/-!
# Classes with a forward map

A smooth map to the circle is forward when every point has a tangent vector, tangent to the
boundary at boundary points, along which it turns forward.  The classes of forward maps form an
open cone and are saturated in the group of all classes.

## Main results

* `Manifold3.eventually_exists_forward_pow_mul`
* `Manifold3.exists_forward_root`
-/

open scoped Topology Manifold ContDiff
open Filter

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

omit [T2Space N] in
/-- **Openness.**  If `g` is forward along `v` in the class `φ`, then for all large `m` the class
`φ ^ m * ψ` of any smooth map has a map that is forward along `v`. -/
theorem eventually_exists_forward_pow_mul {g h : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (hh : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (h y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (v x))
    {φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ)
    (hψ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (h x₀) (FundamentalGroup.map h x₀ γ) = ψ γ) :
    ∀ᶠ m : ℕ in atTop, ∃ G : C(N, Circle),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (G y : ℂ)) ∧
        (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G x (v x)) ∧
          ∀ γ : FundamentalGroup N x₀,
            Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (φ ^ m * ψ) γ := by
  filter_upwards [Circle.eventually_angularSpeed_pow_mul_pos hg hh hv hpos] with m hm
  refine ⟨g ^ (m : ℤ) * h, ?_, ?_, fun γ => ?_⟩
  · simpa using Circle.contMDiff_mul (Circle.contMDiff_pow hg m) hh
  · exact hm
  · rw [Circle.windingNumber_mul_apply,
      Circle.windingNumber_zpow_apply, hφ, hψ, zpow_natCast]
    rfl

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- **Saturation.**  If the multiple `ψ ^ k`, `k ≥ 1`, has a map forward along `v`, so has
`ψ`. -/
theorem exists_forward_root [PathConnectedSpace N] {g : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (v x))
    {ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} {k : ℕ} (hk : 0 < k)
    (hψ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = (ψ ^ k) γ) :
    ∃ g' : C(N, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (g' y : ℂ)) ∧
      (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g' x (v x)) ∧
        ∀ γ : FundamentalGroup N x₀,
          Circle.windingNumber (g' x₀) (FundamentalGroup.map g' x₀ γ) = ψ γ := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨g', hg'⟩ := Circle.exists_zpow_eq_of_fundamentalGroupEquiv_map g x₀ hk fun γ =>
    ⟨ψ γ, (Circle.ofAdd_round_monodromy_exp (g x₀) _).symm.trans
      ((hψ γ).trans (by rw [zpow_natCast]; rfl))⟩
  have he : (fun y => g' y ^ k) = g := funext fun y => by rw [← zpow_natCast]; exact hg' y
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g' y : ℂ) :=
    Circle.contMDiff_of_pow hk.ne' g'.continuous (by simpa [← he] using hg)
  refine ⟨g', hs, fun x => Circle.angularSpeed_pos_of_pow (k := k) (hs.of_le (by simp))
    (he ▸ hpos x), fun γ => ?_⟩
  have hc : g' ^ (k : ℤ) = g := ContinuousMap.ext hg'
  have h1 := hψ γ
  rw [← hc, Circle.windingNumber_zpow_apply,
    zpow_natCast] at h1
  replace h1 := congrArg Multiplicative.toAdd (h1.trans (MonoidHom.pow_apply ψ k γ))
  rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at h1
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ (by exact_mod_cast hk.ne') h1)

end Manifold3
