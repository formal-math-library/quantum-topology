/-
Classes over a fibred face are fibred, from additive double sums.
-/
import Canon.Manifold3.FibersOverCircle
import Canon.Manifold3.ThurstonNorm.Proofs.FibredFace
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibred

/-!
# The classes over a fibred face

Let `φ₀` be fibred and lie, with `φ`, in the open cone over a top-dimensional face, on which the
norm is linear.  For large `m` the class `β = mφ - φ₀` lies there too, and for large `n` the class
`β + nφ₀` has a map forward along the field of `φ₀`, the norms of `β` and `nφ₀` adding up.  If
this makes every positive combination of `β` and `nφ₀` fibred, then `nmφ` is fibred, hence
smoothly so, and with it `φ`.

## Main result

* `Manifold3.isSmoothlyFibred_of_mem_openConeOver`
-/

open scoped Manifold ContDiff Topology
open Filter

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **Classes over a fibred face are fibred**, given that positive combinations of two classes
with additive norms and forward maps are fibred. -/
theorem isSmoothlyFibred_of_mem_openConeOver (x₀ : N)
    (hcore : ∀ (α β : FundamentalGroup N x₀ →* Multiplicative ℤ) (f G : C(N, Circle))
      (v : (x : N) → TangentSpace (𝓡∂ 3) x),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (f y : ℂ)) →
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (G y : ℂ)) →
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)) →
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0) →
      (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x)) →
      (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G x (v x)) →
      (∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = α γ) →
      (∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (α * β) γ) →
      thurstonNormOfHom α ≠ 0 →
      thurstonNormOfHom (α * β) = thurstonNormOfHom α + thurstonNormOfHom β →
      ∀ p q : ℕ, 0 < p → 0 < q → FibersOverCircle (β ^ p * α ^ q))
    {p : Seminorm ℝ (RealFirstCohomology N x₀)} (hp : IsThurstonSeminorm p)
    {F : Set (RealFirstCohomology N x₀)} (hF : IsFibredFace p F)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : realClass φ ∈ Seminorm.openConeOver F) : IsSmoothlyFibred φ := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, -⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  obtain ⟨-, -, hface, φ₀, hfib, hφ₀⟩ := hF
  obtain ⟨ℓ, -, hlin, hcomb, hsmul, hopen⟩ := hface.exists_linear_on_openConeOver
  obtain ⟨g, hg, v, hv, htan, hpos, hgw⟩ := exists_forward_of_isSmoothlyFibred hfib
  -- the class `β = mφ - φ₀`
  obtain ⟨ε, hε, hεmem⟩ := hopen _ hφ (-realClass φ₀)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hβmem : realClass (φ ^ m * φ₀⁻¹) ∈ Seminorm.openConeOver F := by
    have h := hsmul _ (hεmem (1 / m) (by
      rw [abs_of_pos (by positivity), div_le_iff₀ hm0]
      rw [div_lt_iff₀ hε] at hm
      linarith)) m hm0
    rwa [show realClass (φ ^ m * φ₀⁻¹) =
      (m : ℝ) • (realClass φ + (1 / (m : ℝ)) • -realClass φ₀) from AddMonoidHom.ext fun γ => by
        simp [realClass, hm0.ne']]
  set β := φ ^ m * φ₀⁻¹ with hβ
  -- a forward map in the class `α + β`, `α = nφ₀`
  obtain ⟨h, -, hh, -, hhw⟩ := exists_smooth_regular_inducing β
  obtain ⟨n, hn, G, hG, hvG, hGw⟩ := ((eventually_gt_atTop 0).and
    (eventually_exists_forward_pow_mul hg hh hv hpos hgw hhw)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hαmem : realClass (φ₀ ^ n) ∈ Seminorm.openConeOver F := by
    rw [show realClass (φ₀ ^ n) = (n : ℝ) • realClass φ₀ from
      AddMonoidHom.ext fun γ => by simp [realClass]]
    exact hsmul _ hφ₀ n hn0
  have hsum : realClass (φ₀ ^ n * β) = realClass (φ₀ ^ n) + realClass β :=
    AddMonoidHom.ext fun γ => by simp [realClass]
  have hval : ∀ θ, realClass θ ∈ Seminorm.openConeOver F →
      ∃ k : ℕ, thurstonNormOfHom θ = k ∧ ℓ (realClass θ) = k ∧ k ≠ 0 := fun θ hθ => by
    obtain ⟨k, hk, hpk⟩ := hp θ
    obtain ⟨hl, hlpos⟩ := hlin _ hθ
    rw [hl] at hpk
    exact ⟨k, hk, hpk, fun h0 => by rw [hpk, h0, Nat.cast_zero] at hlpos; exact lt_irrefl _ hlpos⟩
  obtain ⟨a, ha, hla, ha0⟩ := hval _ hαmem
  obtain ⟨b', hb', hlb, -⟩ := hval _ hβmem
  obtain ⟨c, hc, hlc, -⟩ := hval (φ₀ ^ n * β) (by
    rw [hsum, ← one_smul ℝ (realClass (φ₀ ^ n)), ← one_smul ℝ (realClass β)]
    exact hcomb _ hαmem _ hβmem 1 1 one_pos one_pos)
  have habc : c = a + b' := by
    rw [hsum, map_add, hla, hlb] at hlc
    exact_mod_cast hlc.symm
  -- so `nmφ` is fibred
  have hgs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (((g ^ (n : ℤ)) y : Circle) : ℂ) := by
    simpa using Circle.contMDiff_pow hg n
  have hkey : FibersOverCircle (β ^ n * (φ₀ ^ n) ^ 1) :=
    hcore (φ₀ ^ n) β (g ^ (n : ℤ)) G v hgs hG hv htan
      (fun x => by
        have h1 : Circle.angularSpeed (𝓡∂ 3) (fun y => g y ^ n) x (v x) =
            n * Circle.angularSpeed (𝓡∂ 3) g x (v x) :=
          Circle.angularSpeed_pow (hg.of_le (by simp)) (v x) n
        rw [show ⇑(g ^ (n : ℤ)) = fun y => g y ^ n from funext fun y => by simp, h1]
        exact mul_pos hn0 (hpos x))
      hvG (fun γ => by rw [Circle.windingNumber_zpow_apply, hgw, zpow_natCast]; rfl) hGw
      (by rw [ha]; exact_mod_cast ha0)
      (by rw [hc, ha, hb', habc, Nat.cast_add]) n 1 hn one_pos
  rw [show β ^ n * (φ₀ ^ n) ^ 1 = φ ^ (m * n) by
    rw [hβ, pow_one, mul_pow, ← pow_mul, inv_pow, inv_mul_cancel_right]] at hkey
  -- hence `φ` is smoothly fibred
  obtain ⟨g₁, hg₁, v₁, -, htan₁, hpos₁, hw₁⟩ :=
    exists_forward_of_isSmoothlyFibred (isSmoothlyFibred_of_fibersOverCircle hkey)
  obtain ⟨g₂, hg₂, hpos₂, hw₂⟩ := exists_forward_root hg₁ hpos₁
    (Nat.mul_pos (Nat.cast_pos.1 hm0) hn) hw₁
  exact isSmoothlyFibred_of_forward g₂ hg₂ (fun x => ⟨v₁ x, htan₁ x, hpos₂ x⟩) hw₂

end Manifold3
