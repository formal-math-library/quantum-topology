/-
A change of coordinates between two metrics near the cylinder.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.DevelopingChart

/-!
# Changes of coordinates between metrics near the cylinder

If a map pulls a metric near the round cylinder back to a constant multiple of another, then the
factor is near `1` and the derivative nearly preserves both the length and the axial component of
vectors: the Ricci tensor, which does not see the factor, is half of the metric along the spheres
and vanishes along the axis.

* `Riemannian.Neck.ricci_smul`: constant factors do not change the Ricci tensor.
* `Riemannian.Neck.exists_transition_close`: the factor, the lengths and the axial components.
-/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 6

namespace Riemannian.Neck

open Surgery (cylinder)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A metric close to the cylinder is one to every worse degree. -/
theorem IsNearCylinder.mono {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a b : ℝ}
    (h : IsNearCylinder G U a) (hab : a ≤ b) : IsNearCylinder G U b :=
  ⟨h.isMetricOn, h.ne_zero, fun x hx => (h.close₀ x hx).trans hab,
    fun x hx => (h.close₁ x hx).trans hab, fun x hx => (h.close₂ x hx).trans hab⟩

/-- A positive constant factor does not change the Ricci tensor. -/
theorem ricci_smul {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hG : IsMetricOn G U) {c : ℝ}
    (hc : 0 < c) {x : E} (hx : x ∈ U) (u v : E) :
    ricci (fun z => c • G z) x u v = ricci G x u v := by
  have hev : ∀ a b : E, (fun z => christoffel (fun z => c • G z) z a b) =ᶠ[𝓝 x]
      fun z => christoffel G z a b := fun a b =>
    (hG.isOpen.eventually_mem hx).mono fun z hz => hG.christoffel_smul hc hz a b
  have h : ∀ a, curvature (fun z => c • G z) x a u v = curvature G x a u v := fun a => by
    simp only [curvature, (hev u v).fderiv_eq, (hev a v).fderiv_eq, hG.christoffel_smul hc hx]
  simp only [ricci, h]

/-- The algebra behind the comparison: `a, b` are squared lengths, `p, q` squared axial parts. -/
theorem abs_sub_le_of_close {a b p q c θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : θ ≤ 1 / 20)
    (hθ₀ : 0 ≤ θ) (hc : |c - 1| ≤ 5 * θ) (h₁ : |a - c * b| ≤ θ * (a + c * b))
    (h₂ : |(a - p) - (b - q)| ≤ θ * (a + b)) :
    |b - a| ≤ 15 * θ * a ∧ |q - p| ≤ 20 * θ * a := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  obtain ⟨h₁₁, h₁₂⟩ := abs_le.1 h₁
  obtain ⟨h₂₁, h₂₂⟩ := abs_le.1 h₂
  have hb' : b ≤ 2 * a := by nlinarith
  have e : |b - a| ≤ 15 * θ * a := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨e₁, e₂⟩ := abs_le.1 e
  exact ⟨e, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- The algebra behind the bound on the factor: one vector without axial part before the change of
coordinates, one without after it. -/
theorem abs_sub_one_le_of_close {a b q a' b' p' c θ : ℝ} (ha : 0 < a) (hb' : 0 < b')
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 20) (hc : 0 < c) (hq : 0 ≤ q) (hp' : 0 ≤ p')
    (h₁ : |a - c * b| ≤ θ * (a + c * b)) (h₂ : |a - (b - q)| ≤ θ * (a + b))
    (k₁ : |a' - c * b'| ≤ θ * (a' + c * b')) (k₂ : |(a' - p') - b'| ≤ θ * (a' + b')) :
    |c - 1| ≤ 5 * θ := by
  rw [abs_le] at h₁ h₂ k₁ k₂
  have up₀ : a * (1 - θ) ≤ b * (1 + θ) := by nlinarith
  have lo₀ : b' * (1 - θ) ≤ a' * (1 + θ) := by nlinarith
  have up : c * (1 - θ) ^ 2 ≤ (1 + θ) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ ha
    nlinarith [mul_le_mul_of_nonneg_left up₀ (show 0 ≤ c * (1 - θ) by nlinarith)]
  have lo : (1 - θ) ^ 2 ≤ c * (1 + θ) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hb'
    nlinarith [mul_le_mul_of_nonneg_left lo₀ (show 0 ≤ 1 - θ by linarith)]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- A non-zero vector of space is orthogonal to a given one. -/
theorem exists_inner_eq_zero (x : E) : ∃ u : E, u ≠ 0 ∧ ⟪x, u⟫ = 0 := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (innerSL ℝ x : E →L[ℝ] ℝ).toLinearMap) (by simp))
  exact ⟨u, hu0, hu⟩

/-- **Changes of coordinates between metrics near the cylinder.** If `τ` pulls `c G` back to `G'`
and both are close enough to the cylinder, then `c` is near `1` and the derivative of `τ` nearly
preserves the length and the axial component. -/
theorem exists_transition_close {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (G G' : E → E →L[ℝ] E →L[ℝ] ℝ) (U U' : Set E), IsNearCylinder G U ε →
      IsNearCylinder G' U' ε → ∀ (τ : E → E) (w : E) (c : ℝ), w ∈ U' → τ w ∈ U →
      ContDiffAt ℝ ∞ τ w → 0 < c →
      (∀ᶠ z in 𝓝 w, ∀ u v, G' z u v = c * G (τ z) (fderiv ℝ τ z u) (fderiv ℝ τ z v)) →
      |c - 1| ≤ η ∧ ∀ u,
        |(‖fderiv ℝ τ w u‖ / ‖τ w‖) ^ 2 - (‖u‖ / ‖w‖) ^ 2| ≤ η * (‖u‖ / ‖w‖) ^ 2 ∧
        |(⟪τ w, fderiv ℝ τ w u⟫ / ‖τ w‖ ^ 2) ^ 2 - (⟪w, u⟫ / ‖w‖ ^ 2) ^ 2| ≤
          η * (‖u‖ / ‖w‖) ^ 2 := by
  set θ := min (1 / 20) (η / 20) with hθdef
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ₁ : θ ≤ 1 / 20 := min_le_left _ _
  have hθ₂ : 20 * θ ≤ η := by linarith [min_le_right (1 / 20 : ℝ) (η / 20)]
  obtain ⟨ε₀, hε₀, hric⟩ := exists_ricci_close (show 0 < θ / 2 by positivity)
  refine ⟨min ε₀ θ, lt_min hε₀ hθ, fun G G' U U' hG hG' τ w c hw hτw hτ hc hpull => ?_⟩
  have hne : w ≠ 0 := hG'.ne_zero w hw
  have hne' : τ w ≠ 0 := hG.ne_zero _ hτw
  set A := fderiv ℝ τ w with hA
  have hp : PullsBackNear G' (fun z => c • G z) τ w := hpull.mono fun z hz u v => hz u v
  -- the data for one vector
  have key : ∀ u, |(‖u‖ / ‖w‖) ^ 2 - c * (‖A u‖ / ‖τ w‖) ^ 2| ≤
      θ * ((‖u‖ / ‖w‖) ^ 2 + c * (‖A u‖ / ‖τ w‖) ^ 2) ∧
      |((‖u‖ / ‖w‖) ^ 2 - (⟪w, u⟫ / ‖w‖ ^ 2) ^ 2) -
        ((‖A u‖ / ‖τ w‖) ^ 2 - (⟪τ w, A u⟫ / ‖τ w‖ ^ 2) ^ 2)| ≤
      θ * ((‖u‖ / ‖w‖) ^ 2 + (‖A u‖ / ‖τ w‖) ^ 2) := by
    intro u
    have e0 : ∀ (x v : E), x ≠ 0 → cylinder x v v = 2 * (‖v‖ / ‖x‖) ^ 2 ∧
        ricci cylinder x v v = (‖v‖ / ‖x‖) ^ 2 - (⟪x, v⟫ / ‖x‖ ^ 2) ^ 2 := fun x v hx => by
      rw [Surgery.cylinder_apply, ricci_cylinder hx, real_inner_self_eq_norm_sq]
      constructor <;> field_simp
    have hr : ricci G' w u u = ricci G (τ w) (A u) (A u) := by
      rw [← ricci_smul hG.isMetricOn hc hτw]
      exact (ricci_pullback hG'.isMetricOn (hG.isMetricOn.smul hc) hw hτw
        (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp u u).symm
    have h1 := (hG.mono (min_le_right ε₀ θ)).abs_sub_le hτw (A u)
    have h2 := (hG'.mono (min_le_right ε₀ θ)).abs_sub_le hw u
    have h3 := hric G U (hG.mono (min_le_left ε₀ θ)) (τ w) hτw (A u)
    have h4 := hric G' U' (hG'.mono (min_le_left ε₀ θ)) w hw u
    rw [(e0 _ _ hne').1] at h1 h3
    rw [(e0 _ _ hne).1] at h2 h4
    rw [(e0 _ _ hne').2] at h3
    rw [(e0 _ _ hne).2, hr] at h4
    rw [hpull.self_of_nhds u u] at h2
    have h1' := mul_le_mul_of_nonneg_left h1 hc.le
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc] at h1'
    rw [abs_le] at h1' h2 h3 h4
    have := sq_nonneg (‖u‖ / ‖w‖)
    have := mul_nonneg hc.le (sq_nonneg (‖A u‖ / ‖τ w‖))
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  have hAs : Function.Surjective A := surjective_fderiv_of_pullsBack hG'.isMetricOn hw hp
  -- the factor
  have hc5 : |c - 1| ≤ 5 * θ := by
    obtain ⟨u, hu, huw⟩ := exists_inner_eq_zero w
    obtain ⟨v, hv, hvw⟩ := exists_inner_eq_zero (τ w)
    obtain ⟨v, rfl⟩ := hAs v
    obtain ⟨ku₁, ku₂⟩ := key u
    obtain ⟨kv₁, kv₂⟩ := key v
    rw [huw] at ku₂
    rw [hvw] at kv₂
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      at ku₂ kv₂
    have hu' : 0 < (‖u‖ / ‖w‖) ^ 2 :=
      pow_pos (div_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hne)) 2
    have hv' : 0 < (‖A v‖ / ‖τ w‖) ^ 2 :=
      pow_pos (div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hne')) 2
    exact abs_sub_one_le_of_close hu' hv' hθ.le hθ₁ hc (sq_nonneg _) (sq_nonneg _)
      ku₁ ku₂ kv₁ kv₂
  refine ⟨hc5.trans (by linarith), fun u => ?_⟩
  obtain ⟨k₁, k₂⟩ := key u
  obtain ⟨r₁, r₂⟩ := abs_sub_le_of_close (sq_nonneg _) (sq_nonneg _) hθ₁ hθ.le hc5 k₁ k₂
  constructor
  · exact r₁.trans (by nlinarith [sq_nonneg (‖u‖ / ‖w‖)])
  · exact r₂.trans (by nlinarith [sq_nonneg (‖u‖ / ‖w‖)])

end Riemannian.Neck
