/-
Paths of pairs are near each other in a gauge that does not move far out.
-/
import Canon.Lemmas.MonopoleFloer.Push.EndPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Gauge transformations which are stopped far out

Two paths of pairs with limits are near each other after gauge transformations which depend slowly
on the time.  Then this is so with gauge transformations which do not depend on the time far out.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearWithin_stopped`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A path is near its limit far out. -/
private theorem eventually_norm_sub_le {l : Filter ℝ} {z : ℝ → MonopoleFloer.Field Y}
    {x : MonopoleFloer.Field Y} (h : TendsToField e l z x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in l, ∀ q, ‖(z t).1 q - x.1 q‖ ≤ r ∧ ‖(z t).2 q - x.2 q‖ ≤ r := by
  filter_upwards [h.1 [] r hr, h.2 [] r hr] with t h1 h2 q using ⟨(h1 q).le, (h2 q).le⟩

/-- **Near paths in a gauge which is stopped far out.** -/
theorem exists_isNearWithin_stopped (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hu0 : ∀ y, u y ≠ 0) :
    ∃ K : ℝ, ∀ {z z' : ℝ → MonopoleFloer.Field Y} {x y x' y' : MonopoleFloer.Field Y},
    TendsToField e atBot z x → TendsToField e atTop z y →
    TendsToField e atBot z' x' → TendsToField e atTop z' y' → ∀ {r : ℝ}, 0 < r →
    IsNearWithin he u (fun _ _ => r) z' z → ∃ γ : ℝ → Y → ℂ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × Y => γ p.1 p.2) ∧
      (∃ g₀, ∀ᶠ t in atBot, γ t = g₀) ∧ (∃ g₁, ∀ᶠ t in atTop, γ t = g₁) ∧ ∀ t q, ‖γ t q‖ = 1 ∧
        ‖deriv (fun s => γ s q) t‖ ≤ K * r ∧
        ‖(gaugeField he u (γ t) (z' t)).1 q - (z t).1 q‖ ≤ K * r ∧
        ‖(gaugeField he u (γ t) (z' t)).2 q - (z t).2 q‖ ≤ K * r := by
  obtain ⟨K, hK⟩ := exists_contDiff_clamp
  refine ⟨K + 2, fun {z z' x y x' y'} hx hy hx' hy' {r} hr ⟨γ, hγ, h⟩ => ?_⟩
  have hr4 : 0 < r / 4 := by positivity
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((eventually_norm_sub_le hx hr4).and
    (eventually_norm_sub_le hx' hr4))
  obtain ⟨T', hT'⟩ := eventually_atTop.1 ((eventually_norm_sub_le hy hr4).and
    (eventually_norm_sub_le hy' hr4))
  obtain ⟨χ, hχ, hχK, h1, h2, h3, h4, h5⟩ := hK (max 0 (max (-S) T')) (le_max_left _ _)
  obtain ⟨T, hT⟩ : ∃ T, T = max 0 (max (-S) T') := ⟨_, rfl⟩
  rw [← hT] at h1 h2 h3 h4 h5
  have hTS : -T ≤ S := neg_le.1 ((le_max_left _ _).trans ((le_max_right _ _).trans hT.ge))
  have hTT : T' ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT.ge)
  -- the times `t` and `χ t` are close to each other on both paths
  have h6 {w : MonopoleFloer.Field Y} {v : ℝ → MonopoleFloer.Field Y} {s t : ℝ}
      (hs : ∀ q, ‖(v s).1 q - w.1 q‖ ≤ r / 4 ∧ ‖(v s).2 q - w.2 q‖ ≤ r / 4)
      (ht : ∀ q, ‖(v t).1 q - w.1 q‖ ≤ r / 4 ∧ ‖(v t).2 q - w.2 q‖ ≤ r / 4) (q : Y) :
      ‖(v t).1 q - (v s).1 q‖ ≤ r / 2 ∧ ‖(v t).2 q - (v s).2 q‖ ≤ r / 2 := by
    constructor
    · have h7 := norm_sub_le_norm_sub_add_norm_sub ((v t).1 q) (w.1 q) ((v s).1 q)
      rw [norm_sub_rev (w.1 q)] at h7
      linarith [(hs q).1, (ht q).1]
    · have h7 := norm_sub_le_norm_sub_add_norm_sub ((v t).2 q) (w.2 q) ((v s).2 q)
      rw [norm_sub_rev (w.2 q)] at h7
      linarith [(hs q).2, (ht q).2]
  have h7 (t : ℝ) : (∀ q, ‖(z t).1 q - (z (χ t)).1 q‖ ≤ r / 2 ∧
      ‖(z t).2 q - (z (χ t)).2 q‖ ≤ r / 2) ∧ ∀ q, ‖(z' t).1 q - (z' (χ t)).1 q‖ ≤ r / 2 ∧
        ‖(z' t).2 q - (z' (χ t)).2 q‖ ≤ r / 2 := by
    rcases le_total |t| T with ht | ht
    · simp [h1 t ht, (half_pos hr).le]
    rcases le_abs'.1 ht with ht | ht
    · have h8 := hS t (ht.trans hTS)
      have h9 := hS (χ t) ((h3 t ht).trans hTS)
      exact ⟨h6 h9.1 h8.1, h6 h9.2 h8.2⟩
    · have h8 := hT' t (hTT.trans ht)
      have h9 := hT' (χ t) (hTT.trans (h2 t ht))
      exact ⟨h6 h9.1 h8.1, h6 h9.2 h8.2⟩
  refine ⟨fun t q => γ (χ t, q),
    hγ.comp ((hχ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    ⟨_, (eventually_le_atBot (-(T + 1))).mono fun t ht => congrArg (fun s q => γ (s, q)) (h5 t ht)⟩,
    ⟨_, (eventually_ge_atTop (T + 1)).mono fun t ht => congrArg (fun s q => γ (s, q)) (h4 t ht)⟩,
    fun t q => ?_⟩
  obtain ⟨h8, h9, h10, h11⟩ := h (χ t) q
  beta_reduce at h9 h10 h11
  have hK0 : 0 ≤ K * r := mul_nonneg ((abs_nonneg _).trans (hχK 0)) hr.le
  refine ⟨h8, ?_, ?_, ?_⟩
  · have h12 : HasDerivAt (fun s => γ (s, q)) (deriv (fun s => γ (s, q)) (χ t)) (χ t) :=
      ((hγ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
        _).hasDerivAt
    have h13 := (h12.scomp t (hχ.differentiable (by simp) t).hasDerivAt).deriv
    refine (congrArg norm h13).trans_le ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul (hχK t) h9 (norm_nonneg _) ((abs_nonneg _).trans (hχK t))]
  · have h12 : (gaugeField he u (fun q => γ (χ t, q)) (z' t)).1 q - (z t).1 q =
        (gaugeField he u (fun q => γ (χ t, q)) (z' (χ t))).1 q - (z (χ t)).1 q +
          ((z' t).1 q - (z' (χ t)).1 q) - ((z t).1 q - (z (χ t)).1 q) := by
      ext k
      simp [gaugeField]
      ring
    rw [h12]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    linarith [((h7 t).1 q).1, ((h7 t).2 q).1]
  · have h12 : (gaugeField he u (fun q => γ (χ t, q)) (z' t)).2 q - (z t).2 q =
        (gaugeField he u (fun q => γ (χ t, q)) (z' (χ t))).2 q - (z (χ t)).2 q +
          spinorSMul (direction he u q) (γ (χ t, q)) ((z' t).2 q - (z' (χ t)).2 q) -
            ((z t).2 q - (z (χ t)).2 q) := by
      simp [gaugeField, spinorSMul, sub_mul]
    rw [h12]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 q)) h8]
    linarith [((h7 t).1 q).2, ((h7 t).2 q).2]

end SeibergWitten.VortexSurface
