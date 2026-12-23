/-
Returning arcs with a segment of the edge on one side of their level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnCurve

/-!
# Low and high returning arcs

A returning arc is low when the segment which it cuts off the edge is below its level. It is high
when it is low for the opposite height.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsSideArc`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSideArc.exists_minimum`
* `Manifold3.SeifertIsotopy.Thin.IsSideArc.edge_slopes`
* `Manifold3.SeifertIsotopy.Thin.IsSideArc.exists_replacement`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- An arc of the level `t` returning to the edge `x = e` at `a < b`, with the segment between
below the level. -/
structure IsSideArc (g : ℝ × ℝ → ℝ) (t e a b : ℝ) (w : ℝ → ℝ × ℝ) : Prop where
  arc : IsBandArc g t w
  left : w (-1) = (e, a)
  right : w 1 = (e, b)
  lt : a < b
  below : ∀ θ ∈ Ioo a b, g (e, θ) < t

variable {g : ℝ × ℝ → ℝ} {t e a b lam μ : ℝ} {w : ℝ → ℝ × ℝ}

/-- The opposite height is regular at the opposite level. -/
theorem IsRegularLevel.neg (h : IsRegularLevel g t) : IsRegularLevel (fun z => -g z) (-t) where
  smooth := h.smooth.neg
  period z := by rw [h.period]
  regular z hz hzt := by simpa using h.regular z hz (neg_inj.1 hzt)
  edge z hz hzt := by simpa using h.edge z hz (neg_inj.1 hzt)

/-- An arc is an arc of the opposite height. -/
theorem IsBandArc.neg (h : IsBandArc g t w) : IsBandArc (fun z => -g z) (-t) w :=
  { h with level := fun y hy => by rw [h.level y hy] }

namespace IsSideArc

variable (h : IsSideArc g t e a b w)
include h

/-- The segment is on an edge. -/
theorem edge_eq : e = 1 ∨ e = -1 := by
  have := h.arc.start
  rw [h.left] at this
  exact (abs_eq zero_le_one).1 this

/-- The ends are on the level. -/
theorem apply_ends : g (e, a) = t ∧ g (e, b) = t :=
  ⟨h.left ▸ h.arc.level (-1) (by simp), h.right ▸ h.arc.level 1 (by simp)⟩

/-- Moved along the strip by an integer, the arc is a side arc. -/
theorem add_int (hg : ∀ z, g (z + (0, 1)) = g z) (k : ℤ) :
    IsSideArc g t e (a + k) (b + k) fun y => w y + (0, (k : ℝ)) := by
  have hper : ∀ z, g (z + (0, (k : ℝ))) = g z := fun z => by
    have : Periodic g ((0, 1) : ℝ × ℝ) := hg
    simpa using this.zsmul k z
  refine ⟨⟨h.arc.smooth.add contDiff_const, fun y hy => (hper _).trans (h.arc.level y hy),
    fun y hy => by simpa [deriv_add_const] using h.arc.velocity y hy, by simpa using h.arc.start,
    by simpa using h.arc.finish, fun y hy => by simpa using h.arc.inside y hy,
    fun y hy r hr j he => ?_⟩, by simp [h.left], by simp [h.right], by linarith [h.lt],
    fun θ hθ => ?_⟩
  · refine h.arc.injOn y hy r hr j (add_right_cancel (b := ((0 : ℝ), (k : ℝ))) ?_)
    rw [he]
    abel
  · have := h.below (θ - k) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [← hper] at this
    simpa using this

/-- Along the edge, the height has a local minimum below the level inside the segment. -/
theorem exists_minimum (hg : ContDiff ℝ ∞ g) (hlam : 0 < lam) {A B : ℝ} (hA : lam * A + μ = a)
    (hB : lam * B + μ = b) :
    ∃ u ∈ Ioo A B, g (e, lam * u + μ) < t ∧ IsLocalMin (fun u => g (e, lam * u + μ)) u := by
  set f : ℝ → ℝ := fun u => g (e, lam * u + μ)
  have hAB : A < B := by
    by_contra hcon
    linarith [h.lt, mul_le_mul_of_nonneg_left (not_lt.1 hcon) hlam.le]
  have hf : Continuous f := hg.continuous.comp
    (continuous_const.prodMk ((continuous_const.mul continuous_id).add continuous_const))
  have hmid : f ((A + B) / 2) < t := h.below _ ⟨by rw [← hA]; nlinarith, by rw [← hB]; nlinarith⟩
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hAB.le) hf.continuousOn
  have hlt : f u < t := (humin ⟨by linarith, by linarith⟩).trans_lt hmid
  have hu' : u ∈ Ioo A B := by
    refine ⟨hu.1.lt_of_ne fun he => ?_, hu.2.lt_of_ne fun he => ?_⟩
    · rw [← he] at hlt
      simp only [f, hA, h.apply_ends.1, lt_self_iff_false] at hlt
    · rw [he] at hlt
      simp only [f, hB, h.apply_ends.2, lt_self_iff_false] at hlt
  exact ⟨u, hu', hlt, humin.isLocalMin (Icc_mem_nhds hu'.1 hu'.2)⟩

/-- Along the edge the height falls at the first end and rises at the second. -/
theorem edge_slopes (hg : IsRegularLevel g t) (hlam : 0 < lam) {A B : ℝ} (hA : lam * A + μ = a)
    (hB : lam * B + μ = b) :
    A < B ∧ deriv (fun u => g (e, lam * u + μ)) A < 0 ∧
      0 < deriv (fun u => g (e, lam * u + μ)) B := by
  set f : ℝ → ℝ := fun u => g (e, lam * u + μ)
  have hAB : A < B := by
    by_contra hcon
    linarith [h.lt, mul_le_mul_of_nonneg_left (not_lt.1 hcon) hlam.le]
  have hend : ∀ x θ, lam * x + μ = θ → g (e, θ) = t →
      ∃ d, d ≠ 0 ∧ HasDerivAt f d x := by
    intro x θ hx hθ
    refine ⟨lam * fderiv ℝ g (e, θ) (0, 1), mul_ne_zero hlam.ne' (hg.edge (e, θ) ?_ hθ), ?_⟩
    · rcases h.edge_eq with rfl | rfl <;> simp
    · have hL : HasDerivAt (fun u => ((e, lam * u + μ) : ℝ × ℝ)) (0, lam) x :=
        ((hasDerivAt_const x e).prodMk (((hasDerivAt_id x).const_mul lam).add_const μ)).congr_deriv
          (by simp)
      refine ((hg.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hL).congr_deriv ?_
      rw [hx, fderiv_apply_prod]
      simp
  have hsign : ∀ u ∈ Ioo A B, f u < t := fun u hu => h.below _
    ⟨by rw [← hA]; nlinarith [hu.1], by rw [← hB]; nlinarith [hu.2]⟩
  obtain ⟨dA, hdA, hA'⟩ := hend A a hA h.apply_ends.1
  obtain ⟨dB, hdB, hB'⟩ := hend B b hB h.apply_ends.2
  have hfA : f A = t := by simp only [f, hA, h.apply_ends.1]
  have hfB : f B = t := by simp only [f, hB, h.apply_ends.2]
  have hdA' : deriv f A < 0 := by
    rw [hA'.deriv]
    refine hdA.lt_of_le (le_of_tendsto hA'.tendsto_slope_zero_right ?_)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hAB)] with s hs
    simp only [hfA, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.1.le)
      (by linarith [hsign (A + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩])
  have hdB' : 0 < deriv f B := by
    rw [hB'.deriv]
    refine hdB.symm.lt_of_le (ge_of_tendsto hB'.tendsto_slope_zero_left ?_)
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hAB)] with s hs
    simp only [hfB, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hs.2.le)
      (by linarith [hsign (B + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩])
  exact ⟨hAB, hdA', hdB'⟩

/-- **A low arc gives a stretch along the edge with one minimum above the level.** -/
theorem exists_replacement (hg : IsRegularLevel g t) (hlam : 0 < lam) {A B ρ : ℝ}
    (hA : lam * A + μ = a) (hB : lam * B + μ = b) (hρ : 0 < ρ) :
    ∃ (c : ℝ → ℝ × ℝ) (u₁ u₂ η m : ℝ), A - ρ < u₁ ∧ u₁ < A ∧ B < u₂ ∧ u₂ < B + ρ ∧ 0 < η ∧
      η ≤ ρ ∧ m ∈ Ioo u₁ u₂ ∧ ContDiff ℝ ∞ c ∧
      (∀ u ∈ Ioo (u₁ - η) (u₂ + η), u ∉ Ioo u₁ u₂ → c u = (e, lam * u + μ)) ∧
      (∀ u ∈ Ioo u₁ u₂, |(c u).1| < 1) ∧ (∀ u ∈ Ioo (u₁ - η) (u₂ + η), deriv c u ≠ 0) ∧
      (∀ u ∈ Ioo u₁ u₂, ∀ r ∈ Ioo u₁ u₂, ∀ k : ℤ, c u = c r + (0, (k : ℝ)) → u = r) ∧
      (∀ u ∈ Icc u₁ u₂, g (c u) ∈ Ioc t (t + ρ)) ∧
      ∀ u ∈ Icc u₁ u₂, (IsLocalMin (fun r => g (c r)) u → u = m) ∧
        ¬IsLocalMax (fun r => g (c r)) u := by
  obtain ⟨C, δ, hC, hC0⟩ := exists_isArcChart hg h.arc
  obtain ⟨hAB, hdA', hdB'⟩ := h.edge_slopes hg hlam hA hB
  obtain ⟨c, u₁, u₂, η, m, h1, h2, h3, h4, hη, hm, hc, hfix, hin, hd, hinj, hrange, hdown, hup⟩ :=
    exists_returnCurve hg.smooth hC hlam.ne' hAB hρ (by rw [hC0, h.left, hA])
      (by rw [hC0, h.right, hB]) hdA' hdB'
  refine ⟨c, u₁, u₂, min η ρ, m, h1, h2, h3, h4, lt_min hη hρ, min_le_right _ _, hm, hc,
    fun u hu hu' => hfix u ⟨by linarith [hu.1, min_le_left η ρ], by linarith [hu.2, min_le_left η ρ]⟩
      hu', hin,
    fun u hu => hd u ⟨by linarith [hu.1, min_le_left η ρ], by linarith [hu.2, min_le_left η ρ]⟩,
    hinj, hrange, fun u hu => ?_⟩
  have hcont : Continuous fun r => g (c r) := hg.smooth.continuous.comp hc.continuous
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc u₁ m) hcont.continuousOn fun r hr =>
    hdown r (by rw [interior_Icc] at hr; exact Ioo_subset_Ico_self hr)
  rcases lt_trichotomy u m with hum | rfl | hum
  · have hne := (hdown u ⟨hu.1, hum⟩).ne
    exact ⟨fun hl => absurd hl.deriv_eq_zero hne, fun hl => hne hl.deriv_eq_zero⟩
  · refine ⟨fun _ => rfl, fun hl => ?_⟩
    obtain ⟨r, hr, hr1, hr2⟩ := ((hl.filter_mono (nhdsWithin_le_nhds (s := Iio u))).and
      (Ioo_mem_nhdsLT hm.1)).exists
    exact absurd hr (not_le.2 (hanti ⟨hr1.le, hr2.le⟩ (right_mem_Icc.2 hm.1.le) hr2))
  · have hne := (hup u ⟨hum, hu.2⟩).ne'
    exact ⟨fun hl => absurd hl.deriv_eq_zero hne, fun hl => hne hl.deriv_eq_zero⟩

end IsSideArc

end Manifold3.SeifertIsotopy.Thin
