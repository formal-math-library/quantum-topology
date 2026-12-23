import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Routes through a horizontal leaf

A route carries each vertical line over a segment outside a column up to a high level, across
into the column, down to a level of its own, horizontally through the column there, and back. The
middle stretches may be lifted by corrections which keep their order: the curves of a route
lifted in this way, with the descent undone in part, are regular and disjoint.

## Main definitions

* `Canon.Clasper.LeafRoute`: the functions which describe a route;
* `Canon.Clasper.LeafRoute.curve`: the curve over a point of the segment.

## Main results

* `Canon.Clasper.LeafRoute.deriv_curve_ne_zero`, `Canon.Clasper.LeafRoute.curve_inj`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)

/-- A route: the line over `(a, L)` goes up, between the heights `zt` and `ztop` over to
`(a, 0)` and on to the abscissa `a + phi u`, lowered by `psi`; on the window `[Za, Zb]` it
crosses the column at the level of `a`. -/
structure LeafRoute where
  /-- The advance in the first coordinate. -/
  phi : ℝ → ℝ
  /-- The advance in the second coordinate, as a part of `L`. -/
  kappa : ℝ → ℝ
  /-- The descent over an abscissa. -/
  psi : ℝ → ℝ
  /-- The level of the crossing of a line. -/
  level : ℝ → ℝ
  /-- The second coordinate of the lines. -/
  L : ℝ
  /-- The abscissae of the lines. -/
  I : Set ℝ
  /-- The first time of the crossing. -/
  Za : ℝ
  /-- The last time of the crossing. -/
  Zb : ℝ
  /-- The height at which the route leaves the line. -/
  zt : ℝ
  /-- The height at which the route is back on the line. -/
  ztop : ℝ
  /-- A height above all levels, below the way back. -/
  top : ℝ
  contDiff_phi : ContDiff ℝ ∞ phi
  contDiff_kappa : ContDiff ℝ ∞ kappa
  contDiff_psi : ContDiff ℝ ∞ psi
  phi_eq_zero : ∀ u ∉ Ioo zt ztop, phi u = 0
  kappa_eq_zero : ∀ u ∉ Ioo zt ztop, kappa u = 0
  kappa_mem : ∀ u, kappa u ∈ Icc (0 : ℝ) 1
  kappa_eq_one : ∀ u, phi u ≠ 0 → kappa u = 1
  psi_nonneg : ∀ x, 0 ≤ psi x
  psi_eq_zero : ∀ a ∈ I, psi a = 0
  window_subset : Icc Za Zb ⊆ Ioo zt ztop
  deriv_phi_pos : ∀ u ∈ Icc Za Zb, 0 < deriv phi u
  covers : ∀ a ∈ I, a + phi Za < -2 ∧ 2 < a + phi Zb
  level_eq : ∀ a ∈ I, ∀ u ∈ Icc Za Zb, u - psi (a + phi u) = level a
  lt_outside : ∀ a ∈ I, ∀ u ∉ Icc Za Zb, a + phi u ∈ Icc (-2 : ℝ) 2 →
    top < u - psi (a + phi u)

namespace LeafRoute

variable (r : LeafRoute)

/-- Corrections of the middle stretches which keep them in order and below the way back. -/
structure IsLift (Δ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ∀ a ∈ r.I, ContDiff ℝ ∞ (Δ a)
  eq_zero : ∀ a ∈ r.I, ∃ η > (0 : ℝ), ∀ x, 2 - η ≤ |x| → Δ a x = 0
  injective : ∀ a ∈ r.I, ∀ a' ∈ r.I, ∀ x, r.level a + Δ a x = r.level a' + Δ a' x → a = a'
  le_top : ∀ a ∈ r.I, ∀ x, r.level a + Δ a x ≤ r.top

open Classical in
/-- The correction, on the crossing only. -/
def bump (Δ : ℝ → ℝ → ℝ) (a u : ℝ) : ℝ := if u ∈ Icc r.Za r.Zb then Δ a (a + r.phi u) else 0

/-- The curve of the route over `(a, L)`, lifted by `Δ`, with the part `t` of the descent. -/
def curve (t : ℝ) (Δ : ℝ → ℝ → ℝ) (a u : ℝ) : V :=
  !₂[a + r.phi u, r.L * (1 - r.kappa u), u - t * r.psi (a + r.phi u) + r.bump Δ a u]

@[simp] lemma curve_apply_zero (t : ℝ) (Δ : ℝ → ℝ → ℝ) (a u : ℝ) :
    r.curve t Δ a u 0 = a + r.phi u := by simp [curve]

@[simp] lemma curve_apply_one (t : ℝ) (Δ : ℝ → ℝ → ℝ) (a u : ℝ) :
    r.curve t Δ a u 1 = r.L * (1 - r.kappa u) := by simp [curve]

@[simp] lemma curve_apply_two (t : ℝ) (Δ : ℝ → ℝ → ℝ) (a u : ℝ) :
    r.curve t Δ a u 2 = u - t * r.psi (a + r.phi u) + r.bump Δ a u := by simp [curve]

variable {r} {Δ : ℝ → ℝ → ℝ} {a : ℝ}

lemma strictMonoOn_phi : StrictMonoOn r.phi (Icc r.Za r.Zb) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) r.contDiff_phi.continuous.continuousOn fun u hu =>
    r.deriv_phi_pos u (interior_subset hu)

/-- Near each time the correction is either that over the point or none. -/
lemma eventually_bump (hΔ : r.IsLift Δ) (ha : a ∈ r.I) (u : ℝ) :
    (u ∈ Ioo r.Za r.Zb ∧ r.bump Δ a =ᶠ[𝓝 u] fun w => Δ a (a + r.phi w)) ∨
      r.bump Δ a =ᶠ[𝓝 u] fun _ => 0 := by
  classical
  obtain ⟨η, hη, h0⟩ := hΔ.eq_zero a ha
  by_cases hio : u ∈ Ioo r.Za r.Zb
  · left
    refine ⟨hio, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hio] with w hw
    simp [bump, Ioo_subset_Icc_self hw]
  right
  by_cases hic : u ∈ Icc r.Za r.Zb
  · have hfar : 2 - η < |a + r.phi u| := by
      obtain ⟨h1, h2⟩ := r.covers a ha
      rcases eq_or_lt_of_le hic.1 with h | h
      · rw [← h]; linarith [neg_le_abs (a + r.phi r.Za)]
      · rcases eq_or_lt_of_le hic.2 with h' | h'
        · rw [h']; linarith [le_abs_self (a + r.phi r.Zb)]
        · exact absurd ⟨h, h'⟩ hio
    filter_upwards [((continuous_const.add r.contDiff_phi.continuous).abs.tendsto u).eventually
      (lt_mem_nhds hfar)] with w hw
    simp only [bump]
    split
    · exact h0 _ hw.le
    · rfl
  · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hic] with w hw
    exact if_neg hw

lemma contDiff_bump (hΔ : r.IsLift Δ) (ha : a ∈ r.I) : ContDiff ℝ ∞ (r.bump Δ a) :=
  contDiff_iff_contDiffAt.2 fun u => by
    rcases eventually_bump hΔ ha u with ⟨-, e⟩ | e
    · exact ((hΔ.contDiff a ha).comp
        (contDiff_const.add r.contDiff_phi)).contDiffAt.congr_of_eventuallyEq e
    · exact contDiffAt_const.congr_of_eventuallyEq e

lemma contDiff_curve (hΔ : r.IsLift Δ) (ha : a ∈ r.I) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => r.curve x.1 Δ a x.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [curve]
  · exact contDiff_const.add (r.contDiff_phi.comp contDiff_snd)
  · exact contDiff_const.mul (contDiff_const.sub (r.contDiff_kappa.comp contDiff_snd))
  · exact (contDiff_snd.sub (contDiff_fst.mul (r.contDiff_psi.comp
      (contDiff_const.add (r.contDiff_phi.comp contDiff_snd))))).add
      ((contDiff_bump hΔ ha).comp contDiff_snd)

/-- Outside the heights of the route the curve is its line. -/
lemma curve_of_notMem (ha : a ∈ r.I) (t : ℝ) {u : ℝ}
    (hu : u ∉ Ioo r.zt r.ztop) : r.curve t Δ a u = !₂[a, r.L, u] := by
  classical
  have hφ := r.phi_eq_zero u hu
  have hb : r.bump Δ a u = 0 := if_neg fun h => hu (r.window_subset h)
  simp [curve, hφ, r.kappa_eq_zero u hu, r.psi_eq_zero a ha, hb]

/-- The curves of a route are regular. -/
theorem deriv_curve_ne_zero (hΔ : r.IsLift Δ) (ha : a ∈ r.I) (t u : ℝ) :
    deriv (r.curve t Δ a) u ≠ 0 := by
  intro h0
  have hc : HasDerivAt (r.curve t Δ a) 0 u := h0 ▸
    (((contDiff_curve hΔ ha).comp (f := fun w : ℝ => (t, w))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) u).hasDerivAt
  have hi : ∀ i : Fin 3, HasDerivAt (fun w => r.curve t Δ a w i) 0 u := fun i =>
    by simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u hc
  have hφ : HasDerivAt (fun w => a + r.phi w) (deriv r.phi u) u :=
    ((r.contDiff_phi.differentiable (by simp) u).hasDerivAt).const_add a
  have hφ0 : deriv r.phi u = 0 := by
    have h := hi 0
    simp only [curve_apply_zero] at h
    exact hφ.unique h
  rcases eventually_bump hΔ ha u with ⟨hu, -⟩ | e
  · exact (r.deriv_phi_pos u (Ioo_subset_Icc_self hu)).ne' hφ0
  · have hψ : HasDerivAt (fun w => r.psi (a + r.phi w)) 0 u := by
      simpa [hφ0, Function.comp_def] using
        ((r.contDiff_psi.differentiable (by simp) _).hasDerivAt).comp u hφ
    have h2 : HasDerivAt (fun w => r.curve t Δ a w 2) 1 u := by
      simp only [curve_apply_two]
      simpa [Pi.add_def, Pi.sub_def] using ((hasDerivAt_id u).sub (hψ.const_mul t)).add
        ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq e)
    exact one_ne_zero ((h2.unique (hi 2)))

/-- Where a lifted point coincides with another, both are on the crossing. -/
lemma mem_window_of_bump_ne (hΔ : r.IsLift Δ) {a' : ℝ} (ha : a ∈ r.I) (ha' : a' ∈ r.I) {u u' : ℝ}
    (hx : a + r.phi u = a' + r.phi u') (hz : u + r.bump Δ a u = u' + r.bump Δ a' u')
    (hne : r.bump Δ a u ≠ 0) : u ∈ Icc r.Za r.Zb ∧ u' ∈ Icc r.Za r.Zb := by
  classical
  have hw : u ∈ Icc r.Za r.Zb := by_contra fun hw => hne (if_neg hw)
  refine ⟨hw, by_contra fun hw' => ?_⟩
  obtain ⟨η, hη, h0⟩ := hΔ.eq_zero a ha
  simp only [bump, if_pos hw, if_neg hw'] at hne hz
  obtain ⟨l1, l2⟩ := abs_lt.1 (not_le.1 fun hle => hne (h0 _ hle))
  have e := r.lt_outside a' ha' u' hw' (by rw [← hx]; exact ⟨by linarith, by linarith⟩)
  have e' := r.level_eq a ha u hw
  rw [← hx] at e
  linarith [hΔ.le_top a ha (a + r.phi u)]

/-- The curves of a route are embedded and disjoint. -/
theorem curve_inj (hΔ : r.IsLift Δ) {a' : ℝ} (ha : a ∈ r.I) (ha' : a' ∈ r.I) (t : ℝ) {u u' : ℝ}
    (h : r.curve t Δ a u = r.curve t Δ a' u') : a = a' ∧ u = u' := by
  classical
  have hx : a + r.phi u = a' + r.phi u' := by simpa using congrArg (fun p : V => p 0) h
  have hz : u + r.bump Δ a u = u' + r.bump Δ a' u' := by
    have := congrArg (fun p : V => p 2) h
    simp only [curve_apply_two, hx] at this
    linarith
  by_cases h0 : r.bump Δ a u = 0 ∧ r.bump Δ a' u' = 0
  · rw [h0.1, h0.2, add_zero, add_zero] at hz
    subst hz
    exact ⟨by linarith, rfl⟩
  obtain ⟨hu, hu'⟩ : u ∈ Icc r.Za r.Zb ∧ u' ∈ Icc r.Za r.Zb := by
    rcases not_and_or.1 h0 with hb | hb
    · exact mem_window_of_bump_ne hΔ ha ha' hx hz hb
    · exact (mem_window_of_bump_ne hΔ ha' ha hx.symm hz.symm hb).symm
  simp only [bump, if_pos hu, if_pos hu'] at hz
  obtain rfl : a = a' := by
    refine hΔ.injective a ha a' ha' (a + r.phi u) ?_
    have e := r.level_eq a ha u hu
    have e' := r.level_eq a' ha' u' hu'
    rw [← hx] at e' hz
    linarith
  exact ⟨rfl, strictMonoOn_phi.injOn hu hu' (by linarith)⟩

/-- Corrections may be interpolated when they order the levels in one way. -/
theorem IsLift.interpolate {Δ' : ℝ → ℝ → ℝ} (hΔ : r.IsLift Δ) (hΔ' : r.IsLift Δ')
    (hord : ∀ a ∈ r.I, ∀ a' ∈ r.I, a ≠ a' → ∀ x,
      0 < (r.level a + Δ a x - (r.level a' + Δ a' x)) *
        (r.level a + Δ' a x - (r.level a' + Δ' a' x)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    r.IsLift fun a x => (1 - s) * Δ a x + s * Δ' a x where
  contDiff a ha := (contDiff_const.mul (hΔ.contDiff a ha)).add
    (contDiff_const.mul (hΔ'.contDiff a ha))
  eq_zero a ha := by
    obtain ⟨η, hη, h⟩ := hΔ.eq_zero a ha
    obtain ⟨η', hη', h'⟩ := hΔ'.eq_zero a ha
    refine ⟨min η η', lt_min hη hη', fun x hx => ?_⟩
    rw [h x (by linarith [min_le_left η η']), h' x (by linarith [min_le_right η η'])]
    ring
  injective a ha a' ha' x e := by
    by_contra hne
    have hs' := sub_nonneg.2 hs.2
    rcases mul_pos_iff.1 (hord a ha a' ha' hne x) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; linarith
    · nlinarith [mul_nonneg hs' h1.le, mul_pos h h2]
    · subst h; linarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs' h1.le, mul_neg_of_pos_of_neg h h2]
  le_top a ha x := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.2 (hΔ'.le_top a ha x)),
      mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (hΔ.le_top a ha x))]

end LeafRoute

end Canon.Clasper
