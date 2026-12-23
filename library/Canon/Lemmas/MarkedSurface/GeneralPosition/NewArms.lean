/-
New arms for a star seen in a second chart: last hits of a round disc and a twist.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.Jordan.ArcChain
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# New arms for a star seen in a second chart

Let `φ` be a change of planar charts near the origin, defined inside the open unit disc and
fixing the origin, and let `dL` be a finite set of directions.  The radii of the unit disc in
these directions are replaced by arcs with the same end points, pairwise disjoint off the origin,
which near the origin are carried by `φ` onto straight rays whose directions avoid a given finite
set `dK`.

The construction: choose a round disc of radius `R` in the image of `φ`; each radius is kept
from its last point `b` over that disc outwards; inside, it is replaced by the preimage under `φ`
of the radius of the round disc to `φ b`, twisted by a rotation of angle `θ` on the disc of half
the radius and by less and less towards the circle of radius `R`.

* `MarkedSurface.exists_last_hit`: the last point of a radius over the round disc.
* `MarkedSurface.twistPath`: the twisted radius.
* `MarkedSurface.exists_isArc_of_chart`: the new arms.
-/

open Set Metric Topology Filter

namespace MarkedSurface

/-- **The last hit.**  Let `φ` be a chart of the plane defined inside the open unit disc, at the
origin and fixing it, whose image contains the closed disc of radius `R`.  On the radius of the
unit disc in the direction `u` there is a last point which `φ` maps into that closed disc; it is
not the origin, it is mapped to the circle of radius `R`, and the rest of the radius is mapped
off the closed disc. -/
theorem exists_last_hit (φ : OpenPartialHomeomorph ℂ ℂ) (hφ : φ.source ⊆ ball 0 1)
    (h0 : (0 : ℂ) ∈ φ.source) (hφ0 : φ 0 = 0) {R : ℝ} (hR : 0 < R)
    (hRt : closedBall (0 : ℂ) R ⊆ φ.target) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (t : ℂ) * u ∈ φ.source ∧ ‖φ (t * u)‖ = R ∧
      ∀ s : ℝ, t < s → s ≤ 1 → (s : ℂ) * u ∈ φ.source → R < ‖φ (s * u)‖ := by
  have hEc : IsCompact (φ.symm '' closedBall (0 : ℂ) R) :=
    (isCompact_closedBall 0 R).image_of_continuousOn (φ.continuousOn_symm.mono hRt)
  have hEs : φ.symm '' closedBall (0 : ℂ) R ⊆ φ.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact φ.map_target (hRt hw)
  have hEn : ∀ z ∈ φ.symm '' closedBall (0 : ℂ) R, ‖φ z‖ ≤ R := by
    rintro _ ⟨w, hw, rfl⟩
    rw [φ.right_inv (hRt hw)]
    exact mem_closedBall_zero_iff.1 hw
  have hEm : ∀ z ∈ φ.source, ‖φ z‖ ≤ R → z ∈ φ.symm '' closedBall (0 : ℂ) R := fun z hz hzR =>
    ⟨φ z, mem_closedBall_zero_iff.2 hzR, φ.left_inv hz⟩
  -- the parameters of the points of the radius over the closed disc
  have hAc : IsCompact
      (Icc (0 : ℝ) 1 ∩ (fun s : ℝ => (s : ℂ) * u) ⁻¹' (φ.symm '' closedBall (0 : ℂ) R)) :=
    isCompact_Icc.inter_right (hEc.isClosed.preimage (by fun_prop))
  have hA0 : (0 : ℝ) ∈
      Icc (0 : ℝ) 1 ∩ (fun s : ℝ => (s : ℂ) * u) ⁻¹' (φ.symm '' closedBall (0 : ℂ) R) := by
    refine ⟨left_mem_Icc.2 zero_le_one, ?_⟩
    show ((0 : ℝ) : ℂ) * u ∈ φ.symm '' closedBall (0 : ℂ) R
    rw [Complex.ofReal_zero, zero_mul]
    exact hEm 0 h0 (by rw [hφ0, norm_zero]; exact hR.le)
  have htA := hAc.sSup_mem ⟨0, hA0⟩
  have hle := fun (s : ℝ) (hs : s ∈
      Icc (0 : ℝ) 1 ∩ (fun s : ℝ => (s : ℂ) * u) ⁻¹' (φ.symm '' closedBall (0 : ℂ) R)) =>
    le_csSup hAc.bddAbove hs
  generalize sSup
    (Icc (0 : ℝ) 1 ∩ (fun s : ℝ => (s : ℂ) * u) ⁻¹' (φ.symm '' closedBall (0 : ℂ) R)) = t
    at htA hle
  have hts : (t : ℂ) * u ∈ φ.source := hEs htA.2
  have htR : ‖φ (t * u)‖ ≤ R := hEn _ htA.2
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne htA.1.2 fun h => ?_
    have h1 : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := hφ hts
    rw [h, Complex.ofReal_one, one_mul, mem_ball_zero_iff, hu] at h1
    exact lt_irrefl _ h1
  have hlast : ∀ s : ℝ, t < s → s ≤ 1 → (s : ℂ) * u ∈ φ.source → R < ‖φ (s * u)‖ := by
    intro s hts' hs1 hss
    by_contra hcon
    exact not_le.2 hts' (hle s ⟨⟨htA.1.1.trans hts'.le, hs1⟩, hEm _ hss (not_lt.1 hcon)⟩)
  have hteq : ‖φ (t * u)‖ = R := by
    refine le_antisymm htR (not_lt.1 fun hlt => ?_)
    have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * u) t := by fun_prop
    have h1 : ∀ᶠ z in 𝓝 ((t : ℂ) * u), z ∈ φ.source ∧ ‖φ z‖ < R :=
      (φ.open_source.eventually_mem hts).and
        (Filter.Tendsto.eventually_lt_const hlt (φ.continuousAt hts).norm)
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] t, ((s : ℂ) * u ∈ φ.source ∧ ‖φ (s * u)‖ < R) ∧ s ∈ Ioo t 1 :=
      ((hc.eventually h1).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT ht1)
    obtain ⟨s, ⟨hss, hsR⟩, hs⟩ := h2.exists
    exact lt_irrefl _ ((hlast s hs.1 hs.2.le hss).trans hsR)
  refine ⟨t, lt_of_le_of_ne htA.1.1 fun h => ?_, ht1, hts, hteq, hlast⟩
  rw [← h, Complex.ofReal_zero, zero_mul, hφ0, norm_zero] at hteq
  exact hR.ne hteq

/-- The twisted radius from the origin to `w`: the point at parameter `s` of the radius, turned
by the angle `θ` for `s ≤ 1 / 2`, by `θ (2 - 2 s)` for `1 / 2 ≤ s ≤ 1`, and not at all for
`1 ≤ s`. -/
noncomputable def twistPath (θ : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  Complex.exp ((θ * max 0 (min 1 (2 - 2 * s)) : ℝ) * Complex.I) * (s * w)

/-- The twisted radius is continuous. -/
theorem continuous_twistPath (θ : ℝ) (w : ℂ) : Continuous (twistPath θ w) := by
  unfold twistPath
  fun_prop

/-- The twisted radius keeps the distance from the origin. -/
theorem norm_twistPath (θ : ℝ) (w : ℂ) {s : ℝ} (hs : 0 ≤ s) : ‖twistPath θ w s‖ = s * ‖w‖ := by
  rw [twistPath, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs]

/-- The twisted radius starts at the origin. -/
theorem twistPath_zero (θ : ℝ) (w : ℂ) : twistPath θ w 0 = 0 := by
  simp [twistPath]

/-- The twisted radius ends at `w`. -/
theorem twistPath_one (θ : ℝ) (w : ℂ) : twistPath θ w 1 = w := by
  simp [twistPath]

/-- The first half of the twisted radius is the radius to `w` turned by the angle `θ`. -/
theorem twistPath_of_le_half (θ : ℝ) (w : ℂ) {s : ℝ} (hs : s ≤ 1 / 2) :
    twistPath θ w s = s * (Complex.exp (θ * Complex.I) * w) := by
  have h1 : min 1 (2 - 2 * s) = 1 := min_eq_left (by linarith)
  rw [twistPath, h1, max_eq_right zero_le_one, mul_one]
  ring

/-- At a parameter other than `0`, the point of the twisted radius determines its end point. -/
theorem twistPath_right_injective (θ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Function.Injective fun w : ℂ => twistPath θ w s := by
  intro w w' h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs)
    (mul_left_cancel₀ (Complex.exp_ne_zero _) h)

/-- Some point `exp (θ i)` of the unit circle lies off a given finite set. -/
theorem exists_exp_mul_I_notMem {Z : Set ℂ} (hZ : Z.Finite) :
    ∃ θ : ℝ, Complex.exp (θ * Complex.I) ∉ Z := by
  by_contra hcon
  push Not at hcon
  have hinj : InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (Icc 0 1) := by
    intro a ha b hb hab
    have hpi := Real.two_le_pi
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := a * Complex.I) (y := b * Complex.I)
      (by simp; linarith [ha.1]) (by simp; linarith [ha.2]) (by simp; linarith [hb.1])
      (by simp; linarith [hb.2]) hab
    simpa using congrArg Complex.im h
  exact Set.Icc_infinite zero_lt_one
    (Set.Finite.of_finite_image (hZ.subset (image_subset_iff.2 fun θ _ => hcon θ)) hinj)

/-- **New arms.**  Let `φ` be a chart of the plane defined inside the open unit disc, at the
origin and fixing it, let `dL` be a finite set of points of the unit circle and `dK` a finite
subset of the plane.  There are arcs `a j` in the unit disc from the origin to the points `j` of
`dL`, which meet the unit circle in their end points only and one another in the origin only,
and unit vectors `c j` off `dK`, such that near the origin `φ` carries `a j` onto the ray in the
direction `c j`. -/
theorem exists_isArc_of_chart (φ : OpenPartialHomeomorph ℂ ℂ) (hφ : φ.source ⊆ ball 0 1)
    (h0 : (0 : ℂ) ∈ φ.source) (hφ0 : φ 0 = 0) (dK : Finset ℂ) {dL : Finset ℂ}
    (hdL : ∀ u ∈ dL, ‖u‖ = 1) :
    ∃ (r : ℝ) (a : dL → Set ℂ) (c : dL → ℂ), 0 < r ∧ ball (0 : ℂ) r ⊆ φ.target ∧
      (∀ j, Jordan.IsArc (a j) 0 j) ∧ (∀ j, a j ⊆ ball 0 1 ∪ {(j : ℂ)}) ∧
      (∀ i j, i ≠ j → a i ∩ a j = {0}) ∧ (∀ j, ‖c j‖ = 1) ∧ (∀ j, c j ∉ dK) ∧
      ∀ j, ∀ z ∈ φ.source, ‖φ z‖ < r → (z ∈ a j ↔ ∃ t : ℝ, 0 ≤ t ∧ φ z = t * c j) := by
  -- a closed round disc in the image of the chart
  have h0t : (0 : ℂ) ∈ φ.target := hφ0 ▸ φ.map_source h0
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 φ.open_target 0 h0t
  obtain ⟨R, hR, hRε⟩ : ∃ R : ℝ, 0 < R ∧ R < ε := ⟨ε / 2, half_pos hε, half_lt_self hε⟩
  have hRt : closedBall (0 : ℂ) R ⊆ φ.target := (closedBall_subset_ball hRε).trans hεt
  -- the last hits of the radii, and their images on the circle of radius `R`
  choose t ht0 ht1 hts htR hlast using
    fun j : dL => exists_last_hit φ hφ h0 hφ0 hR hRt (hdL j j.2)
  obtain ⟨w, hw⟩ : ∃ w : dL → ℂ, ∀ j, w j = φ (t j * (j : ℂ)) := ⟨_, fun _ => rfl⟩
  have hwR : ∀ j, ‖w j‖ = R := fun j => by rw [hw, htR]
  have hwne : ∀ j, w j / (R : ℂ) ≠ 0 := fun j =>
    div_ne_zero (norm_ne_zero_iff.1 (by rw [hwR]; exact hR.ne')) (Complex.ofReal_ne_zero.2 hR.ne')
  -- the angle of the twist
  have hZ : (⋃ j : dL, (fun ζ : ℂ => ζ * (w j / R)) ⁻¹' (dK : Set ℂ)).Finite :=
    Set.finite_iUnion fun j =>
      Set.Finite.preimage (mul_left_injective₀ (hwne j)).injOn dK.finite_toSet
  obtain ⟨θ, hθ⟩ := exists_exp_mul_I_notMem hZ
  have hθ' : ∀ j : dL, Complex.exp (θ * Complex.I) * (w j / R) ∉ dK := fun j hj =>
    hθ (mem_iUnion.2 ⟨j, hj⟩)
  have hc1 : ∀ j : dL, ‖Complex.exp (θ * Complex.I) * (w j / R)‖ = 1 := fun j => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, hwR, Complex.norm_real,
      Real.norm_of_nonneg hR.le, div_self hR.ne']
  -- the inner pieces of the arms
  have hP : ∀ (j : dL) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      twistPath θ (w j) s ∈ closedBall (0 : ℂ) R := fun j s hs => by
    rw [mem_closedBall_zero_iff, norm_twistPath _ _ hs.1, hwR]
    exact mul_le_of_le_one_left hR.le hs.2
  obtain ⟨γ, hγ⟩ : ∃ γ : dL → ℝ → ℂ, ∀ j s, γ j s = φ.symm (twistPath θ (w j) s) :=
    ⟨_, fun _ _ => rfl⟩
  have hγs : ∀ j s, s ∈ Icc (0 : ℝ) 1 → γ j s ∈ φ.source := fun j s hs => by
    rw [hγ]
    exact φ.map_target (hRt (hP j s hs))
  have hφγ : ∀ j s, s ∈ Icc (0 : ℝ) 1 → φ (γ j s) = twistPath θ (w j) s := fun j s hs => by
    rw [hγ]
    exact φ.right_inv (hRt (hP j s hs))
  have hγn : ∀ j s, s ∈ Icc (0 : ℝ) 1 → ‖φ (γ j s)‖ = s * R := fun j s hs => by
    rw [hφγ j s hs, norm_twistPath _ _ hs.1, hwR]
  have hγ0 : ∀ j, γ j 0 = 0 := fun j => by
    have h1 := φ.left_inv h0
    rw [hφ0] at h1
    rw [hγ, twistPath_zero, h1]
  have hγ1 : ∀ j, γ j 1 = t j * (j : ℂ) := fun j => by
    rw [hγ, twistPath_one, hw]
    exact φ.left_inv (hts j)
  have hγc : ∀ j, ContinuousOn (γ j) (Icc 0 1) := fun j => by
    have h1 : γ j = φ.symm ∘ twistPath θ (w j) := funext fun s => hγ j s
    rw [h1]
    exact φ.continuousOn_symm.comp (continuous_twistPath θ (w j)).continuousOn
      fun s hs => hRt (hP j s hs)
  have hγi : ∀ j, InjOn (γ j) (Icc 0 1) := fun j s hs s' hs' h => by
    have h1 := hγn j s hs
    rw [h, hγn j s' hs'] at h1
    exact (mul_right_cancel₀ hR.ne' h1).symm
  -- the outer pieces of the arms
  have htail : ∀ (j : dL) (s : ℝ), 0 ≤ s → ‖(s : ℂ) * (j : ℂ)‖ = s := fun j s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, hdL j j.2, mul_one]
  -- an inner piece meets an outer piece at most in the end point of the inner piece, which is
  -- then the last hit
  have hkey : ∀ (i j : dL) (s s' : ℝ), s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (t j) 1 →
      γ i s = (s' : ℂ) * (j : ℂ) → s' = t j ∧ s = 1 := by
    intro i j s s' hs hs' heq
    have hsrc : (s' : ℂ) * (j : ℂ) ∈ φ.source := heq ▸ hγs i s hs
    have hn : ‖φ (s' * (j : ℂ))‖ = s * R := by
      rw [← heq]
      exact hγn i s hs
    have hs't : s' = t j := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) hs'.1
      have h1 := hlast j s' hlt hs'.2 hsrc
      rw [hn] at h1
      nlinarith [hs.2]
    refine ⟨hs't, ?_⟩
    rw [hs't, htR j] at hn
    have h1 : s * R = 1 * R := by rw [one_mul, ← hn]
    exact mul_right_cancel₀ hR.ne' h1
  -- different arms have different last hits
  have hb : ∀ i j : dL, (t i : ℂ) * (i : ℂ) = t j * (j : ℂ) → i = j := by
    intro i j h
    have hn : t i = t j := by
      have h1 := congrArg norm h
      rwa [htail i _ (ht0 i).le, htail j _ (ht0 j).le] at h1
    rw [hn] at h
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ht0 j).ne') h)
  have hww : ∀ i j : dL, w i = w j → i = j := fun i j h =>
    hb i j (φ.injOn (hts i) (hts j) (by rw [← hw, ← hw, h]))
  refine ⟨R / 2, fun j => γ j '' Icc 0 1 ∪ (fun s : ℝ => (s : ℂ) * (j : ℂ)) '' Icc (t j) 1,
    fun j => Complex.exp (θ * Complex.I) * (w j / R), half_pos hR,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hR.le))).trans hRt,
    ?_, ?_, ?_, hc1, hθ', ?_⟩
  · -- each arm is an arc
    intro j
    have hA : Jordan.IsArc (γ j '' Icc 0 1) 0 (t j * (j : ℂ)) := by
      have h := Jordan.IsArc.of_Icc zero_lt_one (hγc j) (hγi j)
      rwa [hγ0, hγ1] at h
    have hB : Jordan.IsArc ((fun s : ℝ => (s : ℂ) * (j : ℂ)) '' Icc (t j) 1)
        (t j * (j : ℂ)) j := by
      have h := Jordan.IsArc.of_Icc (ht1 j) (γ := fun s : ℝ => (s : ℂ) * (j : ℂ))
        (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * (j : ℂ)).continuousOn
        (fun s hs s' hs' h => by
          have h1 := congrArg norm h
          rwa [htail j s ((ht0 j).le.trans hs.1), htail j s' ((ht0 j).le.trans hs'.1)] at h1)
      simpa using h
    refine hA.union hB (Subset.antisymm ?_ ?_)
    · rintro x ⟨⟨s, hs, rfl⟩, ⟨s', hs', hx⟩⟩
      obtain ⟨h1, -⟩ := hkey j j s s' hs hs' hx.symm
      rw [← hx, h1]
      rfl
    · rintro x rfl
      exact ⟨⟨1, right_mem_Icc.2 zero_le_one, hγ1 j⟩, ⟨t j, left_mem_Icc.2 (ht1 j).le, rfl⟩⟩
  · -- each arm lies in the open disc except for its end point
    rintro j x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inl (hφ (hγs j s hs))
    · rcases eq_or_lt_of_le hs.2 with h | h
      · right
        simp [h]
      · left
        rw [mem_ball_zero_iff, htail j s ((ht0 j).le.trans hs.1)]
        exact h
  · -- different arms meet in the origin only
    intro i j hij
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hxi, hxj⟩
      rcases hxi with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
        rcases hxj with ⟨s', hs', hx⟩ | ⟨s', hs', hx⟩
      · have hn := hγn j s' hs'
        rw [hx, hγn i s hs] at hn
        have hss : s = s' := mul_right_cancel₀ hR.ne' hn
        subst hss
        have hφeq : twistPath θ (w j) s = twistPath θ (w i) s := by
          rw [← hφγ j s hs', hx, hφγ i s hs]
        rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h]
          exact hγ0 i
        · exact absurd (hww i j (twistPath_right_injective θ h.ne' hφeq).symm) hij
      · obtain ⟨h1, h2⟩ := hkey i j s s' hs hs' hx.symm
        have h3 : (t i : ℂ) * (i : ℂ) = t j * (j : ℂ) := by
          rw [← hγ1 i, ← h2, ← h1]
          exact hx.symm
        exact absurd (hb i j h3) hij
      · obtain ⟨h1, h2⟩ := hkey j i s' s hs' hs hx
        have h3 : (t i : ℂ) * (i : ℂ) = t j * (j : ℂ) := by
          rw [← hγ1 j, ← h2, ← h1]
          exact hx.symm
        exact absurd (hb i j h3) hij
      · have hx' : (s' : ℂ) * (j : ℂ) = s * (i : ℂ) := hx
        have hn : s' = s := by
          have h1 := congrArg norm hx'
          rwa [htail j s' ((ht0 j).le.trans hs'.1), htail i s ((ht0 i).le.trans hs.1)] at h1
        rw [hn] at hx'
        have hs0 : s ≠ 0 := ((ht0 i).trans_le hs.1).ne'
        exact absurd (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs0) hx')).symm hij
    · rintro x rfl
      exact ⟨Or.inl ⟨0, left_mem_Icc.2 zero_le_one, hγ0 i⟩,
        Or.inl ⟨0, left_mem_Icc.2 zero_le_one, hγ0 j⟩⟩
  · -- near the origin the chart carries each arm onto a ray
    intro j z hz hzr
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · have hs2 : s ≤ 1 / 2 := by
          rw [hγn j s hs] at hzr
          nlinarith
        refine ⟨s * R, mul_nonneg hs.1 hR.le, ?_⟩
        rw [hφγ j s hs, twistPath_of_le_half _ _ hs2]
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
        push_cast
        field_simp
      · exfalso
        have hzr' : ‖φ ((s : ℂ) * (j : ℂ))‖ < R / 2 := hzr
        rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h, htR j] at hzr'
          linarith
        · have h1 := hlast j s h hs.2 hz
          linarith
    · rintro ⟨τ, hτ, hτeq⟩
      have hτR : τ < R / 2 := by
        rw [hτeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ, hc1 j, mul_one] at hzr
        exact hzr
      have hs : τ / R ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hτ hR.le, by rw [div_le_one hR]; linarith⟩
      refine Or.inl ⟨τ / R, hs, ?_⟩
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      have h1 : twistPath θ (w j) (τ / R) = φ z := by
        rw [twistPath_of_le_half _ _ (by rw [div_le_iff₀ hR]; linarith), hτeq]
        push_cast
        field_simp
      rw [hγ, h1, φ.left_inv hz]

end MarkedSurface
