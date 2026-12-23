/-
Points of trajectories given by their height.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Projection

/-!
# Points at a height

Off the zeros the height tells the points of a trajectory apart.  So the time at which an extreme
height is reached is continuous in the starting point, and between two times that depend
continuously on a parameter the point at an intermediate height does so too.

## Main results

* `Sutured.BalancedDiagram.eq_of_reaches_height`
* `Sutured.BalancedDiagram.tendsto_extremeTime`
* `Sutured.BalancedDiagram.exists_heightPoint`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- A point reached from a point that is not a zero is not one. -/
theorem field_ne_zero_of_reaches {q y : M} {t : ℝ} (hq : D.field q ≠ 0)
    (h : CurveReaches D.field q t y) : D.field y ≠ 0 := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  intro h0
  rw [← apply_eq_of_field_eq_zero D.isGradientLike.1 ordConnected_uIcc hc right_mem_uIcc
    left_mem_uIcc h0] at h0
  exact hq h0

/-- A point reached later is higher. -/
theorem height_lt_of_reaches_of_lt {q p p' : M} {s s' : ℝ} (hq : D.field q ≠ 0) (hlt : s < s')
    (h : CurveReaches D.field q s p) (h' : CurveReaches D.field q s' p') :
    D.height p < D.height p' :=
  height_lt_of_reaches (show 0 < -s + s' by linarith) (field_ne_zero_of_reaches hq h)
    (h.symm.trans D.isGradientLike.1 h')

/-- A trajectory passes a height once. -/
theorem eq_of_reaches_height {q p p' : M} {s s' : ℝ} (hq : D.field q ≠ 0)
    (h : CurveReaches D.field q s p) (h' : CurveReaches D.field q s' p')
    (hf : D.height p = D.height p') : s = s' ∧ p = p' := by
  obtain rfl : s = s' := by
    rcases lt_trichotomy s s' with hlt | he | hlt
    · exact absurd hf (height_lt_of_reaches_of_lt hq hlt h h').ne
    · exact he
    · exact absurd hf (height_lt_of_reaches_of_lt hq hlt h' h).ne'
  exact ⟨rfl, h.eq D.isGradientLike.1 h'⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The times between two reached ones are reached. -/
theorem exists_reaches_of_mem_uIcc {u : ∀ x : M, TangentSpace (𝓡∂ 3) x} {q y : M} {t s : ℝ}
    (h : CurveReaches u q t y) (hs : s ∈ uIcc 0 t) : ∃ p, CurveReaches u q s p := by
  obtain ⟨c, hc, hc0, -⟩ := h
  exact ⟨c s, c, hc.mono (uIcc_subset_uIcc_left hs), hc0, rfl⟩

/-- The times between two reached ones are reached. -/
theorem exists_reaches_of_mem_Icc {q y y' : M} {σ τ s : ℝ} (h : CurveReaches D.field q σ y)
    (h' : CurveReaches D.field q τ y') (hs : s ∈ Icc σ τ) :
    ∃ p, CurveReaches D.field q s p := by
  obtain ⟨p, hp⟩ := exists_reaches_of_mem_uIcc (h.symm.trans D.isGradientLike.1 h')
    (s := s - σ) (by rw [uIcc_of_le (by linarith [hs.1.trans hs.2])]
                     exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  exact ⟨p, by simpa using h.trans D.isGradientLike.1 hp⟩

/-- An extreme height is reached on one side in time. -/
theorem mul_nonneg_of_extreme {q y : M} {t σ : ℝ} (hq : D.field q ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (h : CurveReaches D.field q t y) (hy : D.height y = σ) : 0 ≤ σ * t := by
  by_contra hlt
  have hb := D.isGradientLike.2.2.2.2.2.2.1.1 q
  rcases hσ with rfl | rfl
  · have := height_lt_of_reaches (show 0 < -t by linarith) (field_ne_zero_of_reaches hq h) h.symm
    linarith [hb.2]
  · have := height_lt_of_reaches (show 0 < t by linarith) hq h
    linarith [hb.1]

/-- **The time to an extreme height is continuous.** -/
theorem tendsto_extremeTime {ι : Type*} {l : Filter ι} {qs ys : ι → M} {ts : ι → ℝ} {q y : M}
    {t σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hq0 : D.field q ≠ 0) (hqs0 : ∀ᶠ i in l, D.field (qs i) ≠ 0)
    (hs : ∀ᶠ i in l, CurveReaches D.field (qs i) (ts i) (ys i) ∧ D.height (ys i) = σ)
    (hq : Tendsto qs l (𝓝 q)) (h : CurveReaches D.field q t y) (hy : D.height y = σ) :
    Tendsto ts l (𝓝 t) ∧ Tendsto ys l (𝓝 y) := by
  classical
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have key : ∀ g : Ultrafilter ι, (g : Filter ι) ≤ l →
      Tendsto ts g (𝓝 t) ∧ Tendsto ys g (𝓝 y) := fun g hg => by
    set T := σ * t + 1 with hT
    set vs : ι → ℝ := fun i => σ * min (σ * ts i) T with hvs
    have hex : ∀ᶠ i in (g : Filter ι), 0 ≤ σ * vs i ∧ σ * vs i ≤ T ∧
        ∃ z, CurveReaches D.field (qs i) (vs i) z := by
      filter_upwards [hg hqs0, hg hs] with i hi ⟨hr, hri⟩
      have h1 := mul_nonneg_of_extreme hi hσ hr hri
      have h2 := mul_nonneg_of_extreme hq0 hσ h hy
      rw [hvs]
      simp only [← mul_assoc, hσ2, one_mul]
      refine ⟨le_min h1 (by linarith), min_le_right _ _,
        exists_reaches_of_mem_uIcc hr ?_⟩
      have h3 : min (σ * ts i) T ≤ σ * ts i := min_le_left _ _
      have h4 : 0 ≤ min (σ * ts i) T := le_min h1 (by linarith)
      rcases hσ with rfl | rfl
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    let zs : ι → M := fun i =>
      if hi : ∃ z, CurveReaches D.field (qs i) (vs i) z then hi.choose else qs i
    have hzs : ∀ᶠ i in (g : Filter ι), CurveReaches D.field (qs i) (vs i) (zs i) :=
      hex.mono fun i hi => by simp only [zs, dif_pos hi.2.2]; exact hi.2.2.choose_spec
    obtain ⟨τ, hτ, hτl⟩ := (isCompact_Icc (a := -|T|) (b := |T|)).ultrafilter_le_nhds
      (g.map vs) (le_principal_iff.2 (hex.mono fun i hi => abs_le.1 (by
        have h1 : |σ * vs i| = |vs i| := by rcases hσ with rfl | rfl <;> simp
        rw [← h1, abs_of_nonneg hi.1]
        exact hi.2.1.trans (le_abs_self _))))
    obtain ⟨z, hz, hzl⟩ := exists_curveReaches_of_tendsto D.isGradientLike.1 hzs
      (hq.mono_left hg) hτl
    rcases g.em (fun i => σ * ts i ≤ T) with hle | hgt
    · have hzy : ∀ᶠ i in (g : Filter ι), vs i = ts i ∧ zs i = ys i := by
        filter_upwards [hle, hzs, hg hs] with i hi hzi ⟨hr, _⟩
        have hv : vs i = ts i := by rw [hvs]; simp only [min_eq_left hi, ← mul_assoc, hσ2, one_mul]
        exact ⟨hv, (hv ▸ hzi).eq D.isGradientLike.1 hr⟩
      have hzσ : D.height z = σ := tendsto_nhds_unique
        ((D.isGradientLike.2.1.continuous.tendsto z).comp hzl)
        (tendsto_const_nhds.congr' (by
          filter_upwards [hzy, hg hs] with i hi hsi
          rw [comp_apply, hi.2, hsi.2]))
      obtain ⟨rfl, rfl⟩ := eq_of_reaches_height hq0 hz h (hzσ.trans hy.symm)
      exact ⟨Tendsto.congr' (hzy.mono fun i hi => hi.1) hτl,
        hzl.congr' (hzy.mono fun i hi => hi.2)⟩
    · -- the curve would go on beyond the extreme height
      exfalso
      have hτT : τ = σ * T := tendsto_nhds_unique hτl (tendsto_const_nhds.congr' (by
        filter_upwards [hgt] with i hi
        rw [hvs]
        simp only [min_eq_right (not_le.1 hi).le]))
      have hzb := D.isGradientLike.2.2.2.2.2.2.1.1 z
      rcases hσ with rfl | rfl
      · linarith [height_lt_of_reaches_of_lt hq0 (show t < τ by linarith) h hz, hzb.2]
      · linarith [height_lt_of_reaches_of_lt hq0 (show τ < t by linarith) hz h, hzb.1]
  exact ⟨(tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).1,
    (tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).2⟩

/-- **The point at a height.**  Between two times that depend continuously on a parameter the
point at each intermediate height, measured affinely, and its time depend continuously on the
parameter and the height. -/
theorem exists_heightPoint {X : Type*} [TopologicalSpace X] {q y₀ y₁ : X → M} {σ τ : X → ℝ}
    (hq : Continuous q) (hσ : Continuous σ) (hτ : Continuous τ) (hle : ∀ a, σ a ≤ τ a)
    (hne : ∀ a, D.field (q a) ≠ 0) (h₀ : ∀ a, CurveReaches D.field (q a) (σ a) (y₀ a))
    (h₁ : ∀ a, CurveReaches D.field (q a) (τ a) (y₁ a)) :
    Continuous y₀ ∧ Continuous y₁ ∧ ∃ (s : X × ℝ → ℝ) (P : X × ℝ → M),
      ContinuousOn s (univ ×ˢ Icc 0 1) ∧ ContinuousOn P (univ ×ˢ Icc 0 1) ∧
      ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, s (a, u) ∈ Icc (σ a) (τ a) ∧
        CurveReaches D.field (q a) (s (a, u)) (P (a, u)) ∧
        D.height (P (a, u)) = (1 - u) * D.height (y₀ a) + u * D.height (y₁ a) := by
  classical
  have hw := D.isGradientLike.1
  have hf := D.isGradientLike.2.1.continuous
  have hend : ∀ {t : X → ℝ} {y : X → M}, Continuous t →
      (∀ a, CurveReaches D.field (q a) (t a) (y a)) → Continuous y := fun {t y} ht hy => by
    refine continuous_iff_continuousAt.2 fun a => ?_
    obtain ⟨z, hz, hlim⟩ := exists_curveReaches_of_tendsto hw (.of_forall hy)
      (hq.tendsto a) (ht.tendsto a)
    rwa [hz.eq hw (hy a)] at hlim
  have hy₀ := hend hσ h₀
  have hy₁ := hend hτ h₁
  refine ⟨hy₀, hy₁, ?_⟩
  have hex : ∀ b : X × ℝ, ∃ (s : ℝ) (p : M), b.2 ∈ Icc (0 : ℝ) 1 → s ∈ Icc (σ b.1) (τ b.1) ∧
      CurveReaches D.field (q b.1) s p ∧
      D.height p = (1 - b.2) * D.height (y₀ b.1) + b.2 * D.height (y₁ b.1) := by
    rintro ⟨a, u⟩
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    swap
    · exact ⟨0, q a, fun h => absurd h hu⟩
    obtain ⟨c, hc, hc0, hc1⟩ := (h₀ a).symm.trans hw (h₁ a)
    have hd : 0 ≤ -σ a + τ a := by linarith [hle a]
    rw [uIcc_of_le hd] at hc
    have hmono := D.isGradientLike.monotoneOn_height D.tori_eq_empty ordConnected_Icc hc
      (left_mem_Icc.2 hd) (right_mem_Icc.2 hd) hd
    simp only [comp_apply, hc0, hc1] at hmono
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hd (hf.comp_continuousOn hc.continuousOn)
      (show (1 - u) * D.height (y₀ a) + u * D.height (y₁ a) ∈ Icc _ _ from
        ⟨by simp only [comp_apply, hc0]; nlinarith [hu.1],
          by simp only [comp_apply, hc1]; nlinarith [hu.2]⟩)
    refine ⟨σ a + r, c r, fun _ => ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_, hfr⟩⟩
    exact (h₀ a).trans hw ⟨c, hc.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2),
      hc0, rfl⟩
  choose s P hsP using hex
  have hcont : ∀ b ∈ (univ : Set X) ×ˢ Icc (0 : ℝ) 1,
      Tendsto s (𝓝[univ ×ˢ Icc 0 1] b) (𝓝 (s b)) ∧
        Tendsto P (𝓝[univ ×ˢ Icc 0 1] b) (𝓝 (P b)) := by
    rintro ⟨a, u⟩ ⟨-, hu⟩
    set l := 𝓝[(univ : Set X) ×ˢ Icc (0 : ℝ) 1] (a, u)
    have hl1 : Tendsto Prod.fst l (𝓝 a) :=
      (continuous_fst.tendsto' (a, u) a rfl).mono_left nhdsWithin_le_nhds
    have hl2 : Tendsto Prod.snd l (𝓝 u) :=
      (continuous_snd.tendsto' (a, u) u rfl).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ b in l, s b ∈ Icc (σ b.1) (τ b.1) ∧
        CurveReaches D.field (q b.1) (s b) (P b) ∧
        D.height (P b) = (1 - b.2) * D.height (y₀ b.1) + b.2 * D.height (y₁ b.1) :=
      eventually_nhdsWithin_of_forall fun b hb => hsP b hb.2
    have key : ∀ g : Ultrafilter (X × ℝ), (g : Filter (X × ℝ)) ≤ l →
        Tendsto s g (𝓝 (s (a, u))) ∧ Tendsto P g (𝓝 (P (a, u))) := fun g hg => by
      have hσl := ((hσ.tendsto a).comp hl1).mono_left hg
      have hτl := ((hτ.tendsto a).comp hl1).mono_left hg
      obtain ⟨r, -, hrl⟩ := (isCompact_Icc (a := σ a - 1) (b := τ a + 1)).ultrafilter_le_nhds
        (g.map s) (le_principal_iff.2 (show ∀ᶠ b in (g : Filter (X × ℝ)),
            s b ∈ Icc (σ a - 1) (τ a + 1) by
          filter_upwards [hg hev, hσl.eventually (eventually_gt_nhds (sub_one_lt (σ a))),
            hτl.eventually (eventually_lt_nhds (lt_add_one (τ a)))] with b hb h1 h2
          simp only [comp_apply] at h1 h2
          exact ⟨h1.le.trans hb.1.1, hb.1.2.trans h2.le⟩))
      obtain ⟨z, hz, hzl⟩ := exists_curveReaches_of_tendsto hw
        ((hev.filter_mono hg).mono fun b hb => hb.2.1) (((hq.tendsto a).comp hl1).mono_left hg) hrl
      have hfz : D.height z = (1 - u) * D.height (y₀ a) + u * D.height (y₁ a) :=
        tendsto_nhds_unique ((hf.tendsto z).comp hzl)
          ((((tendsto_const_nhds.sub hl2).mul (((hf.comp hy₀).tendsto a).comp hl1)).add
            (hl2.mul (((hf.comp hy₁).tendsto a).comp hl1))).mono_left hg |>.congr'
              ((hev.filter_mono hg).mono fun b hb => hb.2.2.symm))
      obtain ⟨rfl, rfl⟩ := eq_of_reaches_height (hne a) hz (hsP (a, u) hu).2.1
        (hfz.trans (hsP (a, u) hu).2.2.symm)
      exact ⟨hrl, hzl⟩
    exact ⟨(tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).1,
      (tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).2⟩
  exact ⟨s, P, fun b hb => (hcont b hb).1, fun b hb => (hcont b hb).2,
    fun a u hu => hsP (a, u) hu⟩

end Sutured.BalancedDiagram
