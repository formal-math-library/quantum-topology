/-
The isotopy between two tangles that differ on parameter windows over a convex region of the
plane and are layered there in the same way, for the proof that Reidemeister moves of tangle
diagrams do not change the isotopy class (Khovanov, A functor-valued invariant of tangles,
Proposition 10, easy direction).
-/
import Canon.Lemmas.Tangle.LayerDepth
import Canon.Lemmas.Tangle.IsolatedCrossings

/-!
# Layered replacement of windows of a tangle

Two tangles `T`, `T''` agree off finitely many parameter windows, on which both lie over a
convex region `V` of the plane met by nothing else of either tangle.  Suppose that over `V` both
are *layered* in the same way: the windows carry ranks `r j`, pairwise at least `1 / 4` apart,
and directions `e j = ±1`, and of two points of the windows over one point of the plane the one
in front is the one on the window of smaller rank, or, on one window, the earlier one in the
direction of the window.  Then the two tangles are fixed-end isotopic
(`TangleB.fixedEndIsotopic_of_layers`).

The proof changes the depth of both tangles, keeping the order over every double point, to one
and the same affine function of the parameter on each window (`TangleB.layerDepth`), with values
within `1 / 16` of the rank; the change is damped over margins round the windows that carry no
double points (`TangleB.IsWindowing.exists_enlarged`, from the isolation of the double points of
a generic projection).  Then the straight-line isotopy between two tangles with the same depths
over a convex region applies (`TangleB.fixedEndIsotopic_of_comp_windows`).
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c k : ℕ}

/-- A smooth bump on the line for the interval `[u, v]` with margin `η`: it has values in
`[0, 1]`, is `1` on `[u - η / 4, v + η / 4]` and vanishes off `[u - η / 2, v + η / 2]`. -/
theorem exists_windowBump (u v : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (u - η / 4) (v + η / 4), χ t = 1) ∧
      ∀ t, t ∉ Icc (u - η / 2) (v + η / 2) → χ t = 0 := by
  have h1 : u - η / 2 < u - η / 4 := by linarith
  have h2 : v + η / 4 < v + η / 2 := by linarith
  refine ⟨fun t => MonotoneInterpolation.switch (u - η / 2) (u - η / 4) t *
    (1 - MonotoneInterpolation.switch (v + η / 4) (v + η / 2) t), ?_, ?_, ?_, ?_⟩
  · exact (MonotoneInterpolation.contDiff_switch _ _).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _))
  · intro t
    have a1 := MonotoneInterpolation.switch_nonneg (u - η / 2) (u - η / 4) t
    have a2 := MonotoneInterpolation.switch_le_one (u - η / 2) (u - η / 4) t
    have b1 := MonotoneInterpolation.switch_nonneg (v + η / 4) (v + η / 2) t
    have b2 := MonotoneInterpolation.switch_le_one (v + η / 4) (v + η / 2) t
    exact ⟨mul_nonneg a1 (by linarith), by nlinarith⟩
  · intro t ht
    simp only
    rw [MonotoneInterpolation.switch_of_ge h1 ht.1, MonotoneInterpolation.switch_of_le h2 ht.2]
    ring
  · intro t ht
    simp only
    rcases lt_or_ge t (u - η / 2) with h | h
    · rw [MonotoneInterpolation.switch_of_le h1 h.le, zero_mul]
    · have : v + η / 2 ≤ t := by
        by_contra h'
        exact ht ⟨h, (not_le.1 h').le⟩
      rw [MonotoneInterpolation.switch_of_ge h2 this, sub_self, mul_zero]

/-- The depth function of a layer: the affine function of the parameter that runs, on the window
`[u, v]`, from `r - 1 / 16` to `r + 1 / 16` when `e = 1`, and back when `e = -1`. -/
noncomputable def layerDepth (r e u v t : ℝ) : ℝ := r + e * ((2 * (t - u) / (v - u) - 1) / 16)

/-- The derivative of the depth function of a layer. -/
theorem hasDerivAt_layerDepth (r e u v t : ℝ) :
    HasDerivAt (layerDepth r e u v) (e * (2 / (v - u) / 16)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * (t - u) / (v - u) - 1) (2 / (v - u)) t := by
    have := ((((hasDerivAt_id t).sub_const u).const_mul 2).div_const (v - u)).sub_const 1
    simpa using this
  exact ((h1.div_const 16).const_mul e).const_add r

/-- The depth function of a layer is smooth. -/
theorem contDiff_layerDepth (r e u v : ℝ) : ContDiff ℝ ∞ (layerDepth r e u v) := by
  unfold layerDepth
  fun_prop

/-- The difference of two values of the depth function of a layer. -/
theorem layerDepth_sub {u v : ℝ} (huv : u < v) (r e t t' : ℝ) :
    layerDepth r e u v t' - layerDepth r e u v t = e * (t' - t) * (1 / (8 * (v - u))) := by
  have : v - u ≠ 0 := (sub_pos.2 huv).ne'
  unfold layerDepth
  field_simp
  ring

/-- The depth function of a layer is strictly monotone in the direction given by its sign. -/
theorem layerDepth_lt_iff {u v e : ℝ} (huv : u < v) (r t t' : ℝ) :
    layerDepth r e u v t < layerDepth r e u v t' ↔ e * t < e * t' := by
  have hc : 0 < 1 / (8 * (v - u)) := by have := sub_pos.2 huv; positivity
  rw [← sub_pos, layerDepth_sub huv, mul_pos_iff_of_pos_right hc, mul_sub, sub_pos]

/-- On its window the depth function of a layer stays within `1 / 16` of the rank of the
layer. -/
theorem abs_layerDepth_sub_le {u v e : ℝ} (huv : u < v) (he : e = 1 ∨ e = -1) (r : ℝ) {t : ℝ}
    (ht : t ∈ Icc u v) : |layerDepth r e u v t - r| ≤ 1 / 16 := by
  have hL : 0 < v - u := sub_pos.2 huv
  have h0 : 0 ≤ (t - u) / (v - u) := div_nonneg (by linarith [ht.1]) hL.le
  have h1 : (t - u) / (v - u) ≤ 1 := (div_le_one hL).2 (by linarith [ht.2])
  have hx : layerDepth r e u v t - r = e * ((2 * ((t - u) / (v - u)) - 1) / 16) := by
    unfold layerDepth
    ring
  rw [hx, abs_le]
  rcases he with rfl | rfl <;> constructor <;> linarith

/-- On the window enlarged by a margin not exceeding its length, the depth function of a layer
of rank at most `1 / 2` in absolute value stays inside `(-1, 1)`. -/
theorem abs_layerDepth_lt_one {u v e r η : ℝ} (huv : u < v) (he : e = 1 ∨ e = -1)
    (hr : |r| ≤ 1 / 2) (hη : η ≤ v - u) {t : ℝ} (ht : t ∈ Icc (u - η) (v + η)) :
    |layerDepth r e u v t| < 1 := by
  have hL : 0 < v - u := sub_pos.2 huv
  have h0 : -1 ≤ (t - u) / (v - u) := by
    rw [le_div_iff₀ hL]
    linarith [ht.1]
  have h1 : (t - u) / (v - u) ≤ 2 := by
    rw [div_le_iff₀ hL]
    linarith [ht.2]
  have hx : layerDepth r e u v t = r + e * ((2 * ((t - u) / (v - u)) - 1) / 16) := by
    unfold layerDepth
    ring
  have hr' := abs_le.1 hr
  rw [hx, abs_lt]
  rcases he with rfl | rfl <;> constructor <;> linarith

/-- The depth functions of layers with ranks at least `1 / 4` apart order two points of the
windows by the ranks of the layers, and two points of one window by their parameters, read in
the direction of the layer. -/
theorem layerDepth_lt_iff_of_layers {r e t₀ t₁ : Fin k → ℝ} (hlt : ∀ j, t₀ j < t₁ j)
    (hsep : ∀ j l, j ≠ l → 1 / 4 ≤ |r j - r l|) (he : ∀ j, e j = 1 ∨ e j = -1) {j l : Fin k}
    {t t' : ℝ} (ht : t ∈ Icc (t₀ j) (t₁ j)) (ht' : t' ∈ Icc (t₀ l) (t₁ l)) :
    layerDepth (r j) (e j) (t₀ j) (t₁ j) t < layerDepth (r l) (e l) (t₀ l) (t₁ l) t' ↔
      (r j < r l ∨ (j = l ∧ e j * t < e j * t')) := by
  by_cases hjl : j = l
  · subst hjl
    simp [layerDepth_lt_iff (hlt j)]
  · have h1 := abs_le.1 (abs_layerDepth_sub_le (hlt j) (he j) (r j) ht)
    have h2 := abs_le.1 (abs_layerDepth_sub_le (hlt l) (he l) (r l) ht')
    have h3 := hsep j l hjl
    constructor
    · intro h
      left
      by_contra hn
      rw [abs_of_nonneg (by linarith)] at h3
      linarith
    · rintro (h | ⟨h, -⟩)
      · rw [abs_of_neg (by linarith)] at h3
        linarith
      · exact absurd h hjl

/-- **A margin round the windows.**  For a tangle in generic position with windows over `V`
there is a margin `η > 0` such that the windows enlarged by `η` on both sides stay inside the
open parameter interval, those of one component are disjoint, `η` does not exceed the length of
any window, and at a parameter of an enlarged window outside the window itself no other point of
the tangle lies over the same point of the plane. -/
theorem IsWindowing.exists_enlarged {T : TangleB a c} {V : Set (ℝ × ℝ)}
    {κ : Fin k → Fin a ⊕ Fin c} {t₀ t₁ : Fin k → ℝ} (hW : IsWindowing T V κ t₀ t₁)
    (hG : T.HasGenericProjection) :
    ∃ η : ℝ, 0 < η ∧ (∀ j, η < t₀ j) ∧ (∀ j, t₁ j + η < 1) ∧ (∀ j, η ≤ t₁ j - t₀ j) ∧
      (∀ j l, j ≠ l → κ j = κ l →
        Disjoint (Icc (t₀ j - η) (t₁ j + η)) (Icc (t₀ l - η) (t₁ l + η))) ∧
      ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η), t ∉ Icc (t₀ j) (t₁ j) → ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1,
        proj (T.comp κ' t') = proj (T.comp (κ j) t) → T.comp κ' t' = T.comp (κ j) t := by
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ η in 𝓝[>] (0 : ℝ), η < x := fun {x} hx => by
    have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 x := Ioo_mem_nhdsGT hx
    exact h.mono fun η h => h.2
  have h0 : ∀ j, ∀ᶠ η in 𝓝[>] (0 : ℝ), η < t₀ j := fun j => small (hW.pos j)
  have h1 : ∀ j, ∀ᶠ η in 𝓝[>] (0 : ℝ), t₁ j + η < 1 := fun j =>
    (small (sub_pos.2 (hW.lt_one j))).mono fun η h => by linarith
  have h4 : ∀ j, ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ t₁ j - t₀ j := fun j =>
    (small (sub_pos.2 (hW.lt j))).mono fun η h => h.le
  have hd : ∀ j l, ∀ᶠ η in 𝓝[>] (0 : ℝ), j ≠ l → κ j = κ l →
      Disjoint (Icc (t₀ j - η) (t₁ j + η)) (Icc (t₀ l - η) (t₁ l + η)) := by
    intro j l
    by_cases hjl : j ≠ l ∧ κ j = κ l
    · have hdis := hW.disjoint j l hjl.1 hjl.2
      have hor : t₁ j < t₀ l ∨ t₁ l < t₀ j := by
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        exact Set.disjoint_left.1 hdis
          (⟨le_max_left _ _, max_le (hW.lt j).le hn.1⟩ :
            max (t₀ j) (t₀ l) ∈ Icc (t₀ j) (t₁ j))
          ⟨le_max_right _ _, max_le hn.2 (hW.lt l).le⟩
      rcases hor with h | h
      · filter_upwards [small (half_pos (sub_pos.2 h))] with η hη _ _
        exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
      · filter_upwards [small (half_pos (sub_pos.2 h))] with η hη _ _
        exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2]
    · exact Eventually.of_forall fun η h h' => absurd ⟨h, h'⟩ hjl
  have hn : ∀ j, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (t₀ j - η) (t₁ j + η),
      t ∉ Icc (t₀ j) (t₁ j) → ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1,
        proj (T.comp κ' t') = proj (T.comp (κ j) t) → T.comp κ' t' = T.comp (κ j) t := by
    intro j
    have e0 := T.eventually_no_crossing hG (κ j)
      (hW.Icc_subset j (left_mem_Icc.2 (hW.lt j).le))
    have e1 := T.eventually_no_crossing hG (κ j)
      (hW.Icc_subset j (right_mem_Icc.2 (hW.lt j).le))
    obtain ⟨ρ₀, hρ₀, H₀⟩ := Metric.mem_nhdsWithin_iff.1 e0
    obtain ⟨ρ₁, hρ₁, H₁⟩ := Metric.mem_nhdsWithin_iff.1 e1
    filter_upwards [small hρ₀, small hρ₁] with η hη₀ hη₁ t ht htn
    rcases lt_or_ge t (t₀ j) with h | h
    · exact H₀ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1],
        h.ne⟩
    · have h' : t₁ j < t := by
        by_contra h''
        exact htn ⟨h, not_lt.1 h''⟩
      exact H₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2],
        h'.ne'⟩
  obtain ⟨η, ⟨⟨⟨⟨hη0, hη1⟩, hη4⟩, hηd⟩, hηn⟩, hη⟩ :=
    ((((((eventually_all.2 h0).and (eventually_all.2 h1)).and (eventually_all.2 h4)).and
      (eventually_all.2 fun j => eventually_all.2 (hd j))).and (eventually_all.2 hn)).and
      self_mem_nhdsWithin).exists
  exact ⟨η, hη, hη0, hη1, hη4, hηd, hηn⟩

/-- **Layered replacement.**  `T''` agrees with `T` off the windows of `T` over a convex set `V`
of the plane and maps the windows into `V`; `T` is in generic position and the velocity of `T''`
on the windows has nonzero projection; in both tangles the points of the windows over double
points are ordered in depth by the ranks `r` of the windows, and on one window by the parameter
read in the direction `e`.  Then the two tangles are fixed-end isotopic: both are first deformed
so that the depth on the window `j` is the same affine function of the parameter, with values
near `r j`, and then the straight-line isotopy applies. -/
theorem fixedEndIsotopic_of_layers {T T'' : TangleB a c} (hw : T''.width = T.width)
    (hh : T''.height = T.height) (hG : T.HasGenericProjection) {V : Set (ℝ × ℝ)}
    (hV : Convex ℝ V) {κ : Fin k → Fin a ⊕ Fin c} {t₀ t₁ : Fin k → ℝ}
    (hW : IsWindowing T V κ t₀ t₁)
    (hon : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), proj (T''.comp (κ j) t) ∈ V)
    (hoff : ∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1, (∀ j, κ₀ = κ j → t ∉ Icc (t₀ j) (t₁ j)) →
      T''.comp κ₀ t = T.comp κ₀ t)
    (hv : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), proj (deriv (T''.comp (κ j)) t) ≠ 0)
    (r e : Fin k → ℝ) (hr : ∀ j, |r j| ≤ 1 / 2) (hsep : ∀ j l, j ≠ l → 1 / 4 ≤ |r j - r l|)
    (he : ∀ j, e j = 1 ∨ e j = -1)
    (hord : ∀ j l, ∀ t ∈ Icc (t₀ j) (t₁ j), ∀ t' ∈ Icc (t₀ l) (t₁ l),
      proj (T.comp (κ j) t) = proj (T.comp (κ l) t') → T.comp (κ j) t ≠ T.comp (κ l) t' →
      ((T.comp (κ j) t).2.1 < (T.comp (κ l) t').2.1 ↔
        (r j < r l ∨ (j = l ∧ e j * t < e j * t'))))
    (hord'' : ∀ j l, ∀ t ∈ Icc (t₀ j) (t₁ j), ∀ t' ∈ Icc (t₀ l) (t₁ l),
      proj (T''.comp (κ j) t) = proj (T''.comp (κ l) t') →
      T''.comp (κ j) t ≠ T''.comp (κ l) t' →
      ((T''.comp (κ j) t).2.1 < (T''.comp (κ l) t').2.1 ↔
        (r j < r l ∨ (j = l ∧ e j * t < e j * t')))) :
    T.FixedEndIsotopic T'' := by
  -- the windows of `T''`
  have hW'' : IsWindowing T'' V κ t₀ t₁ := by
    refine ⟨hW.pos, hW.lt, hW.lt_one, fun κ₀ t ht => ⟨fun h => ?_, ?_⟩, hW.disjoint⟩
    · by_contra hn
      have hn' : ∀ j, κ₀ = κ j → t ∉ Icc (t₀ j) (t₁ j) := fun j hj hj' => hn ⟨j, hj, hj'⟩
      rw [hoff κ₀ t ht hn'] at h
      exact hW.proj_notMem ht hn' h
    · rintro ⟨j, rfl, hj⟩
      exact hon j t hj
  have hvT : ∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1, proj (deriv (T.comp κ₀) t) ≠ 0 := fun κ₀ t ht =>
    hG.1 _ (T.mem_jets_iff_comp.2 ⟨κ₀, t, ht, rfl⟩)
  have hvT'' : ∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1, proj (deriv (T''.comp κ₀) t) ≠ 0 := by
    intro κ₀ t ht
    by_cases hin : ∃ j, κ₀ = κ j ∧ t ∈ Icc (t₀ j) (t₁ j)
    · obtain ⟨j, rfl, hj⟩ := hin
      exact hv j t hj
    · have hin' : ∀ j, κ₀ = κ j → t ∉ Icc (t₀ j) (t₁ j) := fun j hj hj' => hin ⟨j, hj, hj'⟩
      have hU : ∀ᶠ s in 𝓝 t, ∀ j, κ₀ = κ j → s ∉ Icc (t₀ j) (t₁ j) := by
        refine eventually_all.2 fun j => ?_
        by_cases hκ : κ₀ = κ j
        · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (hin' j hκ)] with s hs _ using hs
        · exact Eventually.of_forall fun s h => absurd h hκ
      have hd : deriv (T''.comp κ₀) t = deriv (T.comp κ₀) t :=
        deriv_eq_of_eqOn_Icc_inter ht hU
          ((T''.comp_contDiff κ₀).differentiable (by simp)).differentiableAt
          ((T.comp_contDiff κ₀).differentiable (by simp)).differentiableAt
          (fun s hs => hoff κ₀ s hs.1 hs.2)
      rw [hd]
      exact hvT κ₀ t ht
  obtain ⟨η, hη, hη0, hη1, hη4, hηd, hnc⟩ := hW.exists_enlarged hG
  -- the bumps and the depth functions
  have hχ := fun j => exists_windowBump (t₀ j) (t₁ j) hη
  choose χ hχs hχ01 hχ1 hχ0 using hχ
  have hχ1' : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), χ j t = 1 := fun j t ht =>
    hχ1 j t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hχ0' : ∀ j t, t ∉ Icc (t₀ j - η) (t₁ j + η) → χ j t = 0 := fun j t ht =>
    hχ0 j t fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have hDb : ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η),
      |layerDepth (r j) (e j) (t₀ j) (t₁ j) t| < 1 := fun j t ht =>
    abs_layerDepth_lt_one (hW.lt j) (he j) (hr j) (hη4 j) ht
  have hsub : ∀ j, Icc (t₀ j) (t₁ j) ⊆ Icc (t₀ j - η) (t₁ j + η) := fun j t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the first tangle with normalised depths
  obtain ⟨T₁, hiso₁, hw₁, hh₁, hp₁, hd₁, ho₁⟩ := exists_layerDepth hW hvT hη hη0 hη1 hηd hnc
    hχs hχ01 hχ1' hχ0' (fun j => contDiff_layerDepth (r j) (e j) (t₀ j) (t₁ j)) hDb
    (fun j l t ht t' ht' hp hne => (hord j l t ht t' ht' hp hne).trans
      (layerDepth_lt_iff_of_layers hW.lt hsep he ht ht').symm)
  -- the second tangle has no double points over the margins either
  have hnc'' : ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η), t ∉ Icc (t₀ j) (t₁ j) →
      ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1, proj (T''.comp κ' t') = proj (T''.comp (κ j) t) →
        T''.comp κ' t' = T''.comp (κ j) t := by
    intro j t ht htn κ' t' ht' hp
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hη0 j], by linarith [ht.2, hη1 j]⟩
    have hno : ∀ l, κ j = κ l → t ∉ Icc (t₀ l) (t₁ l) := by
      intro l hκ hl
      by_cases hjl : j = l
      · subst hjl
        exact htn hl
      · exact Set.disjoint_left.1 (hηd j l hjl hκ) ht (hsub l hl)
    have e1 : T''.comp (κ j) t = T.comp (κ j) t := hoff _ t ht01 hno
    have hnV : proj (T.comp (κ j) t) ∉ V := hW.proj_notMem ht01 hno
    have hno' : ∀ l, κ' = κ l → t' ∉ Icc (t₀ l) (t₁ l) := by
      intro l hκ hl
      subst hκ
      apply hnV
      rw [← e1, ← hp]
      exact hon l t' hl
    have e2 : T''.comp κ' t' = T.comp κ' t' := hoff _ t' ht' hno'
    rw [e1, e2] at hp ⊢
    exact hnc j t ht htn κ' t' ht' hp
  obtain ⟨T₂, hiso₂, hw₂, hh₂, hp₂, hd₂, ho₂⟩ := exists_layerDepth hW'' hvT'' hη hη0 hη1 hηd
    hnc'' hχs hχ01 hχ1' hχ0' (fun j => contDiff_layerDepth (r j) (e j) (t₀ j) (t₁ j)) hDb
    (fun j l t ht t' ht' hp hne => (hord'' j l t ht t' ht' hp hne).trans
      (layerDepth_lt_iff_of_layers hW.lt hsep he ht ht').symm)
  -- the straight-line isotopy between the normalised tangles
  have key : T₁.FixedEndIsotopic T₂ := by
    refine fixedEndIsotopic_of_comp_windows
      (W := fun κ₀ => ⋃ j ∈ {j | κ₀ = κ j}, Icc (t₀ j) (t₁ j)) (by rw [hw₁, hw₂, hw])
      (by rw [hh₁, hh₂, hh]) (fun κ₀ => (Set.toFinite _).isClosed_biUnion fun j _ => isClosed_Icc)
      ?_ hV ?_ ?_ ?_
    · intro κ₀ t ht
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 ht
      exact hW.Icc_subset j hj
    · intro κ₀ t ht htW
      have hno : ∀ j, κ₀ = κ j → t ∉ Icc (t₀ j) (t₁ j) := fun j hκ hj =>
        htW (mem_iUnion₂.2 ⟨j, hκ, hj⟩)
      have e0 : T''.comp κ₀ t = T.comp κ₀ t := hoff κ₀ t ht hno
      by_cases hin : ∃ j, κ₀ = κ j ∧ t ∈ Icc (t₀ j - η) (t₁ j + η)
      · obtain ⟨j, rfl, hj⟩ := hin
        apply eq_of_proj_eq_of_depth_eq
        · rw [hp₂ _ t ht, hp₁ _ t ht, e0]
        · rw [hd₂ j t hj, hd₁ j t hj, e0]
      · have hin' : ∀ j, κ₀ = κ j → t ∉ Icc (t₀ j - η) (t₁ j + η) := fun j hj hj' =>
          hin ⟨j, hj, hj'⟩
        rw [ho₂ κ₀ t ht hin', ho₁ κ₀ t ht hin', e0]
    · intro κ₀ t ht
      obtain ⟨j, hκ, hj⟩ := mem_iUnion₂.1 ht
      obtain rfl : κ₀ = κ j := hκ
      have ht01 := Ioo_subset_Icc_self (hW.Icc_subset j hj)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hp₁ _ t ht01]
        exact hW.proj_mem j hj
      · rw [hp₂ _ t ht01]
        exact hon j t hj
      · rw [hd₂ j t (hsub j hj), hd₁ j t (hsub j hj), hχ1' j t hj]
        ring
      · have hev : (fun s => (T₁.comp (κ j) s).2.1) =ᶠ[𝓝 t]
            layerDepth (r j) (e j) (t₀ j) (t₁ j) := by
          have hI : Ioo (t₀ j - η / 4) (t₁ j + η / 4) ∈ 𝓝 t :=
            Ioo_mem_nhds (by linarith [hj.1]) (by linarith [hj.2])
          filter_upwards [hI] with s hs
          rw [hd₁ j s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hχ1 j s ⟨hs.1.le, hs.2.le⟩]
          ring
        have hdiff : DifferentiableAt ℝ (T₁.comp (κ j)) t :=
          ((T₁.comp_contDiff (κ j)).differentiable (by simp)).differentiableAt
        have h2 : HasDerivAt (fun s => (T₁.comp (κ j) s).2) (deriv (T₁.comp (κ j)) t).2 t :=
          hdiff.hasDerivAt.snd
        have h3 : HasDerivAt (fun s => (T₁.comp (κ j) s).2.1) (deriv (T₁.comp (κ j)) t).2.1 t :=
          h2.fst
        have h1 : (deriv (T₁.comp (κ j)) t).2.1 = deriv (fun s => (T₁.comp (κ j) s).2.1) t :=
          h3.deriv.symm
        rw [h1, hev.deriv_eq, (hasDerivAt_layerDepth _ _ _ _ t).deriv]
        have hL : t₁ j - t₀ j ≠ 0 := (sub_pos.2 (hW.lt j)).ne'
        have he0 : e j ≠ 0 := by
          rcases he j with h | h <;> rw [h] <;> norm_num
        exact mul_ne_zero he0 (div_ne_zero (div_ne_zero two_ne_zero hL) (by norm_num))
    · intro κ₀ t ht κ' t' ht' hpV hdep
      obtain ⟨j, hκ, hj⟩ := mem_iUnion₂.1 ht
      obtain rfl : κ₀ = κ j := hκ
      rw [hp₁ _ t' ht'] at hpV
      obtain ⟨l, rfl, hl⟩ := (hW.mem_iff κ' t' ht').1 hpV
      rw [hd₁ j t (hsub j hj), hd₁ l t' (hsub l hl), hχ1' j t hj, hχ1' l t' hl] at hdep
      have hdep' : layerDepth (r j) (e j) (t₀ j) (t₁ j) t =
          layerDepth (r l) (e l) (t₀ l) (t₁ l) t' := by linarith
      have h1 := (layerDepth_lt_iff_of_layers hW.lt hsep he hj hl).not.1
        (by rw [hdep']; exact lt_irrefl _)
      have h2 := (layerDepth_lt_iff_of_layers hW.lt hsep he hl hj).not.1
        (by rw [hdep']; exact lt_irrefl _)
      rw [not_or, not_lt] at h1 h2
      by_cases hjl : j = l
      · subst hjl
        have a1 : e j * t' ≤ e j * t := not_lt.1 fun h => h1.2 ⟨rfl, h⟩
        have a2 : e j * t ≤ e j * t' := not_lt.1 fun h => h2.2 ⟨rfl, h⟩
        refine ⟨rfl, ?_⟩
        rcases he j with h | h <;> rw [h] at a1 a2 <;> linarith
      · exfalso
        have h3 := hsep j l hjl
        rw [le_antisymm h2.1 h1.1, sub_self, abs_zero] at h3
        linarith
  exact hiso₁.trans (key.trans hiso₂.symm)

end TangleB
