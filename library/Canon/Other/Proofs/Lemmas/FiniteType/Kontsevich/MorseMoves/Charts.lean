import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Charts along the curves of a link, stable under C¹-small changes

Around every parameter there is an interval over which all C¹-close families of curves are
embedded and either are windows with one common column of heights or have a non-zero slope of
height. Finitely many of them cover the curves, so a close family is the family of curves of a
link, and a change of the curves can be split into changes supported in one chart each.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

variable {n : ℕ}

/-- Smooth periodic curves that are `ε`-close to given ones in position and in velocity. -/
structure IsCloseTo (γ₀ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (γ i)
  periodic : ∀ i, Periodic (γ i) 1
  dist_lt : ∀ i t, ‖γ i t - γ₀ i t‖ < ε
  deriv_dist_lt : ∀ i t, ‖deriv (γ i) t - deriv (γ₀ i) t‖ < ε

variable {γ₀ γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {ε ε' : ℝ}

/-- Closeness is monotone in the bound. -/
lemma IsCloseTo.mono (h : IsCloseTo γ₀ ε γ) (hε : ε ≤ ε') : IsCloseTo γ₀ ε' γ :=
  ⟨h.smooth, h.periodic, fun i t => (h.dist_lt i t).trans_le hε,
    fun i t => (h.deriv_dist_lt i t).trans_le hε⟩

/-- The curves close to given ones form a convex set. -/
lemma IsCloseTo.segment (h : IsCloseTo γ₀ ε γ) (h' : IsCloseTo γ₀ ε γ') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsCloseTo γ₀ ε fun i t => (1 - u) • γ i t + u • γ' i t := by
  have key : ∀ {x y z : EuclideanSpace ℝ (Fin 3)}, ‖x - z‖ < ε → ‖y - z‖ < ε →
      ‖(1 - u) • x + u • y - z‖ < ε := fun {x y z} hx hy => by
    rw [← dist_eq_norm] at hx hy ⊢
    exact (convex_ball z ε) hx hy (by linarith [hu.2]) hu.1 (by ring)
  refine ⟨fun i => ((h.smooth i).const_smul _).add ((h'.smooth i).const_smul _),
    fun i t => by simp only [h.periodic i t, h'.periodic i t],
    fun i t => key (h.dist_lt i t) (h'.dist_lt i t), fun i t => ?_⟩
  have hd := ((((h.smooth i).differentiable (by simp) t).hasDerivAt.const_smul (1 - u)).fun_add
    (((h'.smooth i).differentiable (by simp) t).hasDerivAt.const_smul u)).deriv
  simp only [Pi.smul_apply] at hd
  rw [hd]
  exact key (h.deriv_dist_lt i t) (h'.deriv_dist_lt i t)

/-- A chart of radius `r` around the parameter `c` of the component `i`: on it all `ε`-close
curves are regular and meet no other point, and either all have windows there with one column of
heights or all have non-zero slope of height there. -/
structure IsChart (γ₀ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : Fin n) (c r : ℝ) :
    Prop where
  pos : 0 < r
  lt_quarter : r < 1 / 4
  regular : ∀ γ, IsCloseTo γ₀ ε γ → ∀ s ∈ Icc (c - r) (c + r), deriv (γ i) s ≠ 0
  embedded : ∀ γ, IsCloseTo γ₀ ε γ → ∀ s ∈ Icc (c - r) (c + r), ∀ j t, γ i s = γ j t →
    i = j ∧ ∃ k : ℤ, t = s + k
  window_or_monotone : (∃ J, ∀ γ, IsCloseTo γ₀ ε γ → IsWindow γ i (c - r) (c + r) J) ∨
    ∀ γ, IsCloseTo γ₀ ε γ → ∀ s ∈ Icc (c - r) (c + r), deriv (height ∘ γ i) s ≠ 0

/-- A chart stays one for a smaller bound. -/
lemma IsChart.mono {i : Fin n} {c r : ℝ} (h : IsChart γ₀ ε i c r) (hε : ε' ≤ ε) :
    IsChart γ₀ ε' i c r :=
  ⟨h.pos, h.lt_quarter, fun γ hγ => h.regular γ (hγ.mono hε),
    fun γ hγ => h.embedded γ (hγ.mono hε),
    h.window_or_monotone.imp (fun ⟨J, hJ⟩ => ⟨J, fun γ hγ => hJ γ (hγ.mono hε)⟩)
      fun h γ hγ => h γ (hγ.mono hε)⟩

/-- A coordinate of a point is bounded by its norm. -/
lemma abs_coord_le (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x k

/-- Each coordinate of the velocity is the derivative of the coordinate. -/
lemma deriv_coord {p : ℝ → EuclideanSpace ℝ (Fin 3)} (hp : ContDiff ℝ ∞ p) (k : Fin 3) (t : ℝ) :
    deriv (fun u => p u k) t = deriv p t k :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
    (hp.differentiable (by simp) t).hasDerivAt).deriv

/-- Around every parameter of the curves of a link there is a chart. -/
theorem exists_isChart (hγ₀ : IsLinkCurves γ₀) (i : Fin n) (c : ℝ) :
    ∃ r ε, 0 < ε ∧ IsChart γ₀ ε i c r := by
  classical
  have hcont : ∀ j, Continuous (γ₀ j) := fun j => (hγ₀.smooth j).continuous
  have hdcont : Continuous (deriv (γ₀ i)) := (hγ₀.smooth i).continuous_deriv (by simp)
  -- a coordinate that moves at `c`, horizontal if possible
  obtain ⟨k, hk, hk2⟩ : ∃ k : Fin 3, deriv (γ₀ i) c k ≠ 0 ∧
      (k = 2 → deriv (γ₀ i) c 0 = 0 ∧ deriv (γ₀ i) c 1 = 0) := by
    by_cases h0 : deriv (γ₀ i) c 0 ≠ 0
    · exact ⟨0, h0, fun h => absurd h (by decide)⟩
    by_cases h1 : deriv (γ₀ i) c 1 ≠ 0
    · exact ⟨1, h1, fun h => absurd h (by decide)⟩
    rw [not_not] at h0 h1
    refine ⟨2, fun h2 => hγ₀.deriv_ne_zero i c ?_, fun _ => ⟨h0, h1⟩⟩
    ext l; fin_cases l <;> simp [h0, h1, h2]
  set v := |deriv (γ₀ i) c k| / 2 with hvdef
  have hv : 0 < v := by positivity
  obtain ⟨r₀', hr₀', hspeed⟩ := Metric.eventually_nhds_iff.1
    (((((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hdcont).abs).continuousAt (x := c))
      |>.eventually (lt_mem_nhds (show v < |deriv (γ₀ i) c k| by linarith)))
  set r₀ := min (r₀' / 2) (1 / 8) with hr₀def
  have hr₀ : 0 < r₀ := lt_min (half_pos hr₀') (by norm_num)
  have hr₀8 : r₀ ≤ 1 / 8 := min_le_right _ _
  have hspeed' : ∀ γ, IsCloseTo γ₀ v γ → ∀ s ∈ Icc (c - r₀) (c + r₀), deriv (γ i) s k ≠ 0 := by
    intro γ hγ s hs h0
    have h1 : v < |deriv (γ₀ i) s k| := hspeed (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (r₀' / 2) (1 / 8)])
    have h2 := (abs_coord_le (deriv (γ i) s - deriv (γ₀ i) s) k).trans_lt (hγ.deriv_dist_lt i s)
    simp [h0] at h2
    linarith
  -- points far from the chart in the parameter are far in space
  have hsep : ∀ j : Fin n, ∃ δ > 0, ∀ s ∈ Icc (c - r₀ / 2) (c + r₀ / 2), ∀ t : ℝ,
      (j ≠ i ∨ ∀ m : ℤ, t + m ∉ Ioo (c - r₀) (c + r₀)) → δ ≤ ‖γ₀ j t - γ₀ i s‖ := by
    intro j
    obtain ⟨T, hT, hmem⟩ : ∃ T : Set ℝ, (T = if j = i then Icc (c + r₀) (c + 1 - r₀)
        else Icc (c - r₀) (c - r₀ + 1)) ∧ ∀ t : ℝ,
        (j ≠ i ∨ ∀ m : ℤ, t + m ∉ Ioo (c - r₀) (c + r₀)) → ∃ m : ℤ, t + m ∈ T := by
      refine ⟨_, rfl, fun t ht => ?_⟩
      by_cases hji : j = i
      · refine ⟨-⌊t - (c + r₀)⌋, ?_⟩
        rw [if_pos hji]
        have h₁ := Int.floor_le (t - (c + r₀))
        have h₂ := Int.lt_floor_add_one (t - (c + r₀))
        have h₃ := (ht.resolve_left (not_not.2 hji)) (-⌊t - (c + r₀)⌋ - 1)
        push_cast at h₃ ⊢
        refine ⟨by linarith, ?_⟩
        by_contra hlt
        exact h₃ ⟨by linarith [not_le.1 hlt], by linarith⟩
      · refine ⟨-⌊t - (c - r₀)⌋, ?_⟩
        rw [if_neg hji]
        have h₁ := Int.floor_le (t - (c - r₀))
        have h₂ := Int.lt_floor_add_one (t - (c - r₀))
        push_cast
        exact ⟨by linarith, by linarith⟩
    have hTc : IsCompact T := by rw [hT]; split <;> exact isCompact_Icc
    obtain ⟨δ, hδ, hle⟩ := (isCompact_Icc.prod hTc).exists_forall_le'
      (s := Icc (c - r₀ / 2) (c + r₀ / 2) ×ˢ T) (f := fun p => ‖γ₀ j p.2 - γ₀ i p.1‖) (a := 0)
      (by fun_prop) fun p hp => by
        refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
        obtain ⟨rfl, m, hm⟩ := hγ₀.eq_imp j i _ _ e
        obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hp
        rw [hT, if_pos rfl] at h₃
        have l₁ : (-1 : ℝ) < m := by linarith [h₃.2]
        have l₂ : (m : ℝ) < 0 := by linarith [h₃.1]
        norm_cast at l₁ l₂
        omega
    refine ⟨δ, hδ, fun s hs t ht => ?_⟩
    obtain ⟨m, hm⟩ := hmem t ht
    have hp := (hγ₀.periodic j).int_mul m t
    rw [mul_one] at hp
    rw [← hp]
    exact hle (s, t + m) ⟨hs, hm⟩
  choose δ hδ hle using hsep
  obtain ⟨η, hη, hηδ⟩ : ∃ η > 0, ∀ j, 5 * η ≤ δ j := by
    refine ⟨(Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ δ) / 5, div_pos ?_ (by norm_num),
      fun j => ?_⟩
    · exact (Finset.lt_inf'_iff _).2 fun j _ => hδ j
    · have := Finset.inf'_le (s := Finset.univ) δ (Finset.mem_univ j)
      linarith
  obtain ⟨r₁, hr₁, hosc⟩ := Metric.eventually_nhds_iff.1
    ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hcont i)).continuousAt
      (x := c)).eventually (Metric.ball_mem_nhds _ (half_pos hη)))
  set r := min (r₀ / 2) (r₁ / 2) with hrdef
  have hrr : r ≤ r₀ / 2 := min_le_left _ _
  refine ⟨r, min v (η / 2), lt_min hv (half_pos hη), ?_⟩
  have hr : Icc (c - r) (c + r) ⊆ Icc (c - r₀ / 2) (c + r₀ / 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have near : ∀ γ, IsCloseTo γ₀ (min v (η / 2)) γ → ∀ s ∈ Icc (c - r) (c + r), ∀ j t,
      ‖γ j t - γ i s‖ ≤ 2 * η → j = i ∧ ∃ m : ℤ, t + m ∈ Icc (c - r₀) (c + r₀) := by
    intro γ hγ s hs j t hd
    by_contra hfar
    have h1 := hle j s (hr hs) t <| by
      by_cases hji : j = i
      · exact .inr fun m hm => hfar ⟨hji, m, Ioo_subset_Icc_self hm⟩
      · exact .inl hji
    have h2 := hγ.dist_lt j t
    have h3 := hγ.dist_lt i s
    have h4 := hηδ j
    have h5 := min_le_right v (η / 2)
    have h6 : ‖γ₀ j t - γ₀ i s‖ ≤
        ‖γ j t - γ₀ j t‖ + ‖γ j t - γ i s‖ + ‖γ i s - γ₀ i s‖ := by
      rw [show γ₀ j t - γ₀ i s = -(γ j t - γ₀ j t) + (γ j t - γ i s) + (γ i s - γ₀ i s) by abel]
      exact (norm_add₃_le).trans_eq (by rw [norm_neg])
    linarith
  have inj : ∀ γ, IsCloseTo γ₀ (min v (η / 2)) γ →
      InjOn (fun s => γ i s k) (Icc (c - r₀) (c + r₀)) := by
    intro γ hγ x hx y hy e
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this hy hx e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨z, hz, h0⟩ := exists_deriv_eq_zero hlt
      ((contDiff_euclidean.1 (hγ.smooth i) k).continuous.continuousOn) e
    rw [deriv_coord (hγ.smooth i)] at h0
    exact hspeed' γ (hγ.mono (min_le_left _ _)) z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ h0
  have same : ∀ γ, IsCloseTo γ₀ (min v (η / 2)) γ → ∀ s ∈ Icc (c - r) (c + r), ∀ j t,
      ‖γ j t - γ i s‖ ≤ 2 * η → γ j t k = γ i s k → j = i ∧ ∃ m : ℤ, t = s + m := by
    intro γ hγ s hs j t hd he
    obtain ⟨rfl, m, hm⟩ := near γ hγ s hs j t hd
    refine ⟨rfl, -m, ?_⟩
    have hp := (hγ.periodic j).int_mul m t
    rw [mul_one] at hp
    have h' : s = t + m := inj γ hγ (Icc_subset_Icc (by linarith) (by linarith) (hr hs)) hm
      (show γ j s k = γ j (t + m) k by rw [hp]; exact he.symm)
    push_cast
    linarith
  refine ⟨lt_min (half_pos hr₀) (half_pos hr₁), by linarith, ?_, ?_, ?_⟩
  · intro γ hγ s hs h0
    exact hspeed' γ (hγ.mono (min_le_left _ _)) s
      (Icc_subset_Icc (by linarith) (by linarith) (hr hs)) (by simp [h0])
  · intro γ hγ s hs j t e
    obtain ⟨h, m, hm⟩ := same γ hγ s hs j t (by rw [e]; simpa using hη.le) (by rw [e])
    exact ⟨h.symm, m, hm⟩
  · rcases eq_or_ne k 2 with rfl | hk'
    · refine .inr fun γ hγ s hs h0 => hspeed' γ (hγ.mono (min_le_left _ _)) s
        (Icc_subset_Icc (by linarith) (by linarith) (hr hs)) ?_
      rw [← deriv_coord (hγ.smooth i)]
      exact h0
    · refine .inl ⟨Ioo (γ₀ i c 2 - η) (γ₀ i c 2 + η), fun γ hγ => ?_⟩
      have hk01 : k = 0 ∨ k = 1 := by
        fin_cases k <;> simp at hk' ⊢
      have hcoord : ∀ x y : EuclideanSpace ℝ (Fin 3), horizontal x = horizontal y →
          x 0 = y 0 ∧ x 1 = y 1 ∧ x k = y k := fun x y e => by
        have h0 := congrArg Complex.re e
        have h1 := congrArg Complex.im e
        simp only [horizontal] at h0 h1
        rcases hk01 with rfl | rfl <;> exact ⟨h0, h1, by assumption⟩
      have hmem : ∀ s ∈ Icc (c - r) (c + r),
          γ i s 2 ∈ Ioo (γ₀ i c 2 - η) (γ₀ i c 2 + η) := by
        intro s hs
        have h1 : |γ₀ i s 2 - γ₀ i c 2| < η / 2 := by
          simpa [Real.dist_eq] using hosc (show dist s c < r₁ by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1, hs.2, min_le_right (r₀ / 2) (r₁ / 2)])
        have h2 : |γ i s 2 - γ₀ i s 2| < η / 2 :=
          (abs_coord_le (γ i s - γ₀ i s) 2).trans_lt ((hγ.dist_lt i s).trans_le (min_le_right _ _))
        rw [mem_Ioo]
        constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, (abs_lt.1 h2).1,
          (abs_lt.1 h2).2]
      refine ⟨by linarith [lt_min (half_pos hr₀) (half_pos hr₁)], by linarith,
        convex_Ioo _ _, hmem, fun s hs h0 => ?_, fun j t s hs he hJ => ?_⟩
      · have hd : deriv (horizontal ∘ γ i) s = horizontalCLM (deriv (γ i) s) := by
          rw [show horizontal ∘ γ i = horizontalCLM ∘ γ i from
            funext fun x => (horizontalCLM_apply _).symm]
          exact (horizontalCLM.hasFDerivAt.comp_hasDerivAt s
            ((hγ.smooth i).differentiable (by simp) s).hasDerivAt).deriv
        rw [hd, horizontalCLM_apply] at h0
        refine hspeed' γ (hγ.mono (min_le_left _ _)) s
          (Icc_subset_Icc (by linarith) (by linarith) (hr hs)) ?_
        exact (hcoord _ 0 (h0.trans (by simp [horizontal]; rfl))).2.2
      · obtain ⟨e0, e1, ek⟩ := hcoord _ _ he
        refine same γ hγ s hs j t ?_ ek
        have hJ' : γ j t 2 ∈ Ioo (γ₀ i c 2 - η) (γ₀ i c 2 + η) := hJ
        have hs' := hmem s hs
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        simp only [PiLp.sub_apply, e0, e1, sub_self, Real.norm_eq_abs, sq_abs]
        nlinarith [hJ'.1, hJ'.2, hs'.1, hs'.2]

/-- Finitely many charts cover the curves of a link, with a common bound and with room to
spare. -/
theorem exists_charts (hγ₀ : IsLinkCurves γ₀) :
    ∃ ε > 0, ∃ (N : ℕ) (i : Fin N → Fin n) (c r : Fin N → ℝ),
      (∀ l, IsChart γ₀ ε (i l) (c l) (r l)) ∧
        ∀ j t, ∃ l, i l = j ∧ ∃ m : ℤ, |t + m - c l| < r l / 2 := by
  classical
  choose r ε hε hch using fun p : Fin n × ℝ => exists_isChart hγ₀ p.1 p.2
  have hcov : ∀ j, ∃ F : Finset ℝ,
      Icc (0 : ℝ) 1 ⊆ ⋃ c ∈ F, Metric.ball c (r (j, c) / 2) := fun j => by
    obtain ⟨F, -, hF⟩ := isCompact_Icc.elim_nhds_subcover
      (fun c : ℝ => Metric.ball c (r (j, c) / 2))
      fun c _ => Metric.ball_mem_nhds c (half_pos (hch (j, c)).pos)
    exact ⟨F, hF⟩
  choose F hF using hcov
  set P : Finset (Fin n × ℝ) := Finset.univ.biUnion fun j => (F j).image (Prod.mk j)
  obtain ⟨ε₀, hε₀, hle⟩ : ∃ ε₀ > 0, ∀ p ∈ P, ε₀ ≤ ε p := by
    rcases P.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨P.inf' h ε, (Finset.lt_inf'_iff h).2 fun p _ => hε p,
        fun p hp => Finset.inf'_le ε hp⟩
  let e := P.equivFin.symm
  refine ⟨ε₀, hε₀, P.card, fun l => (e l).1.1, fun l => (e l).1.2, fun l => r (e l).1,
    fun l => (hch _).mono (hle _ (e l).2), fun j t => ?_⟩
  obtain ⟨c, hc, hball⟩ := mem_iUnion₂.1 (hF j
    (show Int.fract t ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩))
  have hp : (j, c) ∈ P := by simp [P, hc]
  refine ⟨e.symm ⟨_, hp⟩, by simp, -⌊t⌋, ?_⟩
  simpa [Int.fract, Real.dist_eq, sub_eq_add_neg] using hball

/-- Curves close to those of a link, within the bound of a covering by charts, are the curves of
a link. -/
theorem IsCloseTo.isLinkCurves (h : IsCloseTo γ₀ ε γ) {N : ℕ} {i : Fin N → Fin n}
    {c r : Fin N → ℝ} (hch : ∀ l, IsChart γ₀ ε (i l) (c l) (r l))
    (hcov : ∀ j t, ∃ l, i l = j ∧ ∃ m : ℤ, |t + m - c l| < r l / 2) : IsLinkCurves γ := by
  have shift : ∀ j (t : ℝ) (m : ℤ), γ j (t + m) = γ j t := fun j t m => by
    simpa using (h.periodic j).int_mul m t
  have hmem : ∀ (j : Fin n) (t : ℝ), ∃ l, i l = j ∧ ∃ m : ℤ, t + m ∈ Icc (c l - r l) (c l + r l) :=
      fun j t => by
    obtain ⟨l, hl, m, hm⟩ := hcov j t
    have := (hch l).pos
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
    exact ⟨l, hl, m, by linarith, by linarith⟩
  refine ⟨h.smooth, h.periodic, fun j t h0 => ?_, fun j j' s t e => ?_⟩
  · obtain ⟨l, rfl, m, hm⟩ := hmem j t
    refine (hch l).regular γ h _ hm ?_
    rw [← h0, ← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext fun x => shift (i l) x m)
  · obtain ⟨l, rfl, m, hm⟩ := hmem j s
    obtain ⟨h₁, p, hp⟩ := (hch l).embedded γ h _ hm j' t (by rw [shift]; exact e)
    exact ⟨h₁, m + p, by push_cast; linarith⟩

/-- Smooth periodic cut-off functions that switch on one chart after another, with bounded
slopes. -/
theorem exists_cutoff {N : ℕ} (i : Fin N → Fin n) (c r : Fin N → ℝ)
    (hr : ∀ l, r l ∈ Icc 0 (1 / 2 : ℝ))
    (hcov : ∀ j t, ∃ l, i l = j ∧ ∃ m : ℤ, |t + m - c l| < r l) :
    ∃ (S : ℕ → Fin n → ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ p j, ContDiff ℝ ∞ (S p j) ∧ Periodic (S p j) 1) ∧
      (∀ p ≤ N, ∀ j t, S p j t ∈ Icc (0 : ℝ) 1 ∧ |deriv (S p j) t| ≤ M) ∧
      (∀ j t, S 0 j t = 0 ∧ S N j t = 1) ∧
      ∀ (l : Fin N) j t, S (l + 1) j t ≠ S l j t →
        j = i l ∧ ∃ m : ℤ, |t + m - c l| < r l := by
  classical
  set β : Fin N → ℝ → ℝ := fun l t => Real.smoothTransition
    (Real.cos (2 * Real.pi * (t - c l)) - Real.cos (2 * Real.pi * r l)) with hβ
  have βs : ∀ l, ContDiff ℝ ∞ (β l) := fun l =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have βp : ∀ l, Periodic (β l) 1 := fun l t => by
    simp only [hβ, show 2 * Real.pi * (t + 1 - c l) = 2 * Real.pi * (t - c l) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have cosShift : ∀ (l) (t : ℝ) (m : ℤ), Real.cos (2 * Real.pi * (t - c l)) =
      Real.cos (2 * Real.pi * |t + m - c l|) := fun l t m => by
    rw [← Real.cos_add_int_mul_two_pi (2 * Real.pi * (t - c l)) m, ← Real.cos_abs, ← abs_of_pos
      Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
    congr 2; ring
  have βpos : ∀ l (t : ℝ) (m : ℤ), |t + m - c l| < r l → 0 < β l t := fun l t m h => by
    refine Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)
    rw [cosShift l t m]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, (hr l).2])
      (mul_lt_mul_of_pos_left h Real.two_pi_pos)
  have βsupp : ∀ l t, β l t ≠ 0 → ∃ m : ℤ, |t + m - c l| < r l := fun l t h => by
    refine ⟨-round (t - c l), ?_⟩
    by_contra hle
    refine h (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_))
    rw [cosShift l t (-round (t - c l))]
    have h₁ := abs_sub_round (t - c l)
    rw [show t - c l - (round (t - c l) : ℝ) = t + ((-round (t - c l) : ℤ) : ℝ) - c l by
      push_cast; ring] at h₁
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg Real.two_pi_pos.le (hr l).1) (by nlinarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left (not_lt.1 hle) Real.two_pi_pos.le)
  set D : Fin n → ℝ → ℝ := fun j t => ∑ l, if i l = j then β l t else 0 with hD
  have Dpos : ∀ j t, 0 < D j t := fun j t => by
    obtain ⟨l, hl, m, hm⟩ := hcov j t
    exact Finset.sum_pos' (fun l _ => by
        split
        · exact Real.smoothTransition.nonneg _
        · exact le_rfl)
      ⟨l, Finset.mem_univ l, by rw [if_pos hl]; exact βpos l t m hm⟩
  have Ds : ∀ j, ContDiff ℝ ∞ (D j) := fun j => ContDiff.sum fun l _ => by
    by_cases h : i l = j
    · simp only [if_pos h]; exact βs l
    · simp only [if_neg h]; exact contDiff_const
  set S : ℕ → Fin n → ℝ → ℝ := fun p j t =>
    (∑ l : Fin N, if (l : ℕ) < p ∧ i l = j then β l t else 0) / D j t with hS
  have Ss : ∀ p j, ContDiff ℝ ∞ (S p j) := fun p j =>
    (ContDiff.sum fun l _ => by
      by_cases h : (l : ℕ) < p ∧ i l = j
      · simp only [if_pos h]; exact βs l
      · simp only [if_neg h]; exact contDiff_const).div (Ds j) fun t => (Dpos j t).ne'
  have Sp : ∀ p j, Periodic (S p j) 1 := fun p j t => by
    simp only [hS, hD, βp _ t]
  have bound : ∀ p j, ∃ M, ∀ t, |deriv (S p j) t| ≤ M := fun p j => by
    have hc : Continuous (deriv (S p j)) := (Ss p j).continuous_deriv (by simp)
    have hp : Periodic (deriv (S p j)) 1 := fun t => by
      rw [← deriv_comp_add_const, funext (Sp p j)]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hc.continuousOn
    refine ⟨M, fun t => ?_⟩
    obtain ⟨u, hu, e⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [e]
    exact hM u (Ico_subset_Icc_self hu)
  choose M hM using bound
  refine ⟨S, ∑ p ∈ Finset.range (N + 1), ∑ j, |M p j|, by positivity,
    fun p j => ⟨Ss p j, Sp p j⟩, fun p hp j t => ⟨⟨?_, ?_⟩, ?_⟩, fun j t => ⟨?_, ?_⟩,
    fun l j t h => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun l _ => by
      split
      · exact Real.smoothTransition.nonneg _
      · exact le_rfl) (Dpos j t).le
  · refine (div_le_one (Dpos j t)).2 (Finset.sum_le_sum fun l _ => ?_)
    by_cases h₁ : i l = j <;> by_cases h₂ : (l : ℕ) < p <;>
      simp [h₁, h₂, Real.smoothTransition.nonneg, hβ]
  · calc |deriv (S p j) t| ≤ |M p j| := (hM p j t).trans (le_abs_self _)
      _ ≤ ∑ j, |M p j| := Finset.single_le_sum (f := fun j => |M p j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun p => ∑ j, |M p j|)
          (fun p _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  · simp [hS]
  · simp only [hS, Fin.is_lt, true_and]
    exact div_self (Dpos j t).ne'
  · by_contra hout
    refine h (congrArg (· / D j t) (Finset.sum_congr rfl fun l' _ => ?_))
    by_cases hl : l' = l
    · subst hl
      by_cases hj : i l' = j
      · have : β l' t = 0 := by_contra fun hb => hout ⟨hj.symm, βsupp l' t hb⟩
        simp [this]
      · simp [hj]
    · have : (l' : ℕ) ≠ l := fun e => hl (Fin.ext e)
      simp only [show ((l' : ℕ) < (l : ℕ) + 1) = ((l' : ℕ) < (l : ℕ)) from
        propext ⟨fun h => by omega, fun h => by omega⟩]

end Canon.Kontsevich
