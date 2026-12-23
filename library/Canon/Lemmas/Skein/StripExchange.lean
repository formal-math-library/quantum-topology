/-
The moves between links of strands across a strip none of which crosses itself.
-/
import Canon.Lemmas.Skein.MoveModels
import Canon.Lemmas.Skein.StripLift
import Canon.Skein.MulticurveLinkMoves

/-!
# Moves of strands which do not cross themselves

The strands are graphs over the strip.

* `Skein.StripModel.not_isModifiedReidemeisterOne_graphs`: no first move removes kinks from them.
* `Skein.StripModel.not_isMarkedReidemeisterTwo_strip`: no marked move is made on the strip.
* `Skein.StripModel.two_crossings_of_second_move`: the second move gives two crossings of the
  same two strands, the same one on top.
* `Skein.StripModel.exists_order_of_third_move`: the strands of the third move, in the order of
  their heights, and the sense in which they turn.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.StripModel

open HomotopicMulticurves MulticurveLink CrossingModel MoveModels

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

variable {n : ℕ} {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {P : StripPaths n}

open Classical in
/-- The first move removes no kinks from strands which are graphs. -/
theorem not_isModifiedReidemeisterOne_graphs (hre : ∀ k u, (P.path k u).re = u)
    (hD : ∀ e : PartialEquiv ℂ ℂ, IsDiscChart o univ e → ∀ z ∈ e.target,
      0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im)
    {Y : MulticurveLink 𝓘(ℝ, ℂ) stripMarked} : ¬IsModifiedReidemeisterOne o P.link Y := by
  rintro ⟨e, γ, h, he, -, -, hk, hX, -⟩
  obtain ⟨hsm, -, hfar, hin, a, a', b, b', h1, h2, h3, hza, -, honly, hturn, -⟩ := hk
  have hmap : MapsTo γ (Icc (-2) 2) e.target := fun t ht =>
    he.2.2.1 ⟨mem_closedBall_zero_iff.2 (hin t (abs_le.2 ht)), mem_univ _⟩
  have hinj : ∀ t ∈ Icc (-2 : ℝ) 2, ∀ t' ∈ Icc (-2 : ℝ) 2, γ t = γ t' →
      (starRingEnd ℂ (deriv γ t) * deriv γ t').im = 0 → t = t' := by
    intro t _ t' _ hg h0
    by_contra hne
    have hq : (starRingEnd ℂ (deriv γ t') * deriv γ t).im = 0 := by
      rw [show ∀ a b : ℂ, (starRingEnd ℂ a * b).im = -(starRingEnd ℂ b * a).im from
        fun a b => by simp; ring, h0, neg_zero]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases honly t t' hlt hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h0] at hturn
    · rcases honly t' t hlt hg.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq] at hturn
  have hin2 : ∀ {t u}, t ≠ u → γ t = γ u → t ∈ Icc (-2 : ℝ) 2 := by
    intro t u htu heq
    by_contra ht
    replace ht : 2 < |t| := not_le.1 fun h => ht (abs_le.1 h)
    rcases le_or_gt |u| 2 with hu | hu
    · have := hin u hu
      rw [← heq, hfar t ht.le, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    · rw [hfar t ht.le, hfar u hu.le] at heq
      exact htu (Complex.ofReal_inj.1 heq)
  obtain ⟨k, u, -, hu, hmono, -⟩ := StripPaths.exists_monotone_lift he (hD e he) hX 0 hsm
    (by norm_num : (0 : ℝ) ≤ 2) hmap hinj
  have ha := hin2 h1.ne hza
  have ha' := hin2 h1.ne' hza.symm
  refine h1.ne ((hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn) ha ha' ?_)
  rw [← hre k (u a), ← hre k (u a'), (hu a ha).2.1, (hu a' ha').2.1, hza]

open Classical in
/-- On the strip no marked move is made: the marked points are not isolated. -/
theorem not_isMarkedReidemeisterTwo_strip {X Y : MulticurveLink 𝓘(ℝ, ℂ) stripMarked} :
    ¬IsMarkedReidemeisterTwo o X Y := by
  rintro ⟨e, k, d, h, he, hM, -⟩
  obtain ⟨hz, hp⟩ : e.symm 0 ∈ e.source ∩ stripMarked := hM ▸ rfl
  have hcont : Continuous fun s : ℝ => e.symm 0 + (s : ℂ) * Complex.I := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((he.1.preimage hcont).mem_nhds (show (0 : ℝ) ∈ _ by simpa using hz))
  have hs := (Set.ext_iff.1 hM (e.symm 0 + ((ε / 2 : ℝ) : ℂ) * Complex.I)).1
    ⟨hball (by simp [abs_of_pos hε]; linarith), by simpa [stripMarked] using hp⟩
  have := congrArg Complex.im hs
  simp at this
  linarith

open Classical in
/-- The second move gives two crossings of the same two strands, the same one on top. -/
theorem two_crossings_of_second_move (hre : ∀ k u, (P.path k u).re = u)
    (hD : ∀ e : PartialEquiv ℂ ℂ, IsDiscChart o univ e → ∀ z ∈ e.target,
      0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im)
    {Y : MulticurveLink 𝓘(ℝ, ℂ) stripMarked} (hm : IsReidemeisterTwo o P.link Y) :
    ∃ k l t t', k ≠ l ∧ t ≠ t' ∧ P.path k t = P.path l t ∧ P.path k t' = P.path l t' ∧
      P.height l t < P.height k t ∧ P.height l t' < P.height k t' := by
  obtain ⟨e, he, -, -, hX, -⟩ := hm
  have hb01 : ∀ t : ℝ, 0 ≤ moveBump t ∧ moveBump t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmap : ∀ i, MapsTo (twoCrossed i) (Icc (-(3 / 2)) (3 / 2)) e.target := by
    intro i t ht
    refine he.2.2.1 ⟨?_, mem_univ _⟩
    rw [mem_closedBall_zero_iff]
    have h := Complex.sq_norm (twoCrossed i t)
    rw [Complex.normSq_apply] at h
    have hy : -1 ≤ (twoCrossed i t).im ∧ (twoCrossed i t).im ≤ 1 := by
      simp only [twoCrossed]
      split_ifs <;> constructor <;> linarith [hb01 t]
    have hx : (twoCrossed i t).re = t := rfl
    nlinarith [norm_nonneg (twoCrossed i t), ht.1, ht.2]
  have hsm : ∀ i, ContDiff ℝ ∞ (twoCrossed i) := fun i => by
    have hb : ContDiff ℝ ∞ moveBump :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      exact contDiff_mk contDiff_id (by simp; fun_prop)
  have hex : ∀ i, _ := fun i => StripPaths.exists_monotone_lift he (hD e he) hX i (hsm i)
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (hmap i)
    fun t _ t' _ h _ => by simpa [twoCrossed] using congrArg Complex.re h
  choose k u _ hu hmono _ using hex
  obtain ⟨q, hq, hq0, hq1⟩ : ∃ q : ℝ, moveBump q = 1 / 2 ∧ 0 < q ∧ q ≤ 3 / 2 := by
    have h : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    exact ⟨_, by rw [moveBump, h]; norm_num; exact smoothTransition_half,
      Real.sqrt_pos.2 (by norm_num), by nlinarith [Real.sqrt_nonneg (3 / 2)]⟩
  have hcross : ∀ s : ℝ, s = q ∨ s = -q → s ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧ u 0 s = u 1 s ∧
      P.path (k 0) (u 0 s) = P.path (k 1) (u 0 s) ∧
        P.height (k 1) (u 0 s) < P.height (k 0) (u 0 s) := by
    intro s hs
    have hb : moveBump s = 1 / 2 := by
      rcases hs with rfl | rfl
      · exact hq
      · simpa [moveBump] using hq
    have hm : s ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := by
      rcases hs with rfl | rfl <;> constructor <;> linarith
    have hg : twoCrossed 0 s = twoCrossed 1 s := by simp [twoCrossed, hb]
    have hp : P.path (k 0) (u 0 s) = P.path (k 1) (u 1 s) := by
      rw [(hu 0 s hm).2.1, (hu 1 s hm).2.1, hg]
    have heq : u 0 s = u 1 s := by
      rw [← hre (k 0) (u 0 s), ← hre (k 1) (u 1 s), hp]
    refine ⟨hm, heq, heq ▸ hp, lt_of_not_ge fun hle => ?_⟩
    have h10 := (StripPaths.height_le_iff hX hg.symm (hmap 1 hm) (hu 1 s hm)
      (by rw [← hg]; exact hu 0 s hm)).2 (by rwa [← heq])
    norm_num at h10
  obtain ⟨hm, -, hc, hlt⟩ := hcross q (Or.inl rfl)
  obtain ⟨hm', -, hc', hlt'⟩ := hcross (-q) (Or.inr rfl)
  refine ⟨k 0, k 1, _, _, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, fun h => ?_,
    hc, hc', hlt, hlt'⟩
  have := ((hmono 0).elim StrictMonoOn.injOn StrictAntiOn.injOn) hm hm' h
  linarith

/-- The slopes of the strands of the third move at their crossings. -/
def crossSlope : Fin 3 → ℤ := ![1, -1, 0]

/-- The sense in which three strands turn, taken in the given order. -/
def turnSense (a : Fin 3 → Fin 3) : ℤ :=
  (crossSlope (a 1) - crossSlope (a 0)) * (crossSlope (a 2) - crossSlope (a 1)) *
    (crossSlope (a 0) - crossSlope (a 2))

open Classical in
/-- A link of the three strands in a picture of the third move: the strands of the picture lie on
three different ones, are ordered as they are, and turn in the same sense. -/
theorem exists_order_of_third_move {P : StripPaths 3} {e : PartialEquiv ℂ ℂ} {up : Bool}
    {h : Fin 3 → ℝ} (he : IsDiscChart o univ e)
    (hD : ∀ z ∈ e.target,
      0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im)
    (hh : Function.Injective h)
    (hX : P.link.HasPicture e (fun _ => univ) (threeStrands up) (fun i _ => h i))
    (hre : ∀ k u, (P.path k u).re = u) {f : Fin 3 → ℝ} (hf : ∀ k u, P.height k u = f k)
    (hslope : ∀ k l u, k ≠ l → P.path k u = P.path l u →
      deriv (P.path k) u = ⟨1, crossSlope k⟩) :
    ∃ a : Fin 3 → Fin 3, Function.Injective a ∧ (∀ i j, h j ≤ h i ↔ f (a j) ≤ f (a i)) ∧
      0 < turnSense a * turnSense id := by
  have hb01 : ∀ t : ℝ, 0 ≤ moveBump t ∧ moveBump t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmap : ∀ i, MapsTo (threeStrands up i) (Icc (-(4 / 5)) (4 / 5)) e.target := by
    intro i t ht
    refine he.2.2.1 ⟨mem_closedBall_zero_iff.2
      ((Complex.norm_le_abs_re_add_abs_im _).trans ?_), mem_univ _⟩
    have h1 : |(threeStrands up i t).re| ≤ 4 / 5 := by
      simp only [threeStrands, apply_ite Complex.re]
      split_ifs <;> exact abs_le.2 ⟨ht.1, ht.2⟩
    have h2 : |(threeStrands up i t).im| ≤ 4 / 5 := by
      simp only [threeStrands, apply_ite Complex.im]
      split_ifs
      · exact abs_le.2 ⟨ht.1, ht.2⟩
      · rw [abs_neg]; exact abs_le.2 ⟨ht.1, ht.2⟩
      all_goals exact abs_le.2 ⟨by linarith [hb01 t], by linarith [hb01 t]⟩
    linarith
  have hflat : ∀ t : ℝ, |t| < 1 → moveBump =ᶠ[nhds t] fun _ => 1 := fun t ht => by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with v hv
    exact Real.smoothTransition.one_of_one_le
      (by nlinarith [abs_lt.1 (show |v| < 1 from hv)])
  have hsm : ∀ i, ContDiff ℝ ∞ (threeStrands up i) := fun i => by
    have hb : ContDiff ℝ ∞ moveBump :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
    unfold threeStrands
    split_ifs
    exacts [contDiff_mk contDiff_id contDiff_id, contDiff_mk contDiff_id contDiff_id.neg,
      contDiff_mk contDiff_id (contDiff_const.mul hb),
      contDiff_mk contDiff_id (contDiff_const.mul hb)]
  have hd : ∀ i t, |t| < 1 → deriv (threeStrands up i) t = ⟨1, crossSlope i⟩ := by
    intro i t ht
    have e1 : threeStrands up i =ᶠ[nhds t] fun v : ℝ => (v : ℂ) +
        (((crossSlope i : ℝ) * v +
          if i = 2 then (if up then 1 / 2 else -1 / 2) else 0 : ℝ) : ℂ) * Complex.I := by
      filter_upwards [hflat t ht] with v hv
      fin_cases i <;> simp [threeStrands, crossSlope, hv, Complex.ext_iff]
    have e2 : HasDerivAt (fun v : ℝ => (v : ℂ) +
        (((crossSlope i : ℝ) * v +
          if i = 2 then (if up then 1 / 2 else -1 / 2) else 0 : ℝ) : ℂ) * Complex.I)
        (1 + (((crossSlope i : ℝ) * 1 : ℝ) : ℂ) * Complex.I) t :=
      (hasDerivAt_id' t).ofReal_comp.add
        ((((hasDerivAt_id' t).const_mul _).add_const _).ofReal_comp.mul_const Complex.I)
    rw [e1.deriv_eq, e2.deriv]
    simp [Complex.ext_iff]
  have hex : ∀ i, _ := fun i => StripPaths.exists_monotone_lift he hD hX i (hsm i)
    (by norm_num : (0 : ℝ) ≤ 4 / 5) (hmap i) fun t _ t' _ h _ => by
      have := congrArg Complex.re h
      simp only [threeStrands, apply_ite Complex.re] at this
      split_ifs at this <;> exact this
  choose k u _ hu _ hsign using hex
  have hinjs : ∀ i j, crossSlope i = crossSlope j → i = j := by decide
  -- the sign of the velocity along each strand
  set c : Fin 3 → ℝ → ℝ := fun i t => (starRingEnd ℂ (deriv (P.path (k i)) (u i t)) *
    StripPaths.carried e (threeStrands up i t) (deriv (threeStrands up i) t)).re
  have hcross : ∀ i j t, t ∈ Icc (-(4 / 5) : ℝ) (4 / 5) → i ≠ j →
      threeStrands up i t = threeStrands up j t →
      k i ≠ k j ∧ (h j ≤ h i ↔ f (k j) ≤ f (k i)) ∧
        (h i ≤ h j ↔ f (k i) ≤ f (k j)) ∧
        0 < ((crossSlope j : ℝ) - crossSlope i) *
          (c i t * c j t * ((crossSlope (k j) : ℝ) - crossSlope (k i))) := by
    intro i j t ht hij hg
    have hl := hu i t ht
    have hl' := hu j t ht
    rw [← hg] at hl'
    have hp : P.path (k i) (u i t) = P.path (k j) (u j t) := hl.2.1.trans hl'.2.1.symm
    have heq : u i t = u j t := by rw [← hre (k i) (u i t), ← hre (k j) (u j t), hp]
    have ho := StripPaths.height_le_iff hX (i := i) (j := j) hg (hmap i ht) hl hl'
    have ho' := StripPaths.height_le_iff hX (i := j) (j := i) hg.symm (hmap j ht) (hu j t ht)
      (by rw [← hg]; exact hl)
    simp only [hf] at ho ho'
    have hk : k i ≠ k j := fun e => by
      rw [e] at ho ho'
      exact hij (hh (le_antisymm (ho'.2 le_rfl) (ho.2 le_rfl)))
    refine ⟨hk, ho, ho', ?_⟩
    have ht1 : |t| < 1 := (abs_le.2 ⟨ht.1, ht.2⟩).trans_lt (by norm_num)
    have hdi := hd i t ht1
    have hdj := hd j t ht1
    have hpi := hslope (k i) (k j) (u i t) hk (hp.trans (by rw [heq]))
    have hpj := hslope (k j) (k i) (u j t) (Ne.symm hk) (by rw [← hp, heq])
    obtain ⟨r, hr⟩ := StripPaths.exists_smul_of_im_eq_zero (P.immersed _ _) hl.2.2
    obtain ⟨r', hr'⟩ := StripPaths.exists_smul_of_im_eq_zero (P.immersed _ _) hl'.2.2
    have hcj : c j t = (starRingEnd ℂ (deriv (P.path (k j)) (u j t)) *
        StripPaths.carried e (threeStrands up i t) (deriv (threeStrands up j) t)).re := by
      show _ = _
      rw [hg]
    have hdet := StripPaths.im_conj_carried (e := e) (threeStrands up i t)
      (deriv (threeStrands up i) t) (deriv (threeStrands up j) t)
    have hD' := hD _ (hmap i ht)
    rw [hcj]
    simp only [c]
    rw [hr, hr'] at hdet ⊢
    rw [hdi, hdj, hpi, hpj] at hdet
    rw [hpi, hpj]
    simp at hdet ⊢
    have hne : (crossSlope j : ℝ) - crossSlope i ≠ 0 := by
      intro h0
      exact hij (hinjs j i (by exact_mod_cast sub_eq_zero.1 h0)).symm
    have key : ((crossSlope j : ℝ) - crossSlope i) * ((r * (1 + crossSlope (k i) ^ 2)) *
        (r' * (1 + crossSlope (k j) ^ 2)) * ((crossSlope (k j) : ℝ) - crossSlope (k i))) =
        ((crossSlope j : ℝ) - crossSlope i) ^ 2 *
          (StripPaths.carried e (threeStrands up i t) 1 |> fun A =>
            A.re * (StripPaths.carried e (threeStrands up i t) Complex.I).im -
              A.im * (StripPaths.carried e (threeStrands up i t) Complex.I).re) *
          ((1 + crossSlope (k i) ^ 2) * (1 + crossSlope (k j) ^ 2)) := by
      linear_combination ((crossSlope j : ℝ) - crossSlope i) *
        (1 + (crossSlope (k i) : ℝ) ^ 2) * (1 + (crossSlope (k j) : ℝ) ^ 2) * hdet
    have hpos : 0 < ((crossSlope j : ℝ) - crossSlope i) ^ 2 *
        (StripPaths.carried e (threeStrands up i t) 1 |> fun A =>
          A.re * (StripPaths.carried e (threeStrands up i t) Complex.I).im -
            A.im * (StripPaths.carried e (threeStrands up i t) Complex.I).re) *
        ((1 + crossSlope (k i) ^ 2) * (1 + crossSlope (k j) ^ 2)) := by
      refine mul_pos (mul_pos (sq_pos_of_ne_zero hne) ?_) (by positivity)
      simp at hD'
      linarith
    linarith
  obtain ⟨t02, t12, hm02, hm12, hg02, hg12⟩ : ∃ t02 t12 : ℝ,
      t02 ∈ Icc (-(4 / 5) : ℝ) (4 / 5) ∧ t12 ∈ Icc (-(4 / 5) : ℝ) (4 / 5) ∧
      threeStrands up 0 t02 = threeStrands up 2 t02 ∧
      threeStrands up 1 t12 = threeStrands up 2 t12 := by
    have hb : ∀ s : ℝ, s = 1 / 2 ∨ s = -1 / 2 → moveBump s = 1 := fun s hs =>
      (hflat s (by rcases hs with rfl | rfl <;> norm_num [abs_lt])).self_of_nhds
    have hb' : moveBump (-(1 / 2)) = 1 := by rw [← neg_div]; exact hb _ (Or.inr rfl)
    cases up
    · exact ⟨-1 / 2, 1 / 2, by norm_num, by norm_num,
        by norm_num [threeStrands, Complex.ext_iff, hb', Fin.ext_iff],
        by norm_num [threeStrands, Complex.ext_iff, hb _ (Or.inl rfl), Fin.ext_iff]⟩
    · exact ⟨1 / 2, -1 / 2, by norm_num, by norm_num,
        by norm_num [threeStrands, Complex.ext_iff, hb _ (Or.inl rfl), Fin.ext_iff],
        by norm_num [threeStrands, Complex.ext_iff, hb', Fin.ext_iff]⟩
  have hm01 : (0 : ℝ) ∈ Icc (-(4 / 5) : ℝ) (4 / 5) := by norm_num
  obtain ⟨n01, o01, o10, s01⟩ := hcross 0 1 0 hm01 (by decide) (by simp [threeStrands])
  obtain ⟨n12, o12, o21, s12⟩ := hcross 1 2 t12 hm12 (by decide) hg12
  obtain ⟨n20, o20, o02, s20⟩ := hcross 2 0 t02 hm02 (by decide) hg02.symm
  refine ⟨k, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij n01 | exact absurd hij n12 | exact absurd hij n20 |
        exact absurd hij.symm n01 | exact absurd hij.symm n12 | exact absurd hij.symm n20
  · intro i j
    fin_cases i <;> fin_cases j
    exacts [iff_of_true le_rfl le_rfl, o01, o02, o10, iff_of_true le_rfl le_rfl, o12, o20, o21,
      iff_of_true le_rfl le_rfl]
  · have hprod := mul_pos (mul_pos s01 s12) s20
    have h0 : 0 < c 0 0 * c 0 t02 := hsign 0 _ hm01 _ hm02
    have h1 : 0 < c 1 0 * c 1 t12 := hsign 1 _ hm01 _ hm12
    have h2 : 0 < c 2 t12 * c 2 t02 := hsign 2 _ hm12 _ hm02
    have : (0 : ℝ) < (turnSense k * turnSense id : ℤ) := by
      have hpp := mul_pos (mul_pos h0 h1) h2
      rw [Int.cast_mul]
      simp only [turnSense, id_eq, Int.cast_mul, Int.cast_sub]
      exact pos_of_mul_pos_left (lt_of_lt_of_eq hprod (by ring)) hpp.le
    exact_mod_cast this

/-- In reversed order three strands turn in the opposite sense. -/
theorem turnSense_reversed {a b : Fin 3 → Fin 3} (ha : Function.Injective a)
    (hb : Function.Injective b) (h : ∀ i j, a j ≤ a i ↔ b i ≤ b j) :
    turnSense a * turnSense b ≤ 0 := by
  revert a b
  unfold Function.Injective turnSense crossSlope
  decide

end

end Skein.StripModel
