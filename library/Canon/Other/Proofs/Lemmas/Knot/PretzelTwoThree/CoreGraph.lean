import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.LevelDiscCircle
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.InnerSweep

/-!
# Graphs with one turn sweep onto cores

A graph that winds once along the inner circle shrinks straight onto the point of the top level at
the angle of a core. It misses the chord if its turn lies over the chord only on the half of the
angle towards that core. So its class is that of one more core, up to a power of `-A³`.

## Main results

* `Canon.PretzelTwoThree.isFramingMultiple_graph_core`
* `Canon.PretzelTwoThree.straightClass_stack_core_left`,
  `Canon.PretzelTwoThree.straightClass_stack_core_right`
* `Canon.PretzelTwoThree.isFramingMultiple_graphStackClass_one_zero` and its three companions.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop)

namespace Canon.PretzelTwoThree

variable {n : ℤ} {R : Type*} [CommRing R] (A : Rˣ) {w : ℝ}

lemma cos_two_pi_mul_core (hw : w = 0 ∨ w = 1 / 2) :
    cos (2 * π * w) = 1 ∨ cos (2 * π * w) = -1 := by
  rcases hw with rfl | rfl
  · simp
  · right; rw [show 2 * π * (1 / 2) = π by ring, cos_pi]

/-- The graph of one turn on the side of a core has the class of that core, up to framing. -/
theorem isFramingMultiple_graph_core {i j a' : ℤ} {g : ℝ → ℝ} (hw : w = 0 ∨ w = 1 / 2)
    (hK : i + j = 1 ∨ i + j = -1) (hg : IsGraph (i + j) a' (a' + j) g)
    (hg' : ∀ t, deriv g t ≠ 0)
    (hside : ∀ t, Int.fract (g t) ∈ Icc (1 / 4 : ℝ) (3 / 4) →
      0 < cos (2 * π * w) * cos (2 * π * t)) (a b : ℕ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (graphStackClass n R A 1 i j a b)
      (straightClass n R A
        (coreStack (stackTime 1) a b ∪ range (coreCircle w (18 / 100)))) := by
  have hθ : (18 / 100 : ℝ) ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by norm_num, by norm_num⟩
  have hθ' : (18 / 100 : ℝ) ∈ Icc (0 : ℝ) (22 / 100) := ⟨by norm_num, by norm_num⟩
  have hinj : Injective g := fun s t e => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨x, -, hx⟩ := exists_deriv_eq_zero h hg.smooth.continuous.continuousOn e
      exact hg' x hx
    · obtain ⟨x, -, hx⟩ := exists_deriv_eq_zero h hg.smooth.continuous.continuousOn e.symm
      exact hg' x hx
  have hKK : (i + j) * (i + j) = 1 := by rcases hK with h | h <;> rw [h] <;> norm_num
  have hint : ∀ {s t : ℝ} {k : ℤ}, g s = g t + k → ∃ m : ℤ, t = s + m := fun {s t k} e => by
    refine ⟨-(k * (i + j)), ?_⟩
    have h2 : s = t + (k * (i + j) : ℤ) := hinj (by
      rw [hg.add_int, ← Int.cast_mul, show k * (i + j) * (i + j) = k by rw [mul_assoc, hKK,
        mul_one]]
      exact e)
    rw [h2]; push_cast; ring
  set B : ℝ → ℝ × ℝ := fun t => (g t, w)
  have hcore := isStraightKnot_coreCircle hw hθ
  have hk : IsStraightKnot (levelCurve (18 / 100) B) := by
    refine ⟨hg.smooth.prodMk (contDiff_const (c := (w, (18 / 100 : ℝ)))), fun _ => hθ, fun t => ⟨i + j, 0, ?_⟩,
      fun s t ⟨k, l, e⟩ => ?_, fun t => .inl ?_⟩
    · simp [levelCurve, B, hg.add_one]
    · simp only [levelCurve, B, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
      exact hint e.1
    · have h := (hg.smooth.differentiable (by simp) t).hasDerivAt.prodMk
        ((hasDerivAt_const t w).prodMk (hasDerivAt_const t (18 / 100 : ℝ)))
      rw [show levelCurve (18 / 100) B = fun t => (g t, w, (18 / 100 : ℝ)) from rfl, h.deriv]
      exact hg' t
  have ha : AvoidsSides (levelCurve (18 / 100) B) := fun t => hcore.2 (g t)
  have hper : periodShifts (range (levelCurve (18 / 100) B)) =
      periodShifts (range (coreCircle w (18 / 100))) := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨k, l, t, e⟩
      exact ⟨k, l, g t, e⟩
    rintro y ⟨k, l, u, e⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, u + m ∈ uIcc (g 0) (g 1) := by
      have h1 := hg.add_one 0
      rw [zero_add] at h1
      refine ⟨⌈min (g 0) (g 1) - u⌉, ?_, ?_⟩
      · show min (g 0) (g 1) ≤ _
        linarith [Int.le_ceil (min (g 0) (g 1) - u)]
      · show _ ≤ max (g 0) (g 1)
        have h2 := Int.ceil_lt_add_one (min (g 0) (g 1) - u)
        have h3 : max (g 0) (g 1) = min (g 0) (g 1) + 1 := by
          rw [h1]; rcases hK with h | h <;> rw [h] <;> push_cast
          · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
          · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
        linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hg.smooth.continuous.continuousOn hm
    simp only [coreCircle, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
    refine ⟨k + m, l, t, ?_⟩
    simp only [levelCurve, B, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    exact ⟨by push_cast; linarith [e.1], e.2⟩
  obtain ⟨hXt, L, hL⟩ := isStraightSet_stack (n := n) (σ := 1) (.inl rfl) a b
  obtain ⟨ν₀, hν₀⟩ := exists_isStraightBand (n := n)
    (isStraightKnot_levelCurve hg.isLevelLoop hθ).1 (isStraightKnot_levelCurve hg.isLevelLoop hθ).2
  obtain ⟨ν₁, hν₁⟩ := exists_isStraightBand (n := n) hk ha
  have hd₀ : Disjoint L.image ν₀.image := Knot.IsSpaceBand.disjoint hν₀ fun t p hp =>
    hL.ne hXt hθ (notMem_periodShifts_stack (.inl rfl) a b rfl) hp
  have hd₁ : Disjoint L.image ν₁.image := Knot.IsSpaceBand.disjoint hν₁ fun t p hp =>
    hL.ne hXt hθ (notMem_periodShifts_stack (.inl rfl) a b rfl) hp
  rw [← straightClass_congr (n := n) (X := coreStack (stackTime 1) a b ∪
      range (levelCurve (18 / 100) B)) (by rw [periodShifts_union, periodShifts_union, hper]) A,
    straightClass_eq (hL.union hν₁.isStraightLink hd₁),
    ← mk_union_eq_graphStackClass A (.inl rfl) hg hL hν₀ hd₀]
  -- the straight shrink
  have hr := topRadius_mem
  set c : ℝ × ℝ → ℝ × ℂ := fun x =>
    (g x.2, (topRadius : ℂ) * ((1 - x.1) • unitLoop x.2 + x.1 • unitLoop w))
  have hc : ContDiff ℝ ∞ c := (hg.smooth.comp contDiff_snd).prodMk
    (contDiff_const.mul (((contDiff_const.sub contDiff_fst).smul
      (contDiff_unitLoop.comp contDiff_snd)).add (contDiff_fst.smul contDiff_const)))
  refine mk_union_innerSweep_isFramingMultiple (r := topRadius) hr.2 hθ' hθ' c hc (fun _ => 1)
    contDiff_const (fun s hs => ?_) (fun t => ?_) (fun t => ?_)
    (fun p hp => sq_topRadius_lt_of_mem_stack hL hp) hν₀ hν₁ hd₀ hd₁ A
  · refine ⟨hc.comp (contDiff_prodMk_right s), contDiff_const, fun t => ⟨i + j, ?_⟩,
      fun _ => rfl, fun s' t' ⟨k, e⟩ => hint (by simpa [c] using congrArg Prod.fst e),
      fun t x y e => ?_, fun t => ?_, fun t e hmem => ?_⟩
    · ext <;> simp [c, hg.add_one, unitLoop_add, show unitLoop 1 = 1 by simp [unitLoop_eq]]
    · have h := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
        ((hc.comp (contDiff_prodMk_right s)).differentiable (by simp) t).hasDerivAt
      have h' : (deriv (fun t => c (s, t)) t).1 = deriv g t :=
        h.unique (hg.smooth.differentiable (by simp) t).hasDerivAt
      have e1 := congrArg Prod.fst e
      simp [h', hg' t] at e1
      subst e1
      simpa using congrArg Prod.snd e
    · calc ‖(c (s, t)).2‖ ≤ topRadius * (‖(1 - s) • unitLoop t‖ + ‖s • unitLoop w‖) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith [hr.1])
        _ = topRadius := by
            rw [norm_smul, norm_smul, norm_unitLoop, norm_unitLoop,
              Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
            ring
    · have hb := chordShift_mem (c (s, t)).2.im
      have h := hside t (by
        rw [show g t = (c (s, t)).1 from rfl, hmem]
        constructor <;> linarith [hb.1, hb.2])
      simp [c, unitLoop_eq, Complex.exp_re, (show topRadius ≠ 0 by linarith [hr.1])] at e
      have e' := congrArg (cos (2 * π * w) * ·) e
      rcases cos_two_pi_mul_core hw with h1 | h1 <;> simp only [h1] at h e e' <;>
        rcases hs.2.lt_or_eq with h2 | h2 <;> nlinarith [hs.1]
  · simp [c, innerCoords, graphLoop, topRadius]
  · simp [c, innerCoords, B, topRadius]

/-- A circle at the top level may be moved out to the place of the next core, if the cores at its
angle are further out. -/
lemma straightClass_stack_core (hw : w = 0 ∨ w = 1 / 2) {a b m : ℕ}
    (hm : ∀ y ∈ periodShifts (coreStack (stackTime 1) a b), y.2.1 = w →
      stackTime 1 m < y.2.2) :
    straightClass n R A (coreStack (stackTime 1) a b ∪ range (coreCircle w (18 / 100))) =
      straightClass n R A
        (coreStack (stackTime 1) a b ∪ range (coreCircle w (stackTime 1 m))) := by
  have h0 : (18 / 100 : ℝ) ≤ stackTime 1 m := by simp [stackTime]; positivity
  have h1 := (stackTime_mem (σ := 1) (.inl rfl) m).2
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * (18 / 100) + s * stackTime 1 m ∈
      Icc (18 / 100 : ℝ) (stackTime 1 m) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hθ : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * (18 / 100) + s * stackTime 1 m ∈
      Icc (3 / 20 : ℝ) (9 / 20) := fun s hs =>
    ⟨by linarith [(hmem s hs).1], by linarith [(hmem s hs).2]⟩
  have := straightClass_union_eq_of_family (isStraightSet_stack (n := n) (σ := 1) (.inl rfl) a b)
    (fun x => coreCircle w ((1 - x.1) * (18 / 100) + x.1 * stackTime 1 m) x.2)
    (contDiff_snd.prodMk (contDiff_const.prodMk (((contDiff_const.sub contDiff_fst).mul
      contDiff_const).add (contDiff_fst.mul contDiff_const))))
    (fun s hs => (isStraightKnot_coreCircle hw (hθ s hs)).1)
    (fun s hs => (isStraightKnot_coreCircle hw (hθ s hs)).2)
    (fun s hs t h => absurd (hm _ h rfl) (not_lt.2 (hmem s hs).2)) A
  simpa using this

lemma stackTime_one_lt {k m : ℕ} (h : k < m) : stackTime 1 m < stackTime 1 k := by
  simp only [stackTime, Int.cast_one, add_lt_add_iff_left]
  exact one_div_lt_one_div_of_lt (by positivity)
    (by linarith [show (k : ℝ) < m from Nat.cast_lt.2 h])

lemma int_ne_half (l : ℤ) : (l : ℝ) ≠ 1 / 2 := fun e => by
  have : ((2 * l : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_inj.1 this
  omega

theorem straightClass_stack_core_left (a b : ℕ) :
    straightClass n R A (coreStack (stackTime 1) a b ∪ range (coreCircle 0 (18 / 100))) =
      straightClass n R A (coreStack (stackTime 1) (a + 1) b) := by
  rw [coreStack_succ_left]
  refine straightClass_stack_core A (.inl rfl) fun y hy hy0 => ?_
  rcases mem_periodShifts_coreStack.1 hy with ⟨-, -, k, hk, e⟩ | ⟨l, hl, -⟩
  · exact e ▸ stackTime_one_lt hk
  · exact absurd (by simpa [hy0] using hl) (int_ne_half l)

theorem straightClass_stack_core_right (a b : ℕ) :
    straightClass n R A (coreStack (stackTime 1) a b ∪ range (coreCircle (1 / 2) (18 / 100))) =
      straightClass n R A (coreStack (stackTime 1) a (b + 1)) := by
  rw [coreStack_succ_right]
  refine straightClass_stack_core A (.inr rfl) fun y hy hy0 => ?_
  rcases mem_periodShifts_coreStack.1 hy with ⟨l, hl, -⟩ | ⟨-, -, k, hk, e⟩
  · exact absurd (show ((-l : ℤ) : ℝ) = 1 / 2 by push_cast; linarith) (int_ne_half (-l))
  · exact e ▸ stackTime_one_lt hk

/-! ### The four graphs with one turn -/

/-- A slightly wavy turn. -/
def wavyTurn (ε t : ℝ) : ℝ := t + ε * sin (2 * π * t)

variable {ε : ℝ}

lemma contDiff_wavyTurn (ε : ℝ) : ContDiff ℝ ∞ (wavyTurn ε) := by unfold wavyTurn; fun_prop

lemma deriv_wavyTurn_pos (hε : |ε| ≤ 1 / 20) (t : ℝ) : 0 < deriv (wavyTurn ε) t := by
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h : HasDerivAt (wavyTurn ε) (1 + ε * (cos (2 * π * t) * (2 * π))) t :=
    (hasDerivAt_id t).add (ha.sin.const_mul ε)
  rw [h.deriv]
  have h1 : |ε * (cos (2 * π * t) * (2 * π))| ≤ 1 / 20 * (1 * 8) := by
    rw [abs_mul, abs_mul, abs_of_pos two_pi_pos]
    gcongr
    · exact abs_cos_le_one _
    · linarith [pi_lt_four]
  linarith [(abs_le.1 h1).1]

lemma wavyTurn_add_int (ε t : ℝ) (m : ℤ) : wavyTurn ε (t + m) = wavyTurn ε t + m := by
  simp only [wavyTurn, show 2 * π * (t + m) = 2 * π * t + m * (2 * π) by ring,
    sin_add_int_mul_two_pi]
  ring

lemma wavyTurn_quarter (ε : ℝ) :
    wavyTurn ε (1 / 4) = 1 / 4 + ε ∧ wavyTurn ε (3 / 4) = 3 / 4 - ε := by
  constructor <;> rw [wavyTurn]
  · rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two, mul_one]
  · rw [show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]; ring

lemma strictMono_wavyTurn (hε : |ε| ≤ 1 / 20) : StrictMono (wavyTurn ε) :=
  strictMono_of_deriv_pos (deriv_wavyTurn_pos hε)

lemma cos_pos_of_fract_wavyTurn (hε : ε ∈ Ioc (0 : ℝ) (1 / 20)) {t : ℝ}
    (h : Int.fract (wavyTurn ε t + 1 / 2) ∈ Icc (1 / 4 : ℝ) (3 / 4)) : 0 < cos (2 * π * t) := by
  have hm := strictMono_wavyTurn (ε := ε) (abs_le.2 ⟨by linarith [hε.1], hε.2⟩)
  set m : ℤ := ⌊wavyTurn ε t + 1 / 2⌋
  have hl : wavyTurn ε ((m : ℝ) + -(1 / 4)) < wavyTurn ε t := by
    rw [add_comm, wavyTurn_add_int, show wavyTurn ε (-(1 / 4)) = -(1 / 4 + ε) by
      rw [wavyTurn, show 2 * π * -(1 / 4) = -(π / 2) by ring, sin_neg, sin_pi_div_two]; ring]
    have : wavyTurn ε t + 1 / 2 - m = Int.fract (wavyTurn ε t + 1 / 2) := rfl
    linarith [h.1, hε.1]
  have hu : wavyTurn ε t < wavyTurn ε ((m : ℝ) + 1 / 4) := by
    rw [add_comm (m : ℝ), wavyTurn_add_int, (wavyTurn_quarter ε).1]
    have : wavyTurn ε t + 1 / 2 - m = Int.fract (wavyTurn ε t + 1 / 2) := rfl
    linarith [h.2, hε.1]
  have h1 := hm.lt_iff_lt.1 hl
  have h2 := hm.lt_iff_lt.1 hu
  rw [← cos_sub_int_mul_two_pi _ m]
  exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

lemma fract_neg_mem {x : ℝ} (h : Int.fract (-x) ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    Int.fract x ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hne : Int.fract (-x) ≠ 0 := by linarith [h.1]
  rw [← neg_neg x, Int.fract_neg hne]
  constructor <;> linarith [h.1, h.2]

/-- The graph turning once at zero is a core there, up to framing. -/
theorem isFramingMultiple_graphStackClass_one_zero (a b : ℕ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (graphStackClass n R A 1 1 0 a b)
      (straightClass n R A (coreStack (stackTime 1) (a + 1) b)) := by
  obtain ⟨q1, q3⟩ := wavyTurn_quarter (1 / 20)
  rw [← straightClass_stack_core_left A a b]
  refine isFramingMultiple_graph_core A (a' := 0) (g := fun t => wavyTurn (1 / 20) t + 1 / 2)
    (.inl rfl) (by norm_num)
    { smooth := (contDiff_wavyTurn _).add contDiff_const
      add_one := fun t => by
        have := wavyTurn_add_int (1 / 20) t 1
        push_cast at this ⊢
        linarith
      quarter := by rw [q1]; norm_num
      threeQuarters := by rw [q3]; norm_num } (fun t => ?_) (fun t h => ?_) a b
  · rw [deriv_add_const]
    exact (deriv_wavyTurn_pos (by norm_num) t).ne'
  · simpa using cos_pos_of_fract_wavyTurn ⟨by norm_num, le_rfl⟩ h

/-- The graph turning back once at zero is a core there, up to framing. -/
theorem isFramingMultiple_graphStackClass_neg_one_zero (a b : ℕ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (graphStackClass n R A 1 (-1) 0 a b)
      (straightClass n R A (coreStack (stackTime 1) (a + 1) b)) := by
  obtain ⟨q1, q3⟩ := wavyTurn_quarter (1 / 20)
  rw [← straightClass_stack_core_left A a b]
  refine isFramingMultiple_graph_core A (a' := -1) (g := fun t => -(wavyTurn (1 / 20) t + 1 / 2) + 1)
    (.inl rfl) (by norm_num)
    { smooth := ((contDiff_wavyTurn _).add contDiff_const).neg.add contDiff_const
      add_one := fun t => by
        have := wavyTurn_add_int (1 / 20) t 1
        push_cast at this ⊢
        linarith
      quarter := by rw [q1]; norm_num
      threeQuarters := by rw [q3]; norm_num } (fun t => ?_) (fun t h => ?_) a b
  · rw [deriv_add_const, deriv.fun_neg, deriv_add_const]
    exact neg_ne_zero.2 (deriv_wavyTurn_pos (by norm_num) t).ne'
  · rw [Int.fract_add_one] at h
    simpa using cos_pos_of_fract_wavyTurn ⟨by norm_num, le_rfl⟩ (fract_neg_mem h)

lemma cos_neg_of_fract_wavyTurn (hε : ε ∈ Ioc (0 : ℝ) (1 / 20)) {t : ℝ}
    (h : Int.fract (wavyTurn (-ε) t) ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cos (2 * π * t) < 0 := by
  have e : wavyTurn ε (t - 1 / 2) + 1 / 2 = wavyTurn (-ε) t := by
    rw [wavyTurn, wavyTurn, show 2 * π * (t - 1 / 2) = 2 * π * t - π by ring, sin_sub_pi]
    ring
  have := cos_pos_of_fract_wavyTurn hε (t := t - 1 / 2) (by rwa [e])
  rw [show 2 * π * (t - 1 / 2) = 2 * π * t - π by ring, cos_sub_pi] at this
  linarith

/-- The graph turning once at one half is a core there, up to framing. -/
theorem isFramingMultiple_graphStackClass_zero_one (a b : ℕ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (graphStackClass n R A 1 0 1 a b)
      (straightClass n R A (coreStack (stackTime 1) a (b + 1))) := by
  obtain ⟨q1, q3⟩ := wavyTurn_quarter (-(1 / 20))
  rw [← straightClass_stack_core_right A a b]
  refine isFramingMultiple_graph_core A (a' := 0) (g := fun t => wavyTurn (-(1 / 20)) t + 1)
    (.inr rfl) (by norm_num)
    { smooth := (contDiff_wavyTurn _).add contDiff_const
      add_one := fun t => by
        have := wavyTurn_add_int (-(1 / 20)) t 1
        push_cast at this ⊢
        linarith
      quarter := by rw [q1]; norm_num
      threeQuarters := by rw [q3]; norm_num } (fun t => ?_) (fun t h => ?_) a b
  · rw [deriv_add_const]
    exact (deriv_wavyTurn_pos (by norm_num) t).ne'
  · rw [Int.fract_add_one] at h
    rw [show 2 * π * (1 / 2) = π by ring, cos_pi]
    linarith [cos_neg_of_fract_wavyTurn ⟨by norm_num, le_rfl⟩ h]

/-- The graph turning back once at one half is a core there, up to framing. -/
theorem isFramingMultiple_graphStackClass_zero_neg_one (a b : ℕ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (graphStackClass n R A 1 0 (-1) a b)
      (straightClass n R A (coreStack (stackTime 1) a (b + 1))) := by
  obtain ⟨q1, q3⟩ := wavyTurn_quarter (-(1 / 20))
  rw [← straightClass_stack_core_right A a b]
  refine isFramingMultiple_graph_core A (a' := 0) (g := fun t => -wavyTurn (-(1 / 20)) t + 1)
    (.inr rfl) (by norm_num)
    { smooth := (contDiff_wavyTurn _).neg.add contDiff_const
      add_one := fun t => by
        have := wavyTurn_add_int (-(1 / 20)) t 1
        push_cast at this ⊢
        linarith
      quarter := by rw [q1]; norm_num
      threeQuarters := by rw [q3]; norm_num } (fun t => ?_) (fun t h => ?_) a b
  · rw [deriv_add_const, deriv.fun_neg]
    exact neg_ne_zero.2 (deriv_wavyTurn_pos (by norm_num) t).ne'
  · rw [Int.fract_add_one] at h
    rw [show 2 * π * (1 / 2) = π by ring, cos_pi]
    linarith [cos_neg_of_fract_wavyTurn ⟨by norm_num, le_rfl⟩ (fract_neg_mem h)]

end Canon.PretzelTwoThree

end
