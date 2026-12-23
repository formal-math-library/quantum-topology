import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarTurn

/-!
# The turn of a planar profile

The new time of a profile rises from `1/8` to `7/8` across the graph of the function within the
width. The angle is a quarter turn where all lower times are near the middle and decreases to zero
before one of them reaches a band, so that over a grid which misses a band in a lower direction
the turn does nothing.

## Main definitions

* `Canon.Bordism.PlanarProfile.turn`: the turn of a profile.
* `Canon.Bordism.PlanarGrid.turn`: the turn of a planar grid.

## Main results

* `Canon.Bordism.PlanarGrid.isTurnOn_turn`: it is a turn over the grid.
-/

open CategoryTheory Set Real
open scoped ContDiff

noncomputable section

namespace Canon.Bordism

variable {j r l : ℕ} {k : Fin (r + 2 + j) → ℕ}

/-- The weight of all lower times being in the middle. -/
def lowerWeight (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l) : ℝ :=
  ∏ i : Fin j, middleWeight (x.1 (Fin.castLE (by omega) i))

theorem continuous_lowerWeight : Continuous (lowerWeight (j := j) (r := r) (l := l)) :=
  continuous_finsetProd _ fun _ _ ↦
    continuous_middleWeight.comp ((continuous_apply _).comp continuous_fst)

theorem lowerWeight_le_one (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l) :
    lowerWeight x ≤ 1 :=
  Finset.prod_le_one (fun _ _ ↦ (middleWeight_mem_Icc _).1) fun _ _ ↦ (middleWeight_mem_Icc _).2

theorem lowerWeight_eq_one {x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l}
    (h : ∀ i : Fin (r + 2 + j), (i : ℕ) < j → x.1 i ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    lowerWeight x = 1 :=
  Finset.prod_eq_one fun i _ ↦ middleWeight_eq_one (h _ i.2).1.le (h _ i.2).2.le

theorem lowerWeight_eq_zero {x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l}
    {i : Fin (r + 2 + j)} (hi : (i : ℕ) < j) (h : x.1 i ≤ 1 / 4 ∨ 3 / 4 ≤ x.1 i) :
    lowerWeight x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) (middleWeight_eq_zero (by
    show x.1 i ≤ _ ∨ _ ≤ x.1 i
    exact h.imp (fun h ↦ h.trans (by norm_num)) fun h ↦ le_trans (by norm_num) h))

namespace PlanarProfile

variable {a b : ℕ} {I : IntervalFamily a l} {J : IntervalFamily b l} (P : PlanarProfile I J)
  (ε : ℝ)

/-- The time measured across the graph, in units of the width. -/
def across (y : (ℝ × ℝ) × TopologicalSimplex l) : ℝ :=
  ε * (y.1.2 - P.fn (y.1.1, y.2)) * (P.width y.2)⁻¹ + 1 / 2

/-- The new time of a profile. -/
def time (y : (ℝ × ℝ) × TopologicalSimplex l) : ℝ :=
  1 / 8 + 3 / 4 * smoothTransition (P.across ε y)

theorem isSmoothAlongFibres_time : IsSmoothAlongFibres (P.time ε) univ := by
  have hg : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ ↦
      1 / 8 + 3 / 4 * smoothTransition (ε * (z.1.2 - z.1.1) * z.2 + 1 / 2) :=
    contDiff_const.add (contDiff_const.mul
      ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (by fun_prop)))
  have hin : IsSmoothAlongFibres
      (fun y : (ℝ × ℝ) × TopologicalSimplex l ↦ (P.fn (y.1.1, y.2), y.1.2)) univ :=
    IsSmoothAlongFibres.prodMk ((P.smooth.comp_right isOpen_univ
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).mono fun _ _ ↦ mem_univ _)
      (IsSmoothAlongFibres.of_contDiff (g := Prod.snd) contDiff_snd)
  have hout := IsSmoothAlongFibres.of_contDiff_param (E := ℝ × ℝ) (Q := ℝ) hg
    (φ := fun s ↦ (P.width s)⁻¹) (P.width.continuous.inv₀ fun s ↦ (P.width_pos s).ne') univ
  have h := IsSmoothAlongFibres.comp hout hin isOpen_univ isOpen_univ (mapsTo_univ _ _)
  exact h

theorem time_mem_Icc (y : (ℝ × ℝ) × TopologicalSimplex l) :
    P.time ε y ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  constructor <;> unfold time <;>
    linarith [smoothTransition.nonneg (P.across ε y), smoothTransition.le_one (P.across ε y)]

theorem time_mem_Ioo (y : (ℝ × ℝ) × TopologicalSimplex l) : P.time ε y ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (P.time_mem_Icc ε y).1,
    lt_of_le_of_lt (P.time_mem_Icc ε y).2 (by norm_num)⟩

variable {P ε}

theorem time_of_across_nonpos {y : (ℝ × ℝ) × TopologicalSimplex l} (h : P.across ε y ≤ 0) :
    P.time ε y = 1 / 8 := by
  simp [time, smoothTransition.zero_of_nonpos h]

theorem time_of_one_le_across {y : (ℝ × ℝ) × TopologicalSimplex l} (h : 1 ≤ P.across ε y) :
    P.time ε y = 7 / 8 := by
  rw [time, smoothTransition.one_of_one_le h]
  norm_num

theorem across_mem_Ioo {y : (ℝ × ℝ) × TopologicalSimplex l}
    (h : P.time ε y ∈ Ioo (1 / 8 : ℝ) (7 / 8)) : P.across ε y ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> by_contra hc
  · exact h.1.ne' (time_of_across_nonpos (not_lt.1 hc))
  · exact h.2.ne (time_of_one_le_across (not_lt.1 hc))

/-- The new time only moves within the width of the graph. -/
theorem abs_sub_lt_width (hε : ε * ε = 1) {y : (ℝ × ℝ) × TopologicalSimplex l}
    (h : P.time ε y ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    |y.1.2 - P.fn (y.1.1, y.2)| < P.width y.2 := by
  obtain ⟨h₀, h₁⟩ := across_mem_Ioo h
  have hw := P.width_pos y.2
  have e : ε * (y.1.2 - P.fn (y.1.1, y.2)) = (P.across ε y - 1 / 2) * P.width y.2 := by
    rw [across, add_sub_cancel_right, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
  rw [abs_lt]
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> constructor <;> nlinarith

variable (P ε)

/-- The derivative of the new time. -/
theorem fibreDeriv_time_apply (y : (ℝ × ℝ) × TopologicalSimplex l) (v : ℝ × ℝ) :
    fibreDeriv (P.time ε) y v = 3 / 4 * deriv smoothTransition (P.across ε y) *
      (ε * (P.width y.2)⁻¹) * (v.2 - deriv (fun t ↦ P.fn (t, y.2)) y.1.1 * v.1) := by
  have hq : HasDerivAt (fun t ↦ P.fn (t, y.2)) (deriv (fun t ↦ P.fn (t, y.2)) y.1.1) y.1.1 :=
    ((P.smooth.1 (y.1.1, y.2) (mem_univ _)).differentiableAt (by simp)).hasDerivAt
  have hfst : HasFDerivAt (fun e : ℝ × ℝ ↦ P.fn (e.1, y.2))
      (deriv (fun t ↦ P.fn (t, y.2)) y.1.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) y.1 :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) y.1 hq hasFDerivAt_fst
  have hu : HasFDerivAt (fun e : ℝ × ℝ ↦ P.across ε (e, y.2)) _ y.1 :=
    (((hasFDerivAt_snd.sub hfst).const_mul ε).mul_const (P.width y.2)⁻¹).add_const (1 / 2)
  have hS : HasDerivAt smoothTransition (deriv smoothTransition (P.across ε y)) (P.across ε y) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h : HasFDerivAt (fun e : ℝ × ℝ ↦ P.time ε (e, y.2)) _ y.1 :=
    ((HasDerivAt.comp_hasFDerivAt (f := fun e : ℝ × ℝ ↦ P.across ε (e, y.2)) y.1 hS hu).const_mul
      (3 / 4)).const_add (1 / 8)
  rw [show fibreDeriv (P.time ε) y = _ from h.fderiv]
  simp
  ring

/-- The turn of a profile. -/
def turn (j r : ℕ) : PlanarTurn j r l where
  time := P.time ε
  angle x := ε * (π / 2) * min 1 (2 * lowerWeight x)
  weight x := middleWeight (P.time ε (planarPair x)) * max 0 (2 * lowerWeight x - 1)
  smooth := P.isSmoothAlongFibres_time ε
  mem_Ioo := P.time_mem_Ioo ε
  continuous_angle := continuous_const.mul
    (continuous_const.min (continuous_const.mul continuous_lowerWeight))
  continuous_weight := (continuous_middleWeight.comp
    ((continuousOn_univ.1 (P.isSmoothAlongFibres_time ε).continuousOn).comp
      continuous_planarPair)).mul
    (continuous_const.max ((continuous_const.mul continuous_lowerWeight).sub continuous_const))

end PlanarProfile

/-- The turn which does nothing. -/
def PlanarTurn.product (j r l : ℕ) : PlanarTurn j r l where
  time _ := 1 / 8
  angle _ := 0
  weight _ := 0
  smooth := IsSmoothAlongFibres.of_contDiff (g := fun _ : ℝ × ℝ ↦ (1 / 8 : ℝ)) contDiff_const
  mem_Ioo _ := by norm_num
  continuous_angle := continuous_const
  continuous_weight := continuous_const

namespace PlanarGrid

open scoped Classical in
/-- The turn of a planar grid: that of its profile, or none where a band is missed. -/
def turn (ε : ℝ) (P : PlanarGrid j r k l) : PlanarTurn j r l :=
  if h : MeetsBothBands P.grid then (P.profile h).turn ε j r else PlanarTurn.product j r l

/-- Where a banded grid misses a band, some lower time lies in one. -/
theorem exists_le_quarter_of_not_meetsBands {I : IntervalGrid k l} (hI : IsBanded I) :
    ∀ {m : ℕ}, m ≤ j → ¬MeetsBands m I → ∀ x ∈ I.box,
      ∃ i : Fin (r + 2 + j), (i : ℕ) < m ∧ (x.1 i ≤ 1 / 4 ∨ 3 / 4 ≤ x.1 i)
  | 0, _, h, _, _ => (h fun i hi ↦ absurd hi (Nat.not_lt_zero _)).elim
  | m + 1, hm, h, x, hx => by
    by_cases h' : MeetsBands m I
    · rw [MeetsBands] at h
      push Not at h
      obtain ⟨i, hi, s, hs⟩ := h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact absurd (hs (h' i hlt s).1) (not_lt.2 (h' i hlt s).2)
      refine ⟨i, Nat.lt_succ_self _, ?_⟩
      have hij : (i : ℕ) < j := hm
      by_cases h₀ : (I i).hi 0 s ≤ 1 / 4
      · left
        rcases hI i hij h' (Fin.last _) s with hl | hl
        · exact (hx i).2.le.trans (hI.le_quarter hij h' (Fin.last _) hl x.2)
        · exact absurd (hs h₀) (not_lt.2 hl)
      · right
        rcases hI i hij h' 0 x.2 with hl | hl
        · exact absurd (hI.le_quarter hij h' 0 hl s) h₀
        · exact hl.trans (hx i).1.le
    · obtain ⟨i, hi, hi'⟩ :=
        exists_le_quarter_of_not_meetsBands hI (Nat.le_of_succ_le hm) h' x hx
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hi'⟩

/-- The turn of a planar grid is a turn over it. -/
theorem isTurnOn_turn {ε : ℝ} (hε : ε * ε = 1) (P : PlanarGrid j r k l) :
    (P.turn ε).IsTurnOn P.grid where
  lower x hx i hi p hp := by
    by_cases h : MeetsBands i P.grid
    · refine ⟨i, le_rfl, ?_⟩
      rcases P.banded i hi h p x.2 with h' | h'
      · exact Or.inl (by linarith [hp.2])
      · exact Or.inr (by linarith [hp.1])
    · obtain ⟨m, hm, hm'⟩ := exists_le_quarter_of_not_meetsBands P.banded hi.le h x hx
      exact ⟨m, Fin.le_def.2 hm.le,
        hm'.imp (fun h ↦ h.trans (by norm_num)) fun h ↦ le_trans (by norm_num) h⟩
  fst x hx p hp := by
    by_cases h : MeetsBothBands P.grid
    · rw [turn, dif_pos h]
      rintro ⟨-, h₀, h₁⟩
      have := PlanarProfile.abs_sub_lt_width (P := P.profile h) hε (y := planarPair x)
        ⟨lt_trans (by norm_num) h₀, lt_trans h₁ (by norm_num)⟩
      rw [abs_lt] at this
      obtain ⟨hlo, hhi⟩ := hx (planarSnd j r)
      rcases (P.profile h).side x.2 p with hs | hs
      · have := hs _ hp
        simp only [planarPair] at *
        linarith
      · have := hs _ hp
        simp only [planarPair] at *
        linarith
    · rw [turn, dif_neg h]
      rintro ⟨-, h₀, -⟩
      norm_num [PlanarTurn.product] at h₀
  snd x hx p hp := by
    by_cases h : MeetsBothBands P.grid
    · rw [turn, dif_pos h]
      rintro ⟨-, h₀, h₁⟩
      have hm : (P.profile h).time ε (planarPair x) ∈ Ioo (1 / 8 : ℝ) (7 / 8) :=
        ⟨lt_trans (by norm_num) h₀, lt_trans h₁ (by norm_num)⟩
      have hq := (P.profile h).regular x.2 (x.1 (planarFst j r))
        ⟨(hx _).1.le, (hx _).2.le⟩ p (x.1 (planarSnd j r)) hp
        (PlanarProfile.abs_sub_lt_width hε hm)
      obtain ⟨ha₀, ha₁⟩ := PlanarProfile.across_mem_Ioo hm
      have hS := deriv_smoothTransition_pos ha₀ ha₁
      have hε' : ε ≠ 0 := fun e ↦ by simp [e] at hε
      show fibreDeriv ((P.profile h).time ε) (planarPair x) (1, 0) ≠ 0
      rw [PlanarProfile.fibreDeriv_time_apply]
      simp only [planarPair] at hS ⊢
      simp [hS.ne', hε', ((P.profile h).width_pos x.2).ne', hq]
    · rw [turn, dif_neg h]
      rintro ⟨-, h₀, -⟩
      norm_num [PlanarTurn.product] at h₀
  weight_eq_one x _ hM := by
    by_cases h : MeetsBothBands P.grid
    · rw [turn, dif_pos h] at hM ⊢
      obtain ⟨hl, h₀, h₁⟩ := hM
      show middleWeight _ * max 0 (2 * lowerWeight x - 1) = 1
      rw [lowerWeight_eq_one hl,
        show middleWeight ((P.profile h).time ε (planarPair x)) = 1 from
          middleWeight_eq_one h₀.le h₁.le]
      norm_num
    · rw [turn, dif_neg h] at hM
      exact absurd hM.2.1 (by norm_num [PlanarTurn.product])
  det_pos x _ := by
    by_cases h : MeetsBothBands P.grid
    · rw [turn, dif_pos h, PlanarTurn.det_eq]
      set w := ((P.profile h).turn ε j r).weight x with hw
      have hw₀ : 0 ≤ w := mul_nonneg (middleWeight_mem_Icc _).1 (le_max_left _ _)
      have hw₁ : w ≤ 1 := mul_le_one₀ (middleWeight_mem_Icc _).2 (le_max_left _ _)
        (max_le zero_le_one (by linarith [lowerWeight_le_one x]))
      rcases hw₀.eq_or_lt with hz | hpos
      · rw [← hz]
        norm_num
      have hne : middleWeight ((P.profile h).time ε (planarPair x)) ≠ 0 ∧
          0 < 2 * lowerWeight x - 1 := by
        refine ⟨fun e ↦ hpos.ne' ?_, ?_⟩
        · simp [hw, PlanarProfile.turn, e]
        · by_contra hc
          refine hpos.ne' ?_
          simp [hw, PlanarProfile.turn, max_eq_left (not_lt.1 hc)]
      obtain ⟨h₀, h₁⟩ := mem_Ioo_of_middleWeight_ne_zero hne.1
      obtain ⟨ha₀, ha₁⟩ := PlanarProfile.across_mem_Ioo (P := P.profile h)
        (y := planarPair x) ⟨lt_trans (by norm_num) h₀, lt_trans h₁ (by norm_num)⟩
      have hang : ((P.profile h).turn ε j r).angle x = ε * (π / 2) := by
        simp [PlanarProfile.turn, min_eq_left
          (show (1 : ℝ) ≤ 2 * lowerWeight x by linarith [hne.2])]
      have hcos : cos (ε * (π / 2)) = 0 := by
        rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
      have hsin : sin (ε * (π / 2)) = ε := by
        rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
      have hb : ((P.profile h).turn ε j r).slopeSnd x =
          3 / 4 * deriv smoothTransition ((P.profile h).across ε (planarPair x)) *
            (ε * ((P.profile h).width x.2)⁻¹) := by
        show fibreDeriv ((P.profile h).time ε) (planarPair x) (0, 1) = _
        rw [PlanarProfile.fibreDeriv_time_apply]
        simp [planarPair]
      rw [hang, hcos, hsin, hb]
      have hS := deriv_smoothTransition_pos ha₀ ha₁
      have hσ := inv_pos.2 ((P.profile h).width_pos x.2)
      have : 0 < ε * (3 / 4 * deriv smoothTransition ((P.profile h).across ε (planarPair x)) *
          (ε * ((P.profile h).width x.2)⁻¹)) := by
        rw [show ε * (3 / 4 * deriv smoothTransition ((P.profile h).across ε (planarPair x)) *
            (ε * ((P.profile h).width x.2)⁻¹)) = ε * ε *
            (3 / 4 * deriv smoothTransition ((P.profile h).across ε (planarPair x)) *
              ((P.profile h).width x.2)⁻¹) by ring, hε]
        positivity
      nlinarith [mul_pos hpos this]
    · rw [turn, dif_neg h, PlanarTurn.det_eq]
      norm_num [PlanarTurn.product]

end PlanarGrid

end Canon.Bordism
