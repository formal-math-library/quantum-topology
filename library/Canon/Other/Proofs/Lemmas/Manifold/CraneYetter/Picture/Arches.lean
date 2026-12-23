import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchCut
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.PicturedTubes

/-!
# The arches of a picture

The tubes of a picture cross the arch of each pair lengthwise, upright in the column of its left
side, and the tube of its meridian is round the middle of the arch.

## Main definitions

* `Canon.CraneYetter.IsPicturedTubes.archSystem`: the arch system of a picture.

## Main results

* `Canon.CraneYetter.sideCurve_column`: a side in a low band above the sorting is a column;
* `Canon.CraneYetter.IsPairedRow.strandPoint_rev`: the two sides of a pair share their strands;
* `Canon.CraneYetter.strandPoint_eq_archCoord`: the strands in an arch.
-/

open Set Real Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open ChainMail Link Link.IsOpenTubeFamily

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Sides

variable {β : Type*} [DecidableEq β] {L L' : List β}

/-- The length along a side at which the arch of its pair has the height `u` at the depth `v`. -/
def columnLength (L' : List β) (x : β) (v u : ℝ) : ℝ :=
  pushTarget L' x v + (if L'.idxOf x % 2 = 0 then 1 else -1) * (u / 16)

/-- Above the sorting and below the bends a side is one of the two columns of its arch. -/
theorem sideCurve_column (x : β) {p : E} (hp : p ∈ sideDomain L')
    (hs : stepStart L'.length < p 1) (hh : sideCurve L L' x p 1 < stepStart L'.length + 7) :
    sideCurve L L' x p = if p 1 ≤ archHeight L' then !₂[16 * (L'.idxOf x : ℝ) + p 0, p 1, p 2]
      else !₂[16 * ((if L'.idxOf x % 2 = 0 then L'.idxOf x + 1 else L'.idxOf x - 1 : ℕ) : ℝ) - p 0,
        2 * archHeight L' - p 1, p 2] := by
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) hp.1.le
  set r := archRadius (L'.idxOf x) (p 0) with hr
  set t := archSign L' x * ((p 1 - archHeight L') / r) with ht
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have e : sideCurve L L' x p =
      archPoint (archCentre (L'.idxOf x)) (archHeight L') r (p 2) t := by
    rw [sideCurve, if_neg (not_le.2 hs)]
  have ht1 : 1 ≤ |t| := by
    by_contra hc
    have h1 := mul_lt_mul_of_pos_left (neg_one_lt_archRise (not_le.1 hc)) (show 0 < r by linarith)
    rw [e] at hh
    simp [archPoint] at hh
    linarith
  have hrt : r * t = archSign L' x * (p 1 - archHeight L') := by
    rw [ht, mul_left_comm, mul_div_cancel₀ _ (by linarith)]
  rw [e]
  rcases le_or_gt t 0 with htn | htp
  · rw [abs_of_nonpos htn] at ht1
    rw [archPoint, archTurn_of_le_neg_one (by linarith), archRise_of_le_neg_one (by linarith), hrt]
    have hneg : archSign L' x * (p 1 - archHeight L') ≤ 0 := hrt ▸
      mul_nonpos_of_nonneg_of_nonpos (by linarith) htn
    have hlt : archSign L' x * (p 1 - archHeight L') < 0 := by
      refine hneg.lt_of_ne fun h0 => ?_
      rw [← hrt, mul_eq_zero] at h0
      rcases h0 with h0 | h0 <;> linarith
    unfold archSign at hlt ⊢
    by_cases he : L'.idxOf x % 2 = 0
    · rw [if_pos he] at hlt ⊢
      rw [if_pos (by linarith)]
      have := archCentre_sub_eight he
      have er : r = 8 - p 0 := by rw [hr, archRadius, if_pos he]
      ext i
      fin_cases i <;> simp [er]
      linarith
    · rw [if_neg he] at hlt ⊢
      rw [if_neg (by linarith), if_neg he]
      have er : r = 8 + p 0 := by rw [hr, archRadius, if_neg he]
      have hd : L'.idxOf x - 1 = 2 * (L'.idxOf x / 2) := by omega
      ext i
      fin_cases i <;> simp [er, hd, archCentre] <;> linarith
  · rw [abs_of_pos htp] at ht1
    rw [archPoint, archTurn_of_one_le ht1, archRise_of_one_le ht1, mul_neg, hrt]
    have hlt : 0 < archSign L' x * (p 1 - archHeight L') := hrt ▸ mul_pos (by linarith) htp
    unfold archSign at hlt ⊢
    by_cases he : L'.idxOf x % 2 = 0
    · rw [if_pos he] at hlt ⊢
      rw [if_neg (by linarith), if_pos he]
      have := archCentre_sub_eight he
      have er : r = 8 - p 0 := by rw [hr, archRadius, if_pos he]
      ext i
      fin_cases i <;> simp [er] <;> linarith
    · rw [if_neg he] at hlt ⊢
      rw [if_pos (by linarith)]
      have hd : L'.idxOf x = 2 * (L'.idxOf x / 2) + 1 := by omega
      have er : r = 8 + p 0 := by rw [hr, archRadius, if_neg he]
      have hc : (L'.idxOf x : ℝ) = 2 * ((L'.idxOf x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hd
      ext i
      fin_cases i <;> simp [er, archCentre, hc]
      linarith

end Sides

section Strands

variable {σ : Type*} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : Fin 4 → Bool}

theorem abs_strandShift_le (up : Bool) {e : ℂ} (he : ‖e‖ ≤ 1) :
    |(strandShift up e).1| ≤ 1 / 250 ∧ |(strandShift up e).2| ≤ 1 / 250 := by
  have h1 := (Complex.abs_re_le_norm e).trans he
  have h2 := (Complex.abs_im_le_norm e).trans he
  cases up <;> simp [strandShift, tubeRadius, abs_mul] <;> constructor <;> linarith

omit [DecidableEq σ] in
/-- The argument of a strand point. -/
theorem strandArg_mem (x : σ × Bool) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) {s : ℝ}
    (hs : s ∈ strandSpan L') :
    (!₂[(strandPlace m).1 + (strandShift (sideForward dir x m) e).1, s,
        (strandPlace m).2 + (strandShift (sideForward dir x m) e).2] : E) ∈ sideDomain L' := by
  obtain ⟨a1, a2⟩ := abs_strandShift_le (sideForward dir x m) he
  obtain ⟨p1, p2⟩ := abs_strandPlace_le m
  refine ⟨?_, hs.2, ?_⟩ <;> simp <;> refine (abs_add_le _ _).trans_lt ?_ <;> linarith

theorem IsPairedRow.columnLength_eq (h : IsPairedRow L L') (c : σ) (v u : ℝ) :
    columnLength L' (c, true) v u = joinHeight L' + v / 4 + u / 16 ∧
      columnLength L' (c, false) v u = 2 * archHeight L' - (joinHeight L' + v / 4 + u / 16) := by
  constructor
  · simp [columnLength, pushTarget, h.even c]
  · simp [columnLength, pushTarget, h.odd c]
    ring

/-- **The strands in an arch**: a point of a strand is in the window of an arch at one length, in
that arch's column, with the same disc coordinates up to the sense of the arch. -/
theorem strandPoint_eq_archCoord (h : IsPairedRow L L') {x : σ × Bool} {m : Fin 4} {s : ℝ}
    (hs : s ∈ strandSpan L') {e : ℂ} (he : ‖e‖ ≤ 1) {c : σ} {y : ℂ × ℝ} (hy : y ∈ archWindow)
    (eq : strandPoint L L' dir x m s e = archCoord L' (L'.idxOf (c, true)) y) :
    x.1 = c ∧
      3 / 40 * y.1.re = (if x.2 then 1 else -1) *
        ((strandPlace m).1 + (strandShift (sideForward dir x m) e).1) ∧
      -(3 / 40 * y.1.im) = (strandPlace m).2 + (strandShift (sideForward dir x m) e).2 ∧
      s = columnLength L' x ((strandPlace m).2 + (strandShift (sideForward dir x m) e).2) y.2 := by
  have h25 := twentyFive_le_stepStart L'.length
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have hre := abs_le.1 ((Complex.abs_re_le_norm y.1).trans hy.1)
  have him := abs_le.1 ((Complex.abs_im_le_norm y.1).trans hy.1)
  have hu := abs_le.1 hy.2
  have hp := strandArg_mem (L' := L') (dir := dir) x m he hs
  have hband : stepStart L'.length + 4 / 5 ≤ archCoord L' (L'.idxOf (c, true)) y 1 ∧
      archCoord L' (L'.idxOf (c, true)) y 1 ≤ stepStart L'.length + 6 / 5 := by
    simp [archCoord]
    constructor <;> linarith
  have hsS : stepStart L'.length < s := by
    by_contra hc
    have e1 := congrArg (fun a : E => a 1) eq
    simp only [strandPoint, sideCurve_of_le x (p := !₂[_, s, _]) (by simpa using not_lt.1 hc),
      rowLeg_apply_one] at e1
    simp at e1
    linarith
  have hcol := sideCurve_column (L := L) x hp (by simpa using hsS) (by
    rw [← strandPoint, eq]
    linarith)
  rw [← strandPoint, eq] at hcol
  obtain ⟨p1, p2⟩ := abs_strandPlace_le m
  obtain ⟨a1, a2⟩ := abs_strandShift_le (sideForward dir x m) he
  obtain ⟨p1', p1''⟩ := abs_le.1 p1
  obtain ⟨a1', a1''⟩ := abs_le.1 a1
  set u := (strandPlace m).1 + (strandShift (sideForward dir x m) e).1 with hu'
  set v := (strandPlace m).2 + (strandShift (sideForward dir x m) e).2 with hv'
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at hcol
  have key : ∀ n : ℕ, ∀ a : ℝ, |a| ≤ 1 / 8 →
      16 * (L'.idxOf (c, true) : ℝ) + 3 / 40 * y.1.re = 16 * n + a → n = L'.idxOf (c, true) := by
    intro n a ha he'
    obtain ⟨b0, b1⟩ := abs_le.1 ha
    rcases lt_trichotomy n (L'.idxOf (c, true)) with g | g | g
    · have : (n : ℝ) + 1 ≤ L'.idxOf (c, true) := by exact_mod_cast g
      linarith
    · exact g
    · have : (L'.idxOf (c, true) : ℝ) + 1 ≤ n := by exact_mod_cast g
      linarith
  obtain ⟨d, b⟩ := x
  by_cases g : s ≤ archHeight L'
  · simp only [g, if_true] at hcol
    have e0 := congrArg (fun a : E => a 0) hcol
    have e1 := congrArg (fun a : E => a 1) hcol
    have e2 := congrArg (fun a : E => a 2) hcol
    simp [archCoord] at e0 e1 e2
    have hn := key (L'.idxOf (d, b)) u (abs_le.2 ⟨by linarith, by linarith⟩) e0
    have hxc : (d, b) = (c, true) := (List.idxOf_inj (h.mem_cap _)).1 hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxc
    refine ⟨rfl, by simp; linarith, e2, ?_⟩
    rw [(h.columnLength_eq d v y.2).1]
    linarith
  simp only [g, if_false] at hcol
  cases b
  · rw [if_neg (h.odd d), h.next d, Nat.add_sub_cancel] at hcol
    have e0 := congrArg (fun a : E => a 0) hcol
    have e1 := congrArg (fun a : E => a 1) hcol
    have e2 := congrArg (fun a : E => a 2) hcol
    simp [archCoord] at e0 e1 e2
    have hn := key (L'.idxOf (d, true)) (-u) (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    obtain rfl : d = c := congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 hn)
    refine ⟨rfl, by simp; linarith, e2, ?_⟩
    rw [(h.columnLength_eq d v y.2).2]
    linarith
  · rw [if_pos (h.even d)] at hcol
    have e0 := congrArg (fun a : E => a 0) hcol
    simp [archCoord] at e0
    have hn := key (L'.idxOf (d, true) + 1) (-u) (abs_le.2 ⟨by linarith, by linarith⟩)
      (by push_cast; linarith)
    have := h.even c
    have := h.even d
    omega

/-- The point of a strand at the length of an arch point is that point. -/
theorem strandPoint_columnLength (h : IsPairedRow L L') {x : σ × Bool} {m : Fin 4} {e : ℂ}
    (he : ‖e‖ ≤ 1) {y : ℂ × ℝ} (hy : |y.2| ≤ 2)
    (h0 : 3 / 40 * y.1.re = (if x.2 then 1 else -1) *
      ((strandPlace m).1 + (strandShift (sideForward dir x m) e).1))
    (h2 : -(3 / 40 * y.1.im) = (strandPlace m).2 + (strandShift (sideForward dir x m) e).2) :
    columnLength L' x ((strandPlace m).2 + (strandShift (sideForward dir x m) e).2) y.2 ∈
        strandSpan L' ∧
      strandPoint L L' dir x m
        (columnLength L' x ((strandPlace m).2 + (strandShift (sideForward dir x m) e).2) y.2) e =
      archCoord L' (L'.idxOf (x.1, true)) y := by
  have h25 := twentyFive_le_stepStart L'.length
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  obtain ⟨a1, a2⟩ := abs_strandShift_le (sideForward dir x m) he
  obtain ⟨p1, p2⟩ := abs_strandPlace_le m
  obtain ⟨hv, hv'⟩ := abs_le.1 ((abs_add_le _ _).trans (add_le_add p2 a2))
  obtain ⟨hu, hu'⟩ := abs_le.1 hy
  obtain ⟨d, b⟩ := x
  set v := (strandPlace m).2 + (strandShift (sideForward dir (d, b) m) e).2 with hvdef
  set u := (strandPlace m).1 + (strandShift (sideForward dir (d, b) m) e).1 with hudef
  have hspan : columnLength L' (d, b) v y.2 ∈ strandSpan L' := by
    cases b
    · rw [(h.columnLength_eq d v y.2).2]; exact ⟨by linarith, by linarith⟩
    · rw [(h.columnLength_eq d v y.2).1]; exact ⟨by linarith, by linarith⟩
  refine ⟨hspan, ?_⟩
  have hp := strandArg_mem (L' := L') (dir := dir) (d, b) m he hspan
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf (d, b)) (show |u| ≤ 1 / 8 from
    (abs_add_le _ _).trans (by linarith))
  have hs : stepStart L'.length < columnLength L' (d, b) v y.2 := by
    cases b
    · rw [(h.columnLength_eq d v y.2).2]; linarith
    · rw [(h.columnLength_eq d v y.2).1]; linarith
  set s := columnLength L' (d, b) v y.2 with hsdef
  set r := archRadius (L'.idxOf (d, b)) u with hr
  change sideCurve L L' (d, b) _ = _
  rw [sideCurve, if_neg (by simpa using hs)]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  rw [← hudef, ← hvdef, ← hr, archSign]
  cases b
  · simp only [Bool.false_eq_true, if_false] at h0
    rw [(h.columnLength_eq d v y.2).2] at hsdef
    have ht : -1 * ((s - archHeight L') / r) ≤ -1 := by
      rw [neg_one_mul, neg_le_neg_iff, one_le_div (by linarith)]
      linarith
    rw [if_neg (h.odd d), archPoint, archTurn_of_le_neg_one ht, archRise_of_le_neg_one ht]
    have er : r = 8 + u := by rw [hr, archRadius, if_neg (h.odd d)]
    have := h.even d
    have hd : L'.idxOf (d, true) = 2 * (L'.idxOf (d, false) / 2) := by
      rw [h.next d]; omega
    ext i
    fin_cases i <;>
      simp [archCoord, archCentre, hd, er, mul_div_cancel₀ _ (show (8 + u : ℝ) ≠ 0 by linarith)] <;>
      linarith
  · simp only [if_true] at h0
    rw [(h.columnLength_eq d v y.2).1] at hsdef
    have ht : 1 * ((s - archHeight L') / r) ≤ -1 := by
      rw [one_mul, div_le_iff₀ (by linarith)]
      linarith
    rw [if_pos (h.even d), archPoint, archTurn_of_le_neg_one ht, archRise_of_le_neg_one ht]
    have er : r = 8 - u := by rw [hr, archRadius, if_pos (h.even d)]
    have := archCentre_sub_eight (h.even d)
    ext i
    fin_cases i <;>
      simp [archCoord, er, mul_div_cancel₀ _ (show (8 - u : ℝ) ≠ 0 by linarith)] <;> linarith

/-- The two sides of a pair carry the same strands over their arch. -/
theorem IsPairedRow.strandPoint_rev (h : IsPairedRow L L') (c : σ) (m : Fin 4) {s : ℝ}
    (hs : stepStart L'.length < s) (hs' : s < 2 * archHeight L' - stepStart L'.length) (e : ℂ) :
    strandPoint L L' dir (c, false) m.rev (2 * archHeight L' - s) e =
      strandPoint L L' dir (c, true) m s e := by
  have hu : (strandShift (sideForward dir (c, false) m.rev) e).1 =
      -(strandShift (sideForward dir (c, true) m) e).1 := by
    simp [sideForward, strandShift]
    cases dir m <;> simp
  have hv : (strandShift (sideForward dir (c, false) m.rev) e).2 =
      (strandShift (sideForward dir (c, true) m) e).2 := rfl
  have hc : archCentre (L'.idxOf (c, false)) = archCentre (L'.idxOf (c, true)) := by
    have := h.even c
    simp only [archCentre, h.next c,
      show (L'.idxOf (c, true) + 1) / 2 = L'.idxOf (c, true) / 2 by omega]
  simp only [strandPoint, sideCurve, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val, (strandPlace_rev m).1, (strandPlace_rev m).2, hu, hv, archSign, h.even c,
    h.odd c, if_true, if_false, hc]
  rw [if_neg (by linarith), if_neg (by linarith)]
  simp only [archRadius, h.even c, h.odd c, if_true, if_false]
  have e1 : 8 + (-(strandPlace m).1 + -(strandShift (sideForward dir (c, true) m) e).1) =
      8 - ((strandPlace m).1 + (strandShift (sideForward dir (c, true) m) e).1) := by ring
  rw [e1]
  congr 1
  ring

/-- The cross section of the strands in an arch. -/
def holeSet : Set ℂ :=
  {z | ∃ m : Fin 4, (3 / 40 * z.re - (strandPlace m).1) ^ 2 +
    (-(3 / 40 * z.im) - (strandPlace m).2) ^ 2 < tubeRadius ^ 2}

theorem holeSet_subset : holeSet ⊆ ball 0 (1 / 2) := by
  rintro z ⟨m, hm⟩
  have hc := (strandPlace_circle m).2
  rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply]
  rw [tubeRadius] at hm
  nlinarith [sq_nonneg (3 / 40 * z.re - (strandPlace m).1 - (strandPlace m).1 * (4 / 25)),
    sq_nonneg (-(3 / 40 * z.im) - (strandPlace m).2 - (strandPlace m).2 * (4 / 25))]

/-- The disc coordinates in a tube of a point that has them in the cross section. -/
theorem exists_strandShift (up : Bool) (a b : ℝ) :
    ∃ e : ℂ, strandShift up e = (a, b) ∧ ‖e‖ ^ 2 * tubeRadius ^ 2 = a ^ 2 + b ^ 2 := by
  refine ⟨⟨(if up then -1 else 1) * a / tubeRadius, b / tubeRadius⟩, ?_, ?_⟩
  · cases up <;> simp [strandShift, tubeRadius] <;> constructor <;> ring
  · rw [Complex.sq_norm, Complex.normSq_apply]
    cases up <;> simp [tubeRadius] <;> ring

theorem norm_strandShift (up : Bool) (e : ℂ) :
    (strandShift up e).1 ^ 2 + (strandShift up e).2 ^ 2 = ‖e‖ ^ 2 * tubeRadius ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases up <;> simp [strandShift] <;> ring

/-- Ribbon tubes stay near their arc. -/
theorem abs_ribbonTube_sub_le (γ : ℝ → E) (s : ℝ) {e : ℂ} (he : ‖e‖ ≤ 1) (i : Fin 3) :
    |ribbonTube γ (s, e) i - γ s i| ≤ 1 / 125 := by
  have h1 := (Complex.abs_re_le_norm e).trans he
  have h2 := (Complex.abs_im_le_norm e).trans he
  have hn : ∀ w : E, |shadowNormal w i| ≤ 1 := fun w => by
    have hq : √(w 0 ^ 2 + w 1 ^ 2) ≥ |w 0| ∧ √(w 0 ^ 2 + w 1 ^ 2) ≥ |w 1| :=
      ⟨Real.abs_le_sqrt (by nlinarith), Real.abs_le_sqrt (by nlinarith)⟩
    fin_cases i <;> simp [shadowNormal, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] <;>
      first
        | exact inv_mul_le_one_of_le₀ hq.2 (Real.sqrt_nonneg _)
        | exact inv_mul_le_one_of_le₀ hq.1 (Real.sqrt_nonneg _)
  have hz : |(!₂[(0 : ℝ), 0, 1] : E) i| ≤ 1 := by fin_cases i <;> simp
  have e1 : ribbonTube γ (s, e) i - γ s i = tubeRadius * e.re * shadowNormal (deriv γ s) i +
      tubeRadius * e.im * (!₂[(0 : ℝ), 0, 1] : E) i := by
    simp only [ribbonTube, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, tubeRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 250)]
  nlinarith [hn (deriv γ s), abs_nonneg e.re, abs_nonneg e.im,
    abs_nonneg (shadowNormal (deriv γ s) i), abs_nonneg ((!₂[(0 : ℝ), 0, 1] : E) i),
    mul_le_mul h1 (hn (deriv γ s)) (abs_nonneg _) zero_le_one,
    mul_le_mul h2 hz (abs_nonneg _) zero_le_one]

/-- A block point is below the sorting. -/
theorem blockPoint_lt (B : BlockArcs) (a : Fin 10) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) {e : ℂ}
    (he : ‖e‖ ≤ 1) (p : ℕ) :
    (blockShift p + ribbonTube (B.arc a) (s, e)) 1 < 24 := by
  have h1 := abs_le.1 (abs_ribbonTube_sub_le (B.arc a) s he 1)
  have h2 : B.arc a s 1 ≤ 47 / 2 := by
    rcases le_or_gt s 0 with g | g
    · rw [B.arc_before a s g]; simp; linarith [hs.1]
    rcases le_or_gt 1 s with g' | g'
    · rw [B.arc_after a s g']; simp; linarith [hs.2]
    · linarith [(B.arc_mem a s ⟨g.le, g'.le⟩).2.1.2]
  simp [blockShift]
  linarith

end Strands

variable {σ : Type} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : Fin 4 → Bool} {ν : Type*}
  {place : ν → ℕ} {B : ν → BlockArcs} {side : ν → Fin 5 → σ × Bool} {K : Link}
  {tube : Fin K.numComponents → ℝ × ℂ → E} {ring : σ → Fin K.numComponents}
  {comp : (σ × Bool) × Fin 4 → Fin K.numComponents}

/-- The tubes of strands in the window of an arch. -/
theorem IsPicturedTubes.exists_strand_of_archCoord
    (T : IsPicturedTubes L L' dir place B side K tube ring comp) (h : IsPairedRow L L') {c : σ}
    {y : ℂ × ℝ} (hy : y ∈ archWindow) {j : Fin K.numComponents} (hj : j ∉ range ring)
    {b : Circle} {e : ℂ} (he : ‖e‖ ≤ 1)
    (eq : sphereTube tube j (b, e) = toSphereThree (archCoord L' (L'.idxOf (c, true)) y)) :
    ∃ x m, x.1 = c ∧ comp (x, m) = j ∧
      3 / 40 * y.1.re = (if x.2 then 1 else -1) *
        ((strandPlace m).1 + (strandShift (sideForward dir x m) e).1) ∧
      -(3 / 40 * y.1.im) = (strandPlace m).2 + (strandShift (sideForward dir x m) e).2 := by
  have eq' : onSolidTorus (tube j) (b, e) = archCoord L' (L'.idxOf (c, true)) y :=
    toSphereThree_injective eq
  rcases T.cover j hj b e he with ⟨x, m, hc, s, hs, hp⟩ | ⟨ξ, a, -, s, hs, hp⟩
  · obtain ⟨h1, h2, h3, -⟩ := strandPoint_eq_archCoord h hs he hy (hp.symm.trans eq')
    exact ⟨x, m, h1, hc, h2, h3⟩
  · have hlow := blockPoint_lt (B ξ) a hs he (place ξ)
    rw [← hp, eq'] at hlow
    have hre := abs_le.1 ((Complex.abs_im_le_norm y.1).trans hy.1)
    have hu := abs_le.1 hy.2
    simp [archCoord, joinHeight] at hlow
    linarith [twentyFive_le_stepStart L'.length]

/-- **The arch system of a picture.** -/
def IsPicturedTubes.archSystem (T : IsPicturedTubes L L' dir place B side K tube ring comp)
    (h : IsPairedRow L L') : ArchSystem K σ where
  tube := tube
  ring := ring
  injective_ring := T.injective_ring
  arch c := archCoord L' (L'.idxOf (c, true))
  isOpenEmbedding_arch c := isOpenEmbedding_archCoord L' _
  injOn_arch c c' x hx x' hx' e := by
    have hre := abs_le.1 ((Complex.abs_re_le_norm x.1).trans hx.1)
    have hre' := abs_le.1 ((Complex.abs_re_le_norm x'.1).trans hx'.1)
    have e0 := congrArg (fun a : E => a 0) e
    simp [archCoord] at e0
    have hq : L'.idxOf (c, true) = L'.idxOf (c', true) := by
      rcases lt_trichotomy (L'.idxOf (c, true)) (L'.idxOf (c', true)) with g | g | g
      · have : (L'.idxOf (c, true) : ℝ) + 1 ≤ L'.idxOf (c', true) := by exact_mod_cast g
        linarith
      · exact g
      · have : (L'.idxOf (c', true) : ℝ) + 1 ≤ L'.idxOf (c, true) := by exact_mod_cast g
        linarith
    obtain rfl : c = c' := congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 hq)
    exact ⟨rfl, (isOpenEmbedding_archCoord L' _).injective e⟩
  ring_tube c b e he := congrArg toSphereThree (T.ring_tube c b e he)
  holes _ := holeSet
  holes_subset _ := holeSet_subset
  mem_strand_iff c y hy := by
    constructor
    · rintro ⟨j, hj, ⟨b, e⟩, he, eq⟩
      obtain ⟨x, m, -, -, h2, h3⟩ := T.exists_strand_of_archCoord h hy hj he.le eq
      have hn : ‖e‖ ^ 2 * tubeRadius ^ 2 < tubeRadius ^ 2 := by
        have := norm_nonneg e
        have : (0 : ℝ) < tubeRadius ^ 2 := by simp [tubeRadius]
        have : ‖e‖ ^ 2 < 1 := by nlinarith [he]
        nlinarith
      rw [← norm_strandShift (sideForward dir x m) e] at hn
      obtain ⟨d, b'⟩ := x
      cases b'
      · simp only [Bool.false_eq_true, if_false] at h2
        refine ⟨m.rev, ?_⟩
        rw [(strandPlace_rev m).1, (strandPlace_rev m).2, h2, h3]
        calc _ = (strandShift (sideForward dir (d, false) m) e).1 ^ 2 +
              (strandShift (sideForward dir (d, false) m) e).2 ^ 2 := by ring
          _ < _ := hn
      · simp only [if_true] at h2
        refine ⟨m, ?_⟩
        rw [h2, h3]
        calc _ = (strandShift (sideForward dir (d, true) m) e).1 ^ 2 +
              (strandShift (sideForward dir (d, true) m) e).2 ^ 2 := by ring
          _ < _ := hn
    · rintro ⟨m, hm⟩
      obtain ⟨e, he, hn⟩ := exists_strandShift (sideForward dir (c, true) m)
        (3 / 40 * y.1.re - (strandPlace m).1) (-(3 / 40 * y.1.im) - (strandPlace m).2)
      have he1 : ‖e‖ < 1 := by
        rw [← hn] at hm
        by_contra hge
        have := one_le_pow₀ (n := 2) (not_lt.1 hge)
        nlinarith [sq_nonneg tubeRadius]
      obtain ⟨hs, hpt⟩ := strandPoint_columnLength (dir := dir) (x := (c, true)) (m := m) h he1.le
        hy.2 (by simp [he]) (by simp [he])
      obtain ⟨b, hb⟩ := T.side_tube (c, true) m _ hs e he1.le
      exact ⟨_, T.comp_notMem _, (b, e), he1, congrArg toSphereThree (hb.trans hpt)⟩
  mem_strandBoundary c y hy j hj b a eq := by
    obtain ⟨x, m, rfl, hc, h2, h3⟩ :=
      T.exists_strand_of_archCoord h hy hj (Circle.norm_coe a).le eq
    refine ⟨?_, fun u hu => ?_⟩
    · have hn := norm_strandShift (sideForward dir x m) (a : ℂ)
      rw [Circle.norm_coe] at hn
      have hc := (strandPlace_circle m).2
      have hx : (3 / 40 * y.1.re) ^ 2 =
          ((strandPlace m).1 + (strandShift (sideForward dir x m) (a : ℂ)).1) ^ 2 := by
        rw [h2]; cases x.2 <;> simp <;> ring
      have hi : (3 / 40 * y.1.im) ^ 2 =
          ((strandPlace m).2 + (strandShift (sideForward dir x m) (a : ℂ)).2) ^ 2 := by
        rw [← h3]; ring
      rw [Complex.norm_def, Real.sqrt_le_left (by norm_num), Complex.normSq_apply]
      rw [tubeRadius] at hn
      nlinarith [sq_nonneg ((strandShift (sideForward dir x m) (a : ℂ)).1 -
        (strandPlace m).1 * (4 / 25)), sq_nonneg ((strandShift (sideForward dir x m) (a : ℂ)).2 -
        (strandPlace m).2 * (4 / 25))]
    · obtain ⟨hs, hpt⟩ := strandPoint_columnLength (dir := dir) (x := x) (m := m) h
        (Circle.norm_coe a).le (y := (y.1, u)) hu h2 h3
      obtain ⟨b', hb'⟩ := T.side_tube x m _ hs a (Circle.norm_coe a).le
      exact ⟨b', hc ▸ congrArg toSphereThree (hb'.trans hpt)⟩

end Canon.CraneYetter

end
