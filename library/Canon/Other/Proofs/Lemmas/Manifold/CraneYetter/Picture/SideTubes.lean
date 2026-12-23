import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Arches

/-!
# The tubes of the strands along the sides

Along a side the tube of a strand has constant offsets in the disc of the side: the real axis of a
cross section is to the left of the way the strand is run, the imaginary one towards the eye. The
coordinates of a side are smooth and, seen from the eye, never fold, so these are tubes; the two
sides of a pair give the same tube over the arch.

## Main definitions

* `Canon.CraneYetter.sideStrand`, `Canon.CraneYetter.strandOffset`: a strand along a side and
  the coordinates of its tube.

## Main results

* `Canon.CraneYetter.exists_hasFDerivAt_sideCurve`: the coordinates do not fold;
* `Canon.CraneYetter.IsPairedRow.strandPoint_meet`: how two such tubes meet.
-/

open Set Real Topology Filter
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

open ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type*} [DecidableEq β] {L L' : List β}

/-- Below the middle of the arches a side is its leg. -/
theorem sideCurve_eq_rowLeg (hp : L.Perm L') (x : β) {p : E} (h0 : |p 0| ≤ 1 / 8)
    (h1 : p 1 ≤ archHeight L' - archRadius (L'.idxOf x) (p 0)) :
    sideCurve L L' x p = rowLeg L L' x (p 1) (p 0) (p 2) := by
  rcases le_or_gt (p 1) (stepStart L'.length) with hs | hs
  · exact sideCurve_of_le x hs
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) h0
  rw [sideCurve, if_neg (not_le.2 hs),
    rowLeg_eq_legPoint x ((twentyFive_le_stepStart _).trans hs.le)]
  unfold archSign
  by_cases he : L'.idxOf x % 2 = 0
  · rw [legPoint_eq_archPoint_left hp he h0 hs.le (by linarith), if_pos he, one_mul, ← neg_div,
      neg_sub]
  · have hh : archHeight L' - archRadius (L'.idxOf x) (p 0) *
        ((archHeight L' - p 1) / archRadius (L'.idxOf x) (p 0)) = p 1 := by
      rw [mul_div_cancel₀ _ (by linarith), sub_sub_cancel]
    have key := legPoint_eq_archPoint_right hp he
      (t := (archHeight L' - p 1) / archRadius (L'.idxOf x) (p 0)) (u := p 0) (v := p 2)
      (by rw [one_le_div (by linarith)]; linarith) (by rw [hh]; exact hs.le)
    rw [hh] at key
    rw [key, if_neg he, neg_one_mul, ← neg_div, neg_sub]

/-- Near every point of its domain a side is either its leg or on its arch. -/
theorem sideCurve_eventuallyEq (hp : L.Perm L') (x : β) {p : E} (hpd : p ∈ sideDomain L') :
    (sideCurve L L' x =ᶠ[𝓝 p] fun q => rowLeg L L' x (q 1) (q 0) (q 2)) ∨
      sideCurve L L' x =ᶠ[𝓝 p] fun q => archPoint (archCentre (L'.idxOf x)) (archHeight L')
        (archRadius (L'.idxOf x) (q 0)) (q 2)
        (archSign L' x * ((q 1 - archHeight L') / archRadius (L'.idxOf x) (q 0))) := by
  have hc : ∀ i, ContinuousAt (fun q : E => q i) p := fun i =>
    (PiLp.continuous_apply 2 _ i).continuousAt
  rcases lt_or_ge (p 1) (archHeight L' - 65 / 8) with h | h
  · left
    filter_upwards [(hc 1).eventually (eventually_lt_nhds h),
      (isOpen_sideDomain L').mem_nhds hpd] with q hq hqd
    exact sideCurve_eq_rowLeg hp x hqd.1.le
      (by linarith [(archRadius_mem (L'.idxOf x) hqd.1.le).2])
  · right
    filter_upwards [(hc 1).eventually (eventually_gt_nhds
      (show stepStart L'.length < p 1 by simp only [archHeight] at h; linarith))] with q hq
    rw [sideCurve, if_neg (not_le.2 hq)]

theorem contDiff_archRadius (n : ℕ) : ContDiff ℝ ∞ (archRadius n) := by
  unfold archRadius
  split_ifs <;> fun_prop

theorem contDiffAt_sideCurve (hp : L.Perm L') (x : β) {p : E} (hpd : p ∈ sideDomain L') :
    ContDiffAt ℝ ∞ (sideCurve L L' x) p := by
  have hc : ∀ i, ContDiff ℝ ∞ (fun q : E => q i) := fun i => contDiff_piLp_apply 2
  rcases sideCurve_eventuallyEq (L := L) hp x hpd with e | e <;>
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
  · have h1 := contDiff_legLift (L := L) (L' := L') x
    have hs := contDiff_slideShare
    refine contDiffAt_piLp' 2 fun i => ?_
    fin_cases i <;> simp [rowLeg] <;> fun_prop
  · have hr : archRadius (L'.idxOf x) (p 0) ≠ 0 := by
      linarith [(archRadius_mem (L'.idxOf x) hpd.1.le).1]
    have hR := contDiff_archRadius (L'.idxOf x)
    have ht : ContDiffAt ℝ ∞
        (fun q : E => archSign L' x * ((q 1 - archHeight L') / archRadius (L'.idxOf x) (q 0))) p :=
      contDiffAt_const.mul (((hc 1).contDiffAt.sub contDiffAt_const).div
        (hR.comp (hc 0)).contDiffAt hr)
    have hT := contDiff_archTurn.contDiffAt.comp p ht
    have hU := contDiff_archRise.contDiffAt.comp p ht
    have hRq := (hR.comp (hc 0)).contDiffAt (x := p)
    refine contDiffAt_piLp' 2 fun i => ?_
    fin_cases i <;> simp [archPoint]
    exacts [contDiffAt_const.add (hRq.mul hT), contDiffAt_const.add (hRq.mul hU),
      (hc 2).contDiffAt]

/-- **The coordinates along a side do not fold**: a unit towards the eye is one, the other disc
coordinate stays in the plane, and seen from the eye it and the way along the side span a pair
that is clockwise. -/
theorem exists_hasFDerivAt_sideCurve (hp : L.Perm L') (x : β) {p : E} (hpd : p ∈ sideDomain L') :
    ∃ D : E →L[ℝ] E, HasFDerivAt (sideCurve L L' x) D p ∧ D !₂[0, 0, 1] = !₂[0, 0, 1] ∧
      D !₂[1, 0, 0] 2 = 0 ∧
      0 < D !₂[0, 1, 0] 1 * D !₂[1, 0, 0] 0 - D !₂[0, 1, 0] 0 * D !₂[1, 0, 0] 1 := by
  have hd := (contDiffAt_sideCurve (L := L) hp x hpd).differentiableAt (by simp)
  refine ⟨fderiv ℝ (sideCurve L L' x) p, hd.hasFDerivAt, ?_⟩
  set D := fderiv ℝ (sideCurve L L' x) p
  -- derivatives along lines of a function that agrees with the coordinates
  have line : ∀ {F : E → E}, sideCurve L L' x =ᶠ[𝓝 p] F → ∀ (w : E) (i : Fin 3) {d : ℝ},
      HasDerivAt (fun s : ℝ => F (p + s • w) i) d 0 → D w i = d := fun {F} e w i {d} h => by
    have hw : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have h1 := (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (f := sideCurve L L' x p) i
      ).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by simp))
        (by simp)
    refine h1.unique (h.congr_of_eventuallyEq ?_)
    have hlim : Tendsto (fun s : ℝ => p + s • w) (𝓝 0) (𝓝 p) := by
      simpa using hw.continuousAt.tendsto
    exact (hlim.eventually e).mono fun s hs => congrArg (fun q : E => q i) hs
  rcases sideCurve_eventuallyEq (L := L) hp x hpd with e | e
  · set g := fun h : ℝ => rowLeg L L' x h 0 0
    have hg : ∀ i, HasDerivAt (fun h => g h i) (deriv g (p 1) i) (p 1) := fun i => by
      simpa [Function.comp_def] using (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (f := g (p 1)) i
        ).hasFDerivAt.comp_hasDerivAt (p 1)
          ((contDiff_rowLeg x 0 0).differentiable (by simp) (p 1)).hasDerivAt
    have gen : ∀ a b c : ℝ, D !₂[a, b, c] = b • deriv g (p 1) + !₂[a, 0, c] := fun a b c => by
      ext i
      refine line e _ i ?_
      have h1 : HasDerivAt (fun s : ℝ => p 1 + s * b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (p 1)
      have h2 : ∀ q a : ℝ, HasDerivAt (fun s : ℝ => q + s * a) a 0 := fun q a => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add q
      have h3 := (hg i).comp_of_eq (0 : ℝ) h1 (by simp)
      refine ((h3.add (h2 ((!₂[p 0, 0, p 2] : E) i) ((!₂[a, 0, c] : E) i))).congr_of_eventuallyEq
        (.of_forall fun s => ?_)).congr_deriv ?_
      · fin_cases i <;> simp [g, rowLeg]
      · simp [mul_comm b]
    have h11 : deriv g (p 1) 1 = 1 := by
      have := hg 1
      simp only [g, rowLeg_apply_one] at this
      exact this.unique (hasDerivAt_id' (p 1))
    refine ⟨?_, ?_, ?_⟩ <;> simp [gen, h11]
  · set r := archRadius (L'.idxOf x) (p 0) with hr
    set ε := archSign L' x
    set t := ε * ((p 1 - archHeight L') / r) with ht
    have hr0 : 0 < r := by linarith [(archRadius_mem (L'.idxOf x) hpd.1.le).1]
    have hT := (contDiff_archTurn.differentiable (by simp) t).hasDerivAt
    have hU := (contDiff_archRise.differentiable (by simp) t).hasDerivAt
    have hrad : HasDerivAt (archRadius (L'.idxOf x)) (-ε) (p 0) := by
      unfold archRadius ε archSign
      split_ifs
      · exact (hasDerivAt_id' (p 0)).const_sub 8
      · simpa using (hasDerivAt_id' (p 0)).const_add 8
    have hε : ε * ε = 1 := by
      rcases (abs_eq (zero_le_one' ℝ)).1 (abs_archSign (L' := L') x) with h | h <;>
        simp [ε, h]
    have gen : ∀ a b c : ℝ, D !₂[a, b, c] =
        !₂[-ε * a * archTurn t + r * (deriv archTurn t *
              (ε * ((b * r - (p 1 - archHeight L') * (-ε * a)) / r ^ 2))),
          -ε * a * archRise t + r * (deriv archRise t *
              (ε * ((b * r - (p 1 - archHeight L') * (-ε * a)) / r ^ 2))), c] := fun a b c => by
      have h2 : ∀ q a : ℝ, HasDerivAt (fun s : ℝ => q + s * a) a 0 := fun q a => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add q
      have h0 : HasDerivAt (fun s : ℝ => archRadius (L'.idxOf x) (p 0 + s * a)) (-ε * a) 0 :=
        hrad.comp_of_eq (0 : ℝ) (h2 (p 0) a) (by simp)
      have h1 : HasDerivAt (fun s : ℝ => ε * ((p 1 + s * b - archHeight L') /
          archRadius (L'.idxOf x) (p 0 + s * a)))
          (ε * ((b * r - (p 1 - archHeight L') * (-ε * a)) / r ^ 2)) 0 := by
        simpa using (((h2 (p 1) b).sub_const (archHeight L')).fun_div h0
          (by simpa using hr0.ne')).const_mul ε
      have hT' := (h0.fun_mul (hT.comp_of_eq (0 : ℝ) h1 (by simp [t, r]))).const_add
        (archCentre (L'.idxOf x))
      have hU' := (h0.fun_mul (hU.comp_of_eq (0 : ℝ) h1 (by simp [t, r]))).const_add
        (archHeight L')
      ext i
      refine line e _ i ?_
      fin_cases i <;> simp [archPoint]
      exacts [by simpa [← hr, ← ht, Function.comp_def] using hT',
        by simpa [← hr, ← ht, Function.comp_def] using hU', by simpa using h2 0 c]
    refine ⟨by simp [gen], by simp [gen], ?_⟩
    simp only [gen, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine lt_of_lt_of_eq (cross_arch_pos t) ?_
    field_simp
    linear_combination r ^ 2 * (archTurn t * deriv archRise t - deriv archTurn t * archRise t) * hε

variable {σ : Type*} [DecidableEq σ] {L L' : List (σ × Bool)}

/-- The coordinates in its side of a point of the tube of a strand. -/
def strandOffset (dir : Fin 4 → Bool) (x : σ × Bool) (m : Fin 4) (s : ℝ) (e : ℂ) : E :=
  !₂[(strandPlace m).1 + (strandShift (sideForward dir x m) e).1, s,
    (strandPlace m).2 + (strandShift (sideForward dir x m) e).2]

omit [DecidableEq σ] in
/-- A point of the tube of a strand lies a shift to the left of the way it is run from it. -/
theorem strandShift_eq (up : Bool) (e : ℂ) :
    strandShift up e = (-(dirSign up * (tubeRadius * e.re)), tubeRadius * e.im) := by
  cases up <;> simp [strandShift, dirSign]

/-- A strand along its side. -/
def sideStrand (L L' : List (σ × Bool)) (x : σ × Bool) (m : Fin 4) (s : ℝ) : E :=
  sideCurve L L' x !₂[(strandPlace m).1, s, (strandPlace m).2]

variable {dir : Fin 4 → Bool}

theorem strandPoint_zero (x : σ × Bool) (m : Fin 4) (s : ℝ) :
    strandPoint L L' dir x m s 0 = sideStrand L L' x m s := by
  simp [strandPoint, strandShift_eq, sideStrand]

theorem abs_tube_offset {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) :
    |tubeRadius * z.re| ≤ 3 / 500 ∧ |tubeRadius * z.im| ≤ 3 / 500 := by
  have h1 := (Complex.abs_re_le_norm z).trans hz
  have h2 := (Complex.abs_im_le_norm z).trans hz
  simp only [tubeRadius, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 250)]
  constructor <;> linarith

omit [DecidableEq σ] in
theorem strandOffset_mem (x : σ × Bool) (m : Fin 4) {s : ℝ} (hs : s ∈ strandSpan L') {z : ℂ}
    (hz : ‖z‖ ≤ 3 / 2) : strandOffset dir x m s z ∈ sideDomain L' := by
  obtain ⟨a0, a1⟩ := abs_strandPlace_le m
  obtain ⟨b0, b1⟩ := abs_tube_offset hz
  refine ⟨?_, by simpa [strandOffset, strandShift_eq] using hs.2, ?_⟩
  · simp only [strandOffset, strandShift_eq, Matrix.cons_val_zero]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, show |dirSign (sideForward dir x m)| = 1 by
      cases sideForward dir x m <;> simp [dirSign], one_mul]
    linarith
  · simp only [strandOffset, strandShift_eq, Matrix.cons_val]
    exact (abs_add_le _ _).trans_lt (by linarith)

omit [DecidableEq σ] in
/-- The place of a strand and an offset in its disc keep within `31/1000` of the middle. -/
theorem strandOffset_sq_lt (x : σ × Bool) (m : Fin 4) (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) :
    strandOffset dir x m s z 0 ^ 2 + strandOffset dir x m s z 2 ^ 2 < (32 / 1000) ^ 2 := by
  set k := dirSign (sideForward dir x m) with hk
  have hk2 : k * k = 1 := dirSign_mul_self _
  have hzz : (tubeRadius * z.re) ^ 2 + (tubeRadius * z.im) ^ 2 ≤ (3 / 500) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    simp only [tubeRadius]
    nlinarith
  have hc := (strandPlace_circle m).2
  simp only [strandOffset, strandShift_eq, Matrix.cons_val_zero, Matrix.cons_val, ← hk]
  nlinarith [sq_nonneg ((6 / 25) * (strandPlace m).1 + k * (tubeRadius * z.re)),
    sq_nonneg ((6 / 25) * (strandPlace m).2 - tubeRadius * z.im)]

theorem strandPlace_eq_of_near {m m' : Fin 4}
    (h : ((strandPlace m).1 - (strandPlace m').1) ^ 2 +
      ((strandPlace m).2 - (strandPlace m').2) ^ 2 ≤ (3 / 250) ^ 2) : m = m' := by
  revert h
  fin_cases m <;> fin_cases m' <;> norm_num [strandPlace]

omit [DecidableEq σ] in
/-- The disc coordinates tell the strand and the offset. -/
theorem strandOffset_inj {x : σ × Bool} {m m' : Fin 4} {s t : ℝ} {z z' : ℂ} (hz : ‖z‖ ≤ 3 / 2)
    (hz' : ‖z'‖ ≤ 3 / 2) (e : strandOffset dir x m s z = strandOffset dir x m' t z') :
    m = m' ∧ s = t ∧ z = z' := by
  have e0 := congrArg (fun a : E => a 0) e
  have e1 := congrArg (fun a : E => a 1) e
  have e2 := congrArg (fun a : E => a 2) e
  simp [strandOffset, strandShift_eq] at e0 e1 e2
  set k := dirSign (sideForward dir x m)
  set k' := dirSign (sideForward dir x m')
  have hk : k * k = 1 := dirSign_mul_self _
  have hk' : k' * k' = 1 := dirSign_mul_self _
  have hb : ∀ {w : ℂ}, ‖w‖ ≤ 3 / 2 → (tubeRadius * w.re) ^ 2 + (tubeRadius * w.im) ^ 2 ≤
      (3 / 500) ^ 2 := fun {w} hw => by
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    simp only [tubeRadius]
    nlinarith
  obtain rfl : m = m' := strandPlace_eq_of_near (by
    have := hb hz
    have := hb hz'
    rw [show (strandPlace m).1 - (strandPlace m').1 =
        k * (tubeRadius * z.re) - k' * (tubeRadius * z'.re) by linarith,
      show (strandPlace m).2 - (strandPlace m').2 =
        tubeRadius * z'.im - tubeRadius * z.im by linarith]
    nlinarith [sq_nonneg (k * (tubeRadius * z.re) + k' * (tubeRadius * z'.re)),
      sq_nonneg (tubeRadius * z'.im + tubeRadius * z.im)])
  refine ⟨rfl, e1, Complex.ext ?_ ?_⟩
  · simpa [k, k', tubeRadius, dirSign_ne_zero] using e0
  · simpa [tubeRadius] using e2

omit [DecidableEq σ] in
/-- On the other side of a pair the mirrored strand is run the other way. -/
theorem sideForward_other (x : σ × Bool) (m : Fin 4) :
    sideForward dir (x.1, !x.2) m.rev = !sideForward dir x m := by
  obtain ⟨c, b⟩ := x
  cases b <;> simp [sideForward]

section Paired

variable (h : IsPairedRow L L')
include h

/-- Two sides of one pair. -/
theorem IsPairedRow.eq_other {x y : σ × Bool} (hne : x ≠ y)
    (e : L'.idxOf x / 2 = L'.idxOf y / 2) : y = (x.1, !x.2) := by
  obtain ⟨c, b⟩ := x
  obtain ⟨d, b'⟩ := y
  have hc := h.even c
  have hd := h.even d
  have hc' := h.next c
  have hd' := h.next d
  obtain rfl : c = d := by
    have : L'.idxOf (c, true) = L'.idxOf (d, true) := by
      cases b <;> cases b' <;> omega
    exact congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 this)
  cases b <;> cases b' <;> simp_all

/-- Over the arch the two sides of a pair give one tube. -/
theorem IsPairedRow.strandPoint_other (x : σ × Bool) (m : Fin 4) {s : ℝ}
    (h1 : stepStart L'.length < s) (h2 : s < 2 * archHeight L' - stepStart L'.length) (z : ℂ) :
    strandPoint L L' dir x m s z =
      strandPoint L L' dir (x.1, !x.2) m.rev (2 * archHeight L' - s) z := by
  obtain ⟨c, c'⟩ := x
  cases c'
  · simpa using h.strandPoint_rev (dir := dir) c m.rev
      (s := 2 * archHeight L' - s) (by linarith) (by linarith) z
  · exact (h.strandPoint_rev c m h1 h2 z).symm

/-- **How the tubes of strands along sides meet**: only in one cross section, at one point. -/
theorem IsPairedRow.strandPoint_meet {x y : σ × Bool} {m m' : Fin 4} {s t : ℝ}
    (hs : s ∈ strandSpan L') (ht : t ∈ strandSpan L') {z z' : ℂ} (hz : ‖z‖ ≤ 3 / 2)
    (hz' : ‖z'‖ ≤ 3 / 2) (e : strandPoint L L' dir x m s z = strandPoint L L' dir y m' t z') :
    z = z' ∧ ∀ w, strandPoint L L' dir x m s w = strandPoint L L' dir y m' t w := by
  have hxd := strandOffset_mem (dir := dir) x m hs hz
  have hyd := strandOffset_mem (dir := dir) y m' ht hz'
  rcases sideCurve_meet h.perm h.nodup (h.mem x) (h.mem y) hxd hyd e with
    ⟨rfl, ep⟩ | ⟨hne, hpair, h1, -, e0, e1, e2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := strandOffset_inj hz hz' ep
    exact ⟨rfl, fun _ => rfl⟩
  · simp [strandOffset, strandShift_eq] at h1 e0 e1 e2
    have hoth : ∀ w, strandPoint L L' dir x m s w =
        strandPoint L L' dir y m.rev (2 * archHeight L' - s) w := fun w => by
      rw [h.eq_other hne hpair]
      exact h.strandPoint_other x m h1 hs.2 w
    have hsrev : 2 * archHeight L' - s ∈ strandSpan L' := by
      have := twentyFive_le_stepStart L'.length
      have := hs.2
      constructor <;> simp only [archHeight] at * <;> linarith
    have e' : strandOffset dir y m.rev (2 * archHeight L' - s) z = strandOffset dir y m' t z' := by
      have := sideForward_other (dir := dir) x m
      rw [← h.eq_other hne hpair] at this
      ext i
      fin_cases i <;> simp [strandOffset, strandShift_eq, this, strandPlace_rev, dirSign_not] <;>
        linarith
    obtain ⟨rfl, rfl, rfl⟩ := strandOffset_inj hz hz' e'
    exact ⟨rfl, hoth⟩

end Paired

end Canon.CraneYetter

end
