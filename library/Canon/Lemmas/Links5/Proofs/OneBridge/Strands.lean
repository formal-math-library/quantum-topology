/-
The strands of the knot of a one bridge braid.
-/
import Canon.Lemmas.Braid.ConfLoop.SlotConj
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Knot
import Canon.Lemmas.Links5.Proofs.OneBridge.Model
import Canon.Lemmas.Links5.Proofs.OneBridge.Page

/-!
# The strands of the knot of a one bridge braid

The knot of the segment that is closed over the tunnel winds around a great circle.  Its strands
are moved, without meeting each other, to points of a circle that follow the segment, one of which
returns along a chord.

## Main definitions

* `Links5.strandVector m a n i θ`: the strand `i` at the angle `θ`.
* `Links5.movingVector m a n u i θ`: the strand on its way to the circle.

## Main results

* `Links5.isConfLoop_strand`: the strands are a loop of configurations.
* `Links5.movingVector_ne`: the strands do not meet on their way.
* `Links5.isConj_strand`: the holonomy of the strands, up to conjugation.
-/

open Set Real Braid Braid.ClosedBraid FloerLinks.Greene.SolidTorusBraid
open scoped ContDiff

namespace Links5

variable {m : ℕ} {a : ℤ} {n : ℕ}

/-- The strand `i` at the angle `θ`. -/
noncomputable def strandVector (m : ℕ) (a : ℤ) (n : ℕ) (i : Fin (m + 1)) (θ : ℝ) : ℝ × ℝ :=
  braidVector (m + 1) a n (i + θ / (2 * π))

/-- The strands are smooth. -/
theorem contDiff_strandVector (hn : 0 < n) (i : Fin (m + 1)) :
    ContDiff ℝ ∞ (strandVector m a n i) :=
  (contDiff_braidVector m.succ_pos hn).comp
    (contDiff_const.add (contDiff_id.div_const _))

/-- After a turn each strand is where the next one was. -/
theorem strandVector_add_two_pi (i : Fin (m + 1)) (θ : ℝ) :
    strandVector m a n i (θ + 2 * π) = strandVector m a n (finRotate (m + 1) i) θ := by
  have hπ := pi_ne_zero
  have e : (i : ℝ) + (θ + 2 * π) / (2 * π) = i + θ / (2 * π) + 1 := by
    field_simp
    ring
  rw [strandVector, strandVector, e]
  by_cases hi : i = Fin.last m
  · rw [hi, finRotate_last]
    have h := braidVector_add_period (w := m + 1) (a := a) (n := n) m.succ_pos (θ / (2 * π)) 1
    rw [Fin.val_zero, Nat.cast_zero, zero_add, ← h, Fin.val_last]
    congr 1
    push_cast
    ring
  · rw [coe_finRotate_of_ne_last hi]
    congr 1
    push_cast
    ring

/-- Distinct strands do not meet. -/
theorem strandVector_injective (hn : 0 < n) (θ : ℝ) :
    Function.Injective fun i => strandVector m a n i θ := by
  intro i j h
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hij) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij))
  have h1 := braidVector_ne (a := a) m.succ_pos hn (i + θ / (2 * π)) (j := j - i)
    (Nat.sub_pos_of_lt hlt) (by have := j.isLt; omega)
  refine h1 (Eq.trans ?_ h.symm)
  show _ = braidVector (m + 1) a n (j + θ / (2 * π))
  rw [Nat.cast_sub (le_of_lt hlt)]
  congr 1
  ring

/-- **The strands are a loop of configurations.** -/
theorem isConfLoop_strand (hn : 0 < n) : IsConfLoop (finRotate (m + 1))
    (fun i θ => pageRadius (strandVector m a n i θ))
    (fun i θ => pageHeight (strandVector m a n i θ)) where
  contDiff_r i := contDiff_page.1.comp (contDiff_strandVector hn i)
  contDiff_z i := contDiff_page.2.comp (contDiff_strandVector hn i)
  pos _ _ := pageRadius_pos _
  inj θ _ _ h h' := strandVector_injective hn θ (page_injective h h')
  shift_r i θ := by rw [strandVector_add_two_pi]
  shift_z i θ := by rw [strandVector_add_two_pi]

/-! ### The angles of the strands -/

/-- The coordinate along the axis grows with the cosine of the angle. -/
theorem axial_lt {α β : ℝ} (h : cos α < cos β) : axial α < axial β := by
  have hm : 0 < meridHalf := lt_trans (by norm_num) meridHalf_bounds.1
  have hR : meridRadius α < meridRadius β := by
    have := mul_lt_mul_of_pos_left h hm
    rw [meridRadius, meridRadius]
    linarith
  have hR2 : meridRadius α ^ 2 < meridRadius β ^ 2 :=
    pow_lt_pow_left₀ hR (meridRadius_pos α).le two_ne_zero
  have h1 := mul_pos (sub_pos.2 hR2) Manifold3.TunnelOne.offset_bounds.2.1
  rw [axial, axial, div_lt_div_iff₀ (denom_meridRadius_pos α) (denom_meridRadius_pos β),
    Manifold3.TunnelOne.denom, Manifold3.TunnelOne.denom]
  linarith

/-- The angle of the strand `i`, a third of a turn after the angle `θ`. -/
noncomputable def strandAngle (m : ℕ) (a : ℤ) (n : ℕ) (i : Fin (m + 1)) (θ : ℝ) : ℝ :=
  braidAngle (m + 1) a n (i + 1 / 3 + θ / (2 * π))

/-- A third of a turn later. -/
theorem strandVector_third (i : Fin (m + 1)) (θ : ℝ) :
    strandVector m a n i (θ + 2 * π / 3) =
      braidVector (m + 1) a n (i + 1 / 3 + θ / (2 * π)) := by
  have hπ := pi_ne_zero
  rw [strandVector]
  congr 1
  field_simp
  ring

/-- The strands before the return over the tunnel. -/
theorem strandVector_of_lt {i : Fin (m + 1)} {θ : ℝ} (h0 : 0 ≤ θ)
    (h : (i : ℝ) + 1 / 3 + θ / (2 * π) < (m + 1 : ℕ)) :
    strandVector m a n i (θ + 2 * π / 3) =
      (surfaceHeight (strandAngle m a n i θ) (i + 1 / 3 + θ / (2 * π)),
        axial (strandAngle m a n i θ)) := by
  have h1 : (0 : ℝ) ≤ i + 1 / 3 + θ / (2 * π) := by positivity
  rw [strandVector_third, braidVector, braidPlace_eq m.succ_pos (k := 0) (by simpa using h1)
    (by simpa using h)]
  simp [strandAngle]

/-- The last strand stays at the angle of the seam in the last two thirds of the turn. -/
theorem strandAngle_last (hn : 0 < n) {θ : ℝ} (h0 : 2 * π / 3 ≤ θ) (h1 : θ ≤ 2 * π) :
    strandAngle m a n (Fin.last m) θ = seamAngle + longitudeTurns (m + 1) a n * (2 * π) := by
  have hπ := pi_pos
  have e0 : 1 / 3 ≤ θ / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e1 : θ / (2 * π) ≤ 1 := (div_le_one (by positivity)).2 h1
  rw [strandAngle, braidAngle_flat (i := ((m + 1 : ℕ) : ℤ)) (by
    rw [abs_le, Fin.val_last]; push_cast; constructor <;> linarith),
    crossingAngle_last m.succ_pos hn]
  ring

/-- The last strand keeps its coordinate along the axis in the last two thirds of the turn. -/
theorem strandVector_last (hn : 0 < n) {θ : ℝ} (h0 : 2 * π / 3 ≤ θ) (h1 : θ ≤ 2 * π) :
    (strandVector m a n (Fin.last m) (θ + 2 * π / 3)).2 = axial seamAngle := by
  have hπ := pi_pos
  have e0 : 1 / 3 ≤ θ / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e1 : θ / (2 * π) ≤ 1 := (div_le_one (by positivity)).2 h1
  rcases lt_or_ge ((m : ℝ) + 1 / 3 + θ / (2 * π)) (m + 1 : ℕ) with h | h
  · rw [strandVector_of_lt (by linarith) (by rwa [Fin.val_last])]
    exact axial_congr (by rw [strandAngle_last hn h0 h1, cos_add_int_mul_two_pi])
  · rw [strandVector_third, braidVector, Fin.val_last, braidPlace_eq m.succ_pos (k := 1)
      (by push_cast at h ⊢; linarith)
      (by push_cast; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)]
    refine axial_congr ?_
    rw [braidAngle_flat (i := 0) (by
      rw [abs_le]; push_cast at h ⊢; constructor <;> linarith), crossingAngle_zero, cos_neg]

/-! ### The homotopy -/

/-- The strands on their way to the points of the plane that go to the track and to its chord. -/
noncomputable def movingVector (m : ℕ) (a : ℤ) (n : ℕ) (u : ℝ) (i : Fin (m + 1)) (θ : ℝ) : ℝ × ℝ :=
  (1 - u) • strandVector m a n i (θ + 2 * π / 3) +
    u • flatVector (strandAngle m a n i θ) (leave i θ)

/-- The levels of two strands on the way determine the cosines of their angles. -/
theorem cos_eq_of_level {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {α β : ℝ}
    (h : (1 - u) * axial α + u * cos α = (1 - u) * axial β + u * cos β) : cos α = cos β := by
  by_contra hne
  wlog hlt : cos α < cos β generalizing α β
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have h1 := axial_lt hlt
  rcases hu.2.lt_or_eq with h2 | h2
  · nlinarith [hu.1]
  · rw [h2] at h
    linarith

/-- Strands before the return over the tunnel do not meet on their way. -/
theorem movingVector_ne_of_lt (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i j : Fin (m + 1)}
    (hij : i ≠ j) {θ : ℝ} (h0 : 0 ≤ θ) (hi : (i : ℝ) + 1 / 3 + θ / (2 * π) < (m + 1 : ℕ))
    (hj : (j : ℝ) + 1 / 3 + θ / (2 * π) < (m + 1 : ℕ)) (hli : leave i θ = 0)
    (hlj : leave j θ = 0) : movingVector m a n u i θ ≠ movingVector m a n u j θ := by
  intro h
  rw [movingVector, movingVector, strandVector_of_lt h0 hi, strandVector_of_lt h0 hj, hli, hlj,
    flatVector_zero, flatVector_zero, Prod.ext_iff] at h
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
  obtain ⟨h1, h2⟩ := h
  have hc := cos_eq_of_level hu h2
  set T := (j : ℝ) + 1 / 3 + θ / (2 * π) with hT
  have e : (i : ℝ) + 1 / 3 + θ / (2 * π) = T + ((i : ℤ) - (j : ℤ) : ℤ) := by
    rw [hT]
    push_cast
    ring
  have hT0 : 0 < T := by positivity
  have hpos : 0 < holeFn (strandAngle m a n j θ) T :=
    holeFn_braidAngle_pos m.succ_pos hn hT0 hj
  rw [e, surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, heightFactor_congr hc,
    holeFn_congr hc] at h1
  have hP := mul_pos (Real.sqrt_pos.2 (heightFactor_pos (strandAngle m a n j θ) T))
    (Real.sqrt_pos.2 hpos)
  set P := √(heightFactor (strandAngle m a n j θ) T) * √(holeFn (strandAngle m a n j θ) T)
  have hQ : 0 < (1 - u) * P + u := by
    rcases hu.1.eq_or_lt with h3 | h3
    · rw [← h3]; linarith
    · have := mul_nonneg (sub_nonneg.2 hu.2) hP.le
      linarith
  have hs : sin (strandAngle m a n i θ) = sin (strandAngle m a n j θ) :=
    mul_right_cancel₀ hQ.ne' (by linear_combination h1)
  obtain ⟨q, hq⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  rw [strandAngle, strandAngle, e] at hq
  refine braidAngle_ne m.succ_pos hn (d := (i : ℤ) - (j : ℤ)) (fun h => hij (Fin.ext ?_)) ?_ T q hq
  · omega
  · have := i.isLt
    have := j.isLt
    omega

/-- The levels on the way along the chord. -/
theorem flatVector_seam_mem {α : ℝ} (hα : cos α = seamCos) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -7 / 8 < (flatVector α t).2 ∧ (flatVector α t).2 < 7 / 8 := by
  obtain ⟨s1, s2⟩ := seamCos_bounds
  have hk := sqrt_two_sub_cos_pos α
  have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
  have h3 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h4 : 7 / 5 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hX : ((1 - 2 * t) * sin α) ^ 2 ≤ 1 - cos α ^ 2 := by
    rw [← sin_sq, mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    nlinarith [ht.1, ht.2]
  have hX0 := sq_nonneg ((1 - 2 * t) * sin α)
  rw [hα] at hX hk
  simp only [flatVector, hα]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- A strand that stays on the track does not meet the last one during its return. -/
theorem movingVector_ne_last (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i : Fin (m + 1)}
    (hi : i ≠ Fin.last m) {θ : ℝ} (h0 : 2 * π / 3 ≤ θ) (h1 : θ ≤ 2 * π) :
    movingVector m a n u i θ ≠ movingVector m a n u (Fin.last m) θ := by
  have hπ := pi_pos
  have him : (i : ℕ) + 1 < m + 1 := by
    have h2 : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
    have := i.isLt
    omega
  have him' : ((i : ℕ) : ℝ) + 1 + 1 ≤ (m + 1 : ℕ) := by exact_mod_cast him
  have e0 : 1 / 3 ≤ θ / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e1 : θ / (2 * π) ≤ 1 := (div_le_one (by positivity)).2 h1
  have hli : leave i θ = 0 := if_neg hi
  have hll : leave (Fin.last m) θ = chordPart θ := if_pos rfl
  have hang : strandAngle m a n i θ = crossingAngle (m + 1) a n ((i + 1 : ℕ) : ℤ) :=
    braidAngle_flat (by rw [abs_le]; push_cast; constructor <;> linarith)
  have hcl : cos (strandAngle m a n (Fin.last m) θ) = seamCos := by
    rw [strandAngle_last hn h0 h1, cos_add_int_mul_two_pi, cos_seamAngle]
  obtain ⟨f1, f2⟩ := flatVector_seam_mem hcl (chordPart_mem θ)
  obtain ⟨s1, s2⟩ := seamCos_bounds
  intro h
  have h2 := congrArg Prod.snd h
  simp only [movingVector, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
  rw [strandVector_of_lt (by linarith) (by linarith), strandVector_last hn h0 h1, hli, hll,
    flatVector_zero, hang] at h2
  simp only at h2
  obtain ⟨c1, c2⟩ := crossingAngle_spec (w := m + 1) (a := a) hn i.val.succ_pos him
  have hstrict : ∀ x y x' y' : ℝ, x < x' → y < y' → (1 - u) * x + u * y < (1 - u) * x' + u * y' :=
    fun x y x' y' hx hy => by
      rcases hu.2.lt_or_eq with h3 | h3
      · nlinarith [hu.1]
      · rw [h3]; linarith
  by_cases hr : residue a n (i + 1) < residue a n (m + 1)
  · have h3 := c1 hr
    exact (hstrict _ _ _ _ (axial_lt (by rw [cos_seamAngle]; linarith)) (by linarith)).ne h2.symm
  · have h3 := c2 hr
    exact (hstrict _ _ _ _ (axial_lt (by rw [cos_seamAngle]; linarith)) (by linarith)).ne h2

/-- **The strands do not meet on their way.** -/
theorem movingVector_ne (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i j : Fin (m + 1)}
    (hij : i ≠ j) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    movingVector m a n u i θ ≠ movingVector m a n u j θ := by
  wlog hi : i ≠ Fin.last m generalizing i j
  · rw [not_not] at hi
    exact (this hij.symm (hi ▸ hij.symm)).symm
  have hπ := pi_pos
  have e1 : θ / (2 * π) ≤ 1 := (div_le_one (by positivity)).2 hθ.2
  have hlt : ∀ k : Fin (m + 1), k ≠ Fin.last m →
      (k : ℝ) + 1 / 3 + θ / (2 * π) < (m + 1 : ℕ) := fun k hk => by
    have h2 : (k : ℕ) ≠ m := fun h => hk (Fin.ext h)
    have h3 := k.isLt
    have h4 : ((k : ℕ) : ℝ) + 1 + 1 ≤ (m + 1 : ℕ) := by
      exact_mod_cast (by omega : (k : ℕ) + 1 + 1 ≤ m + 1)
    linarith
  by_cases hj : j = Fin.last m
  · rcases le_total (2 * π / 3) θ with h | h
    · rw [hj]
      exact movingVector_ne_last hn hu hi h hθ.2
    · have e2 : θ / (2 * π) ≤ 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      refine movingVector_ne_of_lt hn hu hij hθ.1 (hlt i hi) ?_ (if_neg hi) ?_
      · rw [hj, Fin.val_last]
        push_cast
        linarith
      · rw [leave, if_pos hj, chordPart_of_le h]
  · exact movingVector_ne_of_lt hn hu hij hθ.1 (hlt i hi) (hlt j hj) (if_neg hi) (if_neg hj)

/-- The place of the strand `i` on the track. -/
noncomputable def strandPlace (m : ℕ) (a : ℤ) (n : ℕ) (i : Fin (m + 1)) (θ : ℝ) : ℝ :=
  π / 2 - strandAngle m a n i θ

/-- At the end of their way the strands are on the track and on its chord. -/
theorem page_movingVector_one (hn : 0 < n) (i : Fin (m + 1)) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    pageRadius (movingVector m a n 1 i θ) = bridgeRadius 0 (strandPlace m a n) i θ ∧
      pageHeight (movingVector m a n 1 i θ) = bridgeHeight 0 (strandPlace m a n) i θ := by
  obtain ⟨h1, h2⟩ := page_flatVector (strandAngle m a n i θ) (leave i θ)
  have e : movingVector m a n 1 i θ = flatVector (strandAngle m a n i θ) (leave i θ) := by
    simp [movingVector]
  have h0 : strandPlace m a n 0 0 = π / 2 + seamAngle := by
    rw [strandPlace, strandAngle, braidAngle_flat (i := 0) (by
      rw [abs_le]; push_cast; constructor <;> simp), crossingAngle_zero]
    ring
  have key : ∀ F : ℝ → ℝ, (∀ (x : ℝ) (q : ℤ), F (x + q * (2 * π)) = F x) →
      leave i θ * F (π / 2 + strandAngle m a n i θ) = leave i θ * F (strandPlace m a n 0 0) :=
    fun F hF => by
      by_cases hi : i = Fin.last m
      · rcases le_total (2 * π / 3) θ with h | h
        · rw [hi, strandAngle_last hn h hθ.2, h0, ← add_assoc, hF]
        · rw [leave, if_pos hi, chordPart_of_le h, zero_mul, zero_mul]
      · rw [leave, if_neg hi, zero_mul, zero_mul]
  rw [e, h1, h2, key _ (trackRadius_add_int_mul_two_pi 0), key _ (trackHeight_add_int_mul_two_pi 0)]
  exact ⟨rfl, rfl⟩

/-- The places of the strands are in the order of the multiples of the negative slope. -/
theorem strandPlace_sub_mem (hn : 0 < n) {i j : Fin (m + 1)} {q : ℤ}
    (h0 : q < (i : ℕ) * -braidSlope (m + 1) a n - (j : ℕ) * -braidSlope (m + 1) a n)
    (h1 : (i : ℕ) * -braidSlope (m + 1) a n - (j : ℕ) * -braidSlope (m + 1) a n < q + 1) (θ : ℝ) :
    q * (2 * π) < strandPlace m a n i θ - strandPlace m a n j θ ∧
      strandPlace m a n i θ - strandPlace m a n j θ < (q + 1) * (2 * π) := by
  have e : ∀ k : Fin (m + 1), strandAngle m a n k θ =
      parallelAngle (m + 1) a n ((k : ℕ) * braidSlope (m + 1) a n) (1 / 3 + θ / (2 * π)) :=
    fun k => by
      have h := parallelAngle_shift (w := m + 1) (a := a) (n := n) 0 (1 / 3 + θ / (2 * π)) (k : ℕ)
      rw [zero_add, Int.cast_natCast] at h
      rw [← h, strandAngle, braidAngle]
      congr 1
      ring
  have hmono := strictMono_parallelAngle (w := m + 1) (a := a) m.succ_pos hn (1 / 3 + θ / (2 * π))
  have h2 := hmono (show ((i : ℕ) : ℝ) * braidSlope (m + 1) a n + q <
    (j : ℕ) * braidSlope (m + 1) a n by linarith)
  have h3 := hmono (show ((j : ℕ) : ℝ) * braidSlope (m + 1) a n <
    (i : ℕ) * braidSlope (m + 1) a n + (q + 1 : ℤ) by push_cast; linarith)
  simp only [parallelAngle_add_int] at h2 h3
  rw [strandPlace, strandPlace, e, e]
  push_cast at h3
  constructor <;> linarith

/-- No multiple of the slope is a whole number. -/
theorem fract_ne_zero (hn : 0 < n) (d : ℕ) (h0 : 0 < d) (hd : d ≤ m + 1) :
    Int.fract (d * -braidSlope (m + 1) a n) ≠ 0 := fun h => by
  have h1 := Int.fract_add_floor (d * -braidSlope (m + 1) a n)
  rw [h, zero_add] at h1
  refine mul_braidSlope_ne_int (w := m + 1) (a := a) hn (i := d) (by omega) (by simpa using hd)
    (-⌊d * -braidSlope (m + 1) a n⌋) ?_
  push_cast
  linarith

/-- After a turn a strand that stays on the track has the angle of the next one. -/
theorem strandAngle_two_pi {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    strandAngle m a n i (2 * π) = strandAngle m a n (finRotate (m + 1) i) 0 := by
  have hπ := pi_ne_zero
  rw [strandAngle, strandAngle, coe_finRotate_of_ne_last hi, div_self (by positivity)]
  congr 1
  push_cast
  ring

/-- After a turn each strand on its way is where the next one was. -/
theorem movingVector_two_pi (hn : 0 < n) (u : ℝ) (i : Fin (m + 1)) :
    movingVector m a n u i (2 * π) = movingVector m a n u (finRotate (m + 1) i) 0 := by
  have hπ := pi_pos
  have h0 : leave (finRotate (m + 1) i) 0 = 0 := by
    unfold leave
    split_ifs
    · exact chordPart_of_le (by positivity)
    · rfl
  rw [movingVector, movingVector, add_comm (2 * π), strandVector_add_two_pi, zero_add, h0]
  congr 2
  by_cases hi : i = Fin.last m
  · have h1 : strandAngle m a n (finRotate (m + 1) (Fin.last m)) 0 = -seamAngle := by
      rw [finRotate_last, strandAngle, braidAngle_flat (i := 0) (by
        rw [abs_le]; push_cast; constructor <;> simp), crossingAngle_zero]
    rw [hi, h1, leave, if_pos rfl, chordPart_two_pi, strandAngle_last hn (by linarith) le_rfl]
    simp only [flatVector, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_neg, cos_neg]
    norm_num
  · rw [strandAngle_two_pi hi, leave, if_neg hi]

/-- **The holonomy of the strands**, up to conjugation. -/
theorem isConj_strand (hn : 0 < n) {g : BraidGroup (m + 1)}
    (hg : Holonomy (fun i θ => pageRadius (strandVector m a n i θ))
      (fun i θ => pageHeight (strandVector m a n i θ)) 0 (2 * π) g) :
    IsConj g (dualGarside (m + 1) ^ ⌊(m + 1 : ℕ) * -braidSlope (m + 1) a n⌋ *
      descendingSegment (m + 1) 0 (bridgeWidth m (-braidSlope (m + 1) a n))) := by
  have hπ := pi_pos
  have hc := isConfLoop_strand (m := m) (a := a) hn
  have hcont : ∀ i, Continuous (strandVector m a n i) := fun i =>
    (contDiff_strandVector hn i).continuous
  have hang : ∀ i, Continuous (strandAngle m a n i) := fun i =>
    contDiff_braidAngle.continuous.comp (by fun_prop)
  have hl : ∀ i : Fin (m + 1), Continuous (leave i) := fun i => by
    unfold leave
    split_ifs
    · exact continuous_chordPart
    · exact continuous_const
  have hW : ∀ i, Continuous fun p : ℝ × ℝ => movingVector m a n p.1 i p.2 := fun i =>
    ((continuous_const.sub continuous_fst).smul ((hcont i).comp (by fun_prop))).add
      (continuous_fst.smul (continuous_flatVector.comp
        (((hang i).comp continuous_snd).prodMk ((hl i).comp continuous_snd))))
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * π), ∀ i j, i ≠ j →
      pageRadius (movingVector m a n u i θ) ≠ pageRadius (movingVector m a n u j θ) ∨
        pageHeight (movingVector m a n u i θ) ≠ pageHeight (movingVector m a n u j θ) :=
    fun u hu θ hθ i j hij => by
      by_contra! h
      exact movingVector_ne hn hu hij hθ (page_injective h.1 h.2)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the holonomies at the two ends of the way
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ g₁ : BraidGroup (m + 1),
      Holonomy (fun i θ => pageRadius (movingVector m a n u i θ))
        (fun i θ => pageHeight (movingVector m a n u i θ)) 0 (2 * π) g₁ := fun u hu =>
    exists_holonomy
      (fun i => contDiff_page.1.continuous.comp ((hW i).comp (Continuous.prodMk_right u)))
      (fun i => contDiff_page.2.continuous.comp ((hW i).comp (Continuous.prodMk_right u)))
      (hne u hu)
  obtain ⟨g₀, hg₀⟩ := hex 0 h01
  obtain ⟨g₁, hg₁⟩ := hex 1 h11
  have c₀ : IsConj g g₀ := by
    have h := (hg₀.comp_add (-(2 * π / 3))).congr
      (r' := fun i θ => pageRadius (strandVector m a n i θ))
      (z' := fun i θ => pageHeight (strandVector m a n i θ))
      (fun i θ _ => by simp [movingVector]) (fun i θ _ => by simp [movingVector])
    rw [sub_neg_eq_add, sub_neg_eq_add, zero_add, add_comm (2 * π)] at h
    exact (Holonomy.slotConj_of_shift hc.shift_r hc.shift_z
      ⟨by positivity, by linarith⟩ hg h).isConj
  have c₁ : IsConj g₀ g₁ :=
    isConj_of_continuousOn (R := fun u i θ => pageRadius (movingVector m a n u i θ))
      (Z := fun u i θ => pageHeight (movingVector m a n u i θ)) (π₀ := finRotate (m + 1))
      (fun i => (contDiff_page.1.continuous.comp (hW i)).continuousOn)
      (fun i => (contDiff_page.2.continuous.comp (hW i)).continuousOn) hne
      (fun u _ i => by rw [movingVector_two_pi hn]) (fun u _ i => by rw [movingVector_two_pi hn])
      hg₀ hg₁
  have c₂ : IsConj g₁ (dualGarside (m + 1) ^ ⌊(m + 1 : ℕ) * -braidSlope (m + 1) a n⌋ *
      descendingSegment (m + 1) 0 (bridgeWidth m (-braidSlope (m + 1) a n))) := by
    refine isConj_of_order (fract_ne_zero hn) ⟨le_rfl, zero_lt_one⟩ (B := strandPlace m a n)
      (fun i => (continuous_const.sub (hang i)).continuousOn) (fun i hi => ?_)
      (fun θ _ i j _ q h0 h1 => strandPlace_sub_mem hn h0 h1 θ)
      (hg₁.congr (fun i θ hθ => (page_movingVector_one hn i hθ).1.symm)
        fun i θ hθ => (page_movingVector_one hn i hθ).2.symm)
    rw [strandPlace, strandPlace, strandAngle_two_pi hi]
  exact (c₀.trans c₁).trans c₂

end Links5
