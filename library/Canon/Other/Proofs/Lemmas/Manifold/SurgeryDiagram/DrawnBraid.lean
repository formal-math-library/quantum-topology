import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Track
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands

/-!
# A braid drawn with straight crossings

The strands of a braid word are drawn in the plane so that at each letter they pass the middle
along straight lines of slope `±1`, and the strand in front is lifted by a given height there.
This is a track, so it closes up to a link.

## Main definitions

* `Canon.SurgeryDiagram.diagStep`: the step from `0` to `1`, straight in the middle;
* `Canon.SurgeryDiagram.drawnX`, `Canon.SurgeryDiagram.drawnZ`: the strands;
* `Canon.SurgeryDiagram.drawnTrack`: the track.

## Main results

* `Canon.SurgeryDiagram.drawnX_layer`, `Canon.SurgeryDiagram.drawnZ_layer`: one letter.
-/

noncomputable section

open Real (smoothTransition)
open scoped ContDiff

namespace Canon.SurgeryDiagram

open BraidGroup BraidWord

/-- One near the middle of the unit interval, zero outside its middle half. -/
def stepWindow (u : ℝ) : ℝ := smoothTransition ((1 / 16 - (u - 1 / 2) ^ 2) * (64 / 3))

/-- The step from `0` to `1`, equal to `u` near the middle. -/
def diagStep (u : ℝ) : ℝ :=
  smoothTransition u + stepWindow u * (u - smoothTransition u)

theorem contDiff_stepWindow : ContDiff ℝ ∞ stepWindow :=
  smoothTransition.contDiff.comp (by fun_prop)

@[fun_prop]
theorem contDiff_diagStep : ContDiff ℝ ∞ diagStep :=
  smoothTransition.contDiff.add
    (contDiff_stepWindow.mul (contDiff_id.sub smoothTransition.contDiff))

theorem stepWindow_eq_zero {u : ℝ} (h : u ≤ 1 / 4 ∨ 3 / 4 ≤ u) : stepWindow u = 0 :=
  smoothTransition.zero_of_nonpos (by rcases h with h | h <;> nlinarith)

/-- Near the middle the step is straight. -/
theorem diagStep_eq_self {u : ℝ} (h : |u - 1 / 2| ≤ 1 / 8) : diagStep u = u := by
  rw [diagStep, stepWindow, smoothTransition.one_of_one_le (x := (1 / 16 - (u - 1 / 2) ^ 2) * (64 / 3))
    (by nlinarith [sq_abs (u - 1 / 2), abs_nonneg (u - 1 / 2)])]
  ring

theorem diagStep_of_nonpos {u : ℝ} (h : u ≤ 0) : diagStep u = 0 := by
  rw [diagStep, stepWindow_eq_zero (Or.inl (by linarith)), smoothTransition.zero_of_nonpos h]
  ring

theorem diagStep_of_one_le {u : ℝ} (h : 1 ≤ u) : diagStep u = 1 := by
  rw [diagStep, stepWindow_eq_zero (Or.inr (by linarith)), smoothTransition.one_of_one_le h]
  ring

theorem diagStep_half : diagStep (1 / 2) = 1 / 2 :=
  diagStep_eq_self (by norm_num)

theorem diagStep_mem (u : ℝ) : diagStep u ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt u 0 with h | h
  · simp [diagStep_of_nonpos h]
  rcases le_or_gt 1 u with h' | h'
  · simp [diagStep_of_one_le h']
  have hw : stepWindow u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  unfold diagStep
  have hS₀ := smoothTransition.nonneg u
  have hS₁ := smoothTransition.le_one u
  obtain ⟨hw₀, hw₁⟩ := hw
  constructor <;> nlinarith [mul_nonneg hw₀ h.le, mul_nonneg hw₀ (sub_nonneg.2 h'.le),
    mul_nonneg (sub_nonneg.2 hw₁) hS₀, mul_nonneg (sub_nonneg.2 hw₁) (sub_nonneg.2 hS₁)]

/-- The step is at the middle value in the middle only. -/
theorem diagStep_eq_half_iff {u : ℝ} : diagStep u = 1 / 2 ↔ u = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ diagStep_half⟩
  have hw₀ : 0 ≤ stepWindow u := smoothTransition.nonneg _
  have hw₁ : stepWindow u ≤ 1 := smoothTransition.le_one _
  rcases lt_trichotomy u (1 / 2) with hu | hu | hu
  · have := smoothTransition_lt_half hu
    unfold diagStep at h
    nlinarith [mul_nonneg hw₀ (show 0 ≤ 1 / 2 - u by linarith),
      mul_nonneg (sub_nonneg.2 hw₁) (show 0 ≤ 1 / 2 - smoothTransition u by linarith)]
  · exact hu
  · have hS : 1 / 2 < smoothTransition u := by
      rcases le_or_gt 1 u with h1 | h1
      · rw [smoothTransition.one_of_one_le h1]; norm_num
      · rw [← smoothTransition_half]
        exact smoothTransition_strictMonoOn (by norm_num) ⟨by linarith, h1.le⟩ hu
    unfold diagStep at h
    nlinarith [mul_nonneg hw₀ (show 0 ≤ u - 1 / 2 by linarith),
      mul_nonneg (sub_nonneg.2 hw₁) (show 0 ≤ smoothTransition u - 1 / 2 by linarith)]

variable {m : ℕ}

/-- The strand in front at a letter, as a position above it. -/
def frontPos (l : Fin (m - 1) × Bool) : Fin m := if l.2 then right l.1 else left l.1

/-- The place across the plane of the strand from position `p` at the time `u`. -/
def drawnX : BraidWord m → Fin m → ℝ → ℝ
  | [], p, _ => (p : ℝ) + 1
  | l :: w, p, u =>
    let q := Equiv.swap (left l.1) (right l.1) p
    drawnX w q (u - 1) + ((p : ℝ) - (q : ℝ)) * (1 - diagStep u)

/-- The height of the strand from position `p` at the time `u`, when the front strands are lifted
by the profile `h`. -/
def drawnZ (h : ℝ → ℝ) : BraidWord m → Fin m → ℝ → ℝ
  | [], _, _ => 0
  | l :: w, p, u =>
    drawnZ h w (Equiv.swap (left l.1) (right l.1) p) (u - 1) + if p = frontPos l then h u else 0

/-- The position above the `k`-th letter of the strand from position `p`. -/
def placeBefore (w : BraidWord m) (k : ℕ) : Equiv.Perm (Fin m) :=
  Layer.bottom (Layer.ofWord (w.take k))

theorem placeBefore_zero (w : BraidWord m) : placeBefore w 0 = 1 := by
  simp [placeBefore, Layer.ofWord, Layer.bottom]

theorem placeBefore_cons (l : Fin (m - 1) × Bool) (w : BraidWord m) (k : ℕ) (p : Fin m) :
    placeBefore (l :: w) (k + 1) p = placeBefore w k (Equiv.swap (left l.1) (right l.1) p) := by
  simp [placeBefore, Layer.ofWord, Layer.bottom, Layer.perm]

/-- A profile for the lift of the front strands. -/
structure IsLift (h : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  nonneg : ∀ u, 0 ≤ h u
  pos_half : 0 < h (1 / 2)
  eq_zero : ∀ u, u ≤ 0 ∨ 1 ≤ u → h u = 0

variable {h : ℝ → ℝ} (hh : IsLift h)

theorem drawnX_above (w : BraidWord m) (p : Fin m) {u : ℝ} (hu : u ≤ 0) :
    drawnX w p u = (p : ℝ) + 1 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    rw [drawnX, ih _ (by linarith : u - 1 ≤ 0), diagStep_of_nonpos hu]
    ring

include hh in
theorem drawnZ_above (w : BraidWord m) (p : Fin m) {u : ℝ} (hu : u ≤ 0) : drawnZ h w p u = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih => simp [drawnZ, ih _ (by linarith : u - 1 ≤ 0), hh.eq_zero u (Or.inl hu)]

theorem drawnX_below (w : BraidWord m) (p : Fin m) {u : ℝ} (hu : (w.length : ℝ) ≤ u) :
    drawnX w p u = (Layer.bottom (Layer.ofWord w) p : ℝ) + 1 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
    rw [drawnX, ih _ (by linarith), diagStep_of_one_le (by
      linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)])]
    simp [Layer.ofWord, Layer.bottom, Layer.perm]

include hh in
theorem drawnZ_below (w : BraidWord m) (p : Fin m) {u : ℝ} (hu : (w.length : ℝ) ≤ u) :
    drawnZ h w p u = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
    simp [drawnZ, ih _ (by linarith : (w.length : ℝ) ≤ u - 1),
      hh.eq_zero u (Or.inr (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]))]

@[fun_prop]
theorem contDiff_drawnX (w : BraidWord m) (p : Fin m) : ContDiff ℝ ∞ (drawnX w p) := by
  induction w generalizing p with
  | nil => exact contDiff_const
  | cons l w ih =>
    exact ((ih _).comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => u - 1)).add
      (contDiff_const.mul (contDiff_const.sub contDiff_diagStep))

include hh in
theorem contDiff_drawnZ (w : BraidWord m) (p : Fin m) : ContDiff ℝ ∞ (drawnZ h w p) := by
  induction w generalizing p with
  | nil => exact contDiff_const
  | cons l w ih =>
    refine ((ih _).comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => u - 1)).add ?_
    by_cases hp : p = frontPos l
    · simpa [hp] using hh.contDiff
    · simpa [hp] using contDiff_const

/-- In one layer the strands move by one step. -/
theorem drawnX_layer (w : BraidWord m) (k : Fin w.length) (p : Fin m) {u : ℝ}
    (hu : u ∈ Set.Icc (k : ℝ) ((k : ℕ) + 1)) :
    drawnX w p u = (placeBefore w k p : ℝ) + 1 +
      ((Equiv.swap (left (w.get k).1) (right (w.get k).1) (placeBefore w k p) : Fin m).1 -
        (placeBefore w k p : ℝ)) * diagStep (u - (k : ℕ)) := by
  induction w generalizing p u with
  | nil => exact k.elim0
  | cons l w ih =>
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Set.mem_Icc] at hu
      rw [drawnX, drawnX_above w _ (by linarith : u - 1 ≤ 0)]
      simp only [placeBefore_zero, Equiv.Perm.one_apply, Nat.cast_zero, sub_zero,
        List.get_eq_getElem, List.getElem_cons_zero]
      ring
    | succ k =>
      simp only [Nat.cast_add, Nat.cast_one, Set.mem_Icc] at hu
      have hk' : k < w.length := by simpa using hk
      rw [drawnX, ih ⟨k, hk'⟩ _ ⟨by simp; linarith, by simp; linarith⟩,
        diagStep_of_one_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ _)] : 1 ≤ u)]
      simp only [placeBefore_cons, List.get_eq_getElem, List.getElem_cons_succ, sub_self, mul_zero,
        add_zero, Nat.cast_add, Nat.cast_one]
      rw [show u - 1 - (k : ℝ) = u - ((k : ℝ) + 1) by ring]

include hh in
/-- In one layer only the strand in front is lifted. -/
theorem drawnZ_layer (w : BraidWord m) (k : Fin w.length) (p : Fin m) {u : ℝ}
    (hu : u ∈ Set.Icc (k : ℝ) ((k : ℕ) + 1)) :
    drawnZ h w p u =
      if placeBefore w k p = frontPos (w.get k) then h (u - (k : ℕ)) else 0 := by
  induction w generalizing p u with
  | nil => exact k.elim0
  | cons l w ih =>
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Set.mem_Icc] at hu
      rw [drawnZ, drawnZ_above hh w _ (by linarith : u - 1 ≤ 0)]
      simp [placeBefore_zero]
    | succ k =>
      simp only [Nat.cast_add, Nat.cast_one, Set.mem_Icc] at hu
      have hk' : k < w.length := by simpa using hk
      rw [drawnZ, ih ⟨k, hk'⟩ _ ⟨by simp; linarith, by simp; linarith⟩]
      simp [placeBefore_cons, hh.eq_zero u
        (Or.inr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ _)])), sub_sub, add_comm (1 : ℝ)]

include hh in
/-- At the crossing point only one of the two strands is lifted. -/
private theorem lift_ne (l : Fin (m - 1) × Bool) {P Q : Fin m} (hP : P = left l.1) (hQ : Q = right l.1)
    {v : ℝ} (hv : v = 1 / 2)
    (e : (if P = frontPos l then h v else 0) = if Q = frontPos l then h v else 0) : False := by
  subst hP hQ hv
  have hne : left l.1 ≠ right l.1 := by simp [left, right, Fin.ext_iff]
  have := hh.pos_half
  rcases l with ⟨i, b⟩
  cases b <;> simp [frontPos, hne, hne.symm] at e <;> linarith

include hh in
/-- The strands stay apart. -/
theorem drawn_injective (w : BraidWord m) (u : ℝ) :
    Function.Injective fun p => (drawnX w p u, drawnZ h w p u) := by
  intro p q e
  simp only [Prod.mk.injEq] at e
  obtain ⟨ex, ez⟩ := e
  rcases le_or_gt u 0 with hu | hu
  · rw [drawnX_above w p hu, drawnX_above w q hu] at ex
    exact Fin.val_injective (by exact_mod_cast add_right_cancel ex)
  rcases le_or_gt (w.length : ℝ) u with hl | hl
  · rw [drawnX_below w p hl, drawnX_below w q hl] at ex
    exact (Layer.bottom (Layer.ofWord w)).injective
      (Fin.val_injective (by exact_mod_cast add_right_cancel ex))
  have hk : ⌊u⌋₊ < w.length := (Nat.floor_lt hu.le).2 hl
  have hmem : u ∈ Set.Icc ((⟨⌊u⌋₊, hk⟩ : Fin w.length) : ℝ) ((⌊u⌋₊ : ℕ) + 1) :=
    ⟨Nat.floor_le hu.le, (Nat.lt_floor_add_one u).le⟩
  rw [drawnX_layer w _ p hmem, drawnX_layer w _ q hmem] at ex
  rw [drawnZ_layer hh w _ p hmem, drawnZ_layer hh w _ q hmem] at ez
  refine (placeBefore w ⌊u⌋₊).injective ?_
  set P := placeBefore w ⌊u⌋₊ p
  set Q := placeBefore w ⌊u⌋₊ q
  set l := w.get ⟨⌊u⌋₊, hk⟩ with hldef
  set v := u - (⌊u⌋₊ : ℕ)
  by_contra hne
  obtain ⟨hs₀, hs₁⟩ := diagStep_mem v
  obtain ⟨a, rfl⟩ : ∃ a, a = diagStep v := ⟨_, rfl⟩
  have hlr : ((right l.1 : Fin m) : ℝ) = (left l.1 : Fin m) + 1 := by simp [left, right]
  have hcase : ∀ P : Fin m, (P = left l.1 ∧
      ((Equiv.swap (left l.1) (right l.1) P : Fin m) : ℝ) = (P : ℝ) + 1) ∨
      (P = right l.1 ∧ ((Equiv.swap (left l.1) (right l.1) P : Fin m) : ℝ) = (P : ℝ) - 1) ∨
      (P ≠ left l.1 ∧ P ≠ right l.1 ∧
        ((Equiv.swap (left l.1) (right l.1) P : Fin m) : ℝ) = P) := fun P => by
    by_cases h1 : P = left l.1
    · exact .inl ⟨h1, by simp [h1, hlr]⟩
    by_cases h2 : P = right l.1
    · exact .inr (.inl ⟨h2, by simp [h2, hlr]⟩)
    · exact .inr (.inr ⟨h1, h2, by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]⟩)
  have hint : ∀ {i j : Fin m}, i ≠ j → 1 ≤ |(i : ℝ) - (j : ℝ)| := fun {i j} hij => by
    have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| := by
      exact Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hij))
    exact_mod_cast this
  rcases hcase P with ⟨hP, eP⟩ | ⟨hP, eP⟩ | ⟨hP1, hP2, eP⟩ <;>
    rcases hcase Q with ⟨hQ, eQ⟩ | ⟨hQ, eQ⟩ | ⟨hQ1, hQ2, eQ⟩ <;>
    rw [eP, eQ] at ex
  all_goals first
    | exact hne (hP.trans hQ.symm)
    | exact hne (Fin.val_injective (by exact_mod_cast (show (P : ℝ) = Q by linarith)))
    | skip
  · have hv : v = 1 / 2 := diagStep_eq_half_iff.1 (by
      rw [hP, hQ, hlr] at ex; linarith)
    exact lift_ne hh l hP hQ hv ez
  · have h1 := hint hQ1
    have h2 := hint hQ2
    rw [hlr] at h2
    rw [hP] at ex
    rw [le_abs] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · have hv : v = 1 / 2 := diagStep_eq_half_iff.1 (by
      rw [hP, hQ, hlr] at ex; linarith)
    exact lift_ne hh l hQ hP hv ez.symm
  · have h1 := hint hQ1
    have h2 := hint hQ2
    rw [hlr] at h2
    rw [hP, hlr] at ex
    rw [le_abs] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · have h1 := hint hP1
    have h2 := hint hP2
    rw [hlr] at h2
    rw [hQ] at ex
    rw [le_abs] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · have h1 := hint hP1
    have h2 := hint hP2
    rw [hlr] at h2
    rw [hQ, hlr] at ex
    rw [le_abs] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- The drawn strands, as a track. -/
def drawnTrack (w : BraidWord m) : StrandSystem.Track m where
  perm := Layer.bottom (Layer.ofWord w)
  len := w.length
  point p u := (drawnX w p u, drawnZ h w p u)
  len_nonneg := Nat.cast_nonneg _
  contDiff p := (contDiff_drawnX w p).prodMk (contDiff_drawnZ hh w p)
  injective := drawn_injective hh w
  before p u hu := by simp [StrandSystem.base, drawnX_above w p hu, drawnZ_above hh w p hu]
  after p u hu := by simp [StrandSystem.base, drawnX_below w p hu, drawnZ_below hh w p hu]

end Canon.SurgeryDiagram
