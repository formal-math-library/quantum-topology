/-
Non-crossing pairings on the sides of a triangle without returning arcs.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Chords
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# Nested arcs in a triangle

Points on the three sides of a triangle, numbered along each side from the corner with the number
of the side, are paired by arcs that do not cross and do not return to their side.  Then the arcs
are nested round the corners: at the corner `s` the point `i` of the side `s` is paired with the
point `i` counted backwards on the side before it (`NormalSurfaces.exists_nested_arcs`).

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

/-- A point on one of the sides of a triangle. -/
abbrev SidePoint (n : Fin 3 → ℕ) : Type := Σ s : Fin 3, Fin (n s)

/-- The place of a point round the triangle. -/
def SidePoint.place {n : Fin 3 → ℕ} (x : SidePoint n) : ℕ :=
  (if x.1 = 0 then 0 else if x.1 = 1 then n 0 else n 0 + n 1) + x.2.val

/-- A strictly decreasing function between intervals of one length is the reversal. -/
theorem eq_sub_of_strictAnti {a m : ℕ} {f : Fin a → ℕ} (hf : StrictAnti f)
    (hlo : ∀ i, m ≤ f i) (hhi : ∀ i, f i < m + a) (i : Fin a) : f i = m + a - 1 - i.val := by
  have gap : ∀ (d : ℕ) (i : Fin a) (h : i.val + d < a), f ⟨i.val + d, h⟩ + d ≤ f i := by
    intro d
    induction d with
    | zero => exact fun i h => le_refl _
    | succ d ih =>
      intro i h
      have h₁ := ih i (by omega)
      have h₂ := hf (a := ⟨i.val + d, by omega⟩) (b := ⟨i.val + (d + 1), h⟩)
        (by simp only [Fin.lt_def]; omega)
      omega
  have h₁ := gap (a - 1 - i.val) i (by omega)
  have h₂ := gap i.val ⟨0, by omega⟩ (by simp)
  have h₃ := hlo ⟨i.val + (a - 1 - i.val), by omega⟩
  have h₄ := hhi ⟨0, by omega⟩
  have h₅ : (⟨(⟨0, by omega⟩ : Fin a).val + i.val, by simp⟩ : Fin a) = i := by
    ext
    simp
  rw [h₅] at h₂
  omega

/-- The steps round the three sides. -/
theorem sideSteps : ∀ s u : Fin 3, (u ≠ s → u ≠ s + 2 → u = s + 1) ∧ s + 1 + 2 = s ∧
    s + 2 + 1 = s ∧ s ≠ s + 2 + 2 := by
  decide

/-- A side of a triangle is the first, the second or the third. -/
theorem fin3_cases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by
  decide

/-- The arcs at a corner pair points of its two sides. -/
theorem card_back_add {n : Fin 3 → ℕ} {m : SidePoint n → SidePoint n} (hinv : ∀ x, m (m x) = x)
    (hside : ∀ x, (m x).1 ≠ x.1) (s : Fin 3) :
    (Finset.univ.filter fun i : Fin (n s) => (m ⟨s, i⟩).1 = s + 2).card +
      (Finset.univ.filter fun i : Fin (n (s + 2)) => (m ⟨s + 2, i⟩).1 = s + 2 + 2).card =
        n (s + 2) := by
  classical
  let Back : ∀ s : Fin 3, Finset (Fin (n s)) := fun s =>
    Finset.univ.filter fun i => (m ⟨s, i⟩).1 = s + 2
  have hne : ∀ {s : Fin 3} {i : Fin (n s)}, i ∉ Back s → (m ⟨s, i⟩).1 = s + 1 := fun {s i} h => by
    have h₁ := hside ⟨s, i⟩
    have h₂ : (m ⟨s, i⟩).1 ≠ s + 2 := fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
    exact (sideSteps s _).1 h₁ h₂
  show (Back s).card + (Back (s + 2)).card = n (s + 2)
  have he : (Back s).card =
      (Finset.univ.filter fun i : Fin (n (s + 2)) => i ∉ Back (s + 2)).card := by
    refine Finset.card_bij (fun i hi => Fin.cast (congrArg n (Finset.mem_filter.1 hi).2)
      (m ⟨s, i⟩).2) (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hb => ?_⟩)
      (fun i hi j hj e => ?_) fun j hj => ?_
    · have hx : (⟨s + 2, Fin.cast (congrArg n (Finset.mem_filter.1 hi).2) (m ⟨s, i⟩).2⟩ :
          SidePoint n) = m ⟨s, i⟩ :=
        Sigma.ext (Finset.mem_filter.1 hi).2.symm
          ((Fin.heq_ext_iff (congrArg n (Finset.mem_filter.1 hi).2.symm)).2 rfl)
      have h₁ := (Finset.mem_filter.1 hb).2
      rw [hx, hinv] at h₁
      exact (sideSteps s 0).2.2.2 h₁
    · have e' : m ⟨s, i⟩ = m ⟨s, j⟩ :=
        Sigma.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
          ((Fin.heq_ext_iff (congrArg n
            ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm))).2
            (congrArg Fin.val e :))
      simpa [hinv] using congrArg m e'
    · have h₁ : (m ⟨s + 2, j⟩).1 = s := by
        rw [hne (Finset.mem_filter.1 hj).2, (sideSteps s 0).2.2.1]
      have hx : (⟨s, Fin.cast (congrArg n h₁) (m ⟨s + 2, j⟩).2⟩ : SidePoint n) = m ⟨s + 2, j⟩ :=
        Sigma.ext h₁.symm ((Fin.heq_ext_iff (congrArg n h₁.symm)).2 rfl)
      have h₂ : m ⟨s, Fin.cast (congrArg n h₁) (m ⟨s + 2, j⟩).2⟩ = ⟨s + 2, j⟩ := by
        rw [hx, hinv]
      refine ⟨Fin.cast (congrArg n h₁) (m ⟨s + 2, j⟩).2,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Sigma.fst h₂⟩, Fin.ext ?_⟩
      exact congrArg (fun x : SidePoint n => x.2.val) h₂
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n (s + 2))))) (p := fun i => i ∈ Back (s + 2))
  rw [← he, Finset.card_univ, Fintype.card_fin, Finset.filter_univ_mem] at htot
  omega

/-- **Arcs without returns are nested round the corners.** -/
theorem exists_nested_arcs (n : Fin 3 → ℕ) (m : SidePoint n → SidePoint n)
    (hinv : ∀ x, m (m x) = x) (hside : ∀ x, (m x).1 ≠ x.1)
    (hnc : ∀ x y, y ≠ x → y ≠ m x → SameSide x.place (m x).place y.place (m y).place) :
    ∃ A : Fin 3 → ℕ, (∀ s, n s = A s + A (s + 1)) ∧
      ∀ (s : Fin 3) (i : Fin (n s)), i.val < A s →
        (m ⟨s, i⟩).1 = s + 2 ∧ (m ⟨s, i⟩).2.val = n (s + 2) - 1 - i.val := by
  classical
  let Back : ∀ s : Fin 3, Finset (Fin (n s)) := fun s =>
    Finset.univ.filter fun i => (m ⟨s, i⟩).1 = s + 2
  have hne : ∀ {s : Fin 3} {i : Fin (n s)}, i ∉ Back s → (m ⟨s, i⟩).1 = s + 1 := fun {s i} h => by
    have h₁ := hside ⟨s, i⟩
    have h₂ : (m ⟨s, i⟩).1 ≠ s + 2 := fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
    exact (sideSteps s _).1 h₁ h₂
  have hsum : ∀ s : Fin 3, ∀ x : SidePoint n, x.1 = s → x.place =
      (if s = 0 then 0 else if s = 1 then n 0 else n 0 + n 1) + x.2.val := by
    rintro _ x rfl
    rfl
  have hlt : ∀ x : SidePoint n, x.2.val < n x.1 := fun x => x.2.isLt
  -- two chords from one side do not cross
  have cross : ∀ {s : Fin 3} {i j : Fin (n s)}, i < j → (m ⟨s, j⟩).1 = s + 2 →
      (m ⟨s, i⟩).1 = s + 2 ∧ (m ⟨s, j⟩).2.val < (m ⟨s, i⟩).2.val := by
    intro s i j hij hj
    have hne₁ : (⟨s, j⟩ : SidePoint n) ≠ ⟨s, i⟩ := fun e => hij.ne' (by simpa using e)
    have hne₂ : (⟨s, j⟩ : SidePoint n) ≠ m ⟨s, i⟩ := fun e =>
      hside ⟨s, i⟩ (congrArg Sigma.fst e).symm
    have h := hnc _ _ hne₁ hne₂
    have hne₃ : m ⟨s, j⟩ ≠ m ⟨s, i⟩ := fun e => hne₁ (by rw [← hinv ⟨s, j⟩, e, hinv])
    have li := hlt (m ⟨s, i⟩)
    have lj := hlt (m ⟨s, j⟩)
    rw [hsum s ⟨s, i⟩ rfl, hsum s ⟨s, j⟩ rfl, hsum _ _ hj] at h
    replace lj := lt_of_lt_of_eq lj (congrArg n hj)
    by_cases hi : (m ⟨s, i⟩).1 = s + 2
    · refine ⟨hi, ?_⟩
      rw [hsum _ _ hi] at h
      replace li := lt_of_lt_of_eq li (congrArg n hi)
      have hne₄ : (m ⟨s, j⟩).2.val ≠ (m ⟨s, i⟩).2.val := fun e => hne₃ (Sigma.ext
        (hj.trans hi.symm) ((Fin.heq_ext_iff (congrArg n (hj.trans hi.symm))).2 e))
      have := i.isLt
      have := j.isLt
      have : i.val < j.val := hij
      obtain rfl | rfl | rfl := fin3_cases s
      all_goals (simp [SameSide] at h li lj ⊢; omega)
    · exfalso
      have hi' := hne (s := s) (i := i) fun e => hi (Finset.mem_filter.1 e).2
      rw [hsum _ _ hi'] at h
      replace li := lt_of_lt_of_eq li (congrArg n hi')
      have := i.isLt
      have := j.isLt
      have : i.val < j.val := hij
      obtain rfl | rfl | rfl := fin3_cases s
      all_goals (simp [SameSide] at h li lj ⊢; omega)
  -- so the arcs at the first corner of a side come first
  have hback : ∀ s (i : Fin (n s)), i ∈ Back s ↔ i.val < (Back s).card := by
    intro s i
    constructor
    · intro h
      have hsub : (Finset.univ.filter fun j : Fin (n s) => j ≤ i) ⊆ Back s := fun j hj => by
        rcases (Finset.mem_filter.1 hj).2.lt_or_eq with e | e
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cross e (Finset.mem_filter.1 h).2).1⟩
        · exact e ▸ h
      have := Finset.card_le_card hsub
      rw [show (Finset.univ.filter fun j : Fin (n s) => j ≤ i) = Finset.Iic i by ext; simp,
        Fin.card_Iic] at this
      omega
    · intro h
      by_contra hb
      have hsub : Back s ⊆ Finset.Iio i := fun j hj => Finset.mem_Iio.2 (by
        rcases lt_trichotomy j i with e | e | e
        · exact e
        · exact absurd (e ▸ hj) hb
        · exact absurd (show i ∈ Back s from Finset.mem_filter.2
            ⟨Finset.mem_univ _, (cross e (Finset.mem_filter.1 hj).2).1⟩) hb)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  -- the arcs at a corner pair its two sides
  have hcard : ∀ s, (Back s).card + (Back (s + 2)).card = n (s + 2) := card_back_add hinv hside
  refine ⟨fun s => (Back s).card, fun s => ?_, fun s i hi => ?_⟩
  · have := hcard (s + 1)
    rw [(sideSteps s 0).2.1] at this
    dsimp only
    omega
  have hmem : ∀ k : Fin (Back s).card, ∃ (h : k.val < n s),
      (m ⟨s, ⟨k.val, h⟩⟩).1 = s + 2 ∧ (Back (s + 2)).card ≤ (m ⟨s, ⟨k.val, h⟩⟩).2.val := by
    intro k
    have hk : k.val < n s := lt_of_lt_of_le k.isLt
      ((Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin _)))
    have h₁ := (Finset.mem_filter.1 ((hback s ⟨k.val, hk⟩).2 k.isLt)).2
    refine ⟨hk, h₁, not_lt.1 fun hl => ?_⟩
    have hb := (hback (s + 2) (Fin.cast (congrArg n h₁) (m ⟨s, ⟨k.val, hk⟩⟩).2)).2 hl
    have hx : (⟨s + 2, Fin.cast (congrArg n h₁) (m ⟨s, ⟨k.val, hk⟩⟩).2⟩ : SidePoint n) =
        m ⟨s, ⟨k.val, hk⟩⟩ := Sigma.ext h₁.symm ((Fin.heq_ext_iff (congrArg n h₁.symm)).2 rfl)
    have h₂ := (Finset.mem_filter.1 hb).2
    rw [hx, hinv] at h₂
    exact (sideSteps s 0).2.2.2 h₂
  choose hk hk₁ hk₂ using hmem
  refine ⟨hk₁ ⟨i.val, hi⟩, ?_⟩
  have hval : ∀ k, (m ⟨s, ⟨k.val, hk k⟩⟩).2.val < n (s + 2) := fun k =>
    (congrArg n (hk₁ k)) ▸ (m ⟨s, ⟨k.val, hk k⟩⟩).2.isLt
  have := eq_sub_of_strictAnti (f := fun k => (m ⟨s, ⟨k.val, hk k⟩⟩).2.val)
    (m := (Back (s + 2)).card)
    (fun k l h => (cross (i := ⟨k.val, hk k⟩) (j := ⟨l.val, hk l⟩) h (hk₁ l)).2)
    hk₂ (fun k => by have := hval k; have := hcard s; omega) ⟨i.val, hi⟩
  have := hcard s
  dsimp only at *
  simp only [Fin.eta] at *
  omega

end NormalSurfaces
