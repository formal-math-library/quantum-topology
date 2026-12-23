import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.State
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The state of a closed braid

A list of labelled letters, read from top to bottom, gives a successor permutation of visits: the
visits at each label, and two visits of a marker on top of every position. Putting one more
letter on top multiplies the permutation by three transpositions, so that smoothing that letter,
and the relations between letters, become identities between products of transpositions.
-/

namespace Canon

namespace SkeinState

open Equiv BraidGroup

variable {Y Y' : Type*} [DecidableEq Y] [DecidableEq Y'] {n : ℕ}

/-- The marker on top of each position exchanges its two visits; the labels are not touched. -/
def markerPerm (Y : Type*) (n : ℕ) : Equiv.Perm ((Y ⊕ Fin n) × Bool) :=
  (Function.Involutive.toPerm (fun w => (w.1, Sum.elim (fun _ => w.2) (fun _ => !w.2) w.1))
    fun w => by rcases w with ⟨_ | _, b⟩ <;> simp)

/-- The factor by which a labelled letter on top multiplies the successor. The visit `(y, true)`
is that of the strand from the top left. -/
def insertPerm (a : Y × Fin (n - 1)) : Equiv.Perm ((Y ⊕ Fin n) × Bool) :=
  Equiv.swap (.inr (left a.2), true) (.inl a.1, true) *
    Equiv.swap (.inr (right a.2), true) (.inl a.1, false) *
    Equiv.swap (.inl a.1, false) (.inl a.1, true)

/-- The successor of visits in the closed-up stack of labelled letters. -/
def closedPerm : List (Y × Fin (n - 1)) → Equiv.Perm ((Y ⊕ Fin n) × Bool)
  | [] => markerPerm Y n
  | a :: l => closedPerm l * insertPerm a

/-- From the marker on the left position one enters the letter as the strand from the top left. -/
lemma insertPerm_apply_left (a : Y × Fin (n - 1)) :
    insertPerm a (.inr (left a.2), true) = (.inl a.1, true) := by
  simp [insertPerm, Equiv.swap_apply_def, left, right]

/-- From the marker on the right position one enters the letter as the strand from the top right. -/
lemma insertPerm_apply_right (a : Y × Fin (n - 1)) :
    insertPerm a (.inr (right a.2), true) = (.inl a.1, false) := by
  simp [insertPerm, Equiv.swap_apply_def, left, right]

/-- A visit of the letter continues at the marker of the position where it leaves. -/
lemma insertPerm_apply_visit (a : Y × Fin (n - 1)) (b : Bool) :
    insertPerm a (.inl a.1, b) = (.inr (if b then right a.2 else left a.2), true) := by
  cases b <;> simp [insertPerm, Equiv.swap_apply_def, left, right, Fin.ext_iff]

/-- A letter fixes the visits away from it and from the markers of its two positions. -/
lemma insertPerm_apply_of_ne {a : Y × Fin (n - 1)} {u : (Y ⊕ Fin n) × Bool}
    (hy : u.1 ≠ .inl a.1) (hl : u ≠ (.inr (left a.2), true))
    (hr : u ≠ (.inr (right a.2), true)) : insertPerm a u = u := by
  have h : ∀ b, u ≠ (.inl a.1, b) := fun b e => hy (by rw [e])
  simp [insertPerm, Equiv.swap_apply_def, hl, hr, h]

/-- A letter fixes the bottom visit of each marker. -/
lemma insertPerm_apply_false (a : Y × Fin (n - 1)) (p : Fin n) :
    insertPerm a (.inr p, false) = (.inr p, false) :=
  insertPerm_apply_of_ne (by simp) (by simp) (by simp)

/-- The bottom visit of a marker is followed by its top visit. -/
lemma closedPerm_apply_false (l : List (Y × Fin (n - 1))) (p : Fin n) :
    closedPerm l (.inr p, false) = (.inr p, true) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [closedPerm, Equiv.Perm.mul_apply, insertPerm_apply_false, ih]

/-- Only the bottom visit of a marker is followed by its top visit. -/
lemma closedPerm_eq_top_iff (l : List (Y × Fin (n - 1))) {u : (Y ⊕ Fin n) × Bool} {p : Fin n} :
    closedPerm l u = (.inr p, true) ↔ u = (.inr p, false) := by
  rw [← closedPerm_apply_false l p]
  exact (closedPerm l).injective.eq_iff

/-- A label that is not in the stack is fixed. -/
lemma closedPerm_apply_of_notMem {l : List (Y × Fin (n - 1))} {y : Y} (h : y ∉ l.map Prod.fst)
    (b : Bool) : closedPerm l (.inl y, b) = (.inl y, b) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [closedPerm, Equiv.Perm.mul_apply,
      insertPerm_apply_of_ne (by simp [h.1]) (by simp) (by simp), ih h.2]

/-- A further letter changes only the successors at its visits and at the markers of its positions.
-/
lemma closedPerm_cons_of_ne (a : Y × Fin (n - 1)) (l : List (Y × Fin (n - 1)))
    {u : (Y ⊕ Fin n) × Bool} (hy : u.1 ≠ .inl a.1) (hl : u ≠ (.inr (left a.2), true))
    (hr : u ≠ (.inr (right a.2), true)) : closedPerm (a :: l) u = closedPerm l u := by
  rw [closedPerm, Equiv.Perm.mul_apply, insertPerm_apply_of_ne hy hl hr]

/-- A visit of the top letter continues as the stack below does at the position where it leaves. -/
lemma closedPerm_cons_visit (a : Y × Fin (n - 1)) (l : List (Y × Fin (n - 1))) (b : Bool) :
    closedPerm (a :: l) (.inl a.1, b) =
      closedPerm l (.inr (if b then right a.2 else left a.2), true) := by
  rw [closedPerm, Equiv.Perm.mul_apply, insertPerm_apply_visit]

/-- The top left end of the stack enters the top letter as the strand from the left. -/
lemma closedPerm_cons_left {a : Y × Fin (n - 1)} {l : List (Y × Fin (n - 1))}
    (h : a.1 ∉ l.map Prod.fst) :
    closedPerm (a :: l) (.inr (left a.2), true) = (.inl a.1, true) := by
  rw [closedPerm, Equiv.Perm.mul_apply, insertPerm_apply_left, closedPerm_apply_of_notMem h]

/-- The top right end of the stack enters the top letter as the strand from the right. -/
lemma closedPerm_cons_right {a : Y × Fin (n - 1)} {l : List (Y × Fin (n - 1))}
    (h : a.1 ∉ l.map Prod.fst) :
    closedPerm (a :: l) (.inr (right a.2), true) = (.inl a.1, false) := by
  rw [closedPerm, Equiv.Perm.mul_apply, insertPerm_apply_right, closedPerm_apply_of_notMem h]

/-- Smoothing the top letter. -/
lemma smoothPerm_closedPerm_cons (a : Y × Fin (n - 1)) (l : List (Y × Fin (n - 1))) :
    smoothPerm (closedPerm (a :: l)) (.inl a.1) = closedPerm l *
      (Equiv.swap (.inr (left a.2), true) (.inl a.1, true) *
        Equiv.swap (.inr (right a.2), true) (.inl a.1, false)) := by
  simp only [smoothPerm, closedPerm, insertPerm, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- A position that no letter moves leads back to its marker. -/
lemma closedPerm_apply_untouched {l : List (Y × Fin (n - 1))} {p : Fin n}
    (h : ∀ a ∈ l, p ≠ left a.2 ∧ p ≠ right a.2) :
    closedPerm l (.inr p, true) = (.inr p, false) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [closedPerm_cons_of_ne _ _ (by simp) (by simp [h.1.1]) (by simp [h.1.2]), ih h.2]

/-- Renaming the labels and the positions along injections that respect the letters. -/
lemma closedPerm_map {n' : ℕ} {f : Y → Y'} (hf : Function.Injective f) {P : Fin n → Fin n'}
    (hP : Function.Injective P) {G : Fin (n - 1) → Fin (n' - 1)}
    (hl : ∀ i, left (G i) = P (left i)) (hr : ∀ i, right (G i) = P (right i))
    (l : List (Y × Fin (n - 1))) (u : (Y ⊕ Fin n) × Bool) :
    closedPerm (l.map (Prod.map f G)) (Prod.map (Sum.map f P) id u) =
      Prod.map (Sum.map f P) id (closedPerm l u) := by
  have hm : Function.Injective (Prod.map (Sum.map f P) (id : Bool → Bool)) :=
    (hf.sumMap hP).prodMap Function.injective_id
  induction l generalizing u with
  | nil =>
    rcases u with ⟨y | p, b⟩ <;> rfl
  | cons a l ih =>
    have key : insertPerm (Prod.map f G a) (Prod.map (Sum.map f P) id u) =
        Prod.map (Sum.map f P) id (insertPerm a u) := by
      simp only [insertPerm, Equiv.Perm.mul_apply, ← hm.swap_apply]
      simp [hl, hr]
    simp only [List.map_cons, closedPerm, Equiv.Perm.mul_apply, key, ih]

/-- Far-apart letters may change places. -/
lemma insertPerm_comm {a a' : Y × Fin (n - 1)} (hy : a.1 ≠ a'.1)
    (h : (a.2 : ℕ) + 1 < a'.2) : insertPerm a * insertPerm a' = insertPerm a' * insertPerm a := by
  refine (Equiv.Perm.Disjoint.commute fun u => ?_).eq
  by_cases hu : u.1 = .inl a.1 ∨ u = (.inr (left a.2), true) ∨ u = (.inr (right a.2), true)
  · refine Or.inr ?_
    rcases hu with hu | rfl | rfl <;>
      refine insertPerm_apply_of_ne ?_ ?_ ?_ <;>
      simp [Prod.ext_iff, left, right, Fin.ext_iff, *] <;> omega
  · simp only [not_or] at hu
    exact Or.inl (insertPerm_apply_of_ne hu.1 hu.2.1 hu.2.2)

/-- In every state of a closed braid each flow has a potential: on the strand in a position it
is minus the flow in the positions further to the right. -/
lemma exists_potential : ∀ (l : List (Y × Fin (n - 1))), (l.map Prod.fst).Nodup →
    ∀ Z : (Y ⊕ Fin n) × Bool → ℚ,
    (∀ p, Z (closedPerm l (.inr p, true)) = Z (.inr p, true)) →
    (∀ y ∈ l.map Prod.fst, Z (closedPerm l (.inl y, false)) + Z (closedPerm l (.inl y, true)) =
      Z (.inl y, false) + Z (.inl y, true)) →
    ∃ L : (Y ⊕ Fin n) × Bool → ℚ,
      (∀ p, L (closedPerm l (.inr p, true)) = L (.inr p, true)) ∧
      (∀ p b, L (.inr p, b) = -∑ q ∈ Finset.Ioi p, Z (.inr q, b)) ∧
      ∀ y ∈ l.map Prod.fst, L (closedPerm l (.inl y, true)) = L (.inl y, false) ∧
        L (.inl y, true) = L (.inl y, false) - Z (.inl y, false) ∧
        L (closedPerm l (.inl y, false)) =
          L (.inl y, false) - Z (closedPerm l (.inl y, true)) := by
  intro l
  induction l with
  | nil =>
    intro _ Z htop _
    have hZ : ∀ q, Z (.inr q, false) = Z (.inr q, true) := htop
    refine ⟨fun u => u.1.elim (fun _ => 0) fun p => -∑ q ∈ Finset.Ioi p, Z (.inr q, u.2),
      fun p => ?_, fun p b => rfl, by simp⟩
    show -∑ q ∈ Finset.Ioi p, Z (.inr q, false) = -∑ q ∈ Finset.Ioi p, Z (.inr q, true)
    simp only [hZ]
  | cons a l ih =>
    intro hnd Z htop hbal
    obtain ⟨y, i⟩ := a
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hy, hnd⟩ := hnd
    dsimp only at hy
    set σ := closedPerm ((y, i) :: l)
    set τ := closedPerm l
    have hne : left i ≠ right i := by simp [left, right, Fin.ext_iff]
    have hL : σ (.inr (left i), true) = (.inl y, true) := closedPerm_cons_left hy
    have hR : σ (.inr (right i), true) = (.inl y, false) := closedPerm_cons_right hy
    have hσy : ∀ b, σ (.inl y, b) = τ (.inr (if b then right i else left i), true) :=
      closedPerm_cons_visit (y, i) l
    have hσ : ∀ p, p ≠ left i → p ≠ right i → σ (.inr p, true) = τ (.inr p, true) :=
      fun p h₁ h₂ => closedPerm_cons_of_ne _ _ (by simp) (by simp [h₁]) (by simp [h₂])
    have hσl : ∀ {y'}, y' ∈ l.map Prod.fst → ∀ b, σ (.inl y', b) = τ (.inl y', b) :=
      fun {y'} h b => closedPerm_cons_of_ne _ _
        (by simpa using fun e : y' = y => hy (e ▸ h)) (by simp) (by simp)
    let δ : Fin n → ℚ := fun q =>
      (if q = left i then Z (τ (.inr (left i), true)) - Z (.inr (left i), true) else 0) +
      if q = right i then Z (τ (.inr (right i), true)) - Z (.inr (right i), true) else 0
    let Z' : (Y ⊕ Fin n) × Bool → ℚ := fun u =>
      Z u + u.1.elim (fun _ => 0) fun q => if u.2 then δ q else 0
    have hZ'l : Z' (.inr (left i), true) = Z (τ (.inr (left i), true)) := by
      simp [Z', δ, hne]
    have hZ'r : Z' (.inr (right i), true) = Z (τ (.inr (right i), true)) := by
      simp [Z', δ, hne.symm]
    have hZτ : ∀ u, (∀ q, u ≠ ((.inr q, false) : (Y ⊕ Fin n) × Bool)) → Z' (τ u) = Z (τ u) := by
      intro u hu
      have h : ∀ q, τ u ≠ (.inr q, true) := fun q e => hu q ((closedPerm_eq_top_iff l).1 e)
      rcases hτ : τ u with ⟨_ | q, _ | _⟩
      all_goals first | (simp [Z']; done) | exact absurd hτ (h q)
    have htop' : ∀ p, Z' (τ (.inr p, true)) = Z' (.inr p, true) := by
      intro p
      rw [hZτ _ (by simp)]
      rcases eq_or_ne p (left i) with rfl | h₁
      · exact hZ'l.symm
      rcases eq_or_ne p (right i) with rfl | h₂
      · exact hZ'r.symm
      simp [Z', δ, h₁, h₂, ← hσ p h₁ h₂, htop]
    obtain ⟨L', hL'top, hL'formula, hL'y⟩ := ih hnd Z' htop' fun y' hy' => by
      rw [hZτ _ (by simp), hZτ _ (by simp), ← hσl hy', ← hσl hy']
      simpa [Z'] using hbal y' (List.mem_cons_of_mem _ hy')
    -- the two updates cancel
    have hcancel : Z (τ (.inr (left i), true)) - Z (.inr (left i), true) +
        (Z (τ (.inr (right i), true)) - Z (.inr (right i), true)) = 0 := by
      have h := hbal y (by simp)
      rw [hσy, hσy] at h
      simp only [Bool.false_eq_true, if_false, if_true] at h
      have h₁ := htop (left i)
      have h₂ := htop (right i)
      rw [hL] at h₁
      rw [hR] at h₂
      linear_combination h + h₁ + h₂
    have hsum : ∀ p, p ≠ left i → ∑ q ∈ Finset.Ioi p, Z' (.inr q, true) =
        ∑ q ∈ Finset.Ioi p, Z (.inr q, true) := by
      intro p hp
      have hiff : p < left i ↔ p < right i := by
        have : (p : ℕ) ≠ i := fun e => hp (Fin.ext e)
        simp only [left, right, Fin.lt_def]
        omega
      simp only [Z', Sum.elim_inr, if_true, δ, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_Ioi, hiff]
      split_ifs <;> linarith
    have hIoi : ∀ f : Fin n → ℚ, ∑ q ∈ Finset.Ioi (left i), f q =
        f (right i) + ∑ q ∈ Finset.Ioi (right i), f q := by
      intro f
      rw [← Finset.sum_insert (a := right i) (by simp)]
      congr 1
      ext q
      simp only [Finset.mem_Ioi, Finset.mem_insert, left, right, Fin.lt_def, Fin.ext_iff]
      omega
    have hformula : ∀ p b, (if b then -∑ q ∈ Finset.Ioi p, Z (.inr q, true) else L' (.inr p, b)) =
        -∑ q ∈ Finset.Ioi p, Z (.inr q, b) := by
      intro p b
      cases b
      · simp [hL'formula, Z']
      · simp
    let T : Fin n → ℚ := fun p => -∑ q ∈ Finset.Ioi p, Z (.inr q, true)
    let L : (Y ⊕ Fin n) × Bool → ℚ := fun u => u.1.elim
      (fun y' => if y' = y then T (if u.2 then left i else right i) else L' u)
      fun p => if u.2 then T p else L' u
    have hLτ : ∀ u, (∀ q, u ≠ ((.inr q, false) : (Y ⊕ Fin n) × Bool)) → u.1 ≠ .inl y →
        L (τ u) = L' (τ u) := by
      intro u hu huy
      have h : ∀ q, τ u ≠ (.inr q, true) := fun q e => hu q ((closedPerm_eq_top_iff l).1 e)
      rcases hτ : τ u with ⟨y' | q, b⟩
      · have : y' ≠ y := by
          rintro rfl
          rw [← closedPerm_apply_of_notMem hy b, (closedPerm l).injective.eq_iff] at hτ
          exact huy (by rw [hτ])
        simp [L, this]
      · cases b
        · simp [L]
        · exact absurd hτ (h q)
    refine ⟨L, fun p => ?_, fun p b => hformula p b, fun y' hy' => ?_⟩
    · rcases eq_or_ne p (left i) with rfl | h₁
      · simp [hL, L]
      rcases eq_or_ne p (right i) with rfl | h₂
      · simp [hR, L]
      rw [hσ p h₁ h₂, hLτ _ (by simp) (by simp), hL'top, hL'formula, hsum p h₁]
      simp [L, T]
    · rw [List.map_cons, List.mem_cons] at hy'
      rcases hy' with rfl | hy'
      · rw [hσy, hσy]
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [hLτ _ (by simp) (by simp), hLτ _ (by simp) (by simp), hL'top, hL'top, hL'formula,
          hL'formula, hsum (right i) hne.symm]
        refine ⟨by simp [L, T], ?_, ?_⟩
        · have h₂ := htop (right i)
          rw [hR] at h₂
          simp [L, T, hIoi, h₂]
          ring
        · simp [L, T, hIoi, hZ'r, hsum (right i) hne.symm]
          ring
      · have hne' : y' ≠ y := fun e => hy (e ▸ hy')
        rw [hσl hy', hσl hy', hLτ _ (by simp) (by simp [hne']), hLτ _ (by simp) (by simp [hne']),
          ← hZτ _ (by simp : ∀ q, ((.inl y', true) : (Y ⊕ Fin n) × Bool) ≠ (.inr q, false))]
        simpa [L, Z', hne'] using hL'y y' hy'

/-- The states of closed braids are flat. -/
lemma isFlat_closedPerm {l : List (Y × Fin (n - 1))} (hl : (l.map Prod.fst).Nodup) :
    IsFlat (closedPerm l) ((l.map Prod.fst).toFinset.map .inl) := by
  intro Z hZ
  have hmem : ∀ {y : Y}, y ∈ l.map Prod.fst →
      Sum.inl y ∈ (l.map Prod.fst).toFinset.map (.inl : Y ↪ Y ⊕ Fin n) := fun h =>
    Finset.mem_map_of_mem _ (List.mem_toFinset.2 h)
  have hdead : ∀ p b, Z (closedPerm l (.inr p, b)) = Z (.inr p, b) := fun p b =>
    hZ.1 (.inr p, b) (by simp)
  obtain ⟨L, htop, hformula, hy⟩ := exists_potential l hl Z (fun p => hdead p true)
    fun y h => hZ.2 _ (hmem h)
  refine ⟨L, fun u hu => ?_, fun x hx => ?_⟩
  · rcases u with ⟨y | p, b⟩
    · rw [closedPerm_apply_of_notMem fun h => hu (hmem h)]
    · cases b
      · have hZ' : ∀ q, Z (.inr q, true) = Z (.inr q, false) := fun q =>
          closedPerm_apply_false l q ▸ hdead q false
        rw [closedPerm_apply_false, hformula, hformula]
        simp only [hZ']
      · exact htop p
  · obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hx
    exact hy y (List.mem_toFinset.1 hy')

end SkeinState

end Canon
