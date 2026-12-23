import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.SideBySide
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox
import Mathlib.GroupTheory.Nilpotent

/-!
# Words for braids side by side

A word read on the first or on the last of more strands draws its braid beside straight strands,
and stays in its term of the lower central series of the pure braid group.
-/

noncomputable section

namespace Canon.BraidWord

open Layer

variable {k m : ℕ}

/-- On the last strands a shifted word moves as before, and the first strands stay. -/
lemma coord_map_shift (f : Fin (m - 1) → Fin (k + m - 1)) (hf : ∀ i, (f i : ℕ) = k + i) :
    ∀ w : BraidWord m,
    (∀ q : Fin m, bottom (Layer.ofWord (w.map fun l => (f l.1, l.2))) (q.natAdd k) =
        (bottom (Layer.ofWord w) q).natAdd k ∧
      ∀ u, x (Layer.ofWord (w.map fun l => (f l.1, l.2))) (q.natAdd k) u =
          x (Layer.ofWord w) q u + k ∧
        y (Layer.ofWord (w.map fun l => (f l.1, l.2))) (q.natAdd k) u = y (Layer.ofWord w) q u) ∧
    ∀ p : Fin k, bottom (Layer.ofWord (w.map fun l => (f l.1, l.2))) (p.castAdd m) = p.castAdd m ∧
      ∀ u, x (Layer.ofWord (w.map fun l => (f l.1, l.2))) (p.castAdd m) u = (p : ℝ) + 1 ∧
        y (Layer.ofWord (w.map fun l => (f l.1, l.2))) (p.castAdd m) u = 0
  | [] => by
    simp [Layer.ofWord, bottom, x, y]
    intro q
    ring
  | (i, s) :: w => by
    obtain ⟨ih, ih'⟩ := coord_map_shift f hf w
    set c : ℝ := if s then 1 else -1
    have e : Layer.ofWord (((i, s) :: w).map fun l => (f l.1, l.2)) =
        some (f i, c) :: Layer.ofWord (w.map fun l => (f l.1, l.2)) := rfl
    have e' : Layer.ofWord ((i, s) :: w) = some (i, c) :: Layer.ofWord w := rfl
    have hl : BraidGroup.left (f i) = (BraidGroup.left i).natAdd k := by
      ext; simp [BraidGroup.left, hf]
    have hr : BraidGroup.right (f i) = (BraidGroup.right i).natAdd k := by
      ext; simp [BraidGroup.right, hf]; omega
    constructor
    · intro q
      have hinj : Function.Injective (Fin.natAdd k : Fin m → Fin (k + m)) :=
        fun a b h => by simpa [Fin.ext_iff] using h
      have hp : perm (some (f i, c)) (q.natAdd k) = (perm (some (i, c)) q).natAdd k := by
        simp only [perm, hl, hr]
        exact (hinj.swap_apply _ _ _)
      have hpush : push (some (f i, c)) (q.natAdd k) = push (some (i, c)) q := by
        simp only [push, hl, hr, hinj.eq_iff]
      rw [e, e']
      refine ⟨by simp [bottom, hp, (ih _).1], fun u => ?_⟩
      simp [x, y, hp, hpush, ((ih _).2 _).1, ((ih _).2 _).2]
      ring
    · intro p
      have h₁ : p.castAdd m ≠ BraidGroup.left (f i) := fun e => by
        simp [hl, Fin.ext_iff] at e; omega
      have h₂ : p.castAdd m ≠ BraidGroup.right (f i) := fun e => by
        simp [hr, Fin.ext_iff] at e; omega
      have hperm : perm (some (f i, c)) (p.castAdd m) = p.castAdd m :=
        Equiv.swap_apply_of_ne_of_ne h₁ h₂
      rw [e]
      refine ⟨by simp [bottom, hperm, (ih' p).1], fun u => ?_⟩
      simp [x, y, hperm, push, h₁, h₂, ((ih' p).2 _).1, ((ih' p).2 _).2]

/-- A word on the last strands draws its braid to the right of straight strands. -/
theorem strand_map_shift (f : Fin (m - 1) → Fin (k + m - 1)) (hf : ∀ i, (f i : ℕ) = k + i)
    (w : BraidWord m) : strand (w.map fun l => (f l.1, l.2)) =
      sideBySide (strand ([] : BraidWord k)) (strand w) := by
  obtain ⟨h₁, h₂⟩ := coord_map_shift f hf w
  funext p z
  refine p.addCases (fun p => ?_) fun q => ?_
  · rw [sideBySide, Fin.append_left, strand_nil, strand, ← x_ofWord, ← y_ofWord, ((h₂ p).2 _).1,
      ((h₂ p).2 _).2]
  · rw [sideBySide, Fin.append_right]
    ext j
    fin_cases j <;> simp [strand, ← x_ofWord, ← y_ofWord, ((h₁ q).2 _).1, ((h₁ q).2 _).2]

/-- A word on the first strands draws its braid to the left of straight strands. -/
theorem strand_map_first (f : Fin (k - 1) → Fin (k + m - 1)) (hf : ∀ i, (f i : ℕ) = i)
    (w : BraidWord k) : strand (w.map fun l => (f l.1, l.2)) =
      sideBySide (strand w) (strand ([] : BraidWord m)) := by
  have e : Layer.ofWord (w.map fun l => (f l.1, l.2)) = widen (Nat.le_add_right k m) w := by
    rw [widen]
    congr 1
    exact List.map_congr_left fun l _ => Prod.ext (Fin.ext (hf l.1)) rfl
  obtain ⟨h₁, h₂⟩ := coord_widen (Nat.le_add_right k m) w
  funext p z
  refine p.addCases (fun p => ?_) fun q => ?_
  · rw [sideBySide, Fin.append_left, show p.castAdd m = p.castLE (Nat.le_add_right k m) from rfl]
    ext j
    fin_cases j <;> simp [strand, ← x_ofWord, ← y_ofWord, e, ((h₁ p).2 _).1, ((h₁ p).2 _).2]
  · rw [sideBySide, Fin.append_right, strand_nil, strand, ← x_ofWord, ← y_ofWord, e,
      ((h₂ _ (Fin.le_coe_natAdd k q)).2 _).1, ((h₂ _ (Fin.le_coe_natAdd k q)).2 _).2]
    ext j
    fin_cases j <;> simp
    ring

/-- A pure word on the last strands is pure. -/
theorem toPerm_map_shift (f : Fin (m - 1) → Fin (k + m - 1)) (hf : ∀ i, (f i : ℕ) = k + i)
    {w : BraidWord m} (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) :
    BraidGroup.toPerm (BraidGroup.ofWord (w.map fun l => (f l.1, l.2))) = 1 := by
  obtain ⟨h₁, h₂⟩ := coord_map_shift f hf w
  have hb : bottom (Layer.ofWord (w.map fun l => (f l.1, l.2))) = 1 := by
    refine Equiv.ext fun p => p.addCases (fun p => (h₂ p).1) fun q => ?_
    rw [(h₁ q).1, bottom_ofWord, hw]
    simp
  rwa [bottom_ofWord, inv_eq_one] at hb

/-- A homomorphism of braid groups that keeps pure braids pure respects their lower central
series. -/
theorem map_mem_lowerCentralSeries {n : ℕ} (φ : BraidGroup m →* BraidGroup n)
    (hφ : ∀ y ∈ BraidGroup.pureBraidGroup m, φ y ∈ BraidGroup.pureBraidGroup n)
    {β : BraidGroup.pureBraidGroup m} {j : ℕ}
    (h : β ∈ (⊤ : Subgroup (BraidGroup.pureBraidGroup m)).lowerCentralSeries j) :
    (⟨φ β, hφ _ β.2⟩ : BraidGroup.pureBraidGroup n) ∈
      (⊤ : Subgroup (BraidGroup.pureBraidGroup n)).lowerCentralSeries j := by
  let g : BraidGroup.pureBraidGroup m →* BraidGroup.pureBraidGroup n :=
    (φ.comp (BraidGroup.pureBraidGroup m).subtype).codRestrict _ fun y => hφ _ y.2
  exact Subgroup.lowerCentralSeries_mono j le_top
    ((Subgroup.map_lowerCentralSeries ⊤ g j).le (Subgroup.mem_map_of_mem g h))

end Canon.BraidWord
