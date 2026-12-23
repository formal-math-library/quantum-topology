import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction

/-!
# Attaching strips around a disc

A strip on `m` strands has `m + m` ends: the first `m` outside, in order, and the others inside, in
reversed order. The diagram `attach m` puts a disc with `m` ends inside a strip, and `stack m` puts
one strip inside another.
-/

namespace Canon.ArcCode

open Sum

variable (m : ℕ)

/-- The holes of `attach`: the disc and the strip. -/
abbrev attachHoles : Fin 2 → ℕ := ![m, m + m]

/-- The holes of `stack`: the inner and the outer strip. -/
abbrev stackHoles : Fin 2 → ℕ := ![m + m, m + m]

/-- The partial sums of a cycle modulo two on the points of a circle. -/
def prefixSum {n : ℕ} (f : Fin n → ZMod 2) (t : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range t, if h : i < n then f ⟨i, h⟩ else 0

variable {m}

theorem prefixSum_succ {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    prefixSum f (i + 1) = prefixSum f i + f i := by
  rw [prefixSum, Finset.sum_range_succ, dif_pos i.isLt]
  rfl

theorem prefixSum_self {n : ℕ} (f : Fin n → ZMod 2) : prefixSum f n = ∑ i, f i := by
  rw [prefixSum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => dif_pos i.isLt

/-- Forward round a circle the partial sums of a cycle of total zero go on by its values. -/
theorem prefixSum_finRotate {n : ℕ} {f : Fin n → ZMod 2} (hf : ∑ i, f i = 0) (j : Fin n) :
    prefixSum f (finRotate n j) = prefixSum f j + f j := by
  rw [← prefixSum_succ]
  rcases n with _ | n
  · exact j.elim0
  rw [coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last, prefixSum_self, hf]
    rfl
  · rfl

/-- Backward round a circle, the same for the sums that include the point. -/
theorem prefixSum_finRotate_symm {n : ℕ} {f : Fin n → ZMod 2} (hf : ∑ i, f i = 0) (o : Fin n) :
    prefixSum f ((finRotate n).symm o + 1 : ℕ) = prefixSum f (o + 1 : ℕ) + f o := by
  have h := prefixSum_finRotate hf ((finRotate n).symm o)
  rw [Equiv.apply_symm_apply] at h
  rw [prefixSum_succ, prefixSum_succ, h]
  generalize prefixSum f ((finRotate n).symm o : ℕ) = a
  generalize f ((finRotate n).symm o) = b
  rw [add_assoc, CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]

/-- The end of a strip opposite to an outer end `j`. -/
def innerEnd (j : Fin m) : Fin (m + m) := Fin.natAdd m j.rev

/-- The outer end `j` of a strip. -/
def outerEnd (j : Fin m) : Fin (m + m) := Fin.castAdd m j

theorem val_innerEnd (j : Fin m) : (innerEnd j : ℕ) + (j + 1) = m + m := by
  simp [innerEnd]
  omega

/-- An end of a strip is an outer or an inner one. -/
theorem exists_end (x : Fin (m + m)) : (∃ j, x = outerEnd j) ∨ ∃ j, x = innerEnd j := by
  induction x using Fin.addCases with
  | left j => exact .inl ⟨j, rfl⟩
  | right j => exact .inr ⟨j.rev, by simp [innerEnd]⟩

/-- A function on the ends of a strip from its values at inner and outer ends. -/
def endCases {α : Sort*} (outer inner : Fin m → α) (x : Fin (m + m)) : α :=
  Fin.addCases outer (fun j => inner j.rev) x

@[simp]
theorem endCases_outerEnd {α : Sort*} (outer inner : Fin m → α) (j : Fin m) :
    endCases outer inner (outerEnd j) = outer j := by
  simp [endCases, outerEnd]

@[simp]
theorem endCases_innerEnd {α : Sort*} (outer inner : Fin m → α) (j : Fin m) :
    endCases outer inner (innerEnd j) = inner j := by
  show Fin.addCases outer (fun j => inner j.rev) (Fin.natAdd m j.rev) = inner j
  rw [Fin.addCases_right, Fin.rev_rev]

/-- The sum over the ends of a strip. -/
theorem sum_ends (f : Fin (m + m) → ZMod 2) :
    ∑ x, f x = (∑ j, f (outerEnd j)) + ∑ j, f (innerEnd j) := by
  rw [Fin.sum_univ_add, ← Equiv.sum_comp (Fin.revPerm (n := m)) fun j => f (Fin.natAdd m j)]
  rfl

/-- The prefix sums at outer ends are those of the outer ends. -/
theorem prefixSum_outerEnd (f : Fin (m + m) → ZMod 2) (j : ℕ) (hj : j ≤ m) :
    prefixSum f j = prefixSum (fun i => f (outerEnd i)) j := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < j := Finset.mem_range.1 hi
  rw [dif_pos (by omega : i < m + m), dif_pos (by omega : i < m)]
  rfl

/-- Counted back from the last end, the prefix sums are those of the inner ends. -/
theorem prefixSum_innerEnd {f : Fin (m + m) → ZMod 2} (hf : ∑ x, f x = 0) (t : ℕ) (ht : t ≤ m) :
    prefixSum f (m + m - t) = prefixSum (fun i => f (innerEnd i)) t := by
  induction t with
  | zero => rw [Nat.sub_zero, prefixSum_self, hf]; rfl
  | succ t ih =>
    have hstep := prefixSum_succ f (innerEnd ⟨t, by omega⟩)
    have hv := val_innerEnd (⟨t, by omega⟩ : Fin m)
    simp only at hv
    rw [show ((innerEnd ⟨t, by omega⟩ : Fin (m + m)) : ℕ) + 1 = m + m - t by omega,
      ih (by omega), show ((innerEnd ⟨t, by omega⟩ : Fin (m + m)) : ℕ) = m + m - (t + 1) by omega]
      at hstep
    rw [show t + 1 = (⟨t, by omega⟩ : Fin m).val + 1 from rfl,
      prefixSum_succ (fun i => f (innerEnd i))]
    simp only
    rw [hstep, add_assoc (prefixSum f _), CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]

variable (m)

/-- The pairing of `attach`. -/
def attachPairing : Point (attachHoles m) m → Point (attachHoles m) m
  | inl ⟨0, j⟩ => inl ⟨1, innerEnd j⟩
  | inl ⟨1, x⟩ => endCases (fun j => inr j) (fun j => inl ⟨0, j⟩) x
  | inr o => inl ⟨1, outerEnd o⟩

theorem attachPairing_outerEnd (j : Fin m) :
    attachPairing m (inl ⟨1, outerEnd j⟩) = inr j :=
  endCases_outerEnd (α := Point (attachHoles m) m) (fun j => inr j) (fun j => inl ⟨0, j⟩) j

theorem attachPairing_innerEnd (j : Fin m) :
    attachPairing m (inl ⟨1, innerEnd j⟩) = inl ⟨0, j⟩ :=
  endCases_innerEnd (α := Point (attachHoles m) m) (fun j => inr j) (fun j => inl ⟨0, j⟩) j

theorem attachPairing_attachPairing (x : Point (attachHoles m) m) :
    attachPairing m (attachPairing m x) = x := by
  rcases x with ⟨i, j⟩ | o
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact attachPairing_innerEnd m j
    · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_end (m := m) j
      · rw [attachPairing_outerEnd]; rfl
      · rw [attachPairing_innerEnd]; rfl
  · exact attachPairing_outerEnd m o

theorem attachPairing_ne (x : Point (attachHoles m) m) : attachPairing m x ≠ x := by
  rcases x with ⟨i, j⟩ | o
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Sigma.fst (Sum.inl_injective h))
    · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_end (m := m) j
      · rw [attachPairing_outerEnd]; exact Sum.inr_ne_inl
      · rw [attachPairing_innerEnd]
        exact fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Sigma.fst (Sum.inl_injective h))
  · exact Sum.inl_ne_inr

/-- The diagram with a disc of `m` ends inside a strip, whose outer ends go to the rim. -/
def attach : ArcCode (attachHoles m) m :=
  .mk
    (numFreeCircles := 0)
    (arc := Function.Involutive.toPerm (attachPairing m) (attachPairing_attachPairing m))
    (arc_arc := attachPairing_attachPairing m)
    (arc_ne := attachPairing_ne m)
    (isPlanar := isPlanarPairing_of_faceFunction (attachPairing_attachPairing m)
      (attachPairing_ne m) fun g hg hhole hrim => by
        let a : Fin m → ZMod 2 := fun j => g (inl ⟨0, j⟩)
        let s : Fin (m + m) → ZMod 2 := fun x => g (inl ⟨1, x⟩)
        let b : Fin m → ZMod 2 := fun o => g (inr o)
        have ha : (fun j => s (innerEnd j)) = a := funext fun j => hg (inl ⟨0, j⟩)
        have hb : (fun j => s (outerEnd j)) = b := funext fun o => hg (inr o)
        have hinner : ∀ j : Fin m, prefixSum s (innerEnd j : ℕ) = prefixSum a j + a j := fun j => by
          rw [← prefixSum_succ, ← ha, ← prefixSum_innerEnd (hhole 1) _ j.isLt]
          congr 1
          have := val_innerEnd j
          omega
        have houter : ∀ o : Fin m, prefixSum s (outerEnd o : ℕ) = prefixSum b o := fun o => by
          rw [← hb]; exact prefixSum_outerEnd s o o.isLt.le
        refine ⟨Sum.elim
          (fun y => prefixSum (fun j => g (inl ⟨y.1, j⟩)) y.2)
          (fun o => prefixSum b (o + 1)), ?_, ?_⟩
        · rintro (⟨i, j⟩ | o)
          · exact prefixSum_finRotate (hhole i) j
          · exact prefixSum_finRotate_symm hrim o
        · rintro (⟨i, j⟩ | o)
          · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · exact hinner j
            · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := m) j
              · show Sum.elim _ _ (attachPairing m (inl ⟨1, outerEnd c⟩)) = _
                rw [attachPairing_outerEnd]
                show prefixSum b (c + 1) = prefixSum s (outerEnd c : ℕ) + g (inl ⟨1, outerEnd c⟩)
                rw [prefixSum_succ, houter c, show g (inl ⟨1, outerEnd c⟩) = b c from congrFun hb c]
              · show Sum.elim _ _ (attachPairing m (inl ⟨1, innerEnd c⟩)) = _
                rw [attachPairing_innerEnd]
                show prefixSum a c = prefixSum s (innerEnd c : ℕ) + g (inl ⟨1, innerEnd c⟩)
                rw [hinner c, show g (inl ⟨1, innerEnd c⟩) = a c from congrFun ha c, add_assoc,
                  CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
          · show prefixSum s (outerEnd o : ℕ) = prefixSum b (o + 1) + b o
            rw [houter o, prefixSum_succ, add_assoc, CharTwo.add_self_eq_zero
                (R := ZMod 2), add_zero])

/-- The pairing of `stack`. -/
def stackPairing : Point (stackHoles m) (m + m) → Point (stackHoles m) (m + m)
  | inl ⟨0, x⟩ => endCases (fun j => inl ⟨1, innerEnd j⟩) (fun j => inr (innerEnd j)) x
  | inl ⟨1, x⟩ => endCases (fun j => inr (outerEnd j)) (fun j => inl ⟨0, outerEnd j⟩) x
  | inr o => endCases (fun j => inl ⟨1, outerEnd j⟩) (fun j => inl ⟨0, innerEnd j⟩) o

theorem stackPairing_zero_outerEnd (j : Fin m) :
    stackPairing m (inl ⟨0, outerEnd j⟩) = inl ⟨1, innerEnd j⟩ :=
  endCases_outerEnd (α := Point (stackHoles m) (m + m)) (fun j => inl ⟨1, innerEnd j⟩)
    (fun j => inr (innerEnd j)) j

theorem stackPairing_zero_innerEnd (j : Fin m) :
    stackPairing m (inl ⟨0, innerEnd j⟩) = inr (innerEnd j) :=
  endCases_innerEnd (α := Point (stackHoles m) (m + m)) (fun j => inl ⟨1, innerEnd j⟩)
    (fun j => inr (innerEnd j)) j

theorem stackPairing_one_outerEnd (j : Fin m) :
    stackPairing m (inl ⟨1, outerEnd j⟩) = inr (outerEnd j) :=
  endCases_outerEnd (α := Point (stackHoles m) (m + m)) (fun j => inr (outerEnd j))
    (fun j => inl ⟨0, outerEnd j⟩) j

theorem stackPairing_one_innerEnd (j : Fin m) :
    stackPairing m (inl ⟨1, innerEnd j⟩) = inl ⟨0, outerEnd j⟩ :=
  endCases_innerEnd (α := Point (stackHoles m) (m + m)) (fun j => inr (outerEnd j))
    (fun j => inl ⟨0, outerEnd j⟩) j

theorem stackPairing_rim_outerEnd (j : Fin m) :
    stackPairing m (inr (outerEnd j)) = inl ⟨1, outerEnd j⟩ :=
  endCases_outerEnd (α := Point (stackHoles m) (m + m)) (fun j => inl ⟨1, outerEnd j⟩)
    (fun j => inl ⟨0, innerEnd j⟩) j

theorem stackPairing_rim_innerEnd (j : Fin m) :
    stackPairing m (inr (innerEnd j)) = inl ⟨0, innerEnd j⟩ :=
  endCases_innerEnd (α := Point (stackHoles m) (m + m)) (fun j => inl ⟨1, outerEnd j⟩)
    (fun j => inl ⟨0, innerEnd j⟩) j

theorem stackPairing_stackPairing (x : Point (stackHoles m) (m + m)) :
    stackPairing m (stackPairing m x) = x := by
  rcases x with ⟨i, j⟩ | o
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_end (m := m) j <;>
        simp only [stackPairing_zero_outerEnd, stackPairing_zero_innerEnd,
          stackPairing_one_outerEnd, stackPairing_one_innerEnd, stackPairing_rim_outerEnd,
          stackPairing_rim_innerEnd]
  · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_end o <;>
      simp only [stackPairing_zero_innerEnd,
          stackPairing_one_outerEnd, stackPairing_rim_outerEnd,
          stackPairing_rim_innerEnd]

theorem stackPairing_ne (x : Point (stackHoles m) (m + m)) : stackPairing m x ≠ x := by
  rcases x with ⟨i, j⟩ | o
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_end (m := m) j <;>
        simp only [stackPairing_zero_outerEnd, stackPairing_zero_innerEnd,
          stackPairing_one_outerEnd, stackPairing_one_innerEnd] <;>
        first
        | simp
          done
        | exact fun h => absurd (congrArg Sigma.fst (Sum.inl_injective h))
            (Fin.ne_of_val_ne (by simp))
  · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_end o <;>
      simp [stackPairing_rim_outerEnd, stackPairing_rim_innerEnd]

/-- The diagram of one strip inside another. -/
def stack : ArcCode (stackHoles m) (m + m) :=
  .mk
    (numFreeCircles := 0)
    (arc := Function.Involutive.toPerm (stackPairing m) (stackPairing_stackPairing m))
    (arc_arc := stackPairing_stackPairing m)
    (arc_ne := stackPairing_ne m)
    (isPlanar := isPlanarPairing_of_faceFunction (stackPairing_stackPairing m)
      (stackPairing_ne m) fun g hg hhole hrim => by
        let sA : Fin (m + m) → ZMod 2 := fun x => g (inl ⟨0, x⟩)
        let sB : Fin (m + m) → ZMod 2 := fun x => g (inl ⟨1, x⟩)
        let sR : Fin (m + m) → ZMod 2 := fun x => g (inr x)
        have hAB : (fun j => sA (outerEnd j)) = fun j => sB (innerEnd j) := funext fun j => by
          exact (hg (inl ⟨0, outerEnd j⟩)).symm.trans (congrArg g (stackPairing_zero_outerEnd m j))
        have hBR : (fun j => sB (outerEnd j)) = fun j => sR (outerEnd j) := funext fun j => by
          exact (hg (inl ⟨1, outerEnd j⟩)).symm.trans (congrArg g (stackPairing_one_outerEnd m j))
        have hAR : (fun j => sA (innerEnd j)) = fun j => sR (innerEnd j) := funext fun j => by
          exact (hg (inl ⟨0, innerEnd j⟩)).symm.trans (congrArg g (stackPairing_zero_innerEnd m j))
        have e₁ : ∀ j : Fin m, prefixSum sB (innerEnd j : ℕ) =
            prefixSum sA (outerEnd j : ℕ) + sA (outerEnd j) := fun j => by
          have h₁ : prefixSum sB (innerEnd j : ℕ) = prefixSum (fun i => sB (innerEnd i))
              (j + 1) := by
            rw [← prefixSum_innerEnd (hhole 1) _ j.isLt]
            congr 1
            have := val_innerEnd j
            omega
          rw [h₁, ← hAB, ← prefixSum_outerEnd sA _ j.isLt, ← prefixSum_succ]
          rfl
        have e₂ : ∀ j : Fin m, prefixSum sB (outerEnd j : ℕ) = prefixSum sR (outerEnd j : ℕ) :=
          fun j => by
          refine (prefixSum_outerEnd sB _ j.isLt.le).trans ?_
          rw [hBR]
          exact (prefixSum_outerEnd sR _ j.isLt.le).symm
        have e₃ : ∀ j : Fin m, prefixSum sA (innerEnd j : ℕ) = prefixSum sR (innerEnd j : ℕ) :=
          fun j => by
          have hv := val_innerEnd j
          rw [show (innerEnd j : ℕ) = m + m - (j + 1) by omega,
            prefixSum_innerEnd (hhole 0) _ j.isLt, prefixSum_innerEnd hrim _ j.isLt, hAR]
        refine ⟨Sum.elim
          (fun y => prefixSum (fun j => g (inl ⟨y.1, j⟩)) y.2)
          (fun o => prefixSum sR (o + 1)), ?_, ?_⟩
        · rintro (⟨i, j⟩ | o)
          · exact prefixSum_finRotate (hhole i) j
          · exact prefixSum_finRotate_symm hrim o
        · rintro (⟨i, x⟩ | o)
          · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := m) x
              · show Sum.elim _ _ (stackPairing m (inl ⟨0, outerEnd c⟩)) = _
                rw [stackPairing_zero_outerEnd]
                exact e₁ c
              · show Sum.elim _ _ (stackPairing m (inl ⟨0, innerEnd c⟩)) = _
                rw [stackPairing_zero_innerEnd]
                show prefixSum sR (innerEnd c + 1 : ℕ) = prefixSum sA (innerEnd c : ℕ) + sA
                    (innerEnd c)
                rw [prefixSum_succ, ← e₃ c, show sA (innerEnd c) = sR (innerEnd c) from
                    congrFun hAR c]
            · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := m) x
              · show Sum.elim _ _ (stackPairing m (inl ⟨1, outerEnd c⟩)) = _
                rw [stackPairing_one_outerEnd]
                show prefixSum sR (outerEnd c + 1 : ℕ) = prefixSum sB (outerEnd c : ℕ) + sB
                    (outerEnd c)
                rw [prefixSum_succ, ← e₂ c, show sB (outerEnd c) = sR (outerEnd c) from
                    congrFun hBR c]
              · show Sum.elim _ _ (stackPairing m (inl ⟨1, innerEnd c⟩)) = _
                rw [stackPairing_one_innerEnd]
                show prefixSum sA (outerEnd c : ℕ) = prefixSum sB (innerEnd c : ℕ) + sB (innerEnd c)
                rw [e₁ c, show sB (innerEnd c) = sA (outerEnd c) from (congrFun hAB c).symm,
                  add_assoc, CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
          · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end o
            · show Sum.elim _ _ (stackPairing m (inr (outerEnd c))) = _
              rw [stackPairing_rim_outerEnd]
              show prefixSum sB (outerEnd c : ℕ) = prefixSum sR (outerEnd c + 1 : ℕ) + sR
                  (outerEnd c)
              rw [prefixSum_succ, add_assoc, CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
              exact e₂ c
            · show Sum.elim _ _ (stackPairing m (inr (innerEnd c))) = _
              rw [stackPairing_rim_innerEnd]
              show prefixSum sA (innerEnd c : ℕ) = prefixSum sR (innerEnd c + 1 : ℕ) + sR
                  (innerEnd c)
              rw [prefixSum_succ, add_assoc, CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
              exact e₃ c)

end Canon.ArcCode
