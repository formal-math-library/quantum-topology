/-
A push of one hole along the first generator.
-/
import Canon.Lemmas.StableMappingClass.Closing.Push.Fill
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The push along the first generator

With two holes, write `c` for the loop of the last one, which lies next to the first handle
`a, b`.  The automorphism with `a ↦ a⁻¹ c⁻¹ a c a`, `b ↦ b a⁻¹ c a`, `c ↦ a⁻¹ c a`, fixing the
other handles and the other hole, pushes the last hole along `a`.

## Main results

* `StableMappingClass.Closing.exists_pushLoop_eq_first`: the push.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Closing

variable {m : ℕ}

/-- The first generator `a`. -/
abbrev seedA (m : ℕ) : holedGroup (m + 1) 1 := FreeGroup.of (Sum.inl (Sum.inl 0))

/-- The first generator `b`. -/
abbrev seedB (m : ℕ) : holedGroup (m + 1) 1 := FreeGroup.of (Sum.inl (Sum.inr 0))

/-- The loop `c` of the last hole. -/
abbrev seedC (m : ℕ) : holedGroup (m + 1) 1 := circle (m + 1) 1 (Fin.last 1)

/-- The handle values that agree with `A`, `B` on the first handle and fix the others. -/
def firstHandleValues (A B : holedGroup (m + 1) 1) :
    Fin (m + 1) ⊕ Fin (m + 1) → holedGroup (m + 1) 1 :=
  Sum.elim (fun i => if i = 0 then A else FreeGroup.of (Sum.inl (Sum.inl i)))
    fun i => if i = 0 then B else FreeGroup.of (Sum.inl (Sum.inr i))

/-- Values keeping `c [a, b]` satisfy the relation. -/
theorem firstHandleValues_relation {A B C : holedGroup (m + 1) 1}
    (h : C * (A * B * A⁻¹ * B⁻¹) =
      (seedC m) * ((seedA m) * (seedB m) * (seedA m)⁻¹ * (seedB m)⁻¹)) :
    FreeGroup.lift (firstHandleValues A B) (Surface.surfaceRelator (m + 1)) *
      (List.ofFn ![circle (m + 1) 1 0, C]).prod = 1 := by
  set R := (List.ofFn fun i : Fin m =>
    (FreeGroup.of (Sum.inl (Sum.inl i.succ)) : holedGroup (m + 1) 1) *
      FreeGroup.of (Sum.inl (Sum.inr i.succ)) * (FreeGroup.of (Sum.inl (Sum.inl i.succ)))⁻¹ *
      (FreeGroup.of (Sum.inl (Sum.inr i.succ)))⁻¹).prod with hR
  have e : FreeGroup.lift (firstHandleValues A B) (Surface.surfaceRelator (m + 1)) =
      A * B * A⁻¹ * B⁻¹ * R := by
    simp [Surface.surfaceRelator_succ, map_list_prod, List.map_ofFn, Function.comp_def,
      firstHandleValues, hR]
  have e₀ := map_relation (MonoidHom.id (holedGroup (m + 1) 1))
  simp only [Surface.surfaceRelator_succ, map_mul, map_inv, map_list_prod, List.map_ofFn,
    Function.comp_def, FreeGroup.lift_apply_of, MonoidHom.id_apply, ← hR] at e₀
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at e₀ ⊢
  rw [show (Fin.succ 0 : Fin 2) = Fin.last 1 from rfl] at e₀
  rw [e]
  calc A * B * A⁻¹ * B⁻¹ * R * (circle (m + 1) 1 0 * C) =
      C⁻¹ * (C * (A * B * A⁻¹ * B⁻¹)) * R * circle (m + 1) 1 0 * C := by group
    _ = C⁻¹ * (seedC m) * (((seedA m) * (seedB m) * (seedA m)⁻¹ * (seedB m)⁻¹ * R) *
        (circle (m + 1) 1 0 * (seedC m))) * (seedC m)⁻¹ * C := by
      rw [h]; group
    _ = 1 := by rw [e₀]; group

/-- The endomorphism with values `A`, `B` on the first handle and `C` on the last hole. -/
def firstHandleEnd (A B C : holedGroup (m + 1) 1) :
    holedGroup (m + 1) 1 →* holedGroup (m + 1) 1 :=
  liftHom (firstHandleValues A B) ![circle (m + 1) 1 0, C]

/-- The values of `firstHandleEnd`. -/
theorem firstHandleEnd_values {A B C : holedGroup (m + 1) 1}
    (h : C * (A * B * A⁻¹ * B⁻¹) =
      (seedC m) * ((seedA m) * (seedB m) * (seedA m)⁻¹ * (seedB m)⁻¹)) :
    firstHandleEnd A B C (seedA m) = A ∧ firstHandleEnd A B C (seedB m) = B ∧
      firstHandleEnd A B C (seedC m) = C ∧
      firstHandleEnd A B C (circle (m + 1) 1 0) = circle (m + 1) 1 0 ∧
      ∀ i : Fin (m + 1), i ≠ 0 →
        firstHandleEnd A B C (FreeGroup.of (Sum.inl (Sum.inl i))) =
            FreeGroup.of (Sum.inl (Sum.inl i)) ∧
          firstHandleEnd A B C (FreeGroup.of (Sum.inl (Sum.inr i))) =
            FreeGroup.of (Sum.inl (Sum.inr i)) := by
  have r := firstHandleValues_relation h
  refine ⟨by simp [firstHandleEnd, firstHandleValues], by simp [firstHandleEnd, firstHandleValues],
    ?_, ?_, fun i hi => ⟨by simp [firstHandleEnd, firstHandleValues, hi],
      by simp [firstHandleEnd, firstHandleValues, hi]⟩⟩
  · rw [firstHandleEnd, liftHom_circle _ _ r]; rfl
  · rw [firstHandleEnd, liftHom_circle _ _ r]; rfl

/-- A composite of such endomorphisms fixing `a`, `b` and `c` is the identity. -/
theorem firstHandleEnd_comp {A B C A' B' C' : holedGroup (m + 1) 1}
    (h : C * (A * B * A⁻¹ * B⁻¹) = (seedC m) * ((seedA m) * (seedB m) * (seedA m)⁻¹ * (seedB m)⁻¹))
    (h' : C' * (A' * B' * A'⁻¹ * B'⁻¹) = (seedC m) *
        ((seedA m) * (seedB m) * (seedA m)⁻¹ * (seedB m)⁻¹))
    (hA : firstHandleEnd A' B' C' A = (seedA m)) (hB : firstHandleEnd A' B' C' B = (seedB m))
    (hC : firstHandleEnd A' B' C' C = (seedC m)) :
    (firstHandleEnd A' B' C').comp (firstHandleEnd A B C) = MonoidHom.id _ := by
  obtain ⟨ha, hb, hc, h0, hne⟩ := firstHandleEnd_values h
  obtain ⟨-, -, -, h0', hne'⟩ := firstHandleEnd_values h'
  refine holedGroup_hom_ext (fun x => ?_) fun j => ?_
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    rcases x with i | i <;> by_cases hi : i = 0
    · subst hi; rw [ha, hA]
    · rw [(hne i hi).1, (hne' i hi).1]
    · subst hi; rw [hb, hB]
    · rw [(hne i hi).2, (hne' i hi).2]
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    fin_cases j
    · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, h0, h0']
    · rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, hc, hC]

/-- **The push along the first generator.** -/
theorem exists_pushLoop_eq_first :
    ∃ s : fillKernel (m + 1) 0,
      pushLoop (m + 1) 0 s = FreeGroup.of (Sum.inl (Sum.inl (0 : Fin (m + 1)))) := by
  set A : holedGroup (m + 1) 1 :=
      (seedA m)⁻¹ * (seedC m)⁻¹ * (seedA m) * (seedC m) * (seedA m) with hA
  set B : holedGroup (m + 1) 1 := (seedB m) * (seedA m)⁻¹ * (seedC m) * (seedA m) with hB
  set C : holedGroup (m + 1) 1 := (seedA m)⁻¹ * (seedC m) * (seedA m) with hC
  set A' : holedGroup (m + 1) 1 := (seedC m) * (seedA m) * (seedC m)⁻¹ with hA'
  set B' : holedGroup (m + 1) 1 := (seedB m) * (seedC m)⁻¹ with hB'
  set C' : holedGroup (m + 1) 1 :=
      (seedC m) * (seedA m) * (seedC m) * (seedA m)⁻¹ * (seedC m)⁻¹ with hC'
  have h : C * (A * B * A⁻¹ * B⁻¹) = (seedC m) *
      ((seedA m) * (seedB m) * (seedA m)⁻¹ * (seedB m)⁻¹) := by
    rw [hA, hB, hC]; group
  have h' : C' * (A' * B' * A'⁻¹ * B'⁻¹) = (seedC m) *
      ((seedA m) * (seedB m) * (seedA m)⁻¹ * (seedB m)⁻¹) := by
    rw [hA', hB', hC']; group
  obtain ⟨ha, hb, hc, h0, hne⟩ := firstHandleEnd_values h
  obtain ⟨ha', hb', hc', -, -⟩ := firstHandleEnd_values h'
  let φ : MulAut (holedGroup (m + 1) 1) :=
    (firstHandleEnd A B C).toMulEquiv (firstHandleEnd A' B' C')
      (firstHandleEnd_comp h h'
        (by conv_lhs => rw [hA]
            simp only [map_mul, map_inv, ha', hc']; rw [hA', hC']; group)
        (by conv_lhs => rw [hB]
            simp only [map_mul, map_inv, ha', hb', hc']; rw [hA', hB', hC']; group)
        (by conv_lhs => rw [hC]
            simp only [map_mul, map_inv, ha', hc']; rw [hA', hC']; group))
      (firstHandleEnd_comp h' h
        (by conv_lhs => rw [hA']
            simp only [map_mul, map_inv, ha, hc]; rw [hA, hC]; group)
        (by conv_lhs => rw [hB']
            simp only [map_mul, map_inv, hb, hc]; rw [hB, hC]; group)
        (by conv_lhs => rw [hC']
            simp only [map_mul, map_inv, ha, hc]; rw [hA, hC]; group))
  have hφ : ∀ x, φ x = firstHandleEnd A B C x := fun _ => rfl
  let s : framedAut (m + 1) 1 := ⟨⟨![1, (seedA m)], φ⟩, fun j => by
    fin_cases j
    · simpa [hφ] using h0
    · simpa [hφ, hC, seedC] using hc⟩
  have hd : ∀ (j : Fin (0 + 1)), holedMap (m + 1) (fillMap 0) (s.1.left j.castSucc) = 1 :=
    fun j => by fin_cases j; simp [s]
  have hs : s ∈ fillKernel (m + 1) 0 := by
    refine framedAut_ext (fun j => by rw [framedMap_left, fillMap_apply, hd]; rfl) fun x => ?_
    rw [framedMap_right, transportEnd, liftHom_handle]
    change holedMap (m + 1) (fillMap 0) (firstHandleEnd A B C (FreeGroup.of (Sum.inl x))) =
      FreeGroup.of (Sum.inl x)
    have hlast : holedMap (m + 1) (fillMap 0) (circle (m + 1) 1 1) = 1 := holedMap_fillMap_last
    rcases x with i | i <;> by_cases hi : i = 0
    · subst hi; rw [ha, hA]; simp [hlast, seedC, mul_assoc]
    · rw [(hne i hi).1]; simp
    · subst hi; rw [hb, hB]; simp [hlast, seedC, mul_assoc]
    · rw [(hne i hi).2]; simp
  exact ⟨⟨s, hs⟩, by simp [pushLoop_apply, s]⟩

end StableMappingClass.Closing
