/-
Reordering the rows or the columns of a grid diagram by counted commutations.
-/
import Canon.Grid.Moves
import Canon.Lemmas.Grid.Diagram
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Reordering by commutations

A permutation of the rows, or of the columns, of a grid diagram is made by one commutation for each
pair that it reverses, provided that each reversed pair is not interleaved.

## Main results

* `LowDimensionalTopology.GridMoves.commutesWithin_relabelRows`
* `LowDimensionalTopology.GridMoves.commutesWithin_relabelCols`
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram Equiv

variable {n : ℕ}

/-- The diagram `G'` is reached from `G` by at most `m` commutations. -/
inductive CommutesWithin : ℕ → Diagram n → Diagram n → Prop
  | refl (m : ℕ) (G : Diagram n) : CommutesWithin m G G
  | step {m : ℕ} {G H K : Diagram n} (h : G.IsCommutation H) (h' : CommutesWithin m H K) :
      CommutesWithin (m + 1) G K

/-- A larger bound on the number of commutations. -/
theorem CommutesWithin.mono {a b : ℕ} (hab : a ≤ b) {G G' : Diagram n}
    (h : CommutesWithin a G G') : CommutesWithin b G G' := by
  induction h generalizing b with
  | refl => exact .refl _ _
  | step h _ ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact .step h (ih (by omega))

/-- Two sequences of commutations one after the other. -/
theorem CommutesWithin.trans {a b : ℕ} {G G' G'' : Diagram n} (h : CommutesWithin a G G')
    (h' : CommutesWithin b G' G'') : CommutesWithin (a + b) G G'' := by
  induction h with
  | refl => exact h'.mono (by omega)
  | step h _ ih => exact (CommutesWithin.step h (ih h')).mono (by omega)

/-- A commutation can be undone by a commutation. -/
theorem isCommutation_symm {G G' : Diagram n} (h : G.IsCommutation G') : G'.IsCommutation G := by
  have hflip : ∀ a b c d : Fin n, OnOneArc a b c d → a ≠ b → c ≠ d → OnOneArc c d a b := by
    intro a b c d h hab hcd
    simp only [OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at *
    omega
  rcases h with ⟨i, j, hij, hj, harc, hO, hX⟩ | ⟨i, j, hij, hj, harc, hO, hX⟩
  · refine Or.inl ⟨i, j, hij, hj, ?_, ?_, ?_⟩
    · simp only [hO, hX, Perm.coe_mul, Function.comp_apply, swap_apply_left, swap_apply_right]
      exact hflip _ _ _ _ harc (G.O_ne_X i) (G.O_ne_X j)
    · rw [hO, mul_swap_mul_self]
    · rw [hX, mul_swap_mul_self]
  · refine Or.inr ⟨i, j, hij, hj, ?_, ?_, ?_⟩
    · have hne : ∀ r, G.O.symm r ≠ G.X.symm r := fun r h =>
        G.O_ne_X (G.O.symm r) (by rw [apply_symm_apply, h, apply_symm_apply])
      simp only [hO, hX, ← Perm.inv_def, mul_inv_rev, swap_inv, Perm.coe_mul, Function.comp_apply,
        swap_apply_left, swap_apply_right]
      exact hflip _ _ _ _ harc (hne i) (hne j)
    · rw [hO, swap_mul_self_mul]
    · rw [hX, swap_mul_self_mul]

/-- A sequence of commutations can be undone. -/
theorem CommutesWithin.symm {m : ℕ} {G G' : Diagram n} (h : CommutesWithin m G G') :
    CommutesWithin m G' G := by
  induction h with
  | refl => exact .refl _ _
  | @step m _ _ _ h _ ih => exact ih.trans (.step (isCommutation_symm h) (.refl 0 _))

/-- The pairs reversed by a permutation. -/
def reversals (π : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ π p.2 < π p.1

/-- A permutation other than the identity reverses two neighbours, and exchanging them first
leaves one reversed pair fewer. -/
theorem exists_descent {π : Perm (Fin n)} (h : π ≠ 1) :
    ∃ r s : Fin n, r < s ∧ (s : ℕ) ≤ r + 1 ∧ π s < π r ∧
      (reversals (π * swap r s)).card < (reversals π).card ∧
      ∀ a b, a < b → (π * swap r s) b < (π * swap r s) a →
        swap r s a < swap r s b ∧ π (swap r s b) < π (swap r s a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd (Equiv.ext fun a => a.elim0) h
    · exact ⟨m, rfl⟩
  have hmono : ¬ StrictMono π := fun hmono => h (Equiv.ext fun a =>
    congrFun (le_antisymm hmono.le_id hmono.id_le) a)
  rw [Fin.strictMono_iff_lt_succ] at hmono
  push Not at hmono
  obtain ⟨i, hi⟩ := hmono
  have hrs : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hlt : π i.succ < π i.castSucc :=
    lt_of_le_of_ne hi fun h => hrs.ne' (π.injective h)
  refine ⟨i.castSucc, i.succ, hrs, by simp, hlt, ?_, ?_⟩
  rotate_left
  · intro a b hab hba
    refine ⟨?_, hba⟩
    by_cases hp : a = i.castSucc ∧ b = i.succ
    · obtain ⟨rfl, rfl⟩ := hp
      simp only [Perm.coe_mul, Function.comp_apply, swap_apply_left, swap_apply_right] at hba
      exact absurd hba (lt_asymm hlt)
    · simp only [swap_apply_def]
      split_ifs <;>
        simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega
  refine lt_of_le_of_lt ?_
    (Finset.card_erase_lt_of_mem (s := reversals π) (a := (i.castSucc, i.succ))
      (by simp [reversals, hrs, hlt]))
  refine Finset.card_le_card_of_injOn
    (fun p => (swap i.castSucc i.succ p.1, swap i.castSucc i.succ p.2)) ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [reversals, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, reversals, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq]
    refine ⟨⟨?_, hp.2⟩, fun h => ?_⟩
    · have := hp.1
      by_cases hp' : a = i.castSucc ∧ b = i.succ
      · obtain ⟨rfl, rfl⟩ := hp'
        simp only [Perm.coe_mul, Function.comp_apply, swap_apply_left, swap_apply_right] at hp
        exact absurd hp.2 (lt_asymm hlt)
      · simp only [swap_apply_def]
        split_ifs <;>
          simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega
    · rw [swap_apply_eq_iff, swap_apply_eq_iff, swap_apply_left, swap_apply_right] at h
      exact absurd hp.1 (by rw [h.1, h.2]; exact lt_asymm hrs)
  · exact fun p _ q _ h => Prod.ext ((swap _ _).injective (congrArg Prod.fst h))
      ((swap _ _).injective (congrArg Prod.snd h))

/-- The diagram with the row `r` moved to the place `π r`. -/
def relabelRows (G : Diagram n) (π : Perm (Fin n)) : Diagram n where
  O := π * G.O
  X := π * G.X
  O_ne_X i h := G.O_ne_X i (π.injective h)

/-- The diagram with the column `c` moved to the place `π c`. -/
def relabelCols (G : Diagram n) (π : Perm (Fin n)) : Diagram n where
  O := G.O * π⁻¹
  X := G.X * π⁻¹
  O_ne_X i h := G.O_ne_X (π⁻¹ i) h

/-- Rows are moved by one commutation for each reversed pair, if these are not interleaved. -/
theorem commutesWithin_relabelRows (G : Diagram n) (π : Perm (Fin n))
    (h : ∀ r s, r < s → π s < π r →
      OnOneArc (G.O.symm r) (G.X.symm r) (G.O.symm s) (G.X.symm s)) :
    CommutesWithin (reversals π).card G (relabelRows G π) := by
  obtain ⟨d, hd⟩ : ∃ d, (reversals π).card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G π with
  | _ d ih =>
    by_cases h1 : π = 1
    · subst h1
      exact .refl _ _
    obtain ⟨r, s, hrs, hs, hlt, hcard, hmap⟩ := exists_descent h1
    have hstep : G.IsCommutation (relabelRows G (swap r s)) :=
      Or.inr ⟨r, s, hrs, hs, h r s hrs hlt, rfl, rfl⟩
    have hrest := ih _ (hd ▸ hcard) (relabelRows G (swap r s)) (π * swap r s)
      (fun a b hab hba => by
        have := h _ _ (hmap a b hab hba).1 (hmap a b hab hba).2
        simpa [relabelRows, ← Perm.inv_def, mul_inv_rev] using this) rfl
    have he : relabelRows (relabelRows G (swap r s)) (π * swap r s) = relabelRows G π := by
      ext1 <;> simp [relabelRows, mul_assoc]
    rw [he] at hrest
    exact (CommutesWithin.step hstep hrest).mono (by omega)

/-- Columns are moved by one commutation for each reversed pair, if these are not interleaved. -/
theorem commutesWithin_relabelCols (G : Diagram n) (π : Perm (Fin n))
    (h : ∀ r s, r < s → π s < π r → OnOneArc (G.O r) (G.X r) (G.O s) (G.X s)) :
    CommutesWithin (reversals π).card G (relabelCols G π) := by
  obtain ⟨d, hd⟩ : ∃ d, (reversals π).card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G π with
  | _ d ih =>
    by_cases h1 : π = 1
    · subst h1
      have he : relabelCols G 1 = G := by ext1 <;> simp [relabelCols]
      rw [he]
      exact .refl _ _
    obtain ⟨r, s, hrs, hs, hlt, hcard, hmap⟩ := exists_descent h1
    have hstep : G.IsCommutation (relabelCols G (swap r s)) :=
      Or.inl ⟨r, s, hrs, hs, h r s hrs hlt, by simp [relabelCols], by simp [relabelCols]⟩
    have hrest := ih _ (hd ▸ hcard) (relabelCols G (swap r s)) (π * swap r s)
      (fun a b hab hba => by
        have := h _ _ (hmap a b hab hba).1 (hmap a b hab hba).2
        simpa [relabelCols] using this) rfl
    have he : relabelCols (relabelCols G (swap r s)) (π * swap r s) = relabelCols G π := by
      ext1 <;> simp [relabelCols, mul_assoc]
    rw [he] at hrest
    exact (CommutesWithin.step hstep hrest).mono (by omega)

end LowDimensionalTopology.GridMoves
