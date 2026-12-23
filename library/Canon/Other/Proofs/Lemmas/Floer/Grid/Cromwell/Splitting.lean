import Canon.Other.Proofs.Lemmas.Floer.Grid.Commutation
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splittings of rows and of columns

A split row gives a stabilisation only if the new column is next to a marking of the row. Past
every other column the new one moves by commutations, so every split row, and likewise every split
column, is reached by grid moves.
-/

namespace Canon.GridDiagram

open Equiv

variable {n : ℕ} (G : GridDiagram n)

/-- The two new rows of a stabilisation, seen from the old ones. -/
theorem succAbove_adjacent {p q : Fin (n + 1)} {j : Fin n}
    (h : (p = j.castSucc ∧ q = j.succ) ∨ (p = j.succ ∧ q = j.castSucc)) (v : Fin n) :
    (v = j ∧ p.succAbove v = q ∧ q.succAbove v = p) ∨
      (v ≠ j ∧ p.succAbove v = q.succAbove v ∧ p.succAbove v ≠ p ∧ p.succAbove v ≠ q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases eq_or_ne v j with rfl | hv
  · exact Or.inl ⟨rfl, by simp, by simp⟩
  · refine Or.inr ⟨hv, ?_⟩
    simp only [Fin.succAbove, Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ] at hv ⊢
    split_ifs <;> simp <;> omega
  · exact Or.inl ⟨rfl, by simp, by simp⟩
  · refine Or.inr ⟨hv, ?_⟩
    simp only [Fin.succAbove, Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ] at hv ⊢
    split_ifs <;> simp <;> omega

/-- A permutation with one new pair inserted. -/
theorem exists_perm_insert (g : Perm (Fin n)) (c p : Fin (n + 1)) :
    ∃ f : Perm (Fin (n + 1)), f c = p ∧ ∀ s, f (c.succAbove s) = p.succAbove (g s) :=
  ⟨(finSuccEquiv' c).trans ((Equiv.optionCongr g).trans (finSuccEquiv' p).symm), by simp,
    fun s ↦ by simp⟩

/-- A row may be split with the new column anywhere. -/
theorem exists_split (j : Fin n) (c p q : Fin (n + 1))
    (h : (p = j.castSucc ∧ q = j.succ) ∨ (p = j.succ ∧ q = j.castSucc)) :
    ∃ H : GridDiagram (n + 1), H.O c = p ∧ H.X c = q ∧
      (∀ i, H.O (c.succAbove i) = p.succAbove (G.O i) ∧
        H.X (c.succAbove i) = q.succAbove (G.X i)) ∧ G.IsSplitting H j c p q := by
  obtain ⟨O', hOc, hO⟩ := exists_perm_insert G.O c p
  obtain ⟨X', hXc, hX⟩ := exists_perm_insert G.X c q
  have hne : ∀ i, O' i ≠ X' i := fun i ↦ by
    rcases Fin.eq_self_or_eq_succAbove c i with rfl | ⟨s, rfl⟩
    · rw [hOc, hXc]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Fin.ext_iff]
    · rw [hO, hX]
      intro e
      have hG := G.O_ne_X s
      rcases succAbove_adjacent h (G.O s) with ⟨e₁, e₂, -⟩ | ⟨-, e₁, -⟩
      · exact Fin.succAbove_ne q (G.X s) (e.symm.trans e₂)
      · exact hG (Fin.succAbove_right_injective (e₁.symm.trans e))
  exact ⟨⟨O', X', hne, Nat.succ_pos _⟩, hOc, hXc, fun i ↦ ⟨hO i, hX i⟩,
    h, hOc, hXc, fun i ↦ ⟨hO i, hX i⟩⟩

/-- A grid move can be undone by a grid move. -/
theorem gridMove_symm {x y : Σ n, GridDiagram n} (h : GridMove x y) : GridMove y x := by
  cases h with
  | cyclicPermutation h => exact .cyclicPermutation h.symm
  | @commutation n G G' h =>
    exact .commutation (h.imp IsColumnCommutation.symm IsColumnCommutation.symm)
  | stabilization h => exact .destabilization h
  | destabilization h => exact .stabilization h

/-- Sequences of grid moves can be undone. -/
theorem moveReachable_symm {m : ℕ} {G : GridDiagram n} {H : GridDiagram m}
    (h : G.MoveReachable H) : H.MoveReachable G :=
  haveI : Std.Symm GridMove := ⟨fun _ _ ↦ gridMove_symm⟩
  Std.Symm.symm (r := Relation.ReflTransGen GridMove) _ _ h

variable {G}

/-- Across a column of `G` without a marking in the row `j` the new column of a splitting of `j`
moves by a commutation. -/
theorem IsSplitting.isColumnCommutation {K K' : GridDiagram (n + 1)} {j v : Fin n}
    {p q : Fin (n + 1)} (h : G.IsSplitting K j v.castSucc p q)
    (h' : G.IsSplitting K' j v.succ p q) (hO : G.O v ≠ j) (hX : G.X v ≠ j) :
    K.IsColumnCommutation K' := by
  obtain ⟨hpq, hOc, hXc, hs⟩ := h
  obtain ⟨-, hOc', hXc', hs'⟩ := h'
  have key : ∀ f f' : Perm (Fin (n + 1)), ∀ (e : Fin (n + 1)) (g : Fin n → Fin (n + 1)),
      f v.castSucc = e → (∀ s, f (v.castSucc.succAbove s) = g s) →
      f' v.succ = e → (∀ s, f' (v.succ.succAbove s) = g s) →
      f' = f * swap v.castSucc v.succ := by
    intro f f' e g h₁ h₂ h₃ h₄
    refine Equiv.ext fun x ↦ ?_
    rcases Fin.eq_self_or_eq_succAbove v.succ x with rfl | ⟨s, rfl⟩
    · simp [h₁, h₃]
    · rw [h₄, Perm.mul_apply, ← h₂]
      congr 1
      rcases succAbove_adjacent (p := v.succ) (q := v.castSucc) (Or.inr ⟨rfl, rfl⟩) s with
        ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂, e₃⟩
      · rw [e₁, e₂, swap_apply_left]
      · rw [swap_apply_of_ne_of_ne e₃ e₂, e₁]
  refine ⟨v.castSucc, v.succ, ?_, ?_, key _ _ _ _ hOc (fun s ↦ (hs s).1) hOc' fun s ↦ (hs' s).1,
    key _ _ _ _ hXc (fun s ↦ (hs s).2) hXc' fun s ↦ (hs' s).2⟩
  · rw [Fin.sub_val_of_le v.castSucc_lt_succ.le]
    simp
  · obtain ⟨hv₁, hv₂⟩ := hs v
    rw [show v.castSucc.succAbove v = v.succ by simp] at hv₁ hv₂
    rw [hOc, hXc, hv₁, hv₂]
    rcases succAbove_adjacent hpq (G.O v) with ⟨e, -⟩ | ⟨-, -, e₁, e₂⟩
    · exact absurd e hO
    rcases succAbove_adjacent hpq (G.X v) with ⟨e, -⟩ | ⟨-, e₃, e₄, e₅⟩
    · exact absurd e hX
    rw [← e₃]
    simp only [ne_eq, Fin.ext_iff] at e₁ e₂ e₄ e₅
    simp only [NonInterleaved, inOpenArc_iff_order]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

variable (G)

/-- Whether moves reach the splitting of a row does not depend on the new column, for any
equivalence that contains the commutations across columns without a marking in that row and
relates both positions of the new column next to a column with one. -/
theorem splitting_position_irrel (j : Fin n) (P : Fin (n + 1) → Prop)
    (hadj : ∀ v : Fin n, (G.O v = j ∨ G.X v = j) → (P v.castSucc ↔ P v.succ))
    (hother : ∀ v : Fin n, G.O v ≠ j → G.X v ≠ j → (P v.castSucc ↔ P v.succ))
    (c c' : Fin (n + 1)) : P c ↔ P c' := by
  have key : ∀ c, P c ↔ P 0 := fun c ↦ by
    induction c using Fin.induction with
    | zero => rfl
    | succ v ih =>
      by_cases hv : G.O v = j ∨ G.X v = j
      · exact (hadj v hv).symm.trans ih
      · exact (hother v (fun e ↦ hv (.inl e)) fun e ↦ hv (.inr e)).symm.trans ih
  exact (key c).trans (key c').symm

variable {G}

/-- Every splitting of a row is reached by grid moves. -/
theorem IsSplitting.moveReachable {H : GridDiagram (n + 1)} {j : Fin n} {c p q : Fin (n + 1)}
    (h : G.IsSplitting H j c p q) : G.MoveReachable H := by
  let P (c : Fin (n + 1)) : Prop := ∀ K, G.IsSplitting K j c p q → G.MoveReachable K
  have hP : ∀ i, G.O i = j ∨ G.X i = j → ∀ c, c = i.castSucc ∨ c = i.succ → P c :=
    fun i hi c hc K hK ↦ .single (.stabilization ⟨j, i, hi, c, hc, p, q, hK⟩)
  suffices P c from this H h
  refine (G.splitting_position_irrel j P
    (fun v hv ↦ iff_of_true (hP v hv _ (.inl rfl)) (hP v hv _ (.inr rfl)))
    (fun v hO hX ↦ ⟨fun hc K' hK' ↦ ?_, fun hc K hK ↦ ?_⟩) _ c).1
    (hP (G.O.symm j) (.inl (G.O.apply_symm_apply j)) _ (.inr rfl))
  · obtain ⟨K, -, -, -, hK⟩ := G.exists_split j v.castSucc p q h.1
    exact (hc K hK).tail (.commutation (.inl (hK.isColumnCommutation hK' hO hX)))
  · obtain ⟨K', -, -, -, hK'⟩ := G.exists_split j v.succ p q h.1
    exact (hc K' hK').tail (.commutation (.inl (hK.isColumnCommutation hK' hO hX).symm))

/-- A split column whose new row is next to a marking of the column is a split row. -/
theorem IsSplitting.isSplitting_transpose {K : GridDiagram (n + 1)} {j v : Fin n}
    {c p q : Fin (n + 1)} (h : G.transpose.IsSplitting K j c p q)
    (hv : G.transpose.O v = j ∨ G.transpose.X v = j) (hc : c = v.castSucc ∨ c = v.succ) :
    ∃ c' p' q', G.IsSplitting K.transpose v c' p' q' := by
  obtain ⟨hpq, hOc, hXc, hs⟩ := h
  obtain ⟨d, hcd⟩ : ∃ d, (c = v.castSucc ∧ d = v.succ) ∨ (c = v.succ ∧ d = v.castSucc) := by
    rcases hc with rfl | rfl
    exacts [⟨_, .inl ⟨rfl, rfl⟩⟩, ⟨_, .inr ⟨rfl, rfl⟩⟩]
  have hd : c.succAbove v = d := by rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hd' : d.succAbove v = c := by rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hdc : ∀ y, y ≠ v → d.succAbove y = c.succAbove y := fun y hy ↦ by
    rcases succAbove_adjacent hcd y with ⟨e, -⟩ | ⟨-, e, -⟩
    exacts [absurd e hy, e.symm]
  have hp : p.succAbove j = q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hq : q.succAbove j = p := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hne : ∀ x, x ≠ j → p.succAbove x = q.succAbove x := fun x hx ↦ by
    rcases succAbove_adjacent hpq x with ⟨e, -⟩ | ⟨-, e, -⟩
    exacts [absurd e hx, e]
  -- the rows of the old markings in the new diagram
  have hO : ∀ x, K.transpose.O (p.succAbove x) = c.succAbove (G.O x) := fun x ↦
    (symm_apply_eq _).2 (by simp [(hs _).1, transpose])
  have hX : ∀ x, K.transpose.X (q.succAbove x) = c.succAbove (G.X x) := fun x ↦
    (symm_apply_eq _).2 (by simp [(hs _).2, transpose])
  have hOp : K.transpose.O p = c := (symm_apply_eq _).2 hOc.symm
  have hXq : K.transpose.X q = c := (symm_apply_eq _).2 hXc.symm
  rcases hv with hv | hv
  · obtain rfl : v = G.O j := (G.O.symm_apply_eq).1 hv
    refine ⟨q, d, c, hcd.symm.imp And.symm And.symm, ?_, hXq, fun x ↦ ⟨?_, hX x⟩⟩
    · rw [← hp, hO, hd]
    · rcases eq_or_ne x j with rfl | hx
      · rw [hq, hOp, hd']
      · rw [← hne x hx, hO, hdc _ fun e ↦ hx (G.O.injective e)]
  · obtain rfl : v = G.X j := (G.X.symm_apply_eq).1 hv
    refine ⟨p, c, d, hcd, hOp, ?_, fun x ↦ ⟨hO x, ?_⟩⟩
    · rw [← hq, hX, hd]
    · rcases eq_or_ne x j with rfl | hx
      · rw [hp, hXq, hd']
      · rw [hne x hx, hX, hdc _ fun e ↦ hx (G.X.injective e)]

/-- Every splitting of a column is reached by grid moves: the new row moves by commutations next
to the old `O`, and then the result is a splitting of the row of that `O`. -/
theorem IsSplitting.moveReachable_transpose {K : GridDiagram (n + 1)} {j : Fin n}
    {c p q : Fin (n + 1)} (h : G.transpose.IsSplitting K j c p q) :
    G.MoveReachable K.transpose := by
  let P (c : Fin (n + 1)) : Prop :=
    ∀ K, G.transpose.IsSplitting K j c p q → G.MoveReachable K.transpose
  have step : ∀ v : Fin n, G.transpose.O v ≠ j → G.transpose.X v ≠ j →
      (P v.castSucc ↔ P v.succ) := fun v hO hX ↦ by
    refine ⟨fun hc K' hK' ↦ ?_, fun hc K hK ↦ ?_⟩
    · obtain ⟨K, -, -, -, hK⟩ := G.transpose.exists_split j v.castSucc p q h.1
      exact (hc K hK).tail (.commutation (.inr (hK.isColumnCommutation hK' hO hX)))
    · obtain ⟨K', -, -, -, hK'⟩ := G.transpose.exists_split j v.succ p q h.1
      exact (hc K' hK').tail (.commutation (.inr (hK.isColumnCommutation hK' hO hX).symm))
  have near : ∀ v : Fin n, G.transpose.O v = j ∨ G.transpose.X v = j →
      P v.castSucc ∧ P v.succ := by
    intro v hv
    refine ⟨fun K hK ↦ ?_, fun K hK ↦ ?_⟩ <;>
      obtain ⟨_, _, _, h⟩ := hK.isSplitting_transpose hv (by simp) <;>
      exact h.moveReachable
  suffices P c from this K h
  exact (G.transpose.splitting_position_irrel j P
    (fun v hv ↦ iff_of_true (near v hv).1 (near v hv).2) step _ c).1
    (near (G.O j) (.inl (G.O.symm_apply_apply j))).2

end Canon.GridDiagram
