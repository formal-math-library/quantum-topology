/-
Least surfaces of non-zero class.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cost
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve
import Mathlib.Order.WellFounded
import Mathlib.Data.Prod.Lex

/-!
# Least surfaces

Surfaces are compared first by their cost, then by their points on bridges, then by those in glued
regions and then by all their points. A least surface among the two-sided ones of non-zero class
exists when there is any, and it is connected, as every part of it is no larger and one has
non-zero class.

## Main definitions

* `PatternedComplex.Pattern.rank`, `PatternedComplex.Pattern.IsLeastSurface`.

## Main results

* `PatternedComplex.Pattern.exists_isLeastSurface`.
* `PatternedComplex.Pattern.IsLeastSurface.isConnected`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern)

open Classical in
/-- The points on bridges, those in glued regions, and all points. -/
noncomputable def weights : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (∑ d with C.IsBridge d, P.count d,
    toLex (∑ d with C.kind d = .glued, P.count d, ∑ d, P.count d))

/-- The cost and then the weights. -/
noncomputable def rank : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (P.cost.toNat, P.weights)

/-- A two-sided surface of non-zero class of least rank. -/
def IsLeastSurface : Prop :=
  (∃ s, P.IsCoorientation s ∧ ¬ C.IsNull (P.signedCount s)) ∧
    ∀ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t →
      ¬ C.IsNull (Q.signedCount t) → P.rank ≤ Q.rank

variable {P}

/-- Surfaces with fewer cost rank lower. -/
theorem rank_lt_of_cost_lt {Q : C.Pattern} (h : Q.cost < P.cost) : Q.rank < P.rank := by
  have := Q.cost_nonneg
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by omega))

/-- Surfaces of no more cost and lower weights rank lower. -/
theorem rank_lt_of_weights_lt {Q : C.Pattern} (h : Q.cost ≤ P.cost) (hw : Q.weights < P.weights) :
    Q.rank < P.rank := by
  rcases h.lt_or_eq with hlt | heq
  · exact rank_lt_of_cost_lt hlt
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [heq], hw⟩)

/-- Surfaces of no more cost and fewer points on bridges rank lower. -/
theorem rank_lt_of_bridges_lt [DecidablePred C.IsBridge] {Q : C.Pattern} (h : Q.cost ≤ P.cost)
    (hb : ∑ d with C.IsBridge d, Q.count d < ∑ d with C.IsBridge d, P.count d) :
    Q.rank < P.rank :=
  rank_lt_of_weights_lt h (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by convert hb)))

/-- Surfaces of no more cost and fewer points rank lower. -/
theorem rank_lt_of_count_le {Q : C.Pattern} (h : Q.cost ≤ P.cost)
    (hle : ∀ d, Q.count d ≤ P.count d) (hlt : ∃ d, Q.count d < P.count d) : Q.rank < P.rank := by
  classical
  obtain ⟨d, hd⟩ := hlt
  refine rank_lt_of_weights_lt h (Prod.Lex.toLex_lt_toLex.2 ?_)
  have hsum : ∀ (q : Fin C.size → Prop) [DecidablePred q],
      ∑ e with q e, Q.count e ≤ ∑ e with q e, P.count e := fun q _ =>
    Finset.sum_le_sum fun e _ => hle e
  rcases (hsum C.IsBridge).lt_or_eq with h₁ | h₁
  · exact Or.inl h₁
  refine Or.inr ⟨h₁, Prod.Lex.toLex_lt_toLex.2 ?_⟩
  rcases (hsum fun e => C.kind e = .glued).lt_or_eq with h₂ | h₂
  · exact Or.inl h₂
  exact Or.inr ⟨h₂, Finset.sum_lt_sum (fun e _ => hle e) ⟨d, Finset.mem_univ _, hd⟩⟩

/-- **Least surfaces exist.** -/
theorem exists_isLeastSurface {Q : C.Pattern} {t : Point Q.count → Bool}
    (ht : Q.IsCoorientation t) (hn : ¬ C.IsNull (Q.signedCount t)) :
    ∃ P : C.Pattern, P.IsLeastSurface := by
  obtain ⟨r, ⟨P, s, hs, hsn, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt
    {r | ∃ (P : C.Pattern) (s : Point P.count → Bool),
      P.IsCoorientation s ∧ ¬ C.IsNull (P.signedCount s) ∧ P.rank = r}
    ⟨_, Q, t, ht, hn, rfl⟩
  exact ⟨P, ⟨s, hs, hsn⟩, fun R u hu hun => not_lt.1 (hmin R.rank ⟨R, u, hu, hun, rfl⟩)⟩

namespace IsLeastSurface

variable (h : P.IsLeastSurface)
include h

/-- No surface of non-zero class ranks lower. -/
theorem false_of_rank_lt {Q : C.Pattern} {t : Point Q.count → Bool} (ht : Q.IsCoorientation t)
    (hn : ¬ C.IsNull (Q.signedCount t)) (hlt : Q.rank < P.rank) : False :=
  absurd (h.2 Q t ht hn) (not_le.2 hlt)

/-- No two surfaces of lower rank share the class. -/
theorem false_of_partition {Q : C.Pattern} {t : Point Q.count → Bool} (ht : Q.IsCoorientation t)
    (hn : ¬ C.IsNull (Q.signedCount t)) {keep : Point Q.count → Prop} (hp : Q.IsPartition keep)
    (h₁ : (part hp).rank < P.rank) (h₂ : (part hp.compl).rank < P.rank) : False :=
  (not_isNull_part_or hn hp).elim (fun e => h.false_of_rank_lt (ht.part hp) e h₁)
    fun e => h.false_of_rank_lt (ht.part hp.compl) e h₂

/-- **A surface of non-zero class with no more cost and points than a least one is connected.** -/
theorem isConnected_of_le {Q : C.Pattern} {t : Point Q.count → Bool} (ht : Q.IsCoorientation t)
    (hn : ¬ C.IsNull (Q.signedCount t)) (hc : Q.cost ≤ P.cost)
    (hle : ∀ d, Q.count d ≤ P.count d) : Q.IsConnected := fun p q => by
  classical
  by_contra hpq
  let R := fun x y : Point Q.count => y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x
  let keep : Point Q.count → Prop := fun x => Relation.EqvGen R p x
  have hstep : ∀ x y, R x y → (keep y ↔ keep x) := fun x y hxy =>
    ⟨fun e => Relation.EqvGen.trans _ _ _ e (Relation.EqvGen.symm _ _ (.rel _ _ hxy)),
      fun e => Relation.EqvGen.trans _ _ _ e (.rel _ _ hxy)⟩
  have hp : Q.IsPartition keep := ⟨fun x => hstep _ _ (Or.inl rfl),
    fun x => hstep _ _ (Or.inr (Or.inl rfl)), fun x => hstep _ _ (Or.inr (Or.inr rfl))⟩
  have hle₁ : ∀ d, partCount keep d ≤ P.count d := fun d => by
    have := count_eq_add (keep := keep) d
    have := hle d
    omega
  have hle₂ : ∀ d, partCount (fun x => ¬ keep x) d ≤ P.count d := fun d => by
    have := count_eq_add (keep := keep) d
    have := hle d
    omega
  have hpos : ∀ (k : Point Q.count → Prop) {x}, k x → 0 < partCount k x.1 := fun k x hx =>
    Finset.card_pos.2 ⟨x.2, by simp [keptNumbers, hx]⟩
  have hcost := cost_eq_add hp
  have := (part hp).cost_nonneg
  have := (part hp.compl).cost_nonneg
  refine h.false_of_partition ht hn hp
    (rank_lt_of_count_le (by omega) hle₁ ⟨q.1, ?_⟩)
    (rank_lt_of_count_le (by omega) hle₂ ⟨p.1, ?_⟩)
  · have := count_eq_add (keep := keep) q.1
    have := hpos (fun x => ¬ keep x) (x := q) hpq
    have := hle q.1
    show partCount keep q.1 < _
    omega
  · have := count_eq_add (keep := keep) p.1
    have := hpos keep (x := p) (Relation.EqvGen.refl p)
    have := hle p.1
    show partCount (fun x => ¬ keep x) p.1 < _
    omega

/-- **A least surface is connected.** -/
theorem isConnected : P.IsConnected :=
  let ⟨_, hs, hn⟩ := h.1
  h.isConnected_of_le hs hn le_rfl fun _ => le_rfl

end IsLeastSurface

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
