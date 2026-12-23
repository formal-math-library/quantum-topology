import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Mathlib.Data.Fintype.Inv
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Planar matchings

A planar matching from `n` points to `m` points is a crossingless matching of `n` bottom and `m`
top points of a strip, that is, a Temperley–Lieb diagram without closed loops. This file defines
stacking of two matchings with the count of the loops thereby closed, juxtaposition, reflection in
a horizontal line, and the cup, cap and cap-cup diagrams.
-/

namespace Canon

open Function Sum

namespace PlanarMatching

variable {n m k n' m' : ℕ}

/-- The place of a boundary point of the strip in the circular order that reads the bottom points
from left to right and then the top points from right to left. -/
def boundaryPosition : Fin n ⊕ Fin m → ℕ :=
  Sum.elim (fun i => i) (fun j => n + (m - 1 - j))

@[simp] theorem boundaryPosition_inl (i : Fin n) :
    boundaryPosition (inl i : Fin n ⊕ Fin m) = i := rfl

@[simp] theorem boundaryPosition_inr (j : Fin m) :
    boundaryPosition (inr j : Fin n ⊕ Fin m) = n + (m - 1 - j) := rfl

/-- No two of the pairs `{x, p x}` separate each other in the circular order of the boundary. -/
abbrev Noncrossing (p : Fin n ⊕ Fin m → Fin n ⊕ Fin m) : Prop :=
  ∀ x y, ¬(boundaryPosition x < boundaryPosition y ∧ boundaryPosition y < boundaryPosition (p x) ∧
    boundaryPosition (p x) < boundaryPosition (p y))

theorem boundaryPosition_injective : Injective (boundaryPosition : Fin n ⊕ Fin m → ℕ) := by
  rintro (i | j) (i' | j') h <;>
    simp only [boundaryPosition_inl, boundaryPosition_inr, inl.injEq, inr.injEq, Fin.ext_iff,
      reduceCtorEq] at h ⊢ <;>
    omega

end PlanarMatching

open PlanarMatching in
/-- A planar matching from `n` bottom points to `m` top points of a strip: the boundary points
are joined in pairs, and no two pairs separate each other in the circular order of the boundary.
These are the Temperley–Lieb diagrams without closed loops, up to isotopy.


-/
@[ext]
structure PlanarMatching (n m : ℕ) where
  /-- The other end of the arc at a boundary point. -/
  partner : Fin n ⊕ Fin m → Fin n ⊕ Fin m
  partner_involutive : Involutive partner
  partner_ne : ∀ x, partner x ≠ x
  noncrossing : Noncrossing partner

namespace PlanarMatching

variable {n m k n' m' : ℕ}

@[simp] theorem partner_partner (D : PlanarMatching n m) (x : Fin n ⊕ Fin m) :
    D.partner (D.partner x) = x :=
  D.partner_involutive x

instance : DecidableEq (PlanarMatching n m) := fun _ _ =>
  decidable_of_iff _ PlanarMatching.ext_iff.symm

instance : Fintype (PlanarMatching n m) :=
  Fintype.ofEquiv
    {p : Fin n ⊕ Fin m → Fin n ⊕ Fin m // (∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) ∧
      Noncrossing p}
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun D => ⟨D.partner, D.partner_involutive, D.partner_ne, D.noncrossing⟩ }

theorem noncrossing_swap (n : ℕ) : Noncrossing (Sum.swap : Fin n ⊕ Fin n → Fin n ⊕ Fin n) := by
  intro x y
  cases x <;> cases y <;> simp <;> omega

/-- The identity diagram: `n` vertical strands.

-/
protected def id (n : ℕ) : PlanarMatching n n where
  partner := Sum.swap
  partner_involutive := Sum.swap_swap
  partner_ne x := by cases x <;> simp
  noncrossing := noncrossing_swap n

theorem noncrossing_reflect (D : PlanarMatching n m) :
    Noncrossing fun x => (D.partner x.swap).swap := by
  intro x y
  have hpos : ∀ z : Fin m ⊕ Fin n,
      boundaryPosition z + boundaryPosition z.swap + 1 = n + m := by
    rintro (i | i) <;> simp <;> omega
  have h := D.noncrossing (D.partner y.swap) (D.partner x.swap)
  have h₁ := hpos x
  have h₂ := hpos y
  have h₃ := hpos (D.partner x.swap).swap
  have h₄ := hpos (D.partner y.swap).swap
  simp only [partner_partner] at h
  simp only [Sum.swap_swap] at h₃ h₄
  dsimp only
  omega

/-- Reflection of a diagram in a horizontal line: the point at a place of the bottom line goes to
the point at the same place of the top line and back, so it is the anti-automorphism of
`n`-diagrams when `n = m`.


-/
def reflect (D : PlanarMatching n m) : PlanarMatching m n where
  partner x := (D.partner x.swap).swap
  partner_involutive x := by simp
  partner_ne x h := D.partner_ne x.swap (by simpa using congrArg Sum.swap h)
  noncrossing := noncrossing_reflect D

/-- The diagram from no points to two points made of one arc. -/
def cup : PlanarMatching 0 2 where
  partner := Sum.elim Fin.elim0 fun j => inr j.rev
  partner_involutive := by
    unfold Involutive
    decide
  partner_ne := by decide
  noncrossing := by decide

/-- The diagram from two points to no points made of one arc. -/
def cap : PlanarMatching 2 0 := cup.reflect

section Stack

variable (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k)

/-- The arcs of the lower diagram, on the boundary points of two stacked diagrams; points of the
top line are fixed. -/
def lowerStep : Fin n ⊕ (Fin m ⊕ Fin k) → Fin n ⊕ (Fin m ⊕ Fin k) :=
  Sum.elim (fun i => (D₁.partner (inl i)).map id inl)
    (Sum.elim (fun j => (D₁.partner (inr j)).map id inl) (fun l => inr (inr l)))

/-- The arcs of the upper diagram, on the boundary points of two stacked diagrams; points of the
bottom line are fixed. -/
def upperStep : Fin n ⊕ (Fin m ⊕ Fin k) → Fin n ⊕ (Fin m ⊕ Fin k) :=
  Sum.map id D₂.partner

/-- The bottom and top points among the three lines of two stacked diagrams. -/
def outer : Fin n ⊕ Fin k → Fin n ⊕ (Fin m ⊕ Fin k) :=
  Sum.map id inr

/-- When `D₂` is stacked on `D₁`, two points are equivalent iff they lie on the same arc or
circle of the resulting picture. -/
def stackSetoid : Setoid (Fin n ⊕ (Fin m ⊕ Fin k)) :=
  Relation.EqvGen.setoid fun a b => D₁.lowerStep a = b ∨ D₂.upperStep a = b

theorem lowerStep_involutive : Involutive (D₁.lowerStep (k := k)) := by
  have h : ∀ z, D₁.lowerStep (k := k) (z.map id inl) = (D₁.partner z).map id inl := by
    rintro (i | j) <;> rfl
  rintro (i | j | l)
  · change D₁.lowerStep (Sum.map id inl (D₁.partner (inl i))) = _
    rw [h, partner_partner]
    rfl
  · change D₁.lowerStep (Sum.map id inl (D₁.partner (inr j))) = _
    rw [h, partner_partner]
    rfl
  · rfl

theorem upperStep_involutive : Involutive (D₂.upperStep (n := n)) := by
  rintro (i | x)
  · rfl
  · simp [upperStep]

theorem lowerStep_eq_self_iff (a : Fin n ⊕ (Fin m ⊕ Fin k)) :
    D₁.lowerStep a = a ↔ ∃ l, a = inr (inr l) := by
  have hinj : Injective (Sum.map id inl : Fin n ⊕ Fin m → Fin n ⊕ (Fin m ⊕ Fin k)) :=
    injective_id.sumMap inl_injective
  rcases a with i | j | l
  · simpa [lowerStep] using hinj.ne (D₁.partner_ne (inl i))
  · simpa [lowerStep] using hinj.ne (D₁.partner_ne (inr j))
  · simp [lowerStep]

theorem upperStep_eq_self_iff (a : Fin n ⊕ (Fin m ⊕ Fin k)) :
    D₂.upperStep a = a ↔ ∃ i, a = inl i := by
  rcases a with i | x
  · simp [upperStep]
  · simpa [upperStep] using D₂.partner_ne x

instance decidableRelStackSetoid : DecidableRel (stackSetoid D₁ D₂).r := fun a b =>
  decidable_of_iff _
    (Gluing.eqvGen_iff_sameCycle D₁.lowerStep_involutive D₂.upperStep_involutive a b).symm

theorem outer_injective : Injective (outer : Fin n ⊕ Fin k → Fin n ⊕ (Fin m ⊕ Fin k)) :=
  injective_id.sumMap inr_injective

theorem existsUnique_stackPartner (x : Fin n ⊕ Fin k) :
    ∃! y, y ≠ x ∧ (stackSetoid D₁ D₂).r (outer x) (outer y) := by
  have hend : ∀ a, D₁.lowerStep a = a ∨ D₂.upperStep a = a ↔ ∃ y, a = outer y := by
    intro a
    rw [lowerStep_eq_self_iff, upperStep_eq_self_iff, or_comm, Sum.exists]
    rfl
  obtain ⟨b, ⟨hbx, hbend, hb⟩, huniq⟩ :=
    Gluing.existsUnique_end D₁.lowerStep_involutive D₂.upperStep_involutive
      (fun a ha hb => by
        obtain ⟨l, rfl⟩ := (D₁.lowerStep_eq_self_iff a).1 ha
        simp [upperStep_eq_self_iff] at hb) ((hend _).2 ⟨x, rfl⟩)
  obtain ⟨y, rfl⟩ := (hend b).1 hbend
  exact ⟨y, ⟨fun h => hbx (congrArg outer h), hb⟩, fun z hz =>
    outer_injective (huniq _ ⟨outer_injective.ne hz.1, (hend _).2 ⟨z, rfl⟩, hz.2⟩)⟩

/-- The boundary point at the other end of the arc through an outer point of two stacked
diagrams. -/
def stackPartner (x : Fin n ⊕ Fin k) : Fin n ⊕ Fin k :=
  Fintype.choose (fun y => y ≠ x ∧ (stackSetoid D₁ D₂).r (outer x) (outer y))
    (existsUnique_stackPartner D₁ D₂ x)

theorem stackPartner_spec (x : Fin n ⊕ Fin k) : stackPartner D₁ D₂ x ≠ x ∧
    (stackSetoid D₁ D₂).r (outer x) (outer (stackPartner D₁ D₂ x)) :=
  Fintype.choose_spec _ (existsUnique_stackPartner D₁ D₂ x)

theorem stackPartner_eq_iff {x y : Fin n ⊕ Fin k} :
    stackPartner D₁ D₂ x = y ↔ y ≠ x ∧ (stackSetoid D₁ D₂).r (outer x) (outer y) :=
  ⟨fun h => h ▸ stackPartner_spec D₁ D₂ x,
    fun h => (existsUnique_stackPartner D₁ D₂ x).unique (stackPartner_spec D₁ D₂ x) h⟩

theorem stackPartner_involutive : Involutive (stackPartner D₁ D₂) := fun x =>
  (stackPartner_eq_iff D₁ D₂).2
    ⟨(stackPartner_spec D₁ D₂ x).1.symm, .symm _ _ (stackPartner_spec D₁ D₂ x).2⟩

theorem stackPartner_noncrossing : Noncrossing (stackPartner D₁ D₂) := fun x y => by
  rintro ⟨h₁, h₂, h₃⟩
  set px := stackPartner D₁ D₂ x
  set py := stackPartner D₁ D₂ y
  -- indicators of the two arcs of the stacked picture
  let F : Fin n ⊕ (Fin m ⊕ Fin k) → ZMod 2 := fun a =>
    if (stackSetoid D₁ D₂).r (outer x) a then 1 else 0
  let G : Fin n ⊕ (Fin m ⊕ Fin k) → ZMod 2 := fun a =>
    if (stackSetoid D₁ D₂).r (outer y) a then 1 else 0
  have hval : ∀ z w : Fin n ⊕ Fin k, (stackSetoid D₁ D₂).r (outer z) (outer w) ↔
      w = z ∨ w = stackPartner D₁ D₂ z := fun z w => by
    refine ⟨fun h => (em (w = z)).imp_right fun hw => ((stackPartner_eq_iff D₁ D₂).2 ⟨hw, h⟩).symm,
      ?_⟩
    rintro (rfl | rfl)
    exacts [.refl _, (stackPartner_spec D₁ D₂ z).2]
  have hFG : ∀ a, F a * G a = 0 := by
    intro a
    simp only [F, G]
    split_ifs with hx hy <;> simp
    have := (hval x y).1 (.trans _ _ _ hx (.symm _ _ hy))
    rcases this with h | h <;> simp only [h, px] at h₁ h₂ <;> omega
  have hinv : ∀ z a b, D₁.lowerStep a = b ∨ D₂.upperStep a = b →
      ((stackSetoid D₁ D₂).r (outer z) a ↔ (stackSetoid D₁ D₂).r (outer z) b) := fun z a b h =>
    ⟨fun hz => .trans _ _ _ hz (.rel _ _ h),
      fun hz => .trans _ _ _ hz (.symm _ _ (.rel _ _ h))⟩
  have hlow : ∀ (H : Fin n ⊕ (Fin m ⊕ Fin k) → ZMod 2), (∀ a, H (D₁.lowerStep a) = H a) →
      ∀ v : Fin n ⊕ Fin m, H ((D₁.partner v).map id inl) = H (v.map id inl) := by
    rintro H hH (i | j)
    · exact hH (inl i)
    · exact hH (inr (inl j))
  have hFl : ∀ a, F (D₁.lowerStep a) = F a := fun a =>
    if_congr (hinv x a _ (.inl rfl)).symm rfl rfl
  have hGl : ∀ a, G (D₁.lowerStep a) = G a := fun a =>
    if_congr (hinv y a _ (.inl rfl)).symm rfl rfl
  have hFu : ∀ v, F (inr (D₂.partner v)) = F (inr v) := fun v =>
    if_congr (hinv x (inr v) _ (.inr rfl)).symm rfl rfl
  have hGu : ∀ v, G (inr (D₂.partner v)) = G (inr v) := fun v =>
    if_congr (hinv y (inr v) _ (.inr rfl)).symm rfl rfl
  have W₁ := Gluing.sum_lt_eq_zero D₁.partner_involutive D₁.partner_ne boundaryPosition_injective
    (fun a b p q r => D₁.noncrossing a b ⟨p, q, r⟩)
    (hlow F hFl) (hlow G hGl) (fun v => hFG _)
  have W₂ := Gluing.sum_lt_eq_zero D₂.partner_involutive D₂.partner_ne boundaryPosition_injective
    (fun a b p q r => D₂.noncrossing a b ⟨p, q, r⟩) hFu hGu (fun v => hFG _)
  have T₁ := Gluing.sum_eq_zero_of_invariant D₁.partner_involutive D₁.partner_ne
    (f := fun v => F (v.map id inl)) (hlow F hFl)
  have T₂ := Gluing.sum_eq_zero_of_invariant D₂.partner_involutive D₂.partner_ne
    (f := fun v => G (inr v)) hGu
  -- in the composite, the two arcs meet an odd number of times
  have W : ∑ u : Fin n ⊕ Fin k, ∑ v : Fin n ⊕ Fin k, F (outer u) * G (outer v) *
      (if boundaryPosition u < boundaryPosition v then (1 : ZMod 2) else 0) = 1 := by
    have hFo : ∀ u, F (outer u) = (if u = x then 1 else 0) + if u = px then 1 else 0 := by
      intro u
      simp only [F, hval]
      by_cases e : u = x
      · subst e
        simp [px, (stackPartner_spec D₁ D₂ u).1.symm]
      · simp [e, px]
    have hGo : ∀ u, G (outer u) = (if u = y then 1 else 0) + if u = py then 1 else 0 := by
      intro u
      simp only [G, hval]
      by_cases e : u = y
      · subst e
        simp [py, (stackPartner_spec D₁ D₂ u).1.symm]
      · simp [e, py]
    simp only [hFo, hGo, add_mul, mul_add, Finset.sum_add_distrib]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> first | omega | decide
  let w : ℕ → ℕ → ZMod 2 := fun a b => if a < b then 1 else 0
  have hw : ∀ a b : ℕ, (if a < b then (1 : ZMod 2) else 0) = w a b := fun _ _ => rfl
  simp only [hw] at W₁ W₂ W
  simp only [Fintype.sum_sum_type, outer, Sum.map_inl, Sum.map_inr, id_eq, boundaryPosition_inl,
    boundaryPosition_inr] at W₁ W₂ T₁ T₂ W
  have hac : ∀ (i : Fin n) (j : ℕ), w i (n + j) = 1 := fun i j => if_pos (by omega)
  have hca : ∀ (i : Fin n) (j : ℕ), w (n + j) i = 0 := fun i j => if_neg (by omega)
  have hmc : ∀ (i : Fin m) (j : ℕ), w i (m + j) = 1 := fun i j => if_pos (by omega)
  have hcm : ∀ (i : Fin m) (j : ℕ), w (m + j) i = 0 := fun i j => if_neg (by omega)
  simp only [hac, hca, hmc, hcm, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_const_zero, zero_add] at W₁ W₂ W
  have hMM : (∑ i : Fin m, ∑ j : Fin m, F (inr (inl i)) * G (inr (inl j)) *
        w (n + (m - 1 - i)) (n + (m - 1 - j))) +
      (∑ i : Fin m, ∑ j : Fin m, F (inr (inl i)) * G (inr (inl j)) * w i j) =
      (∑ i : Fin m, F (inr (inl i))) * ∑ j : Fin m, G (inr (inl j)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [show w i j = 1 from if_pos h,
        show w (n + (m - 1 - i)) (n + (m - 1 - j)) = 0 from if_neg (by omega)]
      ring
    · rw [Fin.ext h, hFG]
      ring
    · rw [show w i j = 0 from if_neg (by omega),
        show w (n + (m - 1 - i)) (n + (m - 1 - j)) = 1 from if_pos (by omega)]
      ring
  have hCC : (∑ i : Fin k, ∑ j : Fin k, F (inr (inr i)) * G (inr (inr j)) *
        w (n + (k - 1 - i)) (n + (k - 1 - j))) =
      ∑ i : Fin k, ∑ j : Fin k, F (inr (inr i)) * G (inr (inr j)) *
        w (m + (k - 1 - i)) (m + (k - 1 - j)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg _ (if_congr (by omega) rfl rfl)
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at W W₁ W₂ hMM
  refine one_ne_zero (α := ZMod 2) ?_
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination
    W₁ + W₂ - W - hMM + hCC +
      ((∑ i : Fin k, G (inr (inr i))) - ∑ i : Fin m, G (inr (inl i))) * T₁ -
      (∑ i : Fin m, F (inr (inl i))) * (∑ i : Fin k, G (inr (inr i))) * h2

/-- Stacking `D₂` on top of `D₁`: the planar matching of the outer points that is left when the
middle line is erased and all closed loops are removed.




-/
def comp : PlanarMatching n k where
  partner := stackPartner D₁ D₂
  partner_involutive := stackPartner_involutive D₁ D₂
  partner_ne x := (stackPartner_spec D₁ D₂ x).1
  noncrossing := stackPartner_noncrossing D₁ D₂

/-- The number of closed loops formed when `D₂` is stacked on top of `D₁`: the connected pieces
of the picture that reach no outer point.


-/
noncomputable def loopCount : ℕ :=
  Nat.card {c : Quotient (stackSetoid D₁ D₂) //
    ∀ x : Fin n ⊕ Fin k, Quotient.mk (stackSetoid D₁ D₂) (outer x) ≠ c}

end Stack

/-- The boundary points of two diagrams side by side, numbered from left to right. -/
def tensorEquiv (n m n' m' : ℕ) :
    (Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m') ≃ Fin (n + n') ⊕ Fin (m + m') :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

theorem noncrossing_tensor (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    Noncrossing
      (tensorEquiv n m n' m' ∘ Sum.map D.partner E.partner ∘ (tensorEquiv n m n' m').symm) := by
  intro x y
  obtain ⟨z, rfl⟩ := (tensorEquiv n m n' m').surjective x
  obtain ⟨w, rfl⟩ := (tensorEquiv n m n' m').surjective y
  have hl : ∀ a : Fin n ⊕ Fin m, boundaryPosition (tensorEquiv n m n' m' (inl a)) =
      if boundaryPosition a < n then boundaryPosition a
      else boundaryPosition a + n' + m' := by
    rintro (i | j) <;> simp [tensorEquiv]
    omega
  have hr : ∀ b : Fin n' ⊕ Fin m',
      boundaryPosition (tensorEquiv n m n' m' (inr b)) = n + boundaryPosition b := by
    rintro (i | j) <;> simp [tensorEquiv]
    omega
  have hb : ∀ b : Fin n' ⊕ Fin m', boundaryPosition b < n' + m' := by
    rintro (i | j) <;> simp <;> omega
  simp only [comp_apply, Equiv.symm_apply_apply]
  rcases z with a | a <;> rcases w with b | b <;> simp only [Sum.map_inl, Sum.map_inr, hl, hr]
  · have := D.noncrossing a b
    split_ifs <;> omega
  · have := hb b
    have := hb (E.partner b)
    split_ifs <;> omega
  · have := hb a
    have := hb (E.partner a)
    split_ifs <;> omega
  · have := E.noncrossing a b
    omega

/-- Juxtaposition: `D` to the left of `E`, their disjoint union.


-/
def tensor (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    PlanarMatching (n + n') (m + m') where
  partner := tensorEquiv n m n' m' ∘ Sum.map D.partner E.partner ∘ (tensorEquiv n m n' m').symm
  partner_involutive x := by
    simp [Sum.map_map, D.partner_involutive.comp_self, E.partner_involutive.comp_self]
  partner_ne x h := by
    obtain ⟨z, rfl⟩ := (tensorEquiv n m n' m').surjective x
    simp only [comp_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] at h
    rcases z with z | z
    · exact D.partner_ne z (inl_injective h)
    · exact E.partner_ne z (inr_injective h)
  noncrossing := noncrossing_tensor D E

/-- The arcs of a cap at the bottom on the points `i` and `i + 1`, of a cup at the top on the
points above them, and of vertical strands elsewhere. -/
def capCupPartner (i : Fin (n - 1)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, by omega⟩
  Sum.elim (fun j => if j = a ∨ j = b then inl (Equiv.swap a b j) else inr j)
    (fun j => if j = a ∨ j = b then inr (Equiv.swap a b j) else inl j)

theorem capCupPartner_involutive (i : Fin (n - 1)) : Involutive (capCupPartner i) := fun x => by
  rcases x with j | j <;> simp only [capCupPartner, Sum.elim_inl, Sum.elim_inr] <;>
    by_cases h : j = ⟨i, by omega⟩ ∨ j = ⟨i + 1, by omega⟩ <;> simp only [h, if_true, if_false,
      Sum.elim_inl, Sum.elim_inr] <;> rcases h with h | h <;> simp [h]

theorem capCupPartner_ne (i : Fin (n - 1)) (x : Fin n ⊕ Fin n) : capCupPartner i x ≠ x := by
  rcases x with j | j <;> simp only [capCupPartner, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs with h <;>
    first
    | (simp; done)
    | (rcases h with rfl | rfl <;> simp [Fin.ext_iff])

theorem noncrossing_capCupPartner (i : Fin (n - 1)) : Noncrossing (capCupPartner i) := by
  intro x y
  have hi := i.isLt
  rcases x with j | j <;> rcases y with l | l <;>
    simp only [capCupPartner, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp only [boundaryPosition_inl, boundaryPosition_inr, Equiv.swap_apply_def,
      Fin.ext_iff, apply_ite Fin.val] at * <;>
    (try split_ifs) <;> omega

/-- The `n`-strand diagram with a cap at the bottom joining the points `i` and `i + 1`, a cup at
the top joining the points above them, and vertical strands elsewhere.


-/
def capCup (i : Fin (n - 1)) : PlanarMatching n n where
  partner := capCupPartner i
  partner_involutive := capCupPartner_involutive i
  partner_ne := capCupPartner_ne i
  noncrossing := noncrossing_capCupPartner i

end PlanarMatching

end Canon
