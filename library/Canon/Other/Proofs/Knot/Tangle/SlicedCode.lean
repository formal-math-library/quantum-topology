import Canon.Other.Proofs.Knot.Tangle.Sliced
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# The code of a sliced diagram

A coupon-free sliced diagram is a picture of a tangle, so it has a planar diagram code: its
crossings, numbered from the bottom, with the strand pieces between them. The code is built slice
by slice, keeping track of the pairs of places that the part below the current line joins.
-/

namespace Canon

universe u

namespace SlicedTangle

/-- A way of joining places in pairs so that in every pair a strand leaves one place and arrives
at the other; `out` says where strands leave. -/
def Pairing {X : Type} (out : X → Bool) : Type :=
  {σ : Equiv.Perm X // (∀ x, σ (σ x) = x) ∧ ∀ x, out (σ x) = !out x}

namespace Pairing

variable {X Y : Type} {out : X → Bool} {out' : Y → Bool}

/-- A pairing under new names of the places. -/
def relabel (p : Pairing out) (e : Y ≃ X) (h : ∀ y, out' y = out (e y)) : Pairing out' :=
  ⟨e.trans (p.1.trans e.symm), fun y => by simp [p.2.1],
    fun y => by simp [h, p.2.2]⟩

/-- Two pairings side by side. -/
def sum (p : Pairing out) (q : Pairing out') : Pairing (Sum.elim out out') :=
  ⟨Equiv.sumCongr p.1 q.1, by rintro (x | y) <;> simp [p.2.1, q.2.1],
    by rintro (x | y) <;> simp [p.2.2, q.2.2]⟩

/-- Two new places for each `i`, joined to one another; the first is the one where the strand
leaves when `b i` holds. -/
def fresh {I : Type} (b : I → Bool) : Pairing (Sum.elim b fun i => !b i) :=
  ⟨Equiv.sumComm I I, by rintro (i | i) <;> rfl, by rintro (i | i) <;> simp⟩

/-- Whether two chosen places are joined to one another. -/
def joins {o : X ⊕ Fin 2 → Bool} (p : Pairing o) : Bool := (p.1 (Sum.inr 0)).isRight

/-- The partner of a place when the two chosen places have been joined by an arc. -/
def contractFun {o : X ⊕ Fin 2 → Bool} (p : Pairing o) (x : X) : X :=
  match p.1 (Sum.inl x) with
  | Sum.inl y => y
  | Sum.inr i => Sum.elim _root_.id (fun _ => x) (p.1 (Sum.inr i.rev))

theorem inl_contractFun {o : X ⊕ Fin 2 → Bool} (p : Pairing o) (x : X) :
    (∃ y, p.1 (Sum.inl x) = Sum.inl y ∧ p.contractFun x = y) ∨
      ∃ i y, p.1 (Sum.inl x) = Sum.inr i ∧ p.1 (Sum.inr i.rev) = Sum.inl y ∧
        p.contractFun x = y := by
  rcases hx : p.1 (Sum.inl x) with y | i
  · exact Or.inl ⟨y, rfl, by simp [contractFun, hx]⟩
  · refine Or.inr ?_
    rcases hi : p.1 (Sum.inr i.rev) with y | j
    · exact ⟨i, y, rfl, hi, by simp [contractFun, hx, hi]⟩
    · exfalso
      have h1 : p.1 (Sum.inr i) = Sum.inl x := by rw [← hx, p.2.1]
      have h2 : p.1 (Sum.inr j) = Sum.inr i.rev := by rw [← hi, p.2.1]
      have h3 := p.2.2 (Sum.inr i.rev)
      rw [hi] at h3
      by_cases hj : j = i
      · simp [hj, h1] at h2
      · obtain rfl : j = i.rev := by
          have := Fin.val_ne_of_ne hj
          ext
          simp only [Fin.val_rev]
          omega
        simp at h3

/-- The pairing that results when an arc joins two chosen places, one of which has a strand
leaving and the other a strand arriving. -/
def contract {o : X ⊕ Fin 2 → Bool} (p : Pairing o) (h : o (Sum.inr 1) = !o (Sum.inr 0)) :
    Pairing fun x => o (Sum.inl x) := by
  refine ⟨Function.Involutive.toPerm p.contractFun fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases p.inl_contractFun x with ⟨y, h1, h2⟩ | ⟨i, y, h1, h2, h3⟩
    · have : p.1 (Sum.inl y) = Sum.inl x := by rw [← h1, p.2.1]
      rw [h2]
      simp [contractFun, this]
    · have e1 : p.1 (Sum.inl y) = Sum.inr i.rev := by rw [← h2, p.2.1]
      have e2 : p.1 (Sum.inr i) = Sum.inl x := by rw [← h1, p.2.1]
      rw [h3]
      simp [contractFun, e1, e2]
  · change p.contractFun (p.contractFun x) = x
    rcases p.inl_contractFun x with ⟨y, h1, h2⟩ | ⟨i, y, h1, h2, h3⟩
    · have : p.1 (Sum.inl y) = Sum.inl x := by rw [← h1, p.2.1]
      rw [h2]
      simp [contractFun, this]
    · have e1 : p.1 (Sum.inl y) = Sum.inr i.rev := by rw [← h2, p.2.1]
      have e2 : p.1 (Sum.inr i) = Sum.inl x := by rw [← h1, p.2.1]
      rw [h3]
      simp [contractFun, e1, e2]
  · rcases p.inl_contractFun x with ⟨y, h1, h2⟩ | ⟨i, y, h1, h2, h3⟩
    · have := p.2.2 (Sum.inl x)
      change o (Sum.inl (p.contractFun x)) = _
      rw [h2]
      simpa [h1] using this
    · have a := p.2.2 (Sum.inl x)
      have b := p.2.2 (Sum.inr i.rev)
      rw [h1] at a
      rw [h2] at b
      change o (Sum.inl (p.contractFun x)) = _
      rw [h3]
      fin_cases i <;> simp_all

end Pairing

variable {κ : Type u}

/-- Whether the strand at the position `q` round a crossing leaves it, for the positions lower
right, upper right, upper left and lower left of a crossing of the strands `a` and `b`. -/
def leavesAt (a b : TangleEnd κ) (q : Fin 4) : Bool := ![!b.2, a.2, b.2, !a.2] q

/-- The position of slot `0`, at which the lower strand enters the crossing. -/
def firstSlot (a b : TangleEnd κ) (o : Bool) : Fin 4 :=
  if o then (if b.2 then 0 else 2) else (if a.2 then 3 else 1)

/-- Whether a crossing of the strands `a` and `b` is positive: when the strand from the lower
left is on top, exactly when the two strands point both upwards or both downwards. -/
def crossingIsPositive (a b : TangleEnd κ) (o : Bool) : Bool := o == (a.2 == b.2)

/-- Where strands leave, at the slots of crossings with the given signs. -/
def slotLeaves {c : ℕ} (sign : Fin c → Bool) (x : Fin c × Fin 4) : Bool :=
  ![false, sign x.1, true, !sign x.1] x.2

theorem slotLeaves_crossing (a b : TangleEnd κ) (o : Bool) (i : Fin 4) :
    ![false, crossingIsPositive a b o, true, !crossingIsPositive a b o] i =
      leavesAt a b (i + firstSlot a b o) := by
  obtain ⟨_, x⟩ := a
  obtain ⟨_, y⟩ := b
  cases x <;> cases y <;> cases o <;> fin_cases i <;> rfl

/-- The strands on the current line that leave it downwards, into the part below. -/
def downwards (t : List (TangleEnd κ)) (j : Fin t.length) : Bool := !(t[j.1]).2

/-- A line split into a middle part and the two parts beside it. -/
def splitEquiv (l m r : List (TangleEnd κ)) :
    Fin (l ++ (m ++ r)).length ≃ (Fin l.length ⊕ Fin r.length) ⊕ Fin m.length :=
  (finCongr (by simp)).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).trans
      (Equiv.sumAssoc _ _ _).symm))

theorem downwards_splitEquiv (l m r : List (TangleEnd κ))
    (x : (Fin l.length ⊕ Fin r.length) ⊕ Fin m.length) :
    downwards (l ++ (m ++ r)) ((splitEquiv l m r).symm x) =
      Sum.elim (Sum.elim (downwards l) (downwards r)) (downwards m) x := by
  rcases x with (i | i) | i <;>
    simp [splitEquiv, downwards]

/-- The code of the part of a diagram below a line: its crossings with their signs, its free
circles, and the pairing of slots, bottom points and points on the line. -/
def PartialCode (s t : List (TangleEnd κ)) : Type :=
  Σ c : ℕ, Σ sign : Fin c → Bool,
    ℕ × Pairing (Sum.elim (slotLeaves sign) (Sum.elim (fun i => !downwards s i) (downwards t)))

/-- The code of the diagram of vertical strands. -/
def PartialCode.initial (s : List (TangleEnd κ)) : PartialCode s s :=
  ⟨0, Fin.elim0, 0, (Pairing.fresh fun i => !downwards s i).relabel (Equiv.emptySum _ _)
    (by rintro (⟨c, _⟩ | i | i) <;> first | exact c.elim0 | simp [Equiv.emptySum])⟩

/-- The pairing of a line, rewritten so that the middle part of the line stands apart. -/
def sideEquiv {A B : Type} (l m r : List (TangleEnd κ)) :
    A ⊕ (B ⊕ Fin (l ++ (m ++ r)).length) ≃
      (A ⊕ (B ⊕ (Fin l.length ⊕ Fin r.length))) ⊕ Fin m.length :=
  ((Equiv.sumCongr (Equiv.refl A) ((Equiv.sumCongr (Equiv.refl B) (splitEquiv l m r)).trans
    (Equiv.sumAssoc _ _ _).symm)).trans (Equiv.sumAssoc _ _ _).symm)

theorem elim_sideEquiv_symm {A B : Type} (f : A → Bool) (g : B → Bool)
    (l m r : List (TangleEnd κ)) (y : (A ⊕ (B ⊕ (Fin l.length ⊕ Fin r.length))) ⊕ Fin m.length) :
    Sum.elim f (Sum.elim g (downwards (l ++ (m ++ r)))) ((sideEquiv l m r).symm y) =
      Sum.elim (Sum.elim f (Sum.elim g (Sum.elim (downwards l) (downwards r))))
        (downwards m) y := by
  rcases y with (x | x | x | x) | x <;> simp [sideEquiv, downwards_splitEquiv]

/-- The new crossing and the line above it, in terms of the places below: the two lower slots are
the old middle points, and each upper slot is joined to the point above it. -/
def crossingEquiv {A B : Type} {c : ℕ} (k : Fin 4) :
    ((Fin (c + 1) × Fin 4) ⊕ (B ⊕ A)) ⊕ Fin 2 ≃
      (((Fin c × Fin 4) ⊕ (B ⊕ A)) ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) where
  toFun
    | .inl (.inl (i, q)) => i.lastCases
        (![.inl (.inr 1), .inr (.inl 1), .inr (.inl 0), .inl (.inr 0)] (q + k))
        fun i => .inl (.inl (.inl (i, q)))
    | .inl (.inr x) => .inl (.inl (.inr x))
    | .inr j => .inr (.inr j)
  invFun
    | .inl (.inl (.inl (i, q))) => .inl (.inl (i.castSucc, q))
    | .inl (.inl (.inr x)) => .inl (.inr x)
    | .inl (.inr j) => .inl (.inl (Fin.last c, ![3, 0] j - k))
    | .inr (.inl j) => .inl (.inl (Fin.last c, ![2, 1] j - k))
    | .inr (.inr j) => .inr j
  left_inv := by
    rintro ((⟨i, q⟩ | x) | j)
    · induction i using Fin.lastCases with
      | last =>
        obtain ⟨p, rfl⟩ : ∃ p, q = p - k := ⟨q + k, by fin_cases q <;> fin_cases k <;> rfl⟩
        fin_cases p <;> fin_cases k <;> simp
      | cast i => simp
    · rfl
    · rfl
  right_inv := by
    rintro (((⟨i, q⟩ | x) | j) | j | j)
    · simp
    · rfl
    · fin_cases j <;> fin_cases k <;> simp
    · fin_cases j <;> fin_cases k <;> simp
    · rfl

/-- A crossing added on top. -/
def PartialCode.addCrossing {s : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (a b : TangleEnd κ) (o : Bool) (p : PartialCode s (l ++ ([a, b] ++ r))) :
    PartialCode s (l ++ ([b, a] ++ r)) :=
  let ⟨c, sign, n, σ⟩ := p
  ⟨c + 1, Fin.snoc sign (crossingIsPositive a b o), n,
    (((σ.relabel (sideEquiv l [a, b] r).symm fun _ => rfl).sum
        (Pairing.fresh (![b.2, a.2] : Fin 2 → Bool))).relabel
      ((sideEquiv l [b, a] r).trans (crossingEquiv (firstSlot a b o))) (by
      intro x
      obtain ⟨y, rfl⟩ := (sideEquiv l [b, a] r).symm.surjective x
      simp only [elim_sideEquiv_symm, Equiv.trans_apply, Equiv.apply_symm_apply]
      rcases y with (⟨i, q⟩ | x) | j
      · induction i using Fin.lastCases with
        | last =>
          simp [crossingEquiv, slotLeaves, slotLeaves_crossing,
            -List.cons_append, -List.nil_append]
          generalize q + firstSlot a b o = p
          fin_cases p <;> simp [leavesAt, downwards]
        | cast i =>
          simp [crossingEquiv, slotLeaves,
            -List.cons_append, -List.nil_append]
      · simp [crossingEquiv, -List.cons_append, -List.nil_append]
      · fin_cases j <;> simp [crossingEquiv, downwards]))⟩

/-- A minimum added on top. -/
def PartialCode.addCup {s : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (a : TangleEnd κ) (p : PartialCode s (l ++ ([] ++ r))) :
    PartialCode s (l ++ ([a, a.flip] ++ r)) :=
  let ⟨c, sign, n, σ⟩ := p
  ⟨c, sign, n,
    (((σ.relabel (sideEquiv l [] r).symm fun _ => rfl).relabel
        (Equiv.sumEmpty _ (Fin 0)).symm fun _ => rfl).sum
      (Pairing.fresh fun _ : Fin 1 => !a.2)).relabel
      ((sideEquiv l [a, a.flip] r).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)) (by
      intro x
      obtain ⟨y, rfl⟩ := (sideEquiv l [a, a.flip] r).symm.surjective x
      simp only [elim_sideEquiv_symm, Equiv.trans_apply, Equiv.apply_symm_apply]
      rcases y with y | j
      · simp
      · fin_cases j
        · simp [downwards,
            show finSumFinEquiv.symm (0 : Fin 2) = (Sum.inl 0 : Fin 1 ⊕ Fin 1) from rfl]
        · simp [downwards, TangleEnd.flip,
            show finSumFinEquiv.symm (1 : Fin 2) = (Sum.inr 0 : Fin 1 ⊕ Fin 1) from rfl])⟩

/-- A maximum added on top; a free circle appears when it closes an arc up. -/
def PartialCode.addCap {s : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (a : TangleEnd κ) (p : PartialCode s (l ++ ([a, a.flip] ++ r))) :
    PartialCode s (l ++ ([] ++ r)) :=
  let ⟨c, sign, n, σ⟩ := p
  let τ := σ.relabel (sideEquiv l [a, a.flip] r).symm fun _ => rfl
  ⟨c, sign, n + (if τ.joins then 1 else 0),
    (τ.contract (by simp only [elim_sideEquiv_symm]; simp [downwards, TangleEnd.flip])).relabel
      ((sideEquiv l [] r).trans (Equiv.sumEmpty _ (Fin 0))) (by
      intro x
      obtain ⟨y, rfl⟩ := (sideEquiv l [] r).symm.surjective x
      simp only [elim_sideEquiv_symm, Equiv.trans_apply, Equiv.apply_symm_apply]
      rcases y with y | j
      · simp
      · exact j.elim0)⟩

/-- One slice added on top. -/
def PartialCode.addSlice {s : List (TangleEnd κ)} :
    ∀ x : Slice κ (NoCoupon κ), PartialCode s x.src → PartialCode s x.tgt
  | ⟨l, .crossing a b o, r⟩, p => p.addCrossing l r a b o
  | ⟨l, .cup a, r⟩, p => p.addCup l r a
  | ⟨l, .cap a, r⟩, p => p.addCap l r a
  | ⟨_, .coupon box, _⟩, _ => nomatch box

/-- A word of slices added on top. -/
def PartialCode.addWord {s : List (TangleEnd κ)} :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))), IsPath t w u →
      PartialCode s t → PartialCode s u
  | _, _, [], h, p => h ▸ p
  | _, _, x :: w, h, p => addWord w h.2 (addSlice x (h.1.symm ▸ p))

/-- The planar diagram code of a coupon-free sliced diagram, its end points numbered round the
strip, anticlockwise from the left end of the bottom line.


-/
def code {s t : List (TangleEnd κ)} (d : SlicedTangle κ (NoCoupon κ) s t) :
    VirtualTangleDiagram (s.length + t.length) :=
  let ⟨c, sign, n, σ⟩ := (PartialCode.initial s).addWord d.slices d.isPath
  let τ := σ.relabel (Equiv.sumCongr (Equiv.refl _) (stripBoundaryEquiv _ _).symm) fun _ => rfl
  { numCrossings := c
    numFreeCircles := n
    edge := τ.1
    edge_edge := τ.2.1
    edge_ne := fun x h => by simpa [h] using τ.2.2 x
    isPositive := sign
    isInward := fun i =>
      Sum.elim (fun i => !downwards s i) (downwards t) ((stripBoundaryEquiv _ _).symm i)
    edge_outgoing := fun x => by
      have := τ.2.2 x
      revert this
      generalize τ.1 x = y
      rcases x with x | x <;> rcases y with y | y <;> simp [slotLeaves] }

/-- The link diagram drawn by a closed coupon-free sliced diagram.


-/
def linkDiagram (d : SlicedTangle κ (NoCoupon κ) [] []) : LinkDiagram := d.code.toLinkDiagram

end SlicedTangle

end Canon
