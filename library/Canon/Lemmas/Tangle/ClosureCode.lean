/-
Operations on tangle diagram codes used to close a tangle diagram up to a link diagram: renaming
the end points, a crossing added at two neighbouring bottom end points, and small cups joining the
bottom end points in consecutive pairs.
-/
import Canon.Lemmas.Tangle.Raw.Basic
import Canon.Lemmas.TemperleyLieb.Pairing

/-!
# Closing a tangle diagram code

A tangle diagram with all its end points on the bottom line is closed up to a link diagram by
joining the end points `0` and `1`, `2` and `3`, and so on, by small arcs below the line.  Before
that, neighbouring end points may be exchanged by a crossing placed just above the line, and the
end points of a diagram with end points on both lines may be brought to the bottom line by bending
the strip.  This file defines the three operations on codes.

## Main definitions

* `TangleB.RawPD.reindex`: the same diagram with its end points renamed along a bijection.
* `TangleB.RawPD.swap`: a crossing added between the strands that end at two neighbouring bottom end
  points.
* `TangleB.RawPD.closeCups`: the diagram without end points obtained by joining the bottom end
  points `2 j` and `2 j + 1` for all `j`.
* `TangleB.RawPD.Orientation.reindex`, `TangleB.RawPD.Orientation.swap`,
  `TangleB.RawPD.Orientation.closeCups`: the orientations carried along.
-/

namespace TangleB

namespace RawPD

variable {a b a' b' : ℕ}

/-! ### Renaming the end points -/

/-- The darts of a diagram and of the diagram with its end points renamed along `e`. -/
def reindexDart (n : ℕ) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') :
    (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) ≃ (Fin n × ZMod 4) ⊕ (Fin a' ⊕ Fin b') :=
  Equiv.sumCongr (Equiv.refl _) e

/-- The same diagram with its end points renamed: the end point `p` of `D` is the end point `e p`
of `D.reindex e`. -/
def reindex (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') : RawPD a' b' where
  numCrossings := D.numCrossings
  edge := fun d => reindexDart D.numCrossings e (D.edge ((reindexDart D.numCrossings e).symm d))
  edge_edge := fun d => by simp [D.edge_edge]
  edge_ne := fun d h => by
    apply D.edge_ne ((reindexDart D.numCrossings e).symm d)
    rw [Equiv.eq_symm_apply]
    exact h
  oddOver := D.oddOver
  loops := D.loops

/-- An arc of the diagram with renamed end points. -/
theorem reindex_edge (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') (d : D.Dart) :
    (D.reindex e).edge (reindexDart D.numCrossings e d) =
      reindexDart D.numCrossings e (D.edge d) := by
  simp [reindex]

/-- The orientation of the diagram with renamed end points. -/
def Orientation.reindex {D : RawPD a b} (o : D.Orientation) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') :
    (D.reindex e).Orientation where
  out := fun d => o.out ((reindexDart D.numCrossings e).symm d)
  out_edge := fun d => by
    show o.out ((reindexDart D.numCrossings e).symm
      (reindexDart D.numCrossings e (D.edge ((reindexDart D.numCrossings e).symm d)))) = _
    rw [Equiv.symm_apply_apply, o.out_edge]
  out_opp := fun x => o.out_opp x
  loopDir := o.loopDir

/-! ### A crossing at two neighbouring bottom end points -/

/-- The darts of a diagram with one more crossing: those of the diagram and the four ends at the
new crossing, which is the last one. -/
def snocDart (n : ℕ) (a b : ℕ) :
    ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4 ≃ (Fin (n + 1) × ZMod 4) ⊕ (Fin a ⊕ Fin b) where
  toFun := Sum.elim (Sum.map (fun x => (x.1.castSucc, x.2)) id) (fun i => Sum.inl (Fin.last n, i))
  invFun := Sum.elim
    (fun x => Fin.lastCases (motive := fun _ => ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4)
      (Sum.inr x.2) (fun c => Sum.inl (Sum.inl (c, x.2))) x.1)
    (fun p => Sum.inl (Sum.inr p))
  left_inv := by
    rintro ((⟨c, i⟩ | p) | i) <;> simp
  right_inv := by
    rintro (⟨c, i⟩ | p)
    · induction c using Fin.lastCases <;> simp
    · simp

/-- The pairing of the four ends at the new crossing among themselves before they are attached:
the end `0` with the end `3` and the end `1` with the end `2`. -/
def revFour : Equiv.Perm (ZMod 4) where
  toFun := fun i => 3 - i
  invFun := fun i => 3 - i
  left_inv := by decide
  right_inv := by decide

/-- The exchange of roles that attaches the new crossing: the end `3` of the new crossing takes
the place of the bottom end point `k`, and the end `2` that of the bottom end point `k'`. -/
def swapRoles (n : ℕ) (a b : ℕ) (k k' : Fin a) :
    Equiv.Perm (((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4) :=
  Equiv.swap (Sum.inl (Sum.inr (Sum.inl k))) (Sum.inr 3) *
    Equiv.swap (Sum.inl (Sum.inr (Sum.inl k'))) (Sum.inr 2)

/-- The end `2` of the new crossing takes the place of the end point `k'`. -/
theorem swapRoles_two (n : ℕ) (a b : ℕ) {k k' : Fin a} (h : k ≠ k') :
    swapRoles n a b k k' (Sum.inr 2) = Sum.inl (Sum.inr (Sum.inl k')) := by
  rw [swapRoles, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => h (Sum.inl_injective (Sum.inr_injective (Sum.inl_injective e))).symm
  · exact fun e => by cases e

/-- The end `3` of the new crossing takes the place of the end point `k`. -/
theorem swapRoles_three (n : ℕ) (a b : ℕ) (k k' : Fin a) :
    swapRoles n a b k k' (Sum.inr 3) = Sum.inl (Sum.inr (Sum.inl k)) := by
  have h32 : (Sum.inr 3 : ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4) ≠ Sum.inr 2 := fun e => by
    have h : (3 : ZMod 4) ≠ 2 := by decide
    exact h (Sum.inr_injective e)
  rw [swapRoles, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e => by cases e) h32,
    Equiv.swap_apply_right]

/-- The end point `k` takes the place of the end `3` of the new crossing. -/
theorem swapRoles_left (n : ℕ) (a b : ℕ) {k k' : Fin a} (h : k ≠ k') :
    swapRoles n a b k k' (Sum.inl (Sum.inr (Sum.inl k))) = Sum.inr 3 := by
  have h1 : (Sum.inl (Sum.inr (Sum.inl k)) : ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4) ≠
      Sum.inl (Sum.inr (Sum.inl k')) := fun e =>
    h (Sum.inl_injective (Sum.inr_injective (Sum.inl_injective e)))
  rw [swapRoles, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 (fun e => by cases e),
    Equiv.swap_apply_left]

/-- The end point `k'` takes the place of the end `2` of the new crossing. -/
theorem swapRoles_right (n : ℕ) (a b : ℕ) (k k' : Fin a) :
    swapRoles n a b k k' (Sum.inl (Sum.inr (Sum.inl k'))) = Sum.inr 2 := by
  have h23 : (Sum.inr 2 : ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4) ≠ Sum.inr 3 := fun e => by
    have h : (2 : ZMod 4) ≠ 3 := by decide
    exact h (Sum.inr_injective e)
  rw [swapRoles, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (fun e => by cases e) h23]

/-- The exchange of roles moves nothing else. -/
theorem swapRoles_of_ne (n : ℕ) (a b : ℕ) (k k' : Fin a)
    (x : ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4)
    (h0 : x ≠ Sum.inl (Sum.inr (Sum.inl k))) (h1 : x ≠ Sum.inl (Sum.inr (Sum.inl k')))
    (h2 : x ≠ Sum.inr 2) (h3 : x ≠ Sum.inr 3) : swapRoles n a b k k' x = x := by
  rw [swapRoles, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h0 h3]

/-- The exchange of roles is an involution. -/
theorem swapRoles_swapRoles (n : ℕ) (a b : ℕ) {k k' : Fin a} (h : k ≠ k')
    (x : ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4) :
    swapRoles n a b k k' (swapRoles n a b k k' x) = x := by
  by_cases h0 : x = Sum.inl (Sum.inr (Sum.inl k))
  · rw [h0, swapRoles_left n a b h, swapRoles_three]
  by_cases h1 : x = Sum.inl (Sum.inr (Sum.inl k'))
  · rw [h1, swapRoles_right, swapRoles_two n a b h]
  by_cases h2 : x = Sum.inr 2
  · rw [h2, swapRoles_two n a b h, swapRoles_right]
  by_cases h3 : x = Sum.inr 3
  · rw [h3, swapRoles_three, swapRoles_left n a b h]
  rw [swapRoles_of_ne n a b k k' x h0 h1 h2 h3, swapRoles_of_ne n a b k k' x h0 h1 h2 h3]

/-- The inverse of the exchange of roles is the exchange of roles. -/
theorem swapRoles_symm_apply (n : ℕ) (a b : ℕ) {k k' : Fin a} (h : k ≠ k')
    (x : ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) ⊕ ZMod 4) :
    (swapRoles n a b k k').symm x = swapRoles n a b k k' x := by
  rw [Equiv.symm_apply_eq, swapRoles_swapRoles n a b h]

/-- The arcs of the diagram with a crossing added at the bottom end points `k` and `k'`, on the
darts of the diagram together with the four new ends. -/
def swapEdge (D : RawPD a b) (k k' : Fin a) : Equiv.Perm (D.Dart ⊕ ZMod 4) :=
  (swapRoles D.numCrossings a b k k').symm.trans
    ((Equiv.sumCongr D.edgePerm revFour).trans (swapRoles D.numCrossings a b k k'))

/-- The arcs with the new crossing form a pairing. -/
theorem swapEdge_swapEdge (D : RawPD a b) (k k' : Fin a) (x : D.Dart ⊕ ZMod 4) :
    D.swapEdge k k' (D.swapEdge k k' x) = x := by
  have h1 : ∀ y, Equiv.sumCongr D.edgePerm revFour (Equiv.sumCongr D.edgePerm revFour y) = y := by
    rintro (y | i)
    · exact congrArg Sum.inl (D.edge_edge y)
    · exact congrArg Sum.inr (by revert i; decide)
  simp only [swapEdge, Equiv.trans_apply, Equiv.symm_apply_apply, h1, Equiv.apply_symm_apply]

/-- No end is joined to itself by the arcs with the new crossing. -/
theorem swapEdge_ne (D : RawPD a b) (k k' : Fin a) (x : D.Dart ⊕ ZMod 4) :
    D.swapEdge k k' x ≠ x := by
  intro hx
  have h1 : ∀ y, Equiv.sumCongr D.edgePerm revFour y ≠ y := by
    rintro (y | i) hy
    · exact D.edge_ne y (Sum.inl_injective hy)
    · have h2 : ∀ j : ZMod 4, revFour j ≠ j := by decide
      exact h2 i (Sum.inr_injective hy)
  apply h1 ((swapRoles D.numCrossings a b k k').symm x)
  simp only [swapEdge, Equiv.trans_apply] at hx
  exact (Equiv.eq_symm_apply _).2 hx

/-- A crossing added just above the bottom line between the strands that end at the neighbouring
bottom end points `k` and `k + 1`.  Seen with the bottom line below, the four ends at the new
crossing, which is the last crossing of the new diagram, are `0` at the lower left, `1` at the
lower right, `2` at the upper right and `3` at the upper left: the ends `0` and `1` are joined to
the bottom end points `k` and `k + 1`, and the ends `3` and `2` to the darts to which the end
points `k` and `k + 1` of `D` were joined.  The strand from the upper left to the lower right,
through the ends `3` and `1`, is in front when `front` is true. -/
def swap (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) : RawPD a b where
  numCrossings := D.numCrossings + 1
  edge := fun d => snocDart D.numCrossings a b
    (D.swapEdge ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ ((snocDart D.numCrossings a b).symm d))
  edge_edge := fun d => by simp [D.swapEdge_swapEdge]
  edge_ne := fun d hd => by
    apply D.swapEdge_ne ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ ((snocDart D.numCrossings a b).symm d)
    rw [Equiv.eq_symm_apply]
    exact hd
  oddOver := fun c => Fin.lastCases front D.oddOver c
  loops := D.loops


/-- The place in the new diagram of a dart of `D`: an end at a crossing keeps its place, the
bottom end points `k` and `k + 1` become the ends `3` and `2` at the new crossing, and the other
end points keep their places. -/
def swapLift (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (d : D.Dart) :
    (Fin (D.numCrossings + 1) × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  snocDart D.numCrossings a b
    (swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inl d))

/-- The arcs of `D` are arcs of the new diagram, between the new places of their ends. -/
theorem swap_edge_swapLift (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) (d : D.Dart) :
    (D.swap k hk front).edge (D.swapLift k hk d) = D.swapLift k hk (D.edge d) := by
  simp only [swap, swapLift, Equiv.symm_apply_apply, swapEdge, Equiv.trans_apply]
  rfl

/-- The two neighbouring end points are different. -/
theorem fin_mk_ne_succ {a : ℕ} {k : ℕ} (hk : k + 1 < a) :
    (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin a) ≠ ⟨k + 1, hk⟩ := fun h => by
  have := congrArg Fin.val h
  simp at this

/-- An end at a crossing of `D` keeps its place. -/
theorem swapLift_inl (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (x : D.Crossing × ZMod 4) :
    D.swapLift k hk (Sum.inl x) = Sum.inl (x.1.castSucc, x.2) := by
  rw [swapLift, swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
    (fun e => by cases e) (fun e => by cases e)]
  rfl

/-- The bottom end point `k` of `D` becomes the end `3` at the new crossing. -/
theorem swapLift_left (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) :
    D.swapLift k hk (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) =
      Sum.inl (Fin.last D.numCrossings, 3) := by
  rw [swapLift, swapRoles_left _ _ _ (fin_mk_ne_succ hk)]
  rfl

/-- The bottom end point `k + 1` of `D` becomes the end `2` at the new crossing. -/
theorem swapLift_right (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) :
    D.swapLift k hk (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) = Sum.inl (Fin.last D.numCrossings, 2) := by
  rw [swapLift, swapRoles_right]
  rfl

/-- The other end points keep their places. -/
theorem swapLift_inr (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (p : Fin a ⊕ Fin b)
    (h0 : p ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) (h1 : p ≠ Sum.inl ⟨k + 1, hk⟩) :
    D.swapLift k hk (Sum.inr p) = Sum.inr p := by
  rw [swapLift, swapRoles_of_ne _ _ _ _ _ _
    (fun e => h0 (Sum.inr_injective (Sum.inl_injective e)))
    (fun e => h1 (Sum.inr_injective (Sum.inl_injective e)))
    (fun e => by cases e) (fun e => by cases e)]
  rfl

/-- The arcs of the new diagram, on the darts of `D` together with the four new ends. -/
theorem swap_edge_snocDart (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool)
    (x : D.Dart ⊕ ZMod 4) :
    (D.swap k hk front).edge (snocDart D.numCrossings a b x) =
      snocDart D.numCrossings a b (D.swapEdge ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ x) := by
  simp only [swap, Equiv.symm_apply_apply]

/-- The end `0` at the new crossing is joined to the bottom end point `k`. -/
theorem swap_edge_last_zero (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) :
    (D.swap k hk front).edge (Sum.inl (Fin.last D.numCrossings, 0)) =
      Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have h0 : swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inr 0) =
      Sum.inr 0 :=
    swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
      (fun e => absurd (Sum.inr_injective e) (by decide))
      (fun e => absurd (Sum.inr_injective e) (by decide))
  have h3 : revFour 0 = 3 := by decide
  have key := D.swap_edge_snocDart k hk front (Sum.inr 0)
  rw [swapEdge, Equiv.trans_apply, Equiv.trans_apply,
    swapRoles_symm_apply _ _ _ (fin_mk_ne_succ hk), h0, Equiv.sumCongr_apply, Sum.map_inr, h3,
    swapRoles_three] at key
  exact key

/-- The end `1` at the new crossing is joined to the bottom end point `k + 1`. -/
theorem swap_edge_last_one (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) :
    (D.swap k hk front).edge (Sum.inl (Fin.last D.numCrossings, 1)) =
      Sum.inr (Sum.inl ⟨k + 1, hk⟩) := by
  have h1 : swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inr 1) =
      Sum.inr 1 :=
    swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
      (fun e => absurd (Sum.inr_injective e) (by decide))
      (fun e => absurd (Sum.inr_injective e) (by decide))
  have h2 : revFour 1 = 2 := by decide
  have key := D.swap_edge_snocDart k hk front (Sum.inr 1)
  rw [swapEdge, Equiv.trans_apply, Equiv.trans_apply,
    swapRoles_symm_apply _ _ _ (fin_mk_ne_succ hk), h1, Equiv.sumCongr_apply, Sum.map_inr, h2,
    swapRoles_two _ _ _ (fin_mk_ne_succ hk)] at key
  exact key

/-- The strand in front at the new crossing. -/
theorem swap_oddOver_last (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) :
    (D.swap k hk front).oddOver (Fin.last D.numCrossings) = front := by
  simp [swap]

/-- The strands in front at the crossings of `D`. -/
theorem swap_oddOver_castSucc (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool)
    (c : D.Crossing) : (D.swap k hk front).oddOver c.castSucc = D.oddOver c := by
  simp [swap]

/-- The ends at the new crossing, among the darts of `D` and the four new ends. -/
theorem snocDart_symm_last (n a b : ℕ) (i : ZMod 4) :
    (snocDart n a b).symm (Sum.inl (Fin.last n, i)) = Sum.inr i := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- The ends at the crossings of `D`, among the darts of `D` and the four new ends. -/
theorem snocDart_symm_castSucc (n a b : ℕ) (c : Fin n) (i : ZMod 4) :
    (snocDart n a b).symm (Sum.inl (c.castSucc, i)) = Sum.inl (Sum.inl (c, i)) := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- The end points, among the darts of `D` and the four new ends. -/
theorem snocDart_symm_inr (n a b : ℕ) (p : Fin a ⊕ Fin b) :
    (snocDart n a b).symm (Sum.inr p) = Sum.inl (Sum.inr p) := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- The directions on the darts of `D` and on the four new ends before they are attached: the new
end `2` is directed like the bottom end point `k`, the new end `3` like the bottom end point
`k'`, and the new ends `1` and `0` opposite to these. -/
def swapOut {D : RawPD a b} (o : D.Orientation) (k k' : Fin a) : D.Dart ⊕ ZMod 4 → Bool :=
  Sum.elim o.out fun i =>
    if i = 0 then !o.out (Sum.inr (Sum.inl k'))
    else if i = 1 then !o.out (Sum.inr (Sum.inl k))
    else if i = 2 then o.out (Sum.inr (Sum.inl k))
    else o.out (Sum.inr (Sum.inl k'))

/-- The directions before attachment are opposite at the two ends of every arc. -/
theorem swapOut_sumCongr {D : RawPD a b} (o : D.Orientation) (k k' : Fin a) (x : D.Dart ⊕ ZMod 4) :
    swapOut o k k' (Equiv.sumCongr D.edgePerm revFour x) = !swapOut o k k' x := by
  rcases x with y | i
  · exact o.out_edge y
  · have h : ∀ (p q : Bool) (j : ZMod 4),
        (if revFour j = 0 then !q else if revFour j = 1 then !p else if revFour j = 2 then p
          else q) =
        !(if j = 0 then !q else if j = 1 then !p else if j = 2 then p else q) := by decide
    exact h _ _ i

/-- The orientation of the diagram with a crossing added at the bottom end points `k` and
`k + 1`: the directions of `D` on the old arcs, and on the two new strands the directions of the
strands of `D` that ended at `k` and at `k + 1`.  The strand that ended at `k` now ends at
`k + 1`, and conversely. -/
def Orientation.swap {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a) (front : Bool) :
    (D.swap k hk front).Orientation where
  out := fun d => swapOut o ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
    ((swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).symm
      ((snocDart D.numCrossings a b).symm d))
  out_edge := fun d => by
    show swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm ((snocDart D.numCrossings a b).symm
      (snocDart D.numCrossings a b (D.swapEdge _ _ ((snocDart D.numCrossings a b).symm d))))) = _
    rw [Equiv.symm_apply_apply, swapEdge, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply, swapOut_sumCongr]
  out_opp := fun x => by
    obtain ⟨c, i⟩ := x
    have hne := fin_mk_ne_succ hk
    induction c using Fin.lastCases with
    | last =>
      show swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm
          ((snocDart D.numCrossings a b).symm (Sum.inl (Fin.last D.numCrossings, i + 2)))) =
        !swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm
          ((snocDart D.numCrossings a b).symm (Sum.inl (Fin.last D.numCrossings, i))))
      rw [snocDart_symm_last, snocDart_symm_last, swapRoles_symm_apply _ _ _ hne,
        swapRoles_symm_apply _ _ _ hne]
      have h0 : swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inr 0) =
          Sum.inr 0 :=
        swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
          (fun e => absurd (Sum.inr_injective e) (by decide))
          (fun e => absurd (Sum.inr_injective e) (by decide))
      have h1 : swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inr 1) =
          Sum.inr 1 :=
        swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
          (fun e => absurd (Sum.inr_injective e) (by decide))
          (fun e => absurd (Sum.inr_injective e) (by decide))
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      have e02 : (0 : ZMod 4) + 2 = 2 := by decide
      have e13 : (1 : ZMod 4) + 2 = 3 := by decide
      have e20 : (2 : ZMod 4) + 2 = 0 := by decide
      have e31 : (3 : ZMod 4) + 2 = 1 := by decide
      have n10 : (1 : ZMod 4) ≠ 0 := by decide
      rcases hi with rfl | rfl | rfl | rfl
      · rw [e02, h0, swapRoles_two _ _ _ hne]
        simp [swapOut]
      · rw [e13, h1, swapRoles_three]
        simp [swapOut, n10]
      · rw [e20, h0, swapRoles_two _ _ _ hne]
        simp [swapOut]
      · rw [e31, h1, swapRoles_three]
        simp [swapOut, n10]
    | cast c =>
      show swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm
          ((snocDart D.numCrossings a b).symm (Sum.inl (c.castSucc, i + 2)))) =
        !swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm
          ((snocDart D.numCrossings a b).symm (Sum.inl (c.castSucc, i))))
      rw [snocDart_symm_castSucc, snocDart_symm_castSucc, swapRoles_symm_apply _ _ _ hne,
        swapRoles_symm_apply _ _ _ hne,
        swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
          (fun e => by cases e) (fun e => by cases e),
        swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
          (fun e => by cases e) (fun e => by cases e)]
      exact o.out_opp (c, i)
  loopDir := o.loopDir

/-- The direction of a dart of `D` at its new place. -/
theorem Orientation.swap_out_swapLift {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) (d : D.Dart) : (o.swap k hk front).out (D.swapLift k hk d) = o.out d := by
  show swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm
    ((snocDart D.numCrossings a b).symm (snocDart D.numCrossings a b
      (swapRoles D.numCrossings a b _ _ (Sum.inl d))))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The direction of the new bottom end point `k` is that of the old bottom end point `k + 1`,
whose strand now ends there. -/
theorem Orientation.swap_out_left {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) :
    (o.swap k hk front).out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) =
      o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  show swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm
    ((snocDart D.numCrossings a b).symm (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)))) = _
  rw [snocDart_symm_inr, swapRoles_symm_apply _ _ _ (fin_mk_ne_succ hk),
    swapRoles_left _ _ _ (fin_mk_ne_succ hk)]
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  simp [swapOut, h30, h31, h32]

/-- The direction of the new bottom end point `k + 1` is that of the old bottom end point `k`,
whose strand now ends there. -/
theorem Orientation.swap_out_right {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) :
    (o.swap k hk front).out (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) =
      o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  show swapOut o _ _ ((swapRoles D.numCrossings a b _ _).symm
    ((snocDart D.numCrossings a b).symm (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))) = _
  rw [snocDart_symm_inr, swapRoles_symm_apply _ _ _ (fin_mk_ne_succ hk), swapRoles_right]
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  simp [swapOut, h20, h21]

/-- The direction of the end `0` at the new crossing, which is joined to the new bottom end
point `k`. -/
theorem Orientation.swap_out_last_zero {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) :
    (o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, 0)) =
      !o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  rw [← Bool.not_not ((o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, 0))),
    ← (o.swap k hk front).out_edge, swap_edge_last_zero, Orientation.swap_out_left]

/-- The direction of the end `1` at the new crossing, which is joined to the new bottom end
point `k + 1`. -/
theorem Orientation.swap_out_last_one {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) :
    (o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, 1)) =
      !o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rw [← Bool.not_not ((o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, 1))),
    ← (o.swap k hk front).out_edge, swap_edge_last_one, Orientation.swap_out_right]

/-- The direction of the end `2` at the new crossing, which takes the place of the old bottom end
point `k + 1`. -/
theorem Orientation.swap_out_last_two {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) :
    (o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, 2)) =
      o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  have h := o.swap_out_swapLift k hk front (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
  rw [swapLift_right] at h
  exact h

/-- The direction of the end `3` at the new crossing, which takes the place of the old bottom end
point `k`. -/
theorem Orientation.swap_out_last_three {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) :
    (o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, 3)) =
      o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  have h := o.swap_out_swapLift k hk front (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩))
  rw [swapLift_left] at h
  exact h

/-- The directions at the crossings of `D` are kept. -/
theorem Orientation.swap_out_castSucc {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) (x : D.Crossing × ZMod 4) :
    (o.swap k hk front).out (Sum.inl (x.1.castSucc, x.2)) = o.out (Sum.inl x) := by
  have h := o.swap_out_swapLift k hk front (Sum.inl x)
  rw [swapLift_inl] at h
  exact h

/-- The directions at the other end points are kept. -/
theorem Orientation.swap_out_inr {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) (p : Fin a ⊕ Fin b) (h0 : p ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)
    (h1 : p ≠ Sum.inl ⟨k + 1, hk⟩) :
    (o.swap k hk front).out (Sum.inr p) = o.out (Sum.inr p) := by
  have h := o.swap_out_swapLift k hk front (Sum.inr p)
  rw [swapLift_inr D k hk p h0 h1] at h
  exact h

/-! ### Joining the bottom end points in consecutive pairs -/

/-- The pair of bottom end points `(2 j, 2 j + 1)` of a diagram with `2 N` end points on the
bottom line and none on the top line. -/
def cupPair (n : ℕ) {N : ℕ} (j : Fin N) : ((Fin n × ZMod 4) ⊕ (Fin (2 * N) ⊕ Fin 0)) ×
    ((Fin n × ZMod 4) ⊕ (Fin (2 * N) ⊕ Fin 0)) :=
  (Sum.inr (Sum.inl ⟨2 * (j : ℕ), by have := j.isLt; omega⟩),
    Sum.inr (Sum.inl ⟨2 * (j : ℕ) + 1, by have := j.isLt; omega⟩))

/-- The pairs of bottom end points `(2 j, 2 j + 1)`, `j < N`. -/
def cupPairs (n N : ℕ) : List (((Fin n × ZMod 4) ⊕ (Fin (2 * N) ⊕ Fin 0)) ×
    ((Fin n × ZMod 4) ⊕ (Fin (2 * N) ⊕ Fin 0))) :=
  (List.finRange N).map (cupPair n)

/-- The arcs and the number of closed components without crossings after the bottom end points
`2 j` and `2 j + 1` have been joined, for `j = 0, 1, …` in turn. -/
def cupRun {N : ℕ} (D : RawPD (2 * N) 0) : (D.Dart → D.Dart) × ℕ :=
  (cupPairs D.numCrossings N).foldl TemperleyLiebB.joinStep (D.edge, D.loops)

/-- The two end points of a pair are different. -/
theorem cupPair_fst_ne_snd (n : ℕ) {N : ℕ} (j : Fin N) : (cupPair n j).1 ≠ (cupPair n j).2 := by
  intro h
  have := congrArg Fin.val (Sum.inl_injective (Sum.inr_injective h))
  simp at this

/-- The end points of different pairs are different. -/
theorem cupPair_ne_of_ne (n : ℕ) {N : ℕ} {j j' : Fin N} (h : j ≠ j') :
    (cupPair n j).1 ≠ (cupPair n j').1 ∧ (cupPair n j).1 ≠ (cupPair n j').2 ∧
      (cupPair n j).2 ≠ (cupPair n j').1 ∧ (cupPair n j).2 ≠ (cupPair n j').2 := by
  have hv : (j : ℕ) ≠ j' := fun e => h (Fin.ext e)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
  · have := congrArg Fin.val (Sum.inl_injective (Sum.inr_injective e))
    simp only at this
    omega

/-- The pairs of end points of a list without repetitions may be joined in turn. -/
theorem joinable_map_cupPair (n : ℕ) {N : ℕ} :
    ∀ (js : List (Fin N)), js.Nodup →
      ∀ A : Set ((Fin n × ZMod 4) ⊕ (Fin (2 * N) ⊕ Fin 0)),
        (∀ j ∈ js, (cupPair n j).1 ∉ A ∧ (cupPair n j).2 ∉ A) →
        TemperleyLiebB.Joinable A (js.map (cupPair n)) := by
  intro js
  induction js with
  | nil => intro _ A _; trivial
  | cons j js ih =>
    intro hjs A hA
    have hj : j ∉ js := (List.nodup_cons.1 hjs).1
    rw [List.map_cons]
    refine ⟨(hA j List.mem_cons_self).1, (hA j List.mem_cons_self).2, cupPair_fst_ne_snd n j,
      ih (List.nodup_cons.1 hjs).2 _ fun j' hj' => ?_⟩
    have hne : j' ≠ j := fun e => hj (e ▸ hj')
    obtain ⟨h1, h2, h3, h4⟩ := cupPair_ne_of_ne n hne
    have hA' := hA j' (List.mem_cons_of_mem _ hj')
    simp only [Set.mem_insert_iff, not_or]
    exact ⟨⟨h1, h2, hA'.1⟩, h3, h4, hA'.2⟩

/-- The end points of the pairs are all the end points. -/
theorem pairPoints_cupPairs (n N : ℕ) :
    TemperleyLiebB.pairPoints (cupPairs n N) =
      Set.range (Sum.inr : Fin (2 * N) ⊕ Fin 0 → (Fin n × ZMod 4) ⊕ (Fin (2 * N) ⊕ Fin 0)) := by
  ext w
  constructor
  · rintro ⟨y, hy, hw⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    rcases hw with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    rcases p with p | p
    · have hp := p.isLt
      refine ⟨cupPair n ⟨(p : ℕ) / 2, by omega⟩,
        List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with h | h
      · left
        refine congrArg Sum.inr (congrArg Sum.inl (Fin.ext ?_))
        show (p : ℕ) = 2 * ((p : ℕ) / 2)
        omega
      · right
        refine congrArg Sum.inr (congrArg Sum.inl (Fin.ext ?_))
        show (p : ℕ) = 2 * ((p : ℕ) / 2) + 1
        omega
    · exact isEmptyElim p

/-- After the end points have been joined in pairs, the arcs pair the ends at the crossings, and
the end points are retired. -/
theorem isPairing_cupRun {N : ℕ} (D : RawPD (2 * N) 0) :
    TemperleyLiebB.IsPairing (cupRun D).1
      (Set.range (Sum.inr : Fin (2 * N) ⊕ Fin 0 → D.Dart)) := by
  have hpair : TemperleyLiebB.IsPairing D.edge (∅ : Set D.Dart) :=
    ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
  have h := TemperleyLiebB.isPairing_foldl_joinStep (cupPairs D.numCrossings N) D.edge D.loops ∅
    hpair (joinable_map_cupPair D.numCrossings _ (List.nodup_finRange N) ∅ fun _ _ => ⟨id, id⟩)
  rwa [Set.empty_union, pairPoints_cupPairs] at h

/-- After the end points have been joined in pairs, every end at a crossing is joined to another
end at a crossing, and this one back to it. -/
theorem exists_cupRun_inl {N : ℕ} (D : RawPD (2 * N) 0) (x : D.Crossing × ZMod 4) :
    ∃ y, (cupRun D).1 (Sum.inl x) = Sum.inl y ∧ y ≠ x ∧ (cupRun D).1 (Sum.inl y) = Sum.inl x := by
  obtain ⟨hinv, hfix⟩ := isPairing_cupRun D
  rcases h : (cupRun D).1 (Sum.inl x) with y | p
  · refine ⟨y, rfl, fun e => ?_, ?_⟩
    · rw [e] at h
      obtain ⟨q, hq⟩ := (hfix _).1 h
      cases hq
    · rw [← h, hinv]
  · have h1 := hinv (Sum.inl x)
    rw [h, (hfix (Sum.inr p)).2 ⟨p, rfl⟩] at h1
    cases h1

/-- The diagram without end points obtained from a diagram with `2 N` end points on the bottom
line, and none on the top line, by joining the end points `2 j` and `2 j + 1` by an arc below the
line, for every `j < N`.  The crossings and the strands in front are those of `D`; a closed
component without crossings appears whenever the joins close up a curve of `D` that meets no
crossing. -/
def closeCups {N : ℕ} (D : RawPD (2 * N) 0) : RawPD 0 0 where
  numCrossings := D.numCrossings
  edge := Sum.elim
    (fun x => Sum.elim Sum.inl (fun _ => Sum.inl x) ((cupRun D).1 (Sum.inl x))) Sum.inr
  edge_edge := by
    rintro (x | p)
    · obtain ⟨y, h1, -, h2⟩ := exists_cupRun_inl D x
      simp only [Sum.elim_inl, h1, h2]
    · rfl
  edge_ne := by
    rintro (x | p) h
    · obtain ⟨y, h1, h3, -⟩ := exists_cupRun_inl D x
      simp only [Sum.elim_inl, h1] at h
      exact h3 (Sum.inl_injective h)
    · exact isEmptyElim p
  oddOver := D.oddOver
  loops := (cupRun D).2

/-- An arc of the closed-up diagram, in terms of the arcs after the joins. -/
theorem inl_closeCups_edge {N : ℕ} (D : RawPD (2 * N) 0) (x : D.Crossing × ZMod 4) :
    (Sum.inl x : D.Dart) ≠ (cupRun D).1 (Sum.inl x) ∧
      (D.closeCups.edge (Sum.inl x) : D.closeCups.Dart) =
        Sum.elim Sum.inl (fun _ => Sum.inl x) ((cupRun D).1 (Sum.inl x)) := by
  obtain ⟨y, h1, h3, -⟩ := exists_cupRun_inl D x
  exact ⟨fun e => h3 (Sum.inl_injective (e.trans h1)).symm, rfl⟩

end RawPD

end TangleB

namespace TemperleyLiebB

variable {W : Type*} [DecidableEq W]

/-- A splice of two points with opposite colours keeps a colouring in which the two ends of every
arc have opposite colours. -/
theorem splice_anti {σ : W → W} {c : W → Bool} (hc : ∀ w, σ w ≠ w → c (σ w) = !c w) {y y' : W}
    (hy : σ y ≠ y) (hy' : σ y' ≠ y') (hyy : c y' = !c y) (w : W) (hw : splice σ y y' w ≠ w) :
    c (splice σ y y' w) = !c w := by
  unfold splice at hw ⊢
  by_cases h1 : w = y ∨ w = y'
  · rw [if_pos h1] at hw
    exact absurd rfl hw
  · rw [if_neg h1] at hw ⊢
    have hwy : w ≠ y := fun e => h1 (Or.inl e)
    have hwy' : w ≠ y' := fun e => h1 (Or.inr e)
    by_cases h2 : σ w = y
    · rw [if_pos h2]
      have e1 := hc w (fun e => hwy (e ▸ h2.symm ▸ rfl))
      rw [h2] at e1
      rw [hc y' hy', hyy, Bool.not_not, e1]
    · rw [if_neg h2] at hw ⊢
      by_cases h3 : σ w = y'
      · rw [if_pos h3]
        have e1 := hc w (fun e => hwy' (e ▸ h3.symm ▸ rfl))
        rw [h3] at e1
        rw [hc y hy, ← hyy, e1]
      · rw [if_neg h3] at hw ⊢
        exact hc w hw

/-- Joining pairs of points with opposite colours keeps a colouring in which the two ends of
every arc have opposite colours. -/
theorem foldl_joinStep_anti {c : W → Bool} (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L →
      (∀ w, σ w ≠ w → c (σ w) = !c w) → (∀ y ∈ L, c y.2 = !c y.1) →
      ∀ w, (L.foldl joinStep (σ, n)).1 w ≠ w → c ((L.foldl joinStep (σ, n)).1 w) = !c w := by
  induction L with
  | nil => intro σ n D _ _ hc _ w hw; exact hc w hw
  | cons y L ih =>
    intro σ n D hP hj hc hL
    obtain ⟨h1, h2, h3, h4⟩ := hj
    rw [List.foldl_cons]
    refine ih _ _ _ (isPairing_splice hP h1 h2 h3) h4 (fun w hw => ?_)
      (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    exact splice_anti hc (fun e => h1 ((hP.2 _).1 e)) (fun e => h2 ((hP.2 _).1 e))
      (hL y List.mem_cons_self) w hw

end TemperleyLiebB

namespace TangleB

namespace RawPD

/-- The orientation of the closed-up diagram, for an orientation of `D` that is compatible with
the joins: of the two end points `2 j` and `2 j + 1`, one is a starting point and the other is
not.  The closed components without crossings get the direction bit `false`. -/
def Orientation.closeCups {N : ℕ} {D : RawPD (2 * N) 0} (o : D.Orientation)
    (h : ∀ j : Fin N, o.out (cupPair D.numCrossings j).2 = !o.out (cupPair D.numCrossings j).1) :
    D.closeCups.Orientation where
  out := Sum.elim (fun x => o.out (Sum.inl x)) fun _ => false
  out_edge := by
    rintro (x | p)
    · obtain ⟨y, h1, h3, -⟩ := exists_cupRun_inl D x
      have hpair : TemperleyLiebB.IsPairing D.edge (∅ : Set D.Dart) :=
        ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
      have key := TemperleyLiebB.foldl_joinStep_anti (c := o.out) (cupPairs D.numCrossings N)
        D.edge D.loops ∅ hpair
        (joinable_map_cupPair D.numCrossings _ (List.nodup_finRange N) ∅ fun _ _ => ⟨id, id⟩)
        (fun w _ => o.out_edge w)
        (fun y hy => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
          exact h j)
        (Sum.inl x) (by
          show (cupRun D).1 (Sum.inl x) ≠ Sum.inl x
          rw [h1]
          exact fun e => h3 (Sum.inl_injective e))
      show Sum.elim (fun x => o.out (Sum.inl x)) (fun _ => false)
        (Sum.elim Sum.inl (fun _ => Sum.inl x) ((cupRun D).1 (Sum.inl x))) = !o.out (Sum.inl x)
      rw [h1]
      have key' : o.out ((cupRun D).1 (Sum.inl x)) = !o.out (Sum.inl x) := key
      rw [h1] at key'
      exact key'
    · exact isEmptyElim p
  out_opp := fun x => o.out_opp x
  loopDir := fun _ => false

end RawPD

end TangleB
