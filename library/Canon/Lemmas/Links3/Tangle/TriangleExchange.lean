/-
The third Reidemeister move on raw codes of tangle diagrams: relabelling and inverse.
-/
import Canon.Lemmas.Tangle.CodeMoves

/-!
# Relabelling and undoing the third move on raw codes

`TangleB.RawPD.FlipsOrientedTriangle` moves a strand across a triangle of a raw code.  This file
shows that relabelling the two codes does not matter and that the move can be undone: afterwards the
strands that bounded the triangle bound a triangle on the other side of their crossings, and moving
a strand across this one gives the first code back.

## Main results

* `Published3.Links.TangleMoves.isoCarrying_refl`, `isoCarrying_symm`, `isoCarrying_trans`:
  differing by a relabelling is an equivalence relation.
* `Published3.Links.TangleMoves.flipsOrientedTriangle_of_isoCarrying`: relabelled codes.
* `Published3.Links.TangleMoves.flipsOrientedTriangle_symm`: the third move can be undone.
-/

open TangleB RawPD

namespace Published3.Links.TangleMoves

variable {a b : ℕ} {D D' D'' : RawPD a b}

/-! ### Relabelling -/

/-- Different ends of arcs stay different when the crossings and their four ends are relabelled. -/
theorem dartMap_injective (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) :
    Function.Injective (dartMap e r) := by
  rintro (⟨c, i⟩ | p) (⟨c', i'⟩ | p') h
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl_injective h)
    obtain rfl : c = c' := e.injective h₁
    exact congrArg (fun i => Sum.inl (c, i)) (add_right_cancel (G := ZMod 4) h₂)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Sum.inr_injective h)

/-- A relabelling and the relabelling back. -/
theorem dartMap_dartMap_symm (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (d : D'.Dart) : dartMap e r (dartMap e.symm (fun k => -r (e.symm k)) d) = d := by
  rcases d with ⟨k, i⟩ | p
  · exact congrArg Sum.inl (Prod.ext (e.apply_symm_apply k) (neg_add_cancel_right i _))
  · rfl

/-- Every code is a relabelling of itself. -/
theorem isoCarrying_refl (D : RawPD a b) (dir : D.Dart → Bool) : IsoCarrying D D dir dir := by
  have h (d : D.Dart) : dartMap (Equiv.refl D.Crossing) (fun _ => 0) d = d := by
    rcases d with ⟨k, i⟩ | p
    · exact congrArg Sum.inl (Prod.ext rfl (add_zero i))
    · rfl
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun d => ?_, fun x => ?_, fun d => ?_⟩
  · rw [h, h]
  · exact congrArg D.isOver (Prod.ext rfl (add_zero x.2))
  · rw [h]

/-- Two codes that differ only in how their arcs are given. -/
theorem isoCarrying_of_edge_eq (D : RawPD a b) {f : D.Dart → D.Dart} (h₁ : ∀ d, f (f d) = d)
    (h₂ : ∀ d, f d ≠ d) (hf : ∀ d, f d = D.edge d) (dir : D.Dart → Bool) :
    IsoCarrying { D with edge := f, edge_edge := h₁, edge_ne := h₂ } D dir dir := by
  obtain rfl : f = D.edge := funext hf
  exact isoCarrying_refl D dir

/-- A relabelling of a raw code can be undone. -/
theorem isoCarrying_symm {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : IsoCarrying D D' dir dir') : IsoCarrying D' D dir' dir := by
  obtain ⟨hl, e, r, he, ho, hd⟩ := h
  have h₁ := dartMap_dartMap_symm e r
  refine ⟨hl.symm, e.symm, fun k => -r (e.symm k), fun d => dartMap_injective e r ?_, fun u => ?_,
    fun d => ?_⟩
  · rw [← he, h₁, h₁]
  · rw [← ho]
    exact congrArg D'.isOver
      (Prod.ext (e.apply_symm_apply u.1) (neg_add_cancel_right u.2 (r (e.symm u.1))))
  · rw [← hd, h₁]

/-- Two relabellings, one after the other. -/
theorem isoCarrying_trans {dir : D.Dart → Bool} {dir' : D'.Dart → Bool} {dir'' : D''.Dart → Bool}
    (h : IsoCarrying D D' dir dir') (h' : IsoCarrying D' D'' dir' dir'') :
    IsoCarrying D D'' dir dir'' := by
  obtain ⟨hl, e, r, he, ho, hd⟩ := h
  obtain ⟨hl', e', r', he', ho', hd'⟩ := h'
  have h (d : D.Dart) : dartMap (e.trans e') (fun c => r c + r' (e c)) d =
      dartMap e' r' (dartMap e r d) := by
    rcases d with ⟨k, i⟩ | p
    · exact congrArg Sum.inl (Prod.ext rfl (add_assoc i _ _).symm)
    · rfl
  refine ⟨hl.trans hl', e.trans e', fun c => r c + r' (e c), fun d => ?_, fun x => ?_, fun d => ?_⟩
  · rw [h, h, he', he]
  · have h₀ : (e' (e x.1), x.2 + (r x.1 + r' (e x.1))) = (e' (e x.1), x.2 + r x.1 + r' (e x.1)) :=
      Prod.ext rfl (add_assoc x.2 _ _).symm
    exact (congrArg D''.isOver h₀).trans ((ho' (e x.1, x.2 + r x.1)).trans (ho x))
  · rw [h, hd', hd]

/-! ### The exchange of the passages -/

/-- A map between the ends of arcs of two codes that respects crossings carries the exchange of the
passages at a triangle to that at the image of the triangle. -/
theorem map_trianglePerm {c d : ℕ} {E : RawPD c d} {φ : D.Dart → E.Dart}
    (hφ : Function.Injective φ) {ψ : D.Crossing × ZMod 4 → E.Crossing × ZMod 4}
    (h : ∀ x, φ (Sum.inl x) = Sum.inl (ψ x)) (h₁ : ∀ x, ψ (D.rot x) = E.rot (ψ x))
    (h₂ : ∀ x, ψ (D.opp x) = E.opp (ψ x)) (p q s : D.Crossing × ZMod 4) (u : D.Dart) :
    φ (D.trianglePerm p q s u) = E.trianglePerm (ψ p) (ψ q) (ψ s) (φ u) := by
  simp only [trianglePerm, Equiv.Perm.mul_apply, hφ.map_swap, h, h₁, h₂]

/-- A relabelling carries the exchange of the passages at a triangle to that at the relabelled
triangle. -/
theorem dartMap_trianglePerm (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (p q s : D.Crossing × ZMod 4) (d : D.Dart) :
    dartMap e r (D.trianglePerm p q s d) = D'.trianglePerm (e p.1, p.2 + r p.1)
      (e q.1, q.2 + r q.1) (e s.1, s.2 + r s.1) (dartMap e r d) :=
  map_trianglePerm (dartMap_injective e r) (ψ := fun x => (e x.1, x.2 + r x.1)) (fun _ => rfl)
    (fun x => Prod.ext rfl (add_right_comm x.2 1 _))
    (fun x => Prod.ext rfl (add_right_comm x.2 2 _)) p q s d

/-- The end at a crossing of a triangle that follows the corner number `u.1` after `u.2` quarter
turns. -/
def triangleDart (D : RawPD a b) (x : Fin 3 → D.Crossing × ZMod 4) (u : Fin 3 × ZMod 4) : D.Dart :=
  Sum.inl ((x u.1).1, (x u.1).2 + u.2)

/-- The exchange of the passages at a triangle, on the numbers of its twelve ends. -/
def cornerPerm : Equiv.Perm (Fin 3 × ZMod 4) :=
  Equiv.swap (0, 1) (1, 2) * Equiv.swap (0, 3) (1, 0) * Equiv.swap (1, 1) (2, 2) *
    Equiv.swap (1, 3) (2, 0) * Equiv.swap (2, 1) (0, 2) * Equiv.swap (2, 3) (0, 0)

/-- The twelve ends at three different crossings are different. -/
theorem triangleDart_injective {x : Fin 3 → D.Crossing × ZMod 4}
    (hx : Function.Injective fun i => (x i).1) : Function.Injective (triangleDart D x) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl_injective h)
  obtain rfl : i = i' := hx h₁
  exact congrArg (fun j => (i, j)) (add_left_cancel (G := ZMod 4) h₂)

/-- The exchange of the passages at a triangle, by the numbers of the ends. -/
theorem trianglePerm_eq_swap (D : RawPD a b) (x : Fin 3 → D.Crossing × ZMod 4) :
    D.trianglePerm (x 0) (x 1) (x 2) =
      Equiv.swap (triangleDart D x (0, 1)) (triangleDart D x (1, 2)) *
        Equiv.swap (triangleDart D x (0, 3)) (triangleDart D x (1, 0)) *
        Equiv.swap (triangleDart D x (1, 1)) (triangleDart D x (2, 2)) *
        Equiv.swap (triangleDart D x (1, 3)) (triangleDart D x (2, 0)) *
        Equiv.swap (triangleDart D x (2, 1)) (triangleDart D x (0, 2)) *
        Equiv.swap (triangleDart D x (2, 3)) (triangleDart D x (0, 0)) := by
  have h₀ (i : Fin 3) : triangleDart D x (i, 0) = Sum.inl (x i) :=
    congrArg (fun j => Sum.inl ((x i).1, j)) (add_zero (x i).2)
  have h₃ (i : Fin 3) : triangleDart D x (i, 3) = Sum.inl (D.opp (D.rot (x i))) :=
    congrArg (fun j => Sum.inl ((x i).1, j)) (add_assoc (x i).2 1 2).symm
  rw [h₀, h₀, h₀, h₃, h₃, h₃]
  rfl

variable {x : Fin 3 → D.Crossing × ZMod 4}

/-- The exchange of the passages at a triangle takes each of the twelve ends to another one. -/
theorem trianglePerm_triangleDart (hx : Function.Injective fun i => (x i).1) (u : Fin 3 × ZMod 4) :
    D.trianglePerm (x 0) (x 1) (x 2) (triangleDart D x u) = triangleDart D x (cornerPerm u) := by
  simp only [trianglePerm_eq_swap, cornerPerm, Equiv.Perm.mul_apply,
    (triangleDart_injective hx).map_swap]

/-- The exchange of the passages at a triangle keeps all other ends of arcs. -/
theorem trianglePerm_of_forall_ne {d : D.Dart} (hd : ∀ u, d ≠ triangleDart D x u) :
    D.trianglePerm (x 0) (x 1) (x 2) d = d := by
  simp only [trianglePerm_eq_swap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hd _) (hd _)]

/-- The exchange of the passages at a triangle, done twice, changes nothing. -/
theorem trianglePerm_trianglePerm (hx : Function.Injective fun i => (x i).1) (d : D.Dart) :
    D.trianglePerm (x 0) (x 1) (x 2) (D.trianglePerm (x 0) (x 1) (x 2) d) = d := by
  by_cases hd : ∃ u, d = triangleDart D x u
  · obtain ⟨u, rfl⟩ := hd
    have h : ∀ u, cornerPerm (cornerPerm u) = u := by decide
    rw [trianglePerm_triangleDart hx, trianglePerm_triangleDart hx, h]
  · rw [trianglePerm_of_forall_ne (not_exists.1 hd), trianglePerm_of_forall_ne (not_exists.1 hd)]

/-- The exchange of the passages is the same at the triangle on the other side of the three
crossings. -/
theorem trianglePerm_opp (hx : Function.Injective fun i => (x i).1) :
    D.trianglePerm (D.opp (x 0)) (D.opp (x 1)) (D.opp (x 2)) =
      D.trianglePerm (x 0) (x 1) (x 2) := by
  have h (u : Fin 3 × ZMod 4) : triangleDart D (fun i => D.opp (x i)) u =
      triangleDart D x (u.1, u.2 + 2) :=
    congrArg (fun j => Sum.inl ((x u.1).1, j)) ((add_assoc _ _ _).trans (congrArg _ (add_comm _ _)))
  have h' (u : Fin 3 × ZMod 4) : triangleDart D x u =
      triangleDart D (fun i => D.opp (x i)) (u.1, u.2 + 2) := by
    rw [h]
    exact congrArg (triangleDart D x) (Prod.ext rfl (by rw [add_assoc]; exact (add_zero _).symm))
  refine Equiv.ext fun d => ?_
  by_cases hd : ∃ u, d = triangleDart D x u
  · obtain ⟨u, rfl⟩ := hd
    have key : ∀ u : Fin 3 × ZMod 4,
        ((cornerPerm (u.1, u.2 + 2)).1, (cornerPerm (u.1, u.2 + 2)).2 + 2) = cornerPerm u := by
      decide
    rw [trianglePerm_triangleDart hx, h']
    refine (trianglePerm_triangleDart (x := fun i => D.opp (x i)) hx _).trans ?_
    rw [h, key]
  · rw [trianglePerm_of_forall_ne (not_exists.1 hd)]
    exact trianglePerm_of_forall_ne (x := fun i => D.opp (x i)) fun u hu => hd ⟨_, hu.trans (h u)⟩

/-! ### The third move -/

/-- Relabelled codes with a strand moved across a triangle are relabelled codes. -/
theorem isoCarrying_flipTriangle {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (hl : D.loops = D'.loops)
    (he : ∀ d, D'.edge (dartMap e r d) = dartMap e r (D.edge d))
    (ho : ∀ x : D.Crossing × ZMod 4, D'.isOver (e x.1, x.2 + r x.1) = D.isOver x)
    (hd : ∀ d, dir' (dartMap e r d) = dir d) (p q s : D.Crossing × ZMod 4) :
    IsoCarrying (D.flipTriangle p q s) (D'.flipTriangle (e p.1, p.2 + r p.1) (e q.1, q.2 + r q.1)
      (e s.1, s.2 + r s.1)) dir dir' := by
  set p' : D'.Crossing × ZMod 4 := (e p.1, p.2 + r p.1)
  set q' : D'.Crossing × ZMod 4 := (e q.1, q.2 + r q.1)
  set s' : D'.Crossing × ZMod 4 := (e s.1, s.2 + r s.1)
  have hm (d : D.Dart) : dartMap (D := D.flipTriangle p q s) (D' := D'.flipTriangle p' q' s') e r
      d = dartMap e r d := by
    cases d <;> rfl
  have hτ (d : D.Dart) : (D'.trianglePerm p' q' s').symm (dartMap e r d) =
      dartMap e r ((D.trianglePerm p q s).symm d) := by
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (dartMap_trianglePerm e r p q s _)
    rw [Equiv.apply_symm_apply]
  refine ⟨hl, e, r, fun d => ?_, ho, fun d => (congrArg dir' (hm d)).trans (hd d)⟩
  refine (congrArg (D'.flipTriangle p' q' s').edge (hm d)).trans (Eq.trans ?_ (hm _).symm)
  refine (congrArg (fun d => D'.trianglePerm p' q' s' (D'.edge d)) (hτ d)).trans ?_
  exact (congrArg (D'.trianglePerm p' q' s') (he _)).trans (dartMap_trianglePerm e r p q s _).symm

variable {X X' Y Y' : Σ D : RawPD a b, D.Orientation}

/-- **Relabelled codes.**  The third move does not depend on the numbering of the crossings and of
their ends. -/
theorem flipsOrientedTriangle_of_isoCarrying (h : FlipsOrientedTriangle X Y)
    (hX : IsoCarrying X.1 X'.1 X.2.out X'.2.out) (hY : IsoCarrying Y.1 Y'.1 Y.2.out Y'.2.out) :
    FlipsOrientedTriangle X' Y' := by
  obtain ⟨p, q, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hi⟩ := h
  obtain ⟨hl, e, r, he, ho, hd⟩ := hX
  have hside {x y : X.1.Crossing × ZMod 4} (h : X.1.edge (Sum.inl (X.1.rot x)) = Sum.inl y) :
      X'.1.edge (Sum.inl (X'.1.rot (e x.1, x.2 + r x.1))) = Sum.inl (e y.1, y.2 + r y.1) := by
    have h' := he (Sum.inl (X.1.rot x))
    rw [h] at h'
    exact (congrArg (fun i => X'.1.edge (Sum.inl (e x.1, i)))
      (add_right_comm x.2 (r x.1) 1)).trans h'
  exact ⟨(e p.1, p.2 + r p.1), (e q.1, q.2 + r q.1), (e s.1, s.2 + r s.1), e.injective.ne h₁,
    e.injective.ne h₂, e.injective.ne h₃, hside h₄, hside h₅, hside h₆, (ho p).trans h₇,
    (ho s).trans h₈, isoCarrying_trans
      (isoCarrying_symm (isoCarrying_flipTriangle hl he ho hd p q s)) (isoCarrying_trans hi hY)⟩

/-- After a strand has been moved across a triangle, the arcs that bounded it bound a triangle on
the other side of the three crossings. -/
theorem flipTriangle_edge_rot_opp (hx : Function.Injective fun i => (x i).1) {i : Fin 3}
    (h : D.edge (Sum.inl (D.rot (x i))) = Sum.inl (x (i + 1))) :
    (D.flipTriangle (x 0) (x 1) (x 2)).edge (Sum.inl (D.rot (D.opp (x i)))) =
      Sum.inl (D.opp (x (i + 1))) := by
  have h₀ : (Sum.inl (D.rot (D.opp (x i))) : D.Dart) = triangleDart D x (i, 3) :=
    congrArg (fun j => Sum.inl ((x i).1, j)) (add_assoc (x i).2 2 1)
  have h₁ : triangleDart D x (i + 1, 0) = Sum.inl (x (i + 1)) :=
    congrArg (fun j => Sum.inl ((x (i + 1)).1, j)) (add_zero (x (i + 1)).2)
  have h₂ : ∀ i : Fin 3, cornerPerm (i, 3) = (i + 1, 0) ∧ cornerPerm (i, 1) = (i + 1, 2) := by
    decide
  have h₃ : (D.trianglePerm (x 0) (x 1) (x 2)).symm (triangleDart D x (i, 3)) =
      triangleDart D x (i + 1, 0) := by
    rw [Equiv.symm_apply_eq, ← (h₂ i).1, ← trianglePerm_triangleDart hx,
      trianglePerm_trianglePerm hx]
  rw [h₀]
  refine (congrArg (fun d => D.trianglePerm (x 0) (x 1) (x 2) (D.edge d)) (h₃.trans h₁)).trans ?_
  rw [← h, D.edge_edge]
  exact (trianglePerm_triangleDart hx (i, 1)).trans (congrArg (triangleDart D x) (h₂ i).2)

/-- Moving a strand across a triangle and then across the triangle on the other side of the three
crossings gives the code back. -/
theorem isoCarrying_flipTriangle_opp (hx : Function.Injective fun i => (x i).1)
    (dir : D.Dart → Bool) :
    IsoCarrying ((D.flipTriangle (x 0) (x 1) (x 2)).flipTriangle (D.opp (x 0)) (D.opp (x 1))
      (D.opp (x 2))) D dir dir := by
  have hτ := trianglePerm_trianglePerm hx
  have hτ' (d : D.Dart) : (D.trianglePerm (x 0) (x 1) (x 2)).symm d =
      D.trianglePerm (x 0) (x 1) (x 2) d := (Equiv.symm_apply_eq _).2 (hτ d).symm
  refine isoCarrying_of_edge_eq D _ _ (fun d => ?_) dir
  change D.trianglePerm (D.opp (x 0)) (D.opp (x 1)) (D.opp (x 2)) (D.trianglePerm (x 0) (x 1) (x 2)
    (D.edge ((D.trianglePerm (x 0) (x 1) (x 2)).symm
      ((D.trianglePerm (D.opp (x 0)) (D.opp (x 1)) (D.opp (x 2))).symm d)))) = D.edge d
  rw [trianglePerm_opp hx, hτ', hτ', hτ, hτ]

/-- **The third move can be undone.**  After it the three strands bound a triangle on the other side
of the three crossings, and moving a strand across this one gives the first code back. -/
theorem flipsOrientedTriangle_symm (h : FlipsOrientedTriangle X Y) : FlipsOrientedTriangle Y X := by
  obtain ⟨p, q, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hi⟩ := h
  have hx : Function.Injective fun i => (![p, q, s] i).1 := by
    intro i j h
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h h₁, absurd h h₃, absurd h.symm h₁, rfl, absurd h h₂, absurd h.symm h₃,
      absurd h.symm h₂, rfl]
  have hover (u : X.1.Crossing × ZMod 4) : X.1.isOver (X.1.opp u) = X.1.isOver u := by
    have h : ∀ i : ZMod 4, decide (i + 2 = 1 ∨ i + 2 = 3) = decide (i = 1 ∨ i = 3) := by decide
    exact congrArg (· == X.1.oddOver u.1) (h u.2)
  have key : FlipsOrientedTriangle ⟨X.1.flipTriangle p q s, X.2.flipTriangle h₄ h₅ h₆⟩ X :=
    ⟨X.1.opp p, X.1.opp q, X.1.opp s, h₁, h₂, h₃, flipTriangle_edge_rot_opp hx (i := 0) h₄,
      flipTriangle_edge_rot_opp hx (i := 1) h₅, flipTriangle_edge_rot_opp hx (i := 2) h₆,
      (hover p).trans h₇, (hover s).trans h₈, isoCarrying_flipTriangle_opp hx X.2.out⟩
  exact flipsOrientedTriangle_of_isoCarrying key hi (isoCarrying_refl _ _)

end Published3.Links.TangleMoves
