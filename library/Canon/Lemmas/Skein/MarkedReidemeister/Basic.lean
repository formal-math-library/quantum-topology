/-
Vocabulary for the proof of Reidemeister's theorem for marked diagrams on a surface.
-/
import Canon.Diagram.MarkedMoves
import Canon.Diagram.MarkedSymmetry
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# Marked shadows, signed vertex counts and chains of moves

Helper notions shared by the parts of the proof of
`Diagram.MarkedDiagram.ambientIsotopic_isRealization_iff`.

* `Diagram.MarkedDiagram.IsMarkedShadow o p c D`: the curves of the marked diagram `D` are the
  shadows under `p` of the curves `c i` of `M`, and at every vertex the marked corner is one of
  the two corners which make the higher branch the upper one.
* `Diagram.MarkedDiagram.mixedSign`, `Diagram.MarkedDiagram.mixedTait`: the signed count of the
  vertices at which two given curves of a marked diagram meet; for one curve taken twice it is
  the Tait number.
* `Diagram.MarkedDiagram.FlipEquivalent`: two marked diagrams have the same curves and at every
  vertex the same or the opposite marked corner.
* `Diagram.MarkedDiagram.MoveChain`: a sequence of isotopies of the surface which keep the
  numbering and the directions of the curves, and of moves, the second and third moves with the
  information on the signs of their vertices that holds for all such moves but is visible only
  in their normal forms.
-/

open scoped Manifold ContDiff Topology

namespace Diagram

namespace MarkedDiagram

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-! ### Marked shadows -/

section Shadow

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The marked diagram `D` is a **marked shadow** of the curves `c i` of `M`, of period `2π`:
its curves are the shadows of the `c i`, parameter by parameter, and at every vertex, read in
any fibre chart over a chart of the surface which contains the vertex, the branch which is
higher in the fibre passes over the other one for the marked corner. -/
def IsMarkedShadow (o : Manifold.Orientation I M) (p : M → F) (c : Fin n → ℝ → M)
    (D : MarkedDiagram J F n) : Prop :=
  (∀ i s, p (c i s) = D i s) ∧
  ∀ e ψ, Skein.Fibred.IsFibreChart o p e ψ → ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
    D i s ∈ e.source → Skein.Fibred.chartHeight ψ (c j t) < Skein.Fibred.chartHeight ψ (c i s) →
    D.OverIn e i s j t

end Shadow

/-! ### Signed counts of vertices -/

/-- The sign of the point `x` of the surface as a vertex of the `i`-th and the `j`-th curve:
`1` if the two curves pass through `x`, at different points of the circles, and the marked
corner is bounded by two half-branches ahead or by two half-branches behind; `-1` if they pass
through `x` and the marked corner is bounded by one half-branch ahead and one behind; `0` if
they do not both pass through `x`.  For `j = i` this is `D.selfSign i x`. -/
noncomputable def mixedSign (D : MarkedDiagram J F n) (i j : Fin n) (x : F) : ℤ :=
  open Classical in
  if ∃ s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t ∧ (D.IsAhead i s ↔ D.IsAhead j t) then 1
  else if ∃ s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t then -1
  else 0

/-- The signed count of the vertices at which the `i`-th and the `j`-th curve of a marked
diagram meet; zero by default if infinitely many points have a non-zero sign.  For `j = i` this
is the Tait number of the `i`-th curve. -/
noncomputable def mixedTait (D : MarkedDiagram J F n) (i j : Fin n) : ℤ :=
  ∑ᶠ x : F, D.mixedSign i j x

theorem mixedTait_self (D : MarkedDiagram J F n) (i : Fin n) : D.mixedTait i i = D.tait i := rfl

/-! ### Flips of marks -/

/-- The marked diagrams `D` and `D'` have the same curves, and at every vertex the marked corner
of `D'` is the marked corner of `D` or the opposite corner: the two marks at the vertex are both
kept or both changed. -/
def FlipEquivalent (D D' : MarkedDiagram J F n) : Prop :=
  (∀ i s, D' i s = D i s) ∧
  ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
    ((D'.IsAhead i s ↔ D.IsAhead i s) ∧ (D'.IsAhead j t ↔ D.IsAhead j t)) ∨
      ((D'.IsAhead i s ↔ ¬ D.IsAhead i s) ∧ (D'.IsAhead j t ↔ ¬ D.IsAhead j t))

/-! ### Chains of moves -/

/-- An isotopy of the surface carries the marked diagram `D` onto the marked diagram `D'`, the
`i`-th curve onto the `i`-th curve with its direction, up to direction preserving changes of
parameter, and the marked corners onto the marked corners. -/
def OrientedIsotopic (D D' : MarkedDiagram J F n) : Prop :=
  ∃ φ : Fin n → ℝ → ℝ, (∀ i, IsCircleReparam (φ i)) ∧
    Knot.SmoothAmbientIsotopic J (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2))
      (fun x : Fin n × ℝ => D' x.1 x.2) ∧
    ∀ i t, D'.IsAhead i t ↔ D.IsAhead i (φ i t)

/-- The vertices of `D` passed at the pairs of parameters `x` and `y`, of the `i`-th and the
`j`-th curve, have opposite signs. -/
def OppositeSigns (D : MarkedDiagram J F n) (i j : Fin n) (x y : ℝ × ℝ) : Prop :=
  (D.IsAhead i x.1 ↔ D.IsAhead j x.2) ↔ ¬ (D.IsAhead i y.1 ↔ D.IsAhead j y.2)

/-- The vertex of `D` passed at the pair of parameters `x` and the vertex of `D'` passed at the
pair of parameters `x'`, of the `i`-th and the `j`-th curve, have the same sign. -/
def SameSigns (D D' : MarkedDiagram J F n) (i j : Fin n) (x x' : ℝ × ℝ) : Prop :=
  (D.IsAhead i x.1 ↔ D.IsAhead j x.2) ↔ (D'.IsAhead i x'.1 ↔ D'.IsAhead j x'.2)

/-- The marked diagrams `D` and `D'` differ by a second move, in either direction, whose two
vertices have opposite signs. -/
def IsSignedMove2 (D D' : MarkedDiagram J F n) : Prop :=
  (∃ e i j a b a' b' p q, AddsBigon D D' e i j a b a' b' p q ∧ D'.OppositeSigns i j p q) ∨
    ∃ e i j a b a' b' p q, AddsBigon D' D e i j a b a' b' p q ∧ D.OppositeSigns i j p q

/-- The marked diagrams `D` and `D'` differ by a third move which keeps the sign of each of the
three vertices. -/
def IsSignedMove3 (D D' : MarkedDiagram J F n) : Prop :=
  ∃ e i j k a b a' b' a'' b'' x y z x' y' z', IsDiscChart J e ∧
    (∀ l u, ¬ PlaneDiagram.InArc i a b l u → ¬ PlaneDiagram.InArc j a' b' l u →
      ¬ PlaneDiagram.InArc k a'' b'' l u →
      D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u)) ∧
    D.IsTriangle e i j k a b a' b' a'' b'' x y z ∧
    D'.IsTriangle e i j k a b a' b' a'' b'' x' y' z' ∧
    OppositeOrder x.1 y.1 x'.1 y'.1 ∧ OppositeOrder x.2 z.1 x'.2 z'.1 ∧
    OppositeOrder y.2 z.2 y'.2 z'.2 ∧
    D.SameSigns D' i j x x' ∧ D.SameSigns D' i k y y' ∧ D.SameSigns D' j k z z'

/-- The marked diagram `D` is transformed into the marked diagram `D'` by a finite sequence of
isotopies of the surface which keep the numbering and the directions of the curves, first
moves, second moves whose two vertices have opposite signs, and third moves which keep the
signs of the three vertices. -/
inductive MoveChain : MarkedDiagram J F n → MarkedDiagram J F n → Prop
  /-- The empty sequence. -/
  | refl (D : MarkedDiagram J F n) : MoveChain D D
  /-- A sequence followed by an isotopy. -/
  | isotopy {D X Y : MarkedDiagram J F n} : MoveChain D X → X.OrientedIsotopic Y → MoveChain D Y
  /-- A sequence followed by a first move. -/
  | move1 {D X Y : MarkedDiagram J F n} : MoveChain D X → X.IsMove1 Y → MoveChain D Y
  /-- A sequence followed by a second move. -/
  | move2 {D X Y : MarkedDiagram J F n} : MoveChain D X → X.IsSignedMove2 Y → MoveChain D Y
  /-- A sequence followed by a third move. -/
  | move3 {D X Y : MarkedDiagram J F n} : MoveChain D X → X.IsSignedMove3 Y → MoveChain D Y

theorem IsSignedMove2.isMove2 {D D' : MarkedDiagram J F n} (h : D.IsSignedMove2 D') :
    D.IsMove2 D' := by
  rcases h with ⟨e, i, j, a, b, a', b', p, q, h, -⟩ | ⟨e, i, j, a, b, a', b', p, q, h, -⟩
  · exact Or.inl ⟨e, i, j, a, b, a', b', p, q, h⟩
  · exact Or.inr ⟨e, i, j, a, b, a', b', p, q, h⟩

theorem IsSignedMove3.isMove3 {D D' : MarkedDiagram J F n} (h : D.IsSignedMove3 D') :
    D.IsMove3 D' := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h1, h2, h3, h4, h5, h6, h7,
    -⟩ := h
  exact ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h1, h2, h3, h4, h5, h6, h7⟩

/-- The identity change of parameter of the circle. -/
theorem isCircleReparam_id : IsCircleReparam (fun t : ℝ => t) :=
  ⟨contDiff_id, fun _ => rfl, fun t => by simp⟩

theorem OrientedIsotopic.refl [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n) :
    D.OrientedIsotopic D :=
  ⟨fun _ t => t, fun _ => isCircleReparam_id,
    ⟨inferInstance, inferInstance, fun _ => Diffeomorph.refl J F ∞, contMDiff_snd, rfl, rfl⟩,
    fun _ _ => Iff.rfl⟩

/-- Reindexing by the identity and reversing no curve gives back the marks. -/
theorem reorient_false_reindex_refl_isAhead (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ) :
    ((D.reindex (Equiv.refl (Fin n))).reorient fun _ => false).IsAhead i t ↔ D.IsAhead i t := by
  constructor
  · rintro ⟨-, h⟩
    exact h.2 rfl
  · intro h
    exact ⟨D.isAhead_crossing h, fun _ => rfl, fun _ => h⟩

theorem OrientedIsotopic.isotopicVia {D D' : MarkedDiagram J F n} (h : D.OrientedIsotopic D') :
    D.IsotopicVia (Equiv.refl (Fin n)) D' := by
  obtain ⟨φ, hφ, hiso, hmark⟩ := h
  refine ⟨fun _ => false, φ, hφ, ?_, fun i t => ?_⟩
  · have : (fun x : Fin n × ℝ => ((D'.reindex (Equiv.refl (Fin n))).reorient fun _ => false)
        x.1 x.2) = fun x : Fin n × ℝ => D' x.1 x.2 := rfl
    rw [this]
    exact hiso
  · rw [reorient_false_reindex_refl_isAhead]
    exact hmark i t

/-- A chain of moves is a sequence of isotopies and moves which induces the identity
correspondence of the components. -/
theorem MoveChain.moveEquivalentVia {D D' : MarkedDiagram J F n} (h : D.MoveChain D') :
    D.MoveEquivalentVia (Equiv.refl (Fin n)) D' := by
  induction h with
  | refl => exact MoveEquivalentVia.refl
  | isotopy _ hiso ih => exact MoveEquivalentVia.isotopy ih hiso.isotopicVia
  | move1 _ hm ih => exact MoveEquivalentVia.move1 ih hm
  | move2 _ hm ih => exact MoveEquivalentVia.move2 ih hm.isMove2
  | move3 _ hm ih => exact MoveEquivalentVia.move3 ih hm.isMove3

theorem MoveChain.trans {D X Y : MarkedDiagram J F n} (h : D.MoveChain X) (h' : X.MoveChain Y) :
    D.MoveChain Y := by
  induction h' with
  | refl => exact h
  | isotopy _ hiso ih => exact MoveChain.isotopy ih hiso
  | move1 _ hm ih => exact MoveChain.move1 ih hm
  | move2 _ hm ih => exact MoveChain.move2 ih hm
  | move3 _ hm ih => exact MoveChain.move3 ih hm

end MarkedDiagram

end Diagram
