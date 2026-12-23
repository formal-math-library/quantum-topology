import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Knot.Tangle.PlanarArcDiagram
import Canon.Other.Proofs.Knot.Tangle.Projection
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves

/-!
# Planar algebras and their morphisms

A planar algebra is a family of sets indexed by numbers of boundary points on which planar arc
diagrams act, so that radial diagrams act as identities and substitution of diagrams is
composition of operations. The laws are asked up to a relation, so that they also make sense for
isomorphism classes. The tangles with a given string of in and out symbols, which are the tangle
diagrams taken up to the moves, with the operations of oriented arc diagrams on them are the
domain of morphisms of oriented planar algebras.

These are planar algebras of sets over planar arc diagrams, as in Bar-Natan's work. Jones's
planar algebras of vector spaces, over shaded tangles, are those of `Canon.Subfactor`.
-/

namespace Canon

/-- A planar algebra up to the relation `r`: `r` is an equivalence, each operation respects it,
radial diagrams act as identities and the operation of a diagram got by substitution is the
composite of the operations.



-/
structure IsPlanarAlgebra {P : ℕ → Type*} (r : ∀ n, P n → P n → Prop)
    (op : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ}, PlanarArcDiagram k l → (∀ i, P (k i)) → P l) :
    Prop where
  equivalence : ∀ n, Equivalence (r n)
  congr : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : PlanarArcDiagram k l) (x y : ∀ i, P (k i)),
    (∀ i, r (k i) (x i) (y i)) → r l (op D x) (op D y)
  radial : ∀ (n : ℕ) (D : PlanarArcDiagram (fun _ : Fin 1 => n) n) (x : P n),
    D.toArcCode = ArcCode.radial n → r n (op D fun _ => x) x
  comp : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
    (C : PlanarArcDiagram (ArcCode.compHoles k') l) (D : PlanarArcDiagram k l)
    (E : ∀ i, PlanarArcDiagram (k' i) (k i)) (x : ∀ i j, P (k' i j)), C.IsComposite D E →
    r l (op C fun p => x (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
      (op D fun i => op (E i) (x i))

/-- A morphism of oriented planar algebras up to the relations `r` and `r'`: these are equivalences
that the operations respect, and for each string of in and out symbols a map sends related elements
to related ones and commutes with every oriented planar arc diagram. So it is a morphism of the
algebras of classes.



-/
structure IsOrientedPlanarAlgebraHom {P Q : ∀ n : ℕ, (Fin n → Bool) → Type*}
    (r : ∀ n s, P n s → P n s → Prop) (r' : ∀ n s, Q n s → Q n s → Prop)
    (op : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool},
      OrientedPlanarArcDiagram s t → (∀ i, P (k i) (s i)) → P l t)
    (op' : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool},
      OrientedPlanarArcDiagram s t → (∀ i, Q (k i) (s i)) → Q l t)
    (Φ : ∀ n s, P n s → Q n s) : Prop where
  equivalence : ∀ n s, Equivalence (r n s)
  equivalence' : ∀ n s, Equivalence (r' n s)
  congr : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : OrientedPlanarArcDiagram s t) (x y : ∀ i, P (k i) (s i)),
    (∀ i, r (k i) (s i) (x i) (y i)) → r l t (op D x) (op D y)
  congr' : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : OrientedPlanarArcDiagram s t) (x y : ∀ i, Q (k i) (s i)),
    (∀ i, r' (k i) (s i) (x i) (y i)) → r' l t (op' D x) (op' D y)
  map_rel : ∀ {n : ℕ} {s : Fin n → Bool} (x y : P n s), r n s x y → r' n s (Φ n s x) (Φ n s y)
  map_op : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : OrientedPlanarArcDiagram s t) (x : ∀ i, P (k i) (s i)),
    r' l t (Φ l t (op D x)) (op' D fun i => Φ (k i) (s i) (x i))

namespace ArcCode

open Function Sum

variable {c n : ℕ}

/-- The marked points round `c` crossings and on a rim as the places of a tangle code. -/
def crossingPointEquiv (c n : ℕ) :
    Point (fun _ : Fin c => 4) n ≃ (Fin c × Fin 4) ⊕ Fin n :=
  (Equiv.sigmaEquivProd (Fin c) (Fin 4)).sumCongr (Equiv.refl _)

/-- The tangle code of an arc diagram whose holes have four points each: a crossing in each
hole. -/
def toTangleCode (D : ArcCode (fun _ : Fin c => 4) n) :
    UnorientedVirtualTangleDiagram n where
  numCrossings := c
  numFreeCircles := D.numFreeCircles
  edge := (crossingPointEquiv c n).permCongr D.arc
  edge_edge x := by simp [D.arc_arc]
  edge_ne x := by
    obtain ⟨y, rfl⟩ := (crossingPointEquiv c n).surjective x
    simpa [Equiv.permCongr_apply] using D.arc_ne y

theorem toTangleCode_edge (D : ArcCode (fun _ : Fin c => 4) n)
    (x : Point (fun _ : Fin c => 4) n) :
    D.toTangleCode.edge (crossingPointEquiv c n x) = crossingPointEquiv c n (D.arc x) := by
  show (crossingPointEquiv c n).permCongr D.arc (crossingPointEquiv c n x) = _
  simp [Equiv.permCongr_apply]

/-- One step round a crossing or the rim is the same in both codes. -/
theorem toTangleCode_turn (D : ArcCode (fun _ : Fin c => 4) n)
    (x : Point (fun _ : Fin c => 4) n) :
    D.toTangleCode.turn (crossingPointEquiv c n x) =
      crossingPointEquiv c n (turn (fun _ : Fin c => 4) n x) := by
  rcases x with ⟨i, j⟩ | o
  · exact congrArg (fun s => (inl (i, s) : (Fin c × Fin 4) ⊕ Fin n))
      (finRotate_apply (i := j)).symm
  · exact UnorientedVirtualTangleDiagram.turn_inr D.toTangleCode o

/-- A pairing round crossings and a rim is planar exactly when the tangle code with those edges
is. -/
theorem isPlanarPairing_iff (T : UnorientedVirtualTangleDiagram n)
    {p : Equiv.Perm (Point (fun _ : Fin T.numCrossings => 4) n)}
    (hp : ∀ x, T.edge (crossingPointEquiv _ n x) = crossingPointEquiv _ n (p x)) :
    IsPlanarPairing (fun _ : Fin T.numCrossings => 4) n p ↔ T.IsPlanar := by
  have hturn : ∀ x, T.turn (crossingPointEquiv _ n x) =
      crossingPointEquiv _ n (turn (fun _ : Fin T.numCrossings => 4) n x) := by
    rintro (⟨i, j⟩ | o)
    · exact congrArg (fun s => (inl (i, s) : (Fin T.numCrossings × Fin 4) ⊕ Fin n))
        (finRotate_apply (i := j)).symm
    · exact UnorientedVirtualTangleDiagram.turn_inr T o
  have hfaces : numClassesUnder (fun x => turn (fun _ : Fin T.numCrossings => 4) n (p x)) id =
      numClassesUnder (fun x => T.turn (T.edge x)) id :=
    numClassesUnder_congr (crossingPointEquiv _ n) (fun x => by rw [hp, hturn]) fun _ => rfl
  have hpieces : numClassesUnder p (turn (fun _ : Fin T.numCrossings => 4) n) =
      numClassesUnder T.edge T.turn :=
    numClassesUnder_congr (crossingPointEquiv _ n) (fun x => (hp x).symm) fun x => (hturn x).symm
  rw [IsPlanarPairing, hfaces, hpieces]
  simp only [numVertices, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true]
  rw [Finset.filter_true_of_mem fun _ _ => trivial, Finset.card_univ, Fintype.card_fin]
  show _ ↔ 2 * numClassesUnder (fun x => T.turn (T.edge x)) id + (if n = 0 then 0 else 2) =
    2 * T.numCrossings + n + 4 * _
  split_ifs <;> omega

/-- The tangle code of a planar arc diagram is planar. -/
theorem isPlanar_toTangleCode (D : ArcCode (fun _ : Fin c => 4) n) :
    D.toTangleCode.IsPlanar :=
  (isPlanarPairing_iff D.toTangleCode (toTangleCode_edge D)).1 D.isPlanar

/-- The in and out symbols round a crossing with the given sign: the lower strand enters at slot
`0`, the upper one at slot `3` if the crossing is positive and at slot `1` if not. -/
abbrev crossingString {c : ℕ} (ε : Fin c → Bool) : Fin c → Fin 4 → Bool :=
  fun i => ![true, !ε i, false, ε i]

/-- The code of a tangle diagram that signed crossings in the holes give, when the arcs run as
their strands and the ends say. -/
def orientedTangleCode (D : ArcCode (fun _ : Fin c => 4) n) (ε : Fin c → Bool) (t : Fin n → Bool)
    (hD : D.IsDirected (crossingString ε) t) : VirtualTangleDiagram n where
  toUnorientedVirtualTangleDiagram := D.toTangleCode
  isPositive := ε
  isInward := t
  edge_outgoing x := by
    obtain ⟨y, rfl⟩ := (crossingPointEquiv c n).surjective x
    have key : ∀ z, Sum.elim (fun p => ![false, ε p.1, true, !ε p.1] p.2) t
        (crossingPointEquiv c n z) =
          Sum.elim (fun p => !crossingString ε p.1 p.2) t z := by
      rintro (⟨i, j⟩ | o)
      · fin_cases j <;> simp [crossingPointEquiv]
      · rfl
    rw [toTangleCode_edge]
    exact (key _).trans ((hD y).trans (congrArg not (key y)).symm)

end ArcCode

namespace VirtualTangleDiagram

/-- A tangle diagram drawn in a based disc with the string `s` of in and out symbols, its
crossings labelled: their number and signs, and an oriented planar arc diagram with a hole for
each, into which that crossing is put, the hole counting its points anticlockwise from the
incoming lower strand. So it is also part of it how its pieces and its circles without crossings
lie among one another, and which way those circles run. -/
abbrev LabelledDiagram {n : ℕ} (s : Fin n → Bool) : Type :=
  Σ ε : Σ c, Fin c → Bool,
    OrientedPlanarArcDiagram (k := fun _ : Fin ε.1 => 4) (ArcCode.crossingString ε.2) s

/-- The code of a labelled diagram: its edges, the signs of its crossings and the number of its
circles without crossings. How pieces and circles lie among one another and which way circles run
are forgotten. -/
def LabelledDiagram.code {n : ℕ} {s : Fin n → Bool} (T : LabelledDiagram s) :
    VirtualTangleDiagram n :=
  T.2.toArcCode.orientedTangleCode T.1.2 s T.2.isDirected

theorem LabelledDiagram.isInward_code {n : ℕ} {s : Fin n → Bool} (T : LabelledDiagram s) :
    T.code.isInward = s :=
  rfl

theorem LabelledDiagram.isPlanar_code {n : ℕ} {s : Fin n → Bool} (T : LabelledDiagram s) :
    T.code.IsPlanar :=
  ArcCode.isPlanar_toTangleCode T.2.toArcCode

/-- Two diagrams with the same number of ends are diagrams of one oriented tangle.



-/
def RepresentsSameTangle {b : ℕ} (D D' : VirtualTangleDiagram b) : Prop :=
  D.MoveEquiv D'

/-- Labelled diagrams with the string `s` are related when they are diagrams of one tangle. -/
def tangleSetoid {n : ℕ} (s : Fin n → Bool) : Setoid (LabelledDiagram s) where
  r T T' := T.code.RepresentsSameTangle T'.code
  iseqv := (Relation.EqvGen.is_equivalence _).comap LabelledDiagram.code

/-- The oriented tangles in a based disc with the string `s` of in and out symbols: the tangle
diagrams with that string modulo the three Reidemeister moves, the names of crossings forgotten.



-/
def OfString {n : ℕ} (s : Fin n → Bool) : Type :=
  Quotient (tangleSetoid s)

end VirtualTangleDiagram

namespace OrientedPlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}

/-- Labelled diagrams placed into the holes of an oriented planar arc diagram, the crossings
labelled in the order of the holes and then in their own. -/
noncomputable def actLabelled (D : OrientedPlanarArcDiagram s t)
    (T : ∀ i, VirtualTangleDiagram.LabelledDiagram (s i)) :
    VirtualTangleDiagram.LabelledDiagram t :=
  ⟨⟨∑ i, (T i).1.1, fun p => (T (finSigmaFinEquiv.symm p).1).1.2 (finSigmaFinEquiv.symm p).2⟩,
    D.comp fun i => (T i).2⟩

/-- The operation of an oriented planar arc diagram on the tangles with the strings of its holes:
each is placed into its hole.



-/
noncomputable def act (D : OrientedPlanarArcDiagram s t)
    (T : ∀ i, VirtualTangleDiagram.OfString (s i)) : VirtualTangleDiagram.OfString t :=
  Quotient.mk _ (D.actLabelled fun i => Quotient.out (T i))

end OrientedPlanarArcDiagram

end Canon
