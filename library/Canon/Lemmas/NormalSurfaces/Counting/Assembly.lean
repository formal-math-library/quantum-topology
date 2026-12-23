/-
The components of a normal surface, counted by orbit counting.
-/
import Canon.Lemmas.NormalSurfaces.Counting.Bridge
import Canon.Lemmas.NormalSurfaces.Counting.ComponentClasses
import Canon.Lemmas.NormalSurfaces.Counting.ComponentList
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.NormalSurfaces.OrbitCount.Termination

/-!
# Counting the components of a normal surface

Orbit counting on the pieces of the seven coordinates, run for `countingSteps` steps, gives the
number of components of every normal surface with these coordinates and the multiplicities of
their types.

## Main definitions

* `NormalSurfaces.countComponents`: the answer.

## Main results

* `NormalSurfaces.countComponents_spec`: it is right.
-/

namespace NormalSurfaces

open OrbitCount AlgebraicTopology NormalSurface TetrahedralGluing

variable {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ)

/-- The state from which the counting starts. -/
noncomputable def countingStart : State ℤ :=
  State.start (total (extendCoordinates x)) (properPairings G (extendCoordinates x))
    (blockWeights (extendCoordinates x) fun q => eulerWeight G (leastEdges G) q.1 q.2) []

/-- Steps that use up the system of a gluing with coordinates. -/
noncomputable def countingSteps : ℕ := fuel (countingStart G x).pairings.length
    (countingStart G x).bound

/-- The answer of the counting algorithm. -/
noncomputable def countComponents : ℕ × List ((ℤ × Bool) × ℕ) :=
  componentList G (extendCoordinates x) (leastEdges G) (countingSteps G x)

/-- The counting ends with the bound at zero. -/
theorem bound_countingState :
    (countingState G (extendCoordinates x) (leastEdges G) (countingSteps G x)).bound = 0 :=
  (State.isValid_start (fun _ hp => properPairings_le hp) _
    (fun i _ => by simp [valueAt])).iterate_fuel.2

/-- **The counting is right**, given that a class of pieces is orientable exactly when the union
of its pieces is. -/
theorem countComponents_spec (hm : SatisfiesMatching G x) (hq : HasOneSquareType x)
    (hrev : (mirrorDouble G).HasNoReversedEdge)
    (hor : ∀ (S : Set G.space) (D : Piece n → Set (stdSimplex ℝ (Fin 4)))
      (L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))),
      (∀ t, ∃ D : (Σ k : Fin 10, Fin (extendCoordinates x (t, k))) →
          Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
          {z | Quot.mk G.Glued ⟨t, z⟩ ∈ S} = ⋃ p, D p) →
      (∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q)) →
      (∀ t z, Quot.mk G.Glued ⟨t, z⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ z ∈ D p) →
      (∀ t a, IsArcLayout a (fun b => arcSum (extendCoordinates x) (t, a) b) (L t a)) →
      (∀ (p : Piece n) a, D p ∩ faceSet a =
        ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc (extendCoordinates x) p a b i), L p.1 a b i) →
      (∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (z : stdSimplex ℝ (Fin 4)),
        i < arcSum (extendCoordinates x) (t, a) b → z ∈ L t a b i →
          relabelPoint σ⁻¹ z ∈ L f.1 f.2 (σ b) i) →
      (∀ p ∈ allPieces (extendCoordinates x), IsPieceOfType p.2.1 (D p)) →
      (∀ p ∉ allPieces (extendCoordinates x), D p = ∅) →
      ∀ p ∈ allPieces (extendCoordinates x),
        (Nonempty (TopManifold.Orientation 2 (pieceUnion G (extendCoordinates x) D p)) ↔
          IsOrientableComponent G (extendCoordinates x) p)) :
    (∃ S : Set G.space, HasNormalCoordinates G S x) ∧
      ∀ S : Set G.space, HasNormalCoordinates G S x →
        Finite (ConnectedComponents S) ∧
          (countComponents G x).1 = Nat.card (ConnectedComponents S) ∧
            ((countComponents G x).2.map Prod.fst).Nodup ∧
              (∀ e ∈ (countComponents G x).2, 0 < e.2) ∧
                ∀ (χ : ℤ) (o : Bool),
                  (((countComponents G x).2.filter fun e => e.1 = (χ, o)).map Prod.snd).sum =
                    Nat.card {c : ConnectedComponents S //
                      AlgebraicTopology.eulerCharacteristic
                          {p : S // ConnectedComponents.mk p = c} = χ ∧
                        (o = true ↔ Nonempty (TopManifold.Orientation 2
                          {p : S // ConnectedComponents.mk p = c}))} := by
  refine ⟨exists_hasNormalCoordinates hm hq, fun S hS => ?_⟩
  have h := hasNormalCoordinates_iff_pieces.1 hS
  set y := extendCoordinates x
  have hb := bound_countingState G x
  obtain ⟨D, L, hD, hemp, hd, hU, hL, hLp, hglue⟩ :=
    exists_numberedPieces h (octagons_extendCoordinates x)
  obtain ⟨F, hF⟩ := exists_components_equiv_classes h hd hU hL hLp hglue hD hemp
  have hE := isEdgeChoice_leastEdges (G := G)
  have htype : ∀ (p : {p : Piece n // p ∈ allPieces y}),
      eulerCharacteristic {z : S // ConnectedComponents.mk z = F (Quot.mk _ p)} =
          componentEuler G y (leastEdges G) p.1 ∧
        (Nonempty (TopManifold.Orientation 2
            {z : S // ConnectedComponents.mk z = F (Quot.mk _ p)}) ↔
          IsOrientableComponent G y p.1) := fun p => by
    obtain ⟨e⟩ := hF p
    exact ⟨(eulerCharacteristic_eq_of_homeomorph e).trans
        (eulerCharacteristic_pieceUnion h hd hU hL hLp hglue hD hemp hrev hE p.1),
      (nonempty_orientation_congr e).trans (hor S D L h hd hU hL hLp hglue hD hemp p.1 p.2)⟩
  refine ⟨Finite.of_equiv _ F, ?_, ?_, ?_, fun χ o => ?_⟩
  · rw [countComponents, fst_componentList hb]
    exact Nat.card_congr F
  · dsimp only [countComponents, componentList]
    exact nodup_componentTypes _
  · dsimp only [countComponents, componentList]
    exact fun e he => snd_pos_of_mem_componentTypes he
  rw [countComponents]
  have hmul := multiplicity_componentList hb χ o
  rw [OrbitCount.multiplicity] at hmul
  rw [hmul]
  refine Nat.card_congr (Equiv.subtypeEquiv F fun a => ?_)
  induction a using Quot.ind with
  | mk p =>
    rw [(htype p).1, (htype p).2]
    refine ⟨?_, fun h => ⟨p, rfl, h⟩⟩
    rintro ⟨q, hq', h1, h2⟩
    have e := congrArg F hq'
    rw [← (htype q).1, ← e, (htype p).1] at h1
    rw [← (htype q).2, ← e, (htype p).2] at h2
    exact ⟨h1, h2⟩

end NormalSurfaces
