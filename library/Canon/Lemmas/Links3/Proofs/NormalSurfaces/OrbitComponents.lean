import Canon.Lemmas.NormalSurfaces.Counting.ComponentOrientation
import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# The components of a normal surface as classes of pieces

A surface in glued tetrahedra is made of discs, which are numbered by the pieces of its coordinates.
The classes of pieces under shared arcs are the connected components of the surface, and the sum of
the weights of a class and its signs are the Euler characteristic and the orientability of the
component.

## Main results

* `exists_discs`: the components, their Euler characteristics and their orientations.
* `exists_edge_equiv_dart`: the oriented edges of the tetrahedra.
-/

open AlgebraicTopology NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.OrbitCount

namespace Published3.Links.OrbitComponents

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 10 → ℕ}

/-- The part of the surface `S` that the disc with the number `p` covers. -/
def disc (S : Set G.space) (D : Piece n → Set (stdSimplex ℝ (Fin 4))) (p : Piece n) : Set S :=
  Subtype.val ⁻¹' ((fun y => Quot.mk G.Glued ⟨p.1, y⟩) '' D p)

/-- **The components of a surface are the classes of its pieces.**  The discs of a surface with
given coordinates can be numbered by the pieces in such a way that two discs lie in one connected
component exactly when their pieces are joined through shared arcs; the Euler characteristic of the
component is the sum of the weights, and it has an orientation exactly when there are signs. -/
theorem exists_discs {S : Set G.space}
    (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    ∃ D : Piece n → Set (stdSimplex ℝ (Fin 4)),
      (∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p)) ∧
      (∀ z, ∃ p ∈ allPieces x, z ∈ disc S D p) ∧
      ∀ p ∈ allPieces x, ∀ z ∈ disc S D p,
        (∀ q ∈ allPieces x, ∀ w ∈ disc S D q,
          ConnectedComponents.mk w = ConnectedComponents.mk z ↔ SameComponent G x p q) ∧
        ((mirrorDouble G).HasNoReversedEdge → ∀ E, IsEdgeChoice G E →
          eulerCharacteristic {w : S // ConnectedComponents.mk w = ConnectedComponents.mk z} =
            componentEuler G x E p) ∧
        (Nonempty (TopManifold.Orientation 2
          {w : S // ConnectedComponents.mk w = ConnectedComponents.mk z}) ↔
            IsOrientableComponent G x p) := by
  obtain ⟨D, L, hD, hemp, hd, hU, hL, hLp, hglue⟩ := exists_numberedPieces h hoct
  obtain ⟨hA, hcov, hadj, hmeet⟩ := pieceSets_spec h hd hU hL hLp hglue hD hemp
  refine ⟨D, hD, hcov, fun p hp z hz => ?_⟩
  have hiff (q : Piece n) (hq : q ∈ allPieces x) (w : S) (hw : w ∈ disc S D q) :
      ConnectedComponents.mk w = ConnectedComponents.mk z ↔ SameComponent G x p q :=
    connectedComponents_eq_iff hA hcov hadj hmeet hp hq hz hw
  have hmem (w : S) : ConnectedComponents.mk w = ConnectedComponents.mk z ↔
      (w : G.space) ∈ pieceUnion G x D p := by
    constructor
    · intro e
      obtain ⟨q, hq, y, hy, hyw⟩ := hcov w
      exact ⟨q, hq, (hiff q hq w ⟨y, hy, hyw⟩).1 e, y, hy, hyw⟩
    · rintro ⟨q, hq, hpq, y, hy, hyw⟩
      exact (hiff q hq w ⟨y, hy, hyw⟩).2 hpq
  have hsub : pieceUnion G x D p ⊆ S := by
    rintro _ ⟨q, -, -, y, hy, rfl⟩
    exact (hU q.1 y).2 ⟨q, rfl, hy⟩
  let e : {w : S // ConnectedComponents.mk w = ConnectedComponents.mk z} ≃ₜ pieceUnion G x D p :=
    { toFun := fun w => ⟨w.1.1, (hmem w.1).1 w.2⟩
      invFun := fun w => ⟨⟨w.1, hsub w.2⟩, (hmem ⟨w.1, hsub w.2⟩).2 w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact ⟨hiff, fun hrev E hE => (eulerCharacteristic_eq_of_homeomorph e).trans
      (eulerCharacteristic_pieceUnion h hd hU hL hLp hglue hD hemp hrev hE p),
    (nonempty_orientation_congr e).trans
      (nonempty_orientation_pieceUnion_iff h hd hU hL hLp hglue hD hemp p)⟩

/-- **The oriented edges** of the tetrahedra are the darts of the complete graphs on their
corners. -/
theorem exists_edge_equiv_dart (n : ℕ) :
    ∃ F : {e : Edge n // e.2.1 ≠ e.2.2} ≃ Fin n × (⊤ : SimpleGraph (Fin 4)).Dart,
      ∀ e, (F e).1 = e.1.1 ∧ (F e).2.fst = e.1.2.1 ∧ (F e).2.snd = e.1.2.2 :=
  ⟨{ toFun := fun e => (e.1.1, ⟨e.1.2, e.2⟩)
     invFun := fun d => ⟨(d.1, d.2.toProd), d.2.adj⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl, rfl⟩⟩

end Published3.Links.OrbitComponents
