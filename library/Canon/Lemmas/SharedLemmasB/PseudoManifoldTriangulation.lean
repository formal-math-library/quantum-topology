/-
Ordered triangulations of closed oriented three-manifolds are oriented triangulated
pseudo-manifolds.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# Ordered triangulations of closed oriented three-manifolds as pseudo-manifolds

The library has two notions of a triangulation with ordered vertices.
`DefectTQFT.OrderedTriangulation X` triangulates a given closed oriented manifold `X` of any
dimension by a simplicial complex, `QuantumTeichmuller.OrderedTriangulation` glues a
three-dimensional space from tetrahedra along pairs of their sides.  In dimension three the first
is a case of the second: every triangle lies on exactly two tetrahedra, which induce opposite
orientations on it, so the tetrahedra with their signs, glued along common triangles, are a
closed pseudo-manifold in the second sense.

## Main results

* `SharedLemmasB.exists_adjacent`: every side of a tetrahedron is the side of exactly one other
  tetrahedron, with the opposite sign.
* `SharedLemmasB.exists_orderedTriangulation`: the pseudo-manifold of an ordered triangulation.
-/

open scoped Manifold

namespace SharedLemmasB

variable {X : BordismB.ClosedOrientedManifold 3} (τ : DefectTQFT.OrderedTriangulation X)

/-- In an ordered triangulation of a closed oriented three-manifold, every side of a tetrahedron
is the side of exactly one other tetrahedron, and the two induce opposite orientations on it. -/
theorem exists_adjacent (a : τ.toTriangulation.Simplex 3 × Fin 4) :
    ∃ b, b ≠ a ∧ (∀ c : τ.toTriangulation.Simplex 3 × Fin 4,
        c.1.face c.2 = a.1.face a.2 ↔ c = a ∨ c = b) ∧
      (-1) ^ (b.2 : ℕ) * τ.sign b.1 = -((-1) ^ (a.2 : ℕ) * τ.sign a.1) := by
  obtain ⟨oT, hoT⟩ := τ.isOfClass.exists_orientation_isFundamental X.orientation
    finrank_euclideanSpace_fin
  have hs : oT.sign = τ.sign := τ.isOfClass.signs_unique τ.isFundamentalCycle
    (by rw [oT.signedChain_sign]; exact oT.isFundamentalCycle_singularChain_iff.2 hoT)
  obtain ⟨p, q, hpq, hA, h0⟩ := LatticeConjectures.exists_pair_cofaces oT
    (LatticeConjectures.natCard_cofaces_le_two_of_isOfClass τ.isOfClass X.orientation)
    (LatticeConjectures.exists_tetrahedron_superset _) (a.1.face a.2)
  have hc : ∀ c : τ.toTriangulation.Simplex 3 × Fin 4,
      c.1.face c.2 = a.1.face a.2 ↔ c = p ∨ c = q := fun c => by
    simpa using Finset.ext_iff.1 hA c
  rw [hs] at h0
  have hsign : (-1) ^ (p.2 : ℕ) * τ.sign p.1 = -((-1) ^ (q.2 : ℕ) * τ.sign q.1) :=
    Units.ext (by push_cast; exact eq_neg_of_add_eq_zero_left h0)
  rcases (hc a).1 rfl with rfl | rfl
  exacts [⟨q, hpq.symm, hc, by rw [hsign, neg_neg]⟩, ⟨p, hpq, fun c => (hc c).trans or_comm, hsign⟩]

/-- **An ordered triangulation of a closed oriented three-manifold is a closed oriented
triangulated pseudo-manifold**: its tetrahedra, with their signs, are those of a triangulated
pseudo-manifold without boundary, in which two sides are the same face exactly when they are the
same triangle of the manifold. -/
theorem exists_orderedTriangulation :
    ∃ (P : QuantumTeichmuller.OrderedTriangulation) (e : P.Tet ≃ τ.toTriangulation.Simplex 3),
      P.IsClosed ∧ (∀ t, P.sign t = τ.sign (e t)) ∧
        ∀ s t i j, P.face s i = P.face t j ↔ (e s).face i = (e t).face j := by
  choose f hne hf hsign using exists_adjacent τ
  have hff : ∀ a, f (f a) = a := fun a => by
    have h : (f (f a)).1.face (f (f a)).2 = a.1.face a.2 :=
      ((hf (f a) _).2 (Or.inr rfl)).trans ((hf a _).2 (Or.inr rfl))
    exact ((hf a _).1 h).resolve_right (hne _)
  refine ⟨⟨_, τ.sign, f, hff, fun s _ => hsign s⟩, Equiv.refl _, hne, fun _ => rfl,
    fun s t i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact congrArg (Quot.lift (fun a => a.1.face a.2) fun a b hab =>
      ((hf a b).2 (Or.inr hab.symm)).symm) h
  · rcases (hf (t, j) (s, i)).1 h with h | h
    exacts [congrArg (Quot.mk _) h, (Quot.sound (r := fun a b => f a = b) h.symm).symm]

end SharedLemmasB
