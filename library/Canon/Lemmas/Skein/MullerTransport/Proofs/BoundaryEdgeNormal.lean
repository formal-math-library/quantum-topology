/-
Boundary edges are normal in the skein algebra of links.
-/
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Assembly

/-!
# Boundary edges are normal in the skein algebra

The class of a boundary edge of a triangulation commutes, up to a power of the parameter, with the
class of every link: in the quantum torus of the triangulation the generator of a boundary edge
commutes with monomials up to a power that depends only on their numbers of ends at the marked
points. So its left multiples are its right multiples.

## Main results

* `Canon.IdealTriangulation.exists_mk_mul_eq_mul_mk`.
-/

noncomputable section

open Matrix

namespace Canon.IdealTriangulation

open MarkedSurface BasedQuantumTorus

variable {S : MarkedSurface} (T : IdealTriangulation S) {k : Type*} [CommRing k] {v : kˣ}

/-- **Boundary edges are normal in the skein algebra**: the left multiples of the class of a link on
a boundary edge are its right multiples. -/
theorem exists_mk_mul_eq_mul_mk {φ : MullerAlgebra S k v →ₐ[k]
      BasedQuantumTorus v T.gluing.orientationMatrix}
    (hb : S.BoundaryMarked) (hφ : Function.Injective φ)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i)
    {i : Fin T.numEdges} (hi : T.gluing.IsBoundaryEdge i) {L : Link S} (hL : T.IsEdgeLink i L)
    (a : MullerAlgebra S k v) :
    ∃ a', MullerAlgebra.mk k v L * a = a' * MullerAlgebra.mk k v L := by
  classical
  obtain ⟨δ₀, hδ₀⟩ := MullerAlgebra.exists_endGrading S v
  let δ : MullerAlgebra S k v →ₐ[k] AddMonoidAlgebra (MullerAlgebra S k v) (S.carrier →₀ ℤ) :=
    (AddMonoidAlgebra.mapDomainAlgHom k _
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))).comp δ₀
  have hδ : ∀ L, δ (MullerAlgebra.mk k v L) =
      AddMonoidAlgebra.single L.toCurveDiagram.intDegree (MullerAlgebra.mk k v L) := fun L => by
    simp [δ, hδ₀, CurveDiagram.intDegree]
  choose N hN using fun i => T.exists_isEdgeLink hb i
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (mullerRelation S k v) a
  induction w using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap k _ r, by rw [AlgHom.commutes, Algebra.commutes]⟩
  | grade1 L' =>
    have hD : ∀ a, T.edgeDegree a = 0 → (T.gluing.orientationMatrix *ᵥ a) i =
        (a ᵥ* T.gluing.orientationMatrix) i := fun a ha => by
      have h : T.gluing.orientationMatrixᵀ = -T.gluing.orientationMatrix :=
        Matrix.ext fun x y => T.gluing.orientationMatrix_skew y x
      rw [← mulVec_transpose, h, neg_mulVec, Pi.neg_apply,
        T.orientationMatrix_mulVec_eq_zero hb hi ha, neg_zero]
    obtain ⟨n, hn⟩ := exists_gen_mul_eq_smul_mul_gen (u := v) T.edgeDegree i hD
      L'.toCurveDiagram.intDegree
    refine ⟨((v ^ n : kˣ) : k) • MullerAlgebra.mk k v L', hφ ?_⟩
    have h := hn _ (mem_span_monomial_of_grading T.edgeDegree hφ
      (fun j => hval j _ (hN j)) (fun j => by rw [hδ, (hN j).intDegree_eq]) (hδ L'))
    simp only [map_mul, map_smul, hval i L hL, smul_mul_assoc]
    exact h
  | mul x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' * y', by rw [map_mul, ← mul_assoc, hx', mul_assoc, hy', mul_assoc]⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, mul_add, hx', hy', add_mul]⟩

end Canon.IdealTriangulation
