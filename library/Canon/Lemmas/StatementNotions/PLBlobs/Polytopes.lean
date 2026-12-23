import Canon.Lemmas.StatementNotions.PLBlobs.Coarsening
import Canon.Lemmas.StatementNotions.PLPolytope.Cells

/-!
# Polytopes are parts

## Main results

* `PLTopology.IsDecomposition.isPart`: the parts of a decomposition are parts.
* `PLBlob.Polytope.isPart_incl`: a polytope of the same dimension in a polytope is a part of it.
-/

open Set PLBlob PLTopology

/-- The parts of a decomposition are parts. -/
theorem PLTopology.IsDecomposition.isPart {k : ℕ} {ι : Type*} [Finite ι] {X : ι → Manifold k}
    {W : Manifold k} {p : ∀ a, X a → W} (hp : IsDecomposition p) (a : ι) : IsPart (p a) := by
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (hi.isPL a) (hi.injective a)
    ⟨(isCompact_range (hi.isPL a).continuous).isClosed, hi.isOpen_range a⟩
  exact ⟨Z, s, .first hj (funext (hs a))⟩

namespace PLBlob

variable {k n : ℕ}

/-- A homeomorphism is a part. -/
theorem isPart_homeo {D X : Manifold k} (e : D.Homeo X) : IsPart e :=
  (isDecomposition_homeo Unit e).isPart ()

namespace Polytope

theorem isPart_of_superset {P Q : Polytope n k} (hPQ : P.carrier ⊆ Q.carrier)
    (h : Q.carrier ⊆ P.carrier) : IsPart (incl hPQ) := by
  obtain ⟨e, he⟩ := exists_homeo_of_bijective (X := P.toManifold) (Y := Q.toManifold)
    (isPL_inclusion hPQ) ⟨inclusion_injective hPQ, fun x => ⟨⟨x.1, h x.2⟩, rfl⟩⟩
  exact (show ⇑e = incl hPQ from he) ▸ isPart_homeo e

/-- A polytope of the same dimension in a polytope is a **part** of it. -/
theorem isPart_incl {P Q : Polytope n (k + 1)} (hPQ : P.carrier ⊆ Q.carrier) :
    IsPart (incl hPQ) := by
  classical
  obtain ⟨S, hS⟩ := P.isPolytope.isPolyhedron
  have hP : ∀ l ∈ S, ∀ x ∈ P.carrier, 0 ≤ l x := fun l hl x hx => hS.subset hx l hl
  replace hS : ∀ x ∈ Q.carrier, (∀ l ∈ S, 0 ≤ l x) → x ∈ P.carrier := fun x _ hx => hS.superset hx
  induction S using Finset.induction_on generalizing Q with
  | empty => exact isPart_of_superset hPQ fun x hx => hS x hx (by simp)
  | insert l S _ ih =>
    rw [Finset.forall_mem_insert] at hP
    simp only [Finset.forall_mem_insert] at hS
    by_cases! h : ∀ x ∈ Q.carrier, l x ≤ 0
    · refine ih hPQ hP.2 fun x hx hxS => hS x hx ⟨?_, hxS⟩
      exact (eq_zero_of_finrank_eq hPQ (P.finrank_eq.trans Q.finrank_eq.symm) P.nonempty
        (fun y hy => (h y (hPQ hy)).antisymm (hP.1 y hy)) hx).ge
    · have hPl : P.carrier ⊆ (Q.part l h).carrier := fun x hx => ⟨hPQ hx, hP.1 x hx⟩
      refine IsPart.comp (W := (Q.part l h).toManifold) (q := incl inter_subset_left) ?_
        (ih hPl hP.2 fun x hx hxS => hS x hx.1 ⟨hx.2, hxS⟩)
      by_cases! h' : ∀ x ∈ Q.carrier, 0 ≤ l x
      · exact isPart_of_superset _ fun x hx => ⟨hx, h' x hx⟩
      · have h' : ∃ x ∈ Q.carrier, 0 < (-l) x := by simpa using h'
        exact (Q.isDecomposition_part h h' (Bool.rec inter_subset_left inter_subset_left)).isPart
          true

end Polytope

end PLBlob
