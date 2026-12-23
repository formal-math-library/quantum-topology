/-
Closed collared gluings along whole boundaries.
-/
import Canon.BlobComplex.Assembles
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.ChainFactorization.Gluing.CollaredExistence

/-!
# Closed collared gluings

The whole boundary of a manifold is a part of it with nothing left over, and two manifolds whose
boundaries are identified have a collared gluing along them, which is closed: a manifold cut as
`X₁ ∪ (Y × J) ∪ X₂` with `Y` the boundary of both outer pieces.

## Main results

* `QuantisationTheory.BlobCollar.exists_part_isEmpty_rest`: the whole boundary is a part.
* `QuantisationTheory.BlobCollar.exists_closed_collaredGluing`: the closed collared gluing exists.
* `QuantisationTheory.BlobCollar.boundarySet_eq_empty`: without rests a collared gluing is closed.
-/

open Set BlobComplex

namespace QuantisationTheory.BlobCollar

variable {k : ℕ}

/-- A homeomorphic copy of the whole boundary is a part of the boundary, the rest being empty. -/
theorem exists_part_isEmpty_rest {M : Manifold (k + 1)} {Y : Manifold k} (e : Y ≃ₜ M.boundary) :
    ∃ p : BoundaryPart M Y, (∀ y, p.incl y = e y) ∧ IsEmpty p.rest := by
  have hY : Y.rim = ∅ := by
    cases k with
    | zero => rfl
    | succ k =>
      have h := Manifold.rim_boundary M
      exact eq_empty_iff_forall_notMem.2 fun y hy =>
        h.subset ((Manifold.image_boundarySet e).subset ⟨y, hy, rfl⟩)
  exact ⟨{
    incl := ⟨e, e.continuous⟩
    incl_injective := e.injective
    rest := Manifold.none k
    restIncl := ⟨isEmptyElim, continuous_of_discreteTopology⟩
    restIncl_injective := isEmptyElim
    mem_range_or := fun x => Or.inl (e.surjective x)
    incl_mem_range_restIncl_iff := fun y =>
      ⟨fun ⟨a, _⟩ => isEmptyElim a, fun hy => (hY.subset hy).elim⟩
    restIncl_mem_range_incl_iff := isEmptyElim }, fun _ => rfl, inferInstanceAs (IsEmpty (Manifold.none k))⟩

/-- Without rests on the two sides a collared gluing has no boundary: the side is empty too. -/
theorem boundarySet_eq_empty {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} [IsEmpty p.rest] [IsEmpty p'.rest] (X : CollaredGluing p p') :
    X.total.boundarySet = ∅ := by
  rw [X.boundarySet_eq]
  refine eq_empty_iff_forall_notMem.2 fun x => ?_
  rintro ((⟨a, -⟩ | ⟨a, -⟩) | ⟨q, hq, -⟩)
  exacts [isEmptyElim a, isEmptyElim a,
    isEmptyElim ((p.incl_mem_range_restIncl_iff q.1).2 hq).choose]

/-- Two manifolds with one boundary `Y`, a collar over `Y` between them, make a closed manifold,
in every dimension. -/
theorem exists_closed_collaredGluing {M M' : Manifold (k + 1)} {Y : Manifold k}
    (e : Y ≃ₜ M.boundary) (e' : Y ≃ₜ M'.boundary) :
    ∃ (p : BoundaryPart M Y) (p' : BoundaryPart M' Y) (X : CollaredGluing p p'),
      (∀ y, p.incl y = e y) ∧ (∀ y, p'.incl y = e' y) ∧ X.total.boundarySet = ∅ := by
  obtain ⟨p, hp, hr⟩ := exists_part_isEmpty_rest e
  obtain ⟨p', hp', hr'⟩ := exists_part_isEmpty_rest e'
  obtain ⟨X⟩ := p.nonempty_collaredGluing p'
  exact ⟨p, p', X, hp, hp', boundarySet_eq_empty X⟩

/-- Every manifold has a collared double, and it is closed. -/
theorem exists_closed_double (M : Manifold (k + 1)) :
    ∃ (p : BoundaryPart M M.boundary) (X : CollaredGluing p p), X.total.boundarySet = ∅ := by
  obtain ⟨p, -, hr⟩ := exists_part_isEmpty_rest (Homeomorph.refl M.boundary)
  obtain ⟨X⟩ := p.nonempty_collaredGluing p
  exact ⟨p, X, boundarySet_eq_empty X⟩

end QuantisationTheory.BlobCollar
