import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedPaths

/-!
# Attached boxes and components

When the boundaries of all boxes lie where they are attached, finitely many boxes are attached
exactly when others in the same components are.

## Main results

* `CobordismSingularities.areAttached_iff_of_π₀`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {S S' : Diagram N} {J : Type}
  {r : S ⟶ S'}

/-- **Only the components count.**  When the boundaries of all boxes lie in `S`, finitely many boxes
are attached exactly when others in the same components are. -/
theorem areAttached_iff_of_π₀ [Finite J] (hC : IsTarget C) [Mono r] {c : Fin N → SimplexCategory}
    {t : LowerSet (Face 1 c)}
    (hS : ∀ {d l} (p : (S'.obj (Index.mk 1 c)).obj l) (f : Index.mk 1 c ⟶ d), face f ∈ t →
      ∃ y, (r.app d).app l y = (S'.map f).app l p)
    {x y : J → (S'.obj (Index.mk 1 c)) _⦋0⦌} (h : ∀ j, SSet.π₀.mk (x j) = SSet.π₀.mk (y j)) :
    AreAttached C r (part t).ι (fun j => elementMap (x j)) ↔
      AreAttached C r (part t).ι fun j => elementMap (y j) := by
  classical
  let K := S'.obj (Index.mk 1 c)
  let P (x : J → K _⦋0⦌) := AreAttached C r (part t).ι fun j => elementMap (x j)
  have key : ∀ x j a b, Relation.EqvGen SSet.π₀Rel a b →
      (P (Function.update x j a) ↔ P (Function.update x j b)) := fun x j a b h => by
    induction h with
    | rel a b h =>
      obtain ⟨e⟩ := h
      have hx : ∀ i z, K.δ i e.edge = z →
          (fun k => K.δ i (Function.update (fun k => K.σ 0 (x k)) j e.edge k)) =
            Function.update x j z := fun i z hz => by
        rw [← hz]
        funext k
        rw [Function.apply_update fun _ => K.δ i]
        refine congrArg (fun f => Function.update f j _ k) (funext fun k => ?_)
        fin_cases i
        exacts [(SSet.Edge.id (x k)).tgt_eq, (SSet.Edge.id (x k)).src_eq]
      rw [← hx 1 a e.src_eq, ← hx 0 b e.tgt_eq]
      exact areAttached_iff_of_edge hC (fun _ => hS _) (SimplexCategory.δ 1) (SimplexCategory.δ 0)
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  have := Fintype.ofFinite J
  have h' : ∀ s : Finset J, P (s.piecewise y x) ↔ P x := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert j s hj ih =>
      rw [Finset.piecewise_insert, ← ih, key _ j _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 (h j).symm),
        ← Finset.piecewise_eq_of_notMem s y x hj, Function.update_eq_self]
  exact (h' Finset.univ).symm.trans (by rw [Finset.piecewise_univ])

end CobordismSingularities

end
