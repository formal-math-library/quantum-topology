import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Degree
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Union
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.Weight
import Canon.Other.Proofs.Lemmas.FiniteType.Vogel.Insertion

/-!
# Disjoint union of trivalent graphs

The disjoint union of two trivalent graphs, as a bilinear map on trivalent graphs modulo AS and IHX.
-/

noncomputable section

namespace Canon.FiniteType.TrivalentSpace

open JacobiDiagram LeggedGraph

variable {R : Type} [CommRing R]

/-- A trivalent graph as a legged graph without legs. -/
def ofTrivalent : TrivalentSpace R →ₗ[R] LeggedSpace R Empty :=
  weaken isStablePredicate_true fun D _ =>
    ⟨fun i => (D.colour i).elim, fun x => x.elim⟩

/-- The class among all trivalent graphs of a legged graph without legs. -/
def ofLegged : LeggedSpace R Empty →ₗ[R] TrivalentSpace R :=
  weaken isStablePredicate_bijective fun _ _ => trivial

/-- A trivalent graph is its graph without legs. -/
theorem ofLegged_ofTrivalent (x : TrivalentSpace R) : ofLegged (ofTrivalent x) = x :=
  LinearMap.congr_fun (f := ofLegged ∘ₗ ofTrivalent) (g := LinearMap.id)
    (JacobiModule.linearMap_ext fun D hD => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ofLegged, ofTrivalent]
      exact (congrArg _ (weaken_mk _ _ D hD)).trans (weaken_mk _ _ D _)) x

/-- A graph without legs is its trivalent graph. -/
theorem ofTrivalent_ofLegged (x : LeggedSpace R Empty) : ofTrivalent (ofLegged x) = x :=
  LinearMap.congr_fun (f := ofTrivalent ∘ₗ ofLegged) (g := LinearMap.id)
    (JacobiModule.linearMap_ext fun D hD => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ofLegged, ofTrivalent]
      exact (congrArg _ (weaken_mk _ _ D hD)).trans (weaken_mk _ _ D _)) x

/-- The disjoint union of trivalent graphs, extended bilinearly.


-/
def disjointUnion : TrivalentSpace R →ₗ[R] TrivalentSpace R →ₗ[R] TrivalentSpace R :=
  (((unionCls R).compl₁₂ ofTrivalent ofTrivalent).compr₂
    (mapLegsCls R (Equiv.sumEmpty Empty Empty))).compr₂ ofLegged

/-- Disjoint union, on graphs without legs. -/
theorem ofTrivalent_disjointUnion (x y : TrivalentSpace R) :
    ofTrivalent (disjointUnion x y) =
      mapLegsCls R (Equiv.sumEmpty Empty Empty) (unionCls R (ofTrivalent x) (ofTrivalent y)) :=
  ofTrivalent_ofLegged _

end Canon.FiniteType.TrivalentSpace
