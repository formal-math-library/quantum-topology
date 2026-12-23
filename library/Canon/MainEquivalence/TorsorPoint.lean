import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.MainEquivalence.SmoothElements

/-!
# Points whose maps are a torsor under a finite group

A group in the centre of a prestack in groupoids moves the maps out of a point. A pseudo-torsor
point represents a smooth scheme over every other point, and any two maps out of it differ by
elements of the group, on the parts of a decomposition of the target. It is a torsor point if such
maps exist smooth locally. A pseudo-torsor point need not reach every other point: it is a torsor
over the part of the prestack that it reaches, which may be empty.

## Main definitions

* `ComplementaryLemmas.IsPseudoTorsorPoint`: the group permutes the maps simply transitively.
* `SatakeTheory.MainEquivalence.IsTorsorPoint`: moreover maps exist smooth locally.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {Γ : Type*} [Group Γ]

/-- The maps out of `a` are a *pseudo-torsor* under a group in the centre: the group permutes the
maps to each point simply transitively, up to a decomposition of the target into clopen parts. There
may be no such maps. -/
structure ComplementaryLemmas.IsPseudoTorsorPoint (ρ : Γ →* X.baseCenter) (a : X.obj) : Prop where
  hasSmoothElements : HasSmoothElements (coyoneda.obj (op a))
  eq_one {x : X.obj} (hx : Nontrivial (X.p.obj x)) (g : a ⟶ x) {z : Γ} :
    g ≫ (ρ z).1.app x = g → z = 1
  exists_idempotents {x : X.obj} (g g' : a ⟶ x) :
    ∃ (n : ℕ) (e : Fin n → X.p.obj x) (z : Fin n → Γ), CompleteOrthogonalIdempotents e ∧
      ∀ i {y : X.obj} (φ : x ⟶ y), (X.p.map φ).hom (e i) = 1 →
        g' ≫ φ = g ≫ φ ≫ (ρ (z i)).1.app y

/-- The maps out of `a` are a *torsor* under a group in the centre: a pseudo-torsor that has
elements smooth locally, over every point. -/
structure SatakeTheory.MainEquivalence.IsTorsorPoint (ρ : Γ →* X.baseCenter) (a : X.obj) : Prop
    extends ComplementaryLemmas.IsPseudoTorsorPoint ρ a where
  isLocallyReached (x : X.obj) : X.IsLocallyReached RingHom.Smooth (fun _ : Unit => a) x
