/-
Adding a crossing for paths with equal complexes.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FixedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.MarkedSigns

/-!
# Adding a crossing for paths with equal complexes

The map `x ↦ x × {p}` from the signed complex of a path on a surface to that of a path on the
surface with a torus depends on the two complexes alone, although the paths may be over different
marked surfaces.

## Main results

* `RefinedNotions.SignedNaturality.IsCrossingHom.eqToHom_comp`: paths of the surface.
* `RefinedNotions.SignedNaturality.IsCrossingHom.comp_eqToHom`: paths of the surface with the torus.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace ClassComplex.IsCarriedBy

variable {B : Type} {c c' : Setoid B} {δ δ' : (B →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)} {r r'} {C : ClassComplex}
  (e : (⟨B, c, δ, r⟩ : ClassComplex) = ⟨B, c', δ', r'⟩)

/-- Equal complexes are carried to the same ones. -/
theorem exists_eqToHom_comp {ι : B → C.basis} {ε : B → ℤˣ}
    (h : (⟨B, c', δ', r'⟩ : ClassComplex).IsCarriedBy C ι ε) :
    ∃ h' : (⟨B, c, δ, r⟩ : ClassComplex).IsCarriedBy C ι ε,
      eqToHom (congrArg ClassComplex.group e) ≫ ClassComplex.hom _ h.isMap =
        ClassComplex.hom _ h'.isMap := by
  obtain ⟨-, h₁, h₂⟩ := ClassComplex.mk.inj e
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  exact ⟨h, Category.id_comp _⟩

/-- The same complexes are carried to equal ones. -/
theorem exists_comp_eqToHom {ι : C.basis → B} {ε ε' : C.basis → ℤˣ} (hε : ε = ε')
    (h : C.IsCarriedBy ⟨B, c, δ, r⟩ ι ε) :
    ∃ h' : C.IsCarriedBy ⟨B, c', δ', r'⟩ ι ε',
      ClassComplex.hom _ h.isMap ≫ eqToHom (congrArg ClassComplex.group e) =
        ClassComplex.hom _ h'.isMap := by
  obtain ⟨-, h₁, h₂⟩ := ClassComplex.mk.inj e
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  subst hε
  exact ⟨h, Category.comp_id _⟩

end ClassComplex.IsCarriedBy

namespace IsCrossingHom

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {N : NeckPlace E}
  {c : BoundaryCoordinates E.Surface 1} {l : ℝ} {hc : IsShrunkCoordinate c N.coord l} {m : Fin E.k}
  {u : C(E.Surface, Circle)} {u' : C((N.model hc).Surface, Circle)} {p : AngleTorus}
  {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : Crosses a b} {Z Z' : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
  {r' : CirclePath S ha hb hx Z'} {S' : TupleSystem (N.model hc)}
  {a' b' : CircleFamily (N.model hc)} {ha' : IsDiagramFamily (N.model hc) a'}
  {hb' : IsDiagramFamily (N.model hc) b'} {hx' : Crosses a' b'}
  {X X' : MarkedSurface (N.model hc).Surface}
  {q : CirclePath (E := N.model hc) S' ha' hb' hx' X}
  {q' : CirclePath (E := N.model hc) S' ha' hb' hx' X'}

/-- **Another path of the surface** with the same complex. -/
theorem eqToHom_comp (e : circleComplex u m r = circleComplex u m r') {g}
    (h : IsCrossingHom m u u' p r' q g) :
    IsCrossingHom m u u' p r q (eqToHom (congrArg ClassComplex.group e) ≫ g) := by
  obtain ⟨h₁, h₂, ι, hs, hι, k, rfl⟩ := h
  obtain ⟨k', e'⟩ := k.exists_eqToHom_comp e
  exact ⟨h₁, h₂, ι, hs, hι, k', e'⟩

/-- **Another path of the surface with the torus** with the same complex. -/
theorem comp_eqToHom (e : circleComplex (E := N.model hc) u' m q =
      circleComplex (E := N.model hc) u' m q') {g} (h : IsCrossingHom m u u' p r q g) :
    IsCrossingHom m u u' p r q' (g ≫ eqToHom (congrArg ClassComplex.group e)) := by
  obtain ⟨h₁, h₂, ι, hs, hι, k, rfl⟩ := h
  obtain ⟨k', e'⟩ := k.exists_comp_eqToHom e (funext fun x =>
    (markedSign_eq (withCircles ha' hb' hx') X (ι x).1).trans
      (markedSign_eq (withCircles ha' hb' hx') X' (ι x).1).symm)
  exact ⟨h₁, h₂, ι, hs, hι, k', e'⟩

end IsCrossingHom

end RefinedNotions.SignedNaturality
