/-
Morphisms that add a crossing commute with changes of circles over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CrossingMaps

/-!
# Morphisms with the signs of last crossings

A map of the generators of two diagrams may carry the complex of a path over a marked surface to
that of a path over another one, with the signs of the last crossings.  If it does so for the pairs
of a corner and the triangles fit, then the morphisms commute with the changes of the circles.

## Main definitions

* `RefinedNotions.SignedNaturality.IsLastHom`: the morphisms.

## Main results

* `RefinedNotions.SignedNaturality.IsCrossingHom.exists_isLastHom`: adding a crossing of the torus.
* `RefinedNotions.SignedNaturality.IsLastHom.comp_upper`,
  `RefinedNotions.SignedNaturality.IsLastHom.comp_lower`: changes of the circles.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The morphism `g` of the groups of two paths over marked surfaces is given by the map `ι` of
their generators, with the signs of the last crossings. -/
def IsLastHom {D D' : PointedDiagram} (u : C(D.Surface, Circle)) (u' : C(D'.Surface, Circle))
    (m : Fin D.k) (m' : Fin D'.k) {S : Set D.Generator} {S' : Set D'.Generator} (ι : S → S')
    {Z : MarkedSurface D.Surface} {X : MarkedSurface D'.Surface} (P : SurfacePath D Z)
    (P' : SurfacePath D' X)
    (g : (surfaceComplex D u m S P).group ⟶ (surfaceComplex D' u' m' S' P').group) : Prop :=
  ∃ k : (surfaceComplex D u m S P).IsCarriedBy (surfaceComplex D' u' m' S' P') ι
    fun x => markedSign D' X (ι x).1, g = ClassComplex.hom _ k.isMap

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Adding a crossing** of the torus is such a morphism. -/
theorem IsCrossingHom.exists_isLastHom {E : PointedDiagram} {N : NeckPlace E}
    {c : BoundaryCoordinates E.Surface 1} {l : ℝ} {hc : IsShrunkCoordinate c N.coord l}
    {m : Fin E.k} {u : C(E.Surface, Circle)} {u' : C((N.model hc).Surface, Circle)} {p : AngleTorus}
    {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hx : Crosses a b} {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
    {S' : TupleSystem (N.model hc)} {a' b' : CircleFamily (N.model hc)}
    {ha' : IsDiagramFamily (N.model hc) a'} {hb' : IsDiagramFamily (N.model hc) b'}
    {hx' : Crosses a' b'} {X : MarkedSurface (N.model hc).Surface}
    {q : CirclePath (E := N.model hc) S' ha' hb' hx' X} {g} (h : IsCrossingHom m u u' p r q g) :
    ∃ ι : {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b} →
        {x : (withCircles ha' hb' hx').Generator | x.1 ∈ S' a' b'},
      (∀ x, (ι x).1.1 = gluePoint (oldMap c) (x.1.1, newMap c p)) ∧
        IsLastHom (D := withCircles ha hb hx) (D' := withCircles ha' hb' hx') u u' m m ι r.2.1 q.2.1
          g := by
  obtain ⟨-, -, ι, -, hι, k, rfl⟩ := h
  exact ⟨ι, hι, k, rfl⟩

variable {n n' : ℕ} {M : MultiDiagram n} {M' : MultiDiagram n'} {i j l : Fin n} {i' j' l' : Fin n'}
  {u : C(M.Surface, Circle)} {u' : C(M'.Surface, Circle)} {T : Set (Fin n)} {T' : Set (Fin n')}
  {m : Fin M.k} {m' : Fin M'.k} {Z : MarkedSurface M.Surface} {X : MarkedSurface M'.Surface}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {hij' : i' ≠ j'} {hjl' : j' ≠ l'} {hil' : i' ≠ l'}
  {Δ : MultiAnalyticData M} {Δ' : MultiAnalyticData M'} {P Q R : MarkedPath (M := M) Z}
  {P' Q' R' : MarkedPath (M := M') X}

/-- **Changes of the upper circles** commute with these morphisms. -/
theorem IsLastHom.comp_upper {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
    {S₁' : Set (M'.Generator i' j')} {S₃' : Set (M'.Generator i' l')} {κ₁ : S₁ → S₁'}
    {κ₃ : S₃ → S₃'}
    (h : SignRule.HasUpperSquare (D := markedMulti M Z) (D' := markedMulti M' X) (sideRule u T Z)
      (sideRule u' T' X) m m' hjl hjl'
      (fun x => (markedPoint M' X i' j').image S₁' (κ₁ (((markedPoint M Z i j).image S₁).symm x)))
      (fun x => (markedPoint M' X i' l').image S₃' (κ₃ (((markedPoint M Z i l).image S₃).symm x)))
      (fun x => markedSign (M'.pair i' j' hij') X (κ₁ (((markedPoint M Z i j).image S₁).symm x)).1)
      (fun x => markedSign (M'.pair i' l' hil') X (κ₃ (((markedPoint M Z i l).image S₃).symm x)).1)
      (markedMultiData Z Δ) (markedMultiData X Δ') P R P' R')
    (huniq : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M Z) (sideRule u T Z) m P
      (markedPoint M Z i j '' S₁)).group ⟶ (SignRule.pathComplex (D := markedMulti M Z)
        (sideRule u T Z) m R (markedPoint M Z i l '' S₃)).group,
      SignRule.IsUpperHom (D := markedMulti M Z) (sideRule u T Z) (markedMultiData Z Δ) m hjl P R
        φ → SignRule.IsUpperHom (D := markedMulti M Z) (sideRule u T Z) (markedMultiData Z Δ) m hjl
          P R φ' → φ = φ')
    (huniq' : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M' X) (sideRule u' T' X) m' P'
      (markedPoint M' X i' j' '' S₁')).group ⟶ (SignRule.pathComplex (D := markedMulti M' X)
        (sideRule u' T' X) m' R' (markedPoint M' X i' l' '' S₃')).group,
      SignRule.IsUpperHom (D := markedMulti M' X) (sideRule u' T' X) (markedMultiData X Δ') m'
        hjl' P' R' φ → SignRule.IsUpperHom (D := markedMulti M' X) (sideRule u' T' X)
          (markedMultiData X Δ') m' hjl' P' R' φ' → φ = φ')
    {t : (surfaceComplex (M.pair i j hij) u m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) u m S₃ R).group}
    (ht : IsSurfaceUpperHom u T m hij hjl hil S₁ S₃ Δ P R t)
    {t' : (surfaceComplex (M'.pair i' j' hij') u' m' S₁' P').group ⟶
      (surfaceComplex (M'.pair i' l' hil') u' m' S₃' R').group}
    (ht' : IsSurfaceUpperHom u' T' m' hij' hjl' hil' S₁' S₃' Δ' P' R' t')
    {g : (surfaceComplex (M.pair i j hij) u m S₁ P).group ⟶
      (surfaceComplex (M'.pair i' j' hij') u' m' S₁' P').group}
    {g' : (surfaceComplex (M.pair i l hil) u m S₃ R).group ⟶
      (surfaceComplex (M'.pair i' l' hil') u' m' S₃' R').group}
    (hg : IsLastHom (D := M.pair i j hij) (D' := M'.pair i' j' hij') u u' m m' κ₁ P P' g)
    (hg' : IsLastHom (D := M.pair i l hil) (D' := M'.pair i' l' hil') u u' m m' κ₃ R R' g') :
    CommSq t g g' t' := by
  obtain ⟨k₁, rfl⟩ := hg
  obtain ⟨k₃, rfl⟩ := hg'
  exact ⟨ht.comp_hom_eq h huniq huniq' ht' (fun x => by rw [Equiv.symm_apply_apply])
    (fun x => by rw [Equiv.symm_apply_apply]) (fun x => by rw [Equiv.symm_apply_apply])
    (fun x => by rw [Equiv.symm_apply_apply]) k₁ k₃⟩

/-- **Changes of the lower circles** commute with these morphisms. -/
theorem IsLastHom.comp_lower {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}
    {S₂' : Set (M'.Generator j' l')} {S₃' : Set (M'.Generator i' l')} {κ₂ : S₂ → S₂'}
    {κ₃ : S₃ → S₃'}
    (h : SignRule.HasLowerSquare (D := markedMulti M Z) (D' := markedMulti M' X) (sideRule u T Z)
      (sideRule u' T' X) m m' hij hij'
      (fun x => (markedPoint M' X j' l').image S₂' (κ₂ (((markedPoint M Z j l).image S₂).symm x)))
      (fun x => (markedPoint M' X i' l').image S₃' (κ₃ (((markedPoint M Z i l).image S₃).symm x)))
      (fun x => markedSign (M'.pair j' l' hjl') X (κ₂ (((markedPoint M Z j l).image S₂).symm x)).1)
      (fun x => markedSign (M'.pair i' l' hil') X (κ₃ (((markedPoint M Z i l).image S₃).symm x)).1)
      (markedMultiData Z Δ) (markedMultiData X Δ') Q R Q' R')
    (huniq : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M Z) (sideRule u T Z) m Q
      (markedPoint M Z j l '' S₂)).group ⟶ (SignRule.pathComplex (D := markedMulti M Z)
        (sideRule u T Z) m R (markedPoint M Z i l '' S₃)).group,
      SignRule.IsLowerHom (D := markedMulti M Z) (sideRule u T Z) (markedMultiData Z Δ) m hij Q R
        φ → SignRule.IsLowerHom (D := markedMulti M Z) (sideRule u T Z) (markedMultiData Z Δ) m hij
          Q R φ' → φ = φ')
    (huniq' : ∀ φ φ' : (SignRule.pathComplex (D := markedMulti M' X) (sideRule u' T' X) m' Q'
      (markedPoint M' X j' l' '' S₂')).group ⟶ (SignRule.pathComplex (D := markedMulti M' X)
        (sideRule u' T' X) m' R' (markedPoint M' X i' l' '' S₃')).group,
      SignRule.IsLowerHom (D := markedMulti M' X) (sideRule u' T' X) (markedMultiData X Δ') m'
        hij' Q' R' φ → SignRule.IsLowerHom (D := markedMulti M' X) (sideRule u' T' X)
          (markedMultiData X Δ') m' hij' Q' R' φ' → φ = φ')
    {t : (surfaceComplex (M.pair j l hjl) u m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) u m S₃ R).group}
    (ht : IsSurfaceLowerHom u T m hij hjl hil S₂ S₃ Δ Q R t)
    {t' : (surfaceComplex (M'.pair j' l' hjl') u' m' S₂' Q').group ⟶
      (surfaceComplex (M'.pair i' l' hil') u' m' S₃' R').group}
    (ht' : IsSurfaceLowerHom u' T' m' hij' hjl' hil' S₂' S₃' Δ' Q' R' t')
    {g : (surfaceComplex (M.pair j l hjl) u m S₂ Q).group ⟶
      (surfaceComplex (M'.pair j' l' hjl') u' m' S₂' Q').group}
    {g' : (surfaceComplex (M.pair i l hil) u m S₃ R).group ⟶
      (surfaceComplex (M'.pair i' l' hil') u' m' S₃' R').group}
    (hg : IsLastHom (D := M.pair j l hjl) (D' := M'.pair j' l' hjl') u u' m m' κ₂ Q Q' g)
    (hg' : IsLastHom (D := M.pair i l hil) (D' := M'.pair i' l' hil') u u' m m' κ₃ R R' g') :
    CommSq t g g' t' := by
  obtain ⟨k₂, rfl⟩ := hg
  obtain ⟨k₃, rfl⟩ := hg'
  exact ⟨ht.comp_hom_eq h huniq huniq' ht' (fun x => by rw [Equiv.symm_apply_apply])
    (fun x => by rw [Equiv.symm_apply_apply]) (fun x => by rw [Equiv.symm_apply_apply])
    (fun x => by rw [Equiv.symm_apply_apply]) k₂ k₃⟩

end RefinedNotions.SignedNaturality
