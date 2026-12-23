import Canon.Lemmas.MainEquivalence.DirectImage.FixedSections
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.AffineGenerator
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FunctionMaps
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.PointFunctions
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ClosedApproximation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ClosedActions

/-!
# Cones of pullbacks of functions on affine schemes

Let `W` be an affine scheme over a smooth affine scheme `T` and `h` an endomorphism of `W` over `T`.
If finitely many functions on `W` are fixed by `h`, and these and the differences `h^* z - z` span
the functions, then the cone of `h^* - 1` on the direct image of the structure sheaf has a dual.

## Main definitions and results

* `SatakeTheory.MainEquivalence.affineFunctions`: functions as endomorphisms of the unit.
* `SatakeTheory.MainEquivalence.exists_exactPairing_of_fixedFunctions_hom`
-/

universe u

open CategoryTheory SSet MonoidalCategory DerivedGeometry InfinityCat DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  CategoryTheory.Triangulated.CompactThick Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T W : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap hasCoproductsColours

variable {x : DiscretePoint T.proj} (hx : IsStronglyInitial x.pt) {q : DiscretePoint W.proj}
  (hq : IsStronglyInitial q.pt)

variable (hm) in
/-- **Functions on an affine scheme** as endomorphisms of the unit. -/
def affineFunctions : x.R ≃+* End (𝟙_ (ColoursQCoh hm T)) :=
  (RingEquiv.ofBijective _ (bijective_pointFunctions hx)).symm.trans (colourFunction hm T)

theorem affineFunctions_pointFunctions (a : End (unitObject T)) :
    affineFunctions hm hx (pointFunctions x a) = colourFunction hm T a :=
  congrArg (colourFunction hm T)
    ((RingEquiv.ofBijective _ (bijective_pointFunctions hx)).symm_apply_apply a)

theorem mapUnit_affineFunctions (g : W ⟶ T) (e : Edge x.pt ((Hom.points g).app _ q.pt)) (r : x.R) :
    mapUnit (pullbackColourMap hm g) (affineFunctions hm hx r) =
      affineFunctions hm hq ((DiscretePoint.hom (x := x)
        (y := q.map (Hom.points g) (Hom.points_proj g)) e).hom r) := by
  obtain ⟨a, rfl⟩ := (bijective_pointFunctions hx).2 r
  rw [← pointFunctions_pullFunction g e, affineFunctions_pointFunctions,
    affineFunctions_pointFunctions, colourFunction_pullFunction]
  rfl

include hx hq in
/-- **The direct image of the fixed functions** on an affine scheme over a smooth one is perfect if
they are finite. -/
theorem exists_exactPairing_of_fixedFunctions_hom [Algebra.Smooth k x.R] {g : W ⟶ T} {h : W ⟶ W}
    (w : h ≫ g = g) (e : Edge x.pt ((Hom.points g).app _ q.pt))
    (a : Edge q.pt ((Hom.points h).app _ q.pt)) {θ : q.R →ₐ[k] q.R}
    {φ : x.R →ₐ[k] AlgHom.equalizer θ (AlgHom.id k q.R)}
    (ha : DiscretePoint.hom (x := q) (y := q.map (Hom.points h) (Hom.points_proj h)) a =
      CommAlgCat.ofHom θ)
    (he : DiscretePoint.hom (x := x) (y := q.map (Hom.points g) (Hom.points_proj g)) e =
      CommAlgCat.ofHom ((AlgHom.equalizer θ (AlgHom.id k q.R)).val.comp φ))
    (hφ : φ.Finite) (hθ : ∀ y : q.R, ∃ z z', θ z = z ∧ y = z + (θ z' - z'))
    {Γ : ColoursQCoh hm W ⥤ ColoursQCoh hm T} (adj : pullbackColourMap hm g ⊣ Γ)
    {N : ColoursQCoh hm T} {p : Γ.obj (𝟙_ _) ⟶ N} {d : N ⟶ (Γ.obj (𝟙_ _))⟦(1 : ℤ)⟧}
    (hN : Triangle.mk (directImageMap adj adj h w - 𝟙 _) p d ∈ distTriang _) :
    ∃ P, Nonempty (ExactPairing N P) := by
  let _ : Algebra x.R q.R := ((AlgHom.equalizer θ (AlgHom.id k q.R)).val.comp φ).toAlgebra
  let θ' : q.R →ₐ[x.R] q.R := { θ with commutes' r := (φ r).2 }
  have := Algebra.FiniteType.isNoetherianRing k x.R
  have hfin : Module.Finite x.R (AlgHom.equalizer θ' (AlgHom.id x.R q.R)) := by
    let _ : Algebra x.R (AlgHom.equalizer θ (AlgHom.id k q.R)) := φ.toAlgebra
    have : Module.Finite x.R (AlgHom.equalizer θ (AlgHom.id k q.R)) := hφ
    exact Module.Finite.equiv (M := AlgHom.equalizer θ (AlgHom.id k q.R))
      { toFun z := z, invFun z := z, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_dgPoints_of_point
    (isEquivalence_toAnimated k) ⟨x.pt, hx⟩
  have hT : IsPerfectArtinStack T := isPerfectArtinStack_of_isStronglyInitial hy
  have hP : factorsFiniteSums.{u} (ColoursQCoh hm T) N := by
    refine adj.prop_of_fixedSections (pullbackColourMapOfEq hm w).hom
      (factorsFiniteSums.{u} (ColoursQCoh hm T)) (θ := θ') (ρ := affineFunctions hm hx)
      (σ := (affineFunctions hm hq).symm) ?_ ?_ hθ ?_ ?_ ?_ ?_ ?_ hN
    · exact fun r => (affineFunctions hm hq).symm_apply_eq.2
        ((mapUnit_affineFunctions hx hq g e r).trans
          (congrArg (fun f : x.R ⟶ q.R => affineFunctions hm hq (f.hom r)) he))
    · intro b
      obtain ⟨y, rfl⟩ := (affineFunctions hm hq).surjective b
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_eq]
      exact (mapUnit_affineFunctions hq hq h a y).trans
        (congrArg (fun f : q.R ⟶ q.R => affineFunctions hm hq (f.hom y)) ha)
    · exact fun m hm f => (subsingleton_hom_shift_of_neg
        (subsingleton_unit_shift_hom_unit hx x.over (neg_ne_zero.2 hm))).elim _ _
    · exact fun m hm f => (subsingleton_hom_shift_of_neg
        (subsingleton_unit_shift_hom_pushforward hq q.over adj (neg_ne_zero.2 hm))).elim _ _
    · exact fun X => isZero_of_forall_unit_hom hx
    · exact factorsFiniteSums_of_exactPairing hT (𝟙_ _) (𝟙_ _)
    · exact fun M _ => Algebra.exists_hasProjectiveDimensionLT k M
  exact exists_exactPairing_of_factorsFiniteSums hT hP

end SatakeTheory.MainEquivalence

end
