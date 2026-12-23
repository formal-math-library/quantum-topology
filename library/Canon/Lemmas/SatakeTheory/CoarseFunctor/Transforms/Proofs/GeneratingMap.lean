import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PulledProducts
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements

/-!
# Products of crystals with free crystals

Let a prestack map to a smooth affine scheme.  The cohomology of a crystal on the prestack generates
that of its product with the inverse image of the crystal of the free module over the operators, by
a map that is linear for fields along the fibres.

## Main definitions and results

* `SatakeTheory.Transforms.freeCrystal`: the crystal of the free module.
* `SatakeTheory.Transforms.exists_generatingMap`: products with its inverse images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedCategory (singleFunctor)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along the identity. -/
theorem Crystals.nonempty_pull_id_iso (X : ClassicalPrestack k) :
    Nonempty (pull (BasedFunctor.id X.toBasedCategory) ≅ 𝟭 (Crystals X)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨e, -⟩ := exists_colourPullback_id (φ := 𝟙 X.deRham) (ψ := 𝟙 X.deRham)
    (Category.comp_id _)
  exact ⟨eqToIso ((congrArg colourPullback (deRhamMap_id X)).trans
    (pullbackColourMap_comp (isCoCartesianFamily_moduleFamilyProj k)
      (Category.comp_id (𝟙 X.deRham))).symm) ≪≫ e⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

variable (S) in
/-- The crystal of the free module of rank one over the operators. -/
def freeCrystal : Crystals (affinePoints S) :=
  (Crystals.ofStable (affinePoints S)).obj ((crystal k S).obj ((singleFunctor _ 0).obj
    (ModuleCat.of (differentialOperators k S) (differentialOperators k S))))

instance smooth_universalPoint : Algebra.Smooth k ((affinePoints S).p.obj (universalPoint S)) :=
  inferInstanceAs (Algebra.Smooth k S)

variable (S) in
/-- The universal chart of an affine scheme. -/
theorem nonempty_chartComplex_universalPoint :
    Nonempty (Crystals.toStable (affinePoints S) ⋙ chartComplex (universalPoint S) ≅
      affineComplex S) := by
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack (universalPoint S) (universalPoint S)
  obtain ⟨i⟩ := nonempty_affineComplex_pointPrestack (universalPoint S)
  obtain ⟨j⟩ := Crystals.nonempty_pull_id_iso (affinePoints S)
  obtain ⟨j'⟩ := Crystals.nonempty_pull_iso (F := pointPrestack (universalPoint S))
    (G := BasedFunctor.id (affinePoints S).toBasedCategory) m (𝟙 _)
    (hm.trans ((universalHom_universalPoint S).trans (Category.comp_id (𝟙 S)).symm))
  exact ⟨i ≪≫ Functor.isoWhiskerRight (j' ≪≫ j) (affineComplex S)⟩

variable (S) in
/-- Shifts of the free crystal on the universal chart. -/
theorem nonempty_chartComplex_freeCrystal (n : ℤ) :
    Nonempty ((Crystals.toStable (affinePoints S) ⋙ chartComplex (universalPoint S)).obj
      ((freeCrystal S)⟦n⟧) ≅ (singleFunctor _ (-n)).obj
        (ModuleCat.of (differentialOperators k S) (differentialOperators k S))) := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
    StableHomotopy (DerivedGeometry.Prestack.isStableCategory_qcoh (affinePoints S).deRham) :=
      crystal k S
  have : E.IsEquivalence := isEquivalence_crystal k S
  let P := ModuleCat.of (differentialOperators k S) (differentialOperators k S)
  obtain ⟨i⟩ := nonempty_chartComplex_universalPoint S
  obtain ⟨j⟩ := nonempty_crystal_shift_iso k S ((singleFunctor _ 0).obj P) n
  let O := Crystals.ofStable (affinePoints S)
  let s := ((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (add_neg_cancel n)).app P
  exact ⟨i.app _ ≪≫ E.inv.mapIso (O.inv.mapIso ((O.commShiftIso n).symm.app _) ≪≫
    O.asEquivalence.unitIso.symm.app _ ≪≫ j.symm ≪≫ E.mapIso s) ≪≫
      E.asEquivalence.unitIso.symm.app _⟩

variable {X : ClassicalPrestack k} (t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory)

/-- The map of algebras of a point that maps to a point of an affine scheme. -/
abbrev affineImage (w : X.obj) : S ⟶ X.p.obj w :=
  (universalHom (t.obj w)).1 ≫ eqToHom (t.w_obj w)

variable {w : X.obj} [Algebra.Smooth k (X.p.obj w)] (ht : (affineImage t w).hom.toRingHom.Smooth)
  {m : ℕ} (e : CoordinateSystem k (X.p.obj w) (Fin m))

include ht e in
/-- **Products with free crystals**: the cohomology of a crystal generates that of its product with
the inverse image of a free crystal, and the map is linear for fields along the fibres. -/
theorem exists_generatingMap (F : Crystals X) (n i : ℤ) :
    ∃ (j : ℤ) (ℓ : (pointCohomology w j).obj F →+
      (pointCohomology w i).obj ((Crystals.pull t).obj ((freeCrystal S)⟦n⟧) ⊗ F)),
      (∀ (f : F ⟶ F) x, ℓ ((pointCohomology w j).map f x) =
        (pointCohomology w i).map (_ ◁ f) (ℓ x)) ∧
      (∀ a x, ℓ (e.differentialFrame.coeff a • x) = e.differentialFrame.coeff a • ℓ x) ∧
      (∀ a : Fin m → X.p.obj w, (∀ s, ∑ l, a l * e.deriv l ((affineImage t w).hom s) = 0) →
        ∀ x, ℓ (∑ l, e.differentialFrame.coeff (a l) • e.differentialFrame.op l • x) =
          ∑ l, e.differentialFrame.coeff (a l) • e.differentialFrame.op l • ℓ x) ∧
      Submodule.span (differentialOperators k (X.p.obj w)) (Set.range ℓ) = ⊤ := by
  let P := ModuleCat.of (differentialOperators k S) (differentialOperators k S)
  refine (nonempty_chartComplex_freeCrystal S n).elim fun β => ?_
  refine (exists_objectProducts t (universalHom (t.obj w)) ht e (add_neg_cancel_right i n)
    (SmoothCrystals.projective_free k S) β).elim fun ℓ h =>
      ⟨i + n, (ℓ F).flip (1 : differentialOperators k S), fun f x => (h.1 f x _).symm,
        fun a x => (h.2 F).map_smul_left a x _, fun a ha x => (h.2 F).sum_smul e ha x _, ?_⟩
  have h1 := (h.2 F).span_eq_top ht (Y := {(1 : differentialOperators k S)})
    Ideal.span_singleton_one
  rwa [Set.biUnion_singleton] at h1

end SatakeTheory.Transforms

end
