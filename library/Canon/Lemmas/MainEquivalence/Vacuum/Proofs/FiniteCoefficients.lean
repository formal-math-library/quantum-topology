import Canon.Lemmas.MainEquivalence.TStructure.NaturalTruncations
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.ChartCoefficient

/-!
# Coefficients of complexes on which a noetherian algebra acts

A noetherian algebra acts on a complex of modules over the operators on a chart with weighted
coordinates. If the Koszul complexes of its homology modules have finitely generated cohomology,
then so has its coefficient at the locus where the coordinates of weight at most zero vanish.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.coefficientHomology`: the homology of coefficients.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.finite_valueModule_coefficientHomology`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.MainEquivalence

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R A : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing A] [Algebra k A]
  [Algebra.Smooth k A] {n : ℕ} {c : CoordinateSystem k R (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k) {g : R →ₐ[k] A} (hg : Function.Surjective g)
  (hker : RingHom.ker g.toRingHom = Ideal.span (W.coord '' {i | W.weight i ≤ 0}))

/-- The homology of coefficients as groups. -/
def coefficientHomology (g : R →ₐ[k] A) (ψ : A) (j : ℤ) :
    DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ AddCommGrpCat.{u} :=
  restrictedCoefficient g ψ ⋙ DerivedCategory.homologyFunctor _ j ⋙ forget₂ _ AddCommGrpCat

instance (ψ : A) : (restrictedCoefficient g ψ).IsTriangulated := by
  have : (exponentialTwist (k := k) ψ).IsTriangulated := by
    delta exponentialTwist
    infer_instance
  infer_instance

instance (ψ : A) (j : ℤ) : (coefficientHomology g ψ j).PreservesZeroMorphisms :=
  inferInstanceAs ((restrictedCoefficient g ψ ⋙ DerivedCategory.homologyFunctor _ j) ⋙
    forget₂ _ AddCommGrpCat.{u}).PreservesZeroMorphisms

instance (ψ : A) (j : ℤ) : (coefficientHomology g ψ j).IsHomological :=
  ⟨fun S hS => ((DerivedCategory.homologyFunctor _ j).map_distinguished_exact _
    ((restrictedCoefficient g ψ).map_distinguished S hS)).map (forget₂ _ AddCommGrpCat.{u})⟩

instance (ψ : A) (j : ℤ) : (coefficientHomology g ψ j).Additive := inferInstance

omit [Algebra.Smooth k A] in
/-- The homology of coefficients of translates. -/
theorem nonempty_shift_coefficientHomology_iso {C : Type*} [Category* C] [HasShift C ℤ]
    (G : C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k R))) [G.CommShift ℤ]
    (g : R →ₐ[k] A) (ψ : A) (i j : ℤ) : Nonempty (G ⋙ coefficientHomology g ψ (i + j) ≅
      shiftFunctor C i ⋙ G ⋙ coefficientHomology g ψ j) :=
  let T := G ⋙ restrictedCoefficient g ψ
  let U := forget₂ (ModuleCat.{u} (differentialOperators k k)) AddCommGrpCat.{u}
  ⟨Functor.isoWhiskerLeft T (Functor.isoWhiskerRight
      ((DerivedCategory.homologyFunctor _ 0).shiftIso i j (i + j) rfl).symm U) ≪≫
    Functor.isoWhiskerRight (T.commShiftIso i).symm (DerivedCategory.homologyFunctor _ j ⋙ U)⟩

include hg hker in
/-- **Coefficients are finitely generated** if the Koszul complexes of the homology modules are. -/
theorem finite_valueModule_coefficientHomology {B : Type*} [CommRing B] [IsNoetherianRing B]
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} (α : B →+* End K)
    (h : ∀ (l : ℕ) (s : Fin l ≃ Fin n) (q m : ℤ), Module.Finite B (valueModule
      (DerivedCategory.homologyFunctor _ q ⋙
        koszulHomology k (fun i j => W.commute_operator (s i) (s j)) m) α)) (j : ℤ) :
    Module.Finite B (valueModule
      (coefficientHomology g (-∑ j, W.value j • g (W.coord j)) j) α) := by
  let N : ℤ := (Finset.univ.filter fun j => 0 < W.weight j).card
  let ψ := -∑ j, W.value j • g (W.coord j)
  let T := restrictedCoefficient g ψ
  let U := forget₂ (ModuleCat.{u} (differentialOperators k k)) AddCommGrpCat.{u}
  have hz (X : DerivedCategory (ModuleCat.{u} (differentialOperators k R)))
      (hX : ∀ q, -N ≤ q → q ≤ -N + n →
        IsZero ((DerivedCategory.homologyFunctor _ q).obj (X⟦j⟧))) :
      IsZero ((coefficientHomology g ψ j).obj X) := by
    obtain ⟨e⟩ := DerivedCategory.nonempty_homology_obj_shift_iso T X (add_zero j)
    exact U.map_isZero
      ((isZero_homology_restrictedCoefficient W hg hker (neg_add_cancel N) hX).of_iso e.symm)
  refine finite_valueModule α DerivedCategory.TStructure.t _ (a := j - N - 1) (b := j - N + n + 1)
    (fun X hX => hz X fun q hq _ => ?_) (fun X hX => hz X fun q _ hq => ?_) fun q => ?_
  · have := DerivedCategory.TStructure.t.isLE_shift X (j - N - 1) j (-N - 1) (by omega)
    exact DerivedCategory.isZero_of_isLE _ (-N - 1) q (by omega)
  · have := DerivedCategory.TStructure.t.isGE_shift X (j - N + n + 1) j (-N + n + 1) (by omega)
    exact DerivedCategory.isZero_of_isGE _ (-N + n + 1) q (by omega)
  · obtain ⟨e⟩ := DerivedCategory.nonempty_truncGELE_iso_comp
      (ModuleCat.{u} (differentialOperators k R)) q
    obtain ⟨l, s, ⟨e'⟩⟩ := exists_singleFunctor_comp_iso W hg hker (i := j - q - N) (j := j - q)
      (by omega)
    let D := ModuleCat.{u} (differentialOperators k R)
    let e₁ : DerivedCategory.singleFunctor D q ⋙ coefficientHomology g ψ j ≅
        DerivedCategory.singleFunctor D 0 ⋙ T ⋙ DerivedCategory.homologyFunctor _ (j - q) ⋙ U :=
      Functor.isoWhiskerRight ((DerivedCategory.singleFunctors D).shiftIso (-q) q 0 (by omega)).symm
        (coefficientHomology g ψ j) ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.singleFunctor D 0)
        (Functor.isoWhiskerRight (T.commShiftIso (-q)) (DerivedCategory.homologyFunctor _ j ⋙ U) ≪≫
        Functor.isoWhiskerLeft T (Functor.isoWhiskerRight
          ((DerivedCategory.homologyFunctor _ 0).shiftIso (-q) j (j - q) (by omega)) U))
    exact finite_valueModule_of_iso (Functor.isoWhiskerLeft (DerivedCategory.homologyFunctor D q)
      (e'.symm ≪≫ e₁.symm) ≪≫ Functor.isoWhiskerRight e.symm (coefficientHomology g ψ j))
      (Iso.refl K) (fun a => by simp) (h l s q (j - q - N))

end SatakeTheory.CoarseFunctor.Joint
