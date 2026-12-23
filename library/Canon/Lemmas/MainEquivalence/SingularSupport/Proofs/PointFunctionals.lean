import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ClosedPointImages
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ShiftDerivedPoint
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointClasses
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointFunctions

/-!
# The functional of the residue field at a point

Let a dg point of a prestack go to a point over the ground field, with evaluation of functions at
it.  The residue field, as a sheaf on the slice under the dg point, has a universal functional: the
maps to its tensor product with a sheaf are the maps to the sheaf, on inverse images at the point.

## Main results

* `SatakeTheory.MainEquivalence.isPointwiseEquivalence_toPoint_slice`: the slice under the point.
* `SatakeTheory.MainEquivalence.exists_pointFunctional`: the functional.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Functions that vanish on sheaves vanish on colours. -/
theorem map_smul_id_eq_zero {O Z : Prestack k} {π : Z ⟶ O} {v : (dgPoints O : SSet.{u + 1}) _⦋0⦌}
    (hv : IsStronglyInitial v) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra O).app _ v = algebraVertex R)
    {E : StableHomotopy (isStableCategory_moduleCategory R) ⥤ ColoursQCoh hm O}
    (e : toColours hm O ≅ stableValue hR ⋙ E) {r : zeroHomology R.1}
    (h : ∀ ρ : unitObject O ⟶ unitObject O,
      (stableValue hR).map ρ = scalarEnd r _ → (hoPull π).map ρ = 0) :
    (pullbackColourMap hm π).map (E.map (r • 𝟙 (freeModule R))) = 0 := by
  let V := stableValue hR
  have : V.IsEquivalence := StableHomotopy.isEquivalence_map (isEquivalence_pointValue hm.1 hR hv)
  suffices H : ∀ X, V.obj (unitObject O) = X →
      (pullbackColourMap hm π).map (E.map (r • 𝟙 X)) = 0 from
    H _ (congrArg hoObj (pointValue_structureSheaf hR))
  rintro _ rfl
  obtain ⟨ρ, hρ⟩ := V.map_surjective (r • 𝟙 (V.obj (unitObject O)))
  have h₁ : E.map (V.map ρ) = e.inv.app _ ≫ (toColours hm O).map ρ ≫ e.hom.app _ := by
    rw [e.hom.naturality ρ, Iso.inv_hom_id_app_assoc]
    rfl
  have h₂ := (toColoursPull hm π).hom.naturality ρ
  rw [Functor.comp_map, h ρ (hρ.trans (smul_id_eq_scalarEnd _ _)), Functor.map_zero,
    zero_comp] at h₂
  have h₃ : (pullbackColourMap hm π).map ((toColours hm O).map ρ) = 0 :=
    (cancel_epi ((toColoursPull hm π).hom.app _)).1 (h₂.symm.trans comp_zero.symm)
  rw [← hρ, h₁, Functor.map_comp, Functor.map_comp, h₃, zero_comp, comp_zero]

/-- The kernel of a point over the ground field is maximal. -/
theorem isMaximal_ker_of_bijective {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing K]
    [Algebra k K] (hK : Function.Bijective (algebraMap k K)) (θ : A →ₐ[k] K) :
    (RingHom.ker θ).IsMaximal := by
  let i : K ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k K) hK).symm
  have h := RingHom.ker_isMaximal_of_surjective (i.toAlgHom.comp θ) fun c =>
    ⟨algebraMap k A c, AlgHom.commutes _ c⟩
  have h' : RingHom.ker (i.toAlgHom.comp θ) = RingHom.ker θ := by
    ext a
    simp [RingHom.mem_ker]
  exact h' ▸ h

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The slice under a point over the ground field is a point. -/
theorem isPointwiseEquivalence_toPoint_slice {K : CommAlgCat.{u} k}
    (hK : Function.Bijective (algebraMap k K)) {O : Prestack k} {z : O.points _⦋0⦌}
    (hz : O.proj.app _ z = constantVertex K) :
    IsPointwiseEquivalence (toPoint (pointSlice O z)) := by
  have := pointSlice.quasicategory_base O
  refine isPointwiseEquivalence_of_isStronglyInitial _ (HomInitial.isStronglyInitial_identity z) ?_
  have h := congrArg (O.proj.app _) (pointSlice.toBase_identityPoint O z)
  exact h.trans hz ▸ isStronglyInitial_constantVertex hK

variable {Y : Prestack k} {σ : Y.points _⦋0⦌} {K : CommAlgCat.{u} k}
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {ε : SSet.Edge y.1.1 σ}
  {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →ₐ[k] K}

/-- **The functional of the residue field of a point.** -/
theorem exists_pointFunctional (hK : Function.Bijective (algebraMap k K))
    (hσ : Y.proj.app _ σ = constantVertex K) (hh : dgPoints.IsEvaluationAlong (edgeClass ε) θ)
    (hy : (dgPoints.algebra (pointSlice Y y.1.1)).app _ (pointSlice.identityDGPoint Y y) =
      algebraVertex (algebraOf ((dgPoints.algebra Y).app _ y)))
    {E : StableHomotopy (isStableCategory_moduleCategory
      (algebraOf ((dgPoints.algebra Y).app _ y))) ⥤ ColoursQCoh hm (pointSlice Y y.1.1)}
    [E.CommShift ℤ] [E.IsEquivalence] (e : E.obj (freeModule _) ≅ 𝟙_ _)
    (e₁ : toColours hm _ ≅ stableValue hy ⋙ E) :
    ∃ w : pointSlice Y σ ⟶ pointSlice (pointSlice Y y.1.1) (altSlice.edgeVertex _ ε),
      w ≫ pointSlice.toBase _ _ ≫ pointSlice.toBase Y _ = pointSlice.toBase Y σ ∧
        (Hom.points w).app _ (pointSlice.identityPoint Y σ) = pointSlice.identityPoint _ _ ∧
          ∃ κ : (pullbackColourMap hm (pointSlice.toBase _ _) ⋙ pullbackColourMap hm w).obj
              (E.obj ((heart _).obj (.of _ (_ ⧸ RingHom.ker θ)))) ⟶ 𝟙_ _,
            (∀ M W, Function.Bijective (functionalOf
              (pullbackColourMap hm _ ⋙ pullbackColourMap hm w) κ (M := M) (W := W))) ∧
            ∀ f : (pullbackColourMap hm _ ⋙ pullbackColourMap hm w).obj _ ⟶ 𝟙_ _,
              ∃ s, f = κ ≫ s := by
  obtain ⟨w, hw, hw', -⟩ := exists_sliceMap_edgeVertex ε
  refine ⟨w, hw, hw', ?_⟩
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y y.1.1)
  have hwe : IsPointwiseEquivalence w :=
    isPointwiseEquivalence_of_isStronglyInitial w (HomInitial.isStronglyInitial_identity σ)
      (hw' ▸ HomInitial.isStronglyInitial_identity _)
  let O := pointSlice Y y.1.1
  let p := pointSlice.toBase O (altSlice.edgeVertex _ ε)
  have hv : IsStronglyInitial (pointSlice.identityDGPoint Y y) :=
    pointSlice.isStronglyInitial_identityDGPoint Y y (isEquivalence_toAnimated k)
  have hZ : IsPointwiseEquivalence (toPoint (pointSlice O (altSlice.edgeVertex _ ε))) :=
    isPointwiseEquivalence_toPoint_slice hK
      ((congrArg (Y.proj.app _) (SSet.yonedaEquiv_const σ)).trans hσ)
  have hpl := pointSlice.leftFibrations_points O (altSlice.edgeVertex _ ε)
  obtain ⟨S, adj, hS⟩ := exists_affineProjection hm p hpl (isAffineMorphism_pointSlice_toBase O _
    ⟨_, HomInitial.isStronglyInitial_identity y.1.1⟩)
  have : (pullbackColourMap hm w).IsEquivalence := Tori.isEquivalence_colourPullback hwe
  have hθ : (RingHom.ker θ).IsMaximal := isMaximal_ker_of_bijective hK θ
  have hS' (W) : IsIso (adj.projectionMap W (𝟙_ _)) := hS W _
  obtain ⟨b⟩ := nonempty_residue_iso hZ adj e hθ fun r hr => by
    refine (pullbackColourMap hm w).map_injective ?_
    have h : (pullbackColourMap hm p ⋙ pullbackColourMap hm w).map
        (E.map (r • 𝟙 (freeModule _))) = 0 := by
      rw [pullbackColourMap_comp hm (rfl : w ≫ p = _)]
      exact map_smul_id_eq_zero hv hy e₁ fun ρ hρ => hoPull_map_eq_zero hh
        ((congrArg ((Hom.points p).app _) hw').trans (pointSlice.toBase_identityPoint _ _)) hy hr hρ
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact (congrArg (_ ≫ · ≫ _) h).trans (((congrArg (_ ≫ ·) zero_comp).trans comp_zero).trans
      (Functor.map_zero _ _ _).symm)
  let z := (shiftFunctorZero (ColoursQCoh hm (pointSlice O (altSlice.edgeVertex _ ε))) ℤ).symm.app
    (𝟙_ _)
  exact exists_bijective_functionalOf adj (exists_map_eq_of_point hZ adj e z z)
    (pullbackColourMap hm w) b

end SatakeTheory.MainEquivalence
