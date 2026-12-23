import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndCoherent.Proofs.QCohColimits
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.InvertibleSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem

/-!
# Endomorphisms of line bundles that are non-zero at the closed points

On a prestack covered by affine opens of finite type over an algebraically closed field, an
endomorphism of the structure sheaf is a function on each open, and one without zeros at the
rational points is a unit.  An endomorphism of a line bundle is the action of a function, so it is
invertible as soon as its value at every rational point is non-zero.

## Main results

* `DerivedGeometry.Prestack.isIso_of_isIso_evaluation_cover`: isomorphisms are seen on a cover.
* `DerivedGeometry.PerfectStacks.isIso_unitEnd_of_forall_point_ne_zero`: functions without zeros.
* `DerivedGeometry.PerfectStacks.isIso_of_forall_point_ne_zero`: endomorphisms of line bundles.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne

/-- A function on an algebra of finite type over an algebraically closed field that does not
vanish at any rational point is a unit. -/
theorem isUnit_of_forall_algHom_ne_zero {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {a : A} (h : ∀ φ : A →ₐ[k] k, φ a ≠ 0) : IsUnit a := by
  by_contra ha
  obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 ha)
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) := inferInstance
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine h (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)) ?_
  simp [Ideal.Quotient.eq_zero_iff_mem.2 ham]

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

namespace Prestack

open _root_.DerivedGeometry.Prestack

/-- **A map of sheaves is invertible when its values on an affine cover are.** -/
theorem isIso_of_isIso_evaluation_cover {Z : Prestack k} {κ : Type w}
    {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hy : ∀ i, IsAffineOpenPoint Z (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    {s t : hoFunctor.obj (QCoh Z : SSet.{u + 1})} (f : s ⟶ t)
    (h : ∀ i, IsIso ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.map f)) :
    IsIso f := by
  have hS := isStableCategory_qcoh Z
  have := hS.quasicategory
  obtain ⟨_, _, _, _, _, φ, -, hd⟩ := exists_isTriangulated_hoFunctor _ hS
  have hM : ∀ i, IsStableCategory
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}) := fun i =>
    isStableCategory_underlying_modProj
  choose _ _ _ _ _ ψ hψ hdM using fun i => exists_isTriangulated_hoFunctor _ (hM i)
  obtain ⟨K, p, q, hK⟩ := Pretriangulated.distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hK).1
    (isZero_of_isZero_evaluation (isEquivalence_toAnimated k) hy hcov K fun i => ?_)
  have := (hM i).quasicategory
  obtain ⟨_, hex⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (preservesSmallColimits_underlyingEvaluation Z (y i)) (hM i).exists_zero φ (ψ i)
    hS.exists_zero (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance)
    hd (hdM i)
  exact (Triangle.isZero₃_iff_isIso₁ _
    ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.map_distinguished _ hK)).2 (h i)

end Prestack

namespace PerfectStacks

open _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

/-- A functor taking a right action of an endomorphism of the unit on an object isomorphic to the
unit, monoidally, takes it to a conjugate of that endomorphism. -/
lemma map_rightAct_eq_conj {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (a : 𝟙_ C ⟶ 𝟙_ C) {M : C}
    (j : 𝟙_ D ≅ F.obj M) :
    F.map (rightAct a M) = (j.inv ≫ Functor.LaxMonoidal.ε F) ≫ F.map a ≫
      Functor.OplaxMonoidal.η F ≫ j.hom := by
  have h : F.map (rightAct a M) =
      rightAct (Functor.LaxMonoidal.ε F ≫ F.map a ≫ Functor.OplaxMonoidal.η F) (F.obj M) := by
    rw [rightAct, rightAct, F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
  rw [h]
  have h' := comp_rightAct (Functor.LaxMonoidal.ε F ≫ F.map a ≫ Functor.OplaxMonoidal.η F) j.hom
  rw [rightAct_unit] at h'
  rw [← cancel_epi j.hom, h']
  simp

variable {X : Prestack k} (hY : IsSymmetricMonoidal (qcohProj X))

/-- A dg point with values in `k`. -/
def IsRationalPoint (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) : Prop :=
  z ∈ classicalPoints X ∧ Function.Bijective (algebraMap k (schemeRing z))

variable [IsAlgClosed k] {κ : Type w} {y : κ → (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ i, IsAffineOpenPoint X (y i).1.1)
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))
  (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))

include hy hcov hft

/-- **A function without zeros at the rational points of an affine cover of finite type is
invertible.** -/
theorem isIso_unitEnd_of_forall_point_ne_zero (a : 𝟙_ (HomotopyQCoh X hY) ⟶ 𝟙_ _)
    (ha : ∀ (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hS : (dgPoints.algebra X).app _ z = algebraVertex S), IsRationalPoint z →
      letI := hoPreadditive (isStableCategory_moduleCategory S)
      (pointFunctor hY hS).map a ≠ 0) : IsIso a := by
  have := quasicategory_dgAlgebra k
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  suffices IsIso (LC.inv.map a) from isIso_of_fully_faithful LC.inv a
  refine isIso_of_isIso_evaluation_cover hy hcov _ fun i => ?_
  let R := algebraOf ((dgPoints.algebra X).app _ (y i))
  have hR : (dgPoints.algebra X).app _ (y i) = algebraVertex R := CoherentNerve.eq_ofNerve_zero _
  suffices h : IsIso ((pointFunctor hY hR).map a) by
    obtain ⟨K, hK, ⟨e⟩, -⟩ := exists_pointFunctor_iso hY hR
    have h₁ : IsIso ((evaluationColours hY (y i)).map a) := by
      have : IsIso (K.map ((evaluationColours hY (y i)).map a)) :=
        (NatIso.isIso_map_iff e a).2 h
      exact isIso_of_fully_faithful K _
    let LD := underlyingToColours
      (moduleTensorCategoryAt ((dgPoints.algebra X).app _ (y i)))
    have : LD.IsEquivalence := isEquivalence_underlyingToColours _
    have h₂ : IsIso (LD.map
        ((hoFunctor.map (underlyingEvaluation X (y i))).toFunctor.map (LC.inv.map a))) :=
      (NatIso.isIso_map_iff (evaluationColoursIso hY (y i)) a).2 h₁
    exact isIso_of_fully_faithful LD _
  obtain ⟨K, hK, ⟨eK⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hR
  let w : (pointFunctor hY hR).obj (𝟙_ _) ≅ hoObj (unitObject R) :=
    (eK.app _).symm ≪≫ K.mapIso (Functor.Monoidal.εIso (evaluationColours hY (y i))).symm ≪≫ k₁
  have hst := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨t, ht⟩ := (bijective_scalarEnd_unitObject (R := R)).2
    (w.inv ≫ (pointFunctor hY hR).map a ≫ w.hom)
  replace ht : (pointFunctor hY hR).map a = w.hom ≫ scalarEnd t _ ≫ w.inv := by
    simp [show scalarEnd t _ = _ from ht]
  suffices IsUnit t by
    have := isIso_scalarEnd this (hoObj (unitObject R))
    rw [ht]
    infer_instance
  replace ht : (pointFunctor hY hR).map a = scalarEnd t _ :=
    ht.trans (scalarEnd_eq_conj t w).symm
  have := hft i
  refine isUnit_of_forall_algHom_ne_zero (k := k) (A := schemeRing (y i)) fun φ hφ => ?_
  obtain ⟨z, E, f, e, hE, hcl, he⟩ := exists_classical_edge (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints X) X.2) (y i) k φ.toRingHom
  let S := algebraOf ((dgPoints.algebra X).app _ z)
  have hS : (dgPoints.algebra X).app _ z = algebraVertex S := CoherentNerve.eq_ofNerve_zero _
  let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
    hoPreadditive (isStableCategory_moduleCategory S)
  refine ha z S hS ⟨hcl, ?_⟩ ?_
  · have hk : ∀ c, algebraMap k (schemeRing z) c = e.symm c := fun c => by
      refine (e.eq_symm_apply).2 ?_
      rw [← (CommDGAlgCat.zeroHomologyMap f).commutes c, he]
      exact φ.commutes c
    rw [show (algebraMap k (schemeRing z) : k → schemeRing z) = e.symm from funext hk]
    exact e.symm.bijective
  have := (isStableCategory_moduleCategory S).quasicategory
  have := hasFiniteBiproducts_hoFunctor (isStableCategory_moduleCategory S)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory S)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨η⟩ := nonempty_pointFunctor_edgeIso hY hR hS f E hE
  have h0 : CommDGAlgCat.zeroHomologyMap f t = 0 :=
    e.injective ((he t).trans (hφ.trans (map_zero e).symm))
  have h₁ : (pointFunctor hY hR ⋙ (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor).map a =
      0 := by
    rw [Functor.comp_map, ht, map_baseChange_scalarEnd, h0]
    exact congrArg (fun c : CatCenter _ => c.app _) (map_zero (scalarCenter S))
  rw [← NatIso.naturality_2 η a, h₁, zero_comp, comp_zero]

/-- **An endomorphism of a line bundle that is non-zero at the rational points is invertible.** -/
theorem isIso_of_forall_point_ne_zero {M N : HomotopyQCoh X hY} (eM : M ⊗ N ≅ 𝟙_ _)
    (hM : ∀ z, IsRationalPoint z → Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj M))
    (v : M ⟶ M)
    (hv : ∀ (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hS : (dgPoints.algebra X).app _ z = algebraVertex S), IsRationalPoint z →
      letI := hoPreadditive (isStableCategory_moduleCategory S)
      (pointFunctor hY hS).map v ≠ 0) : IsIso v := by
  have := quasicategory_dgAlgebra k
  obtain ⟨a, rfl⟩ := exists_rightAct_eq eM v
  have : IsIso a := isIso_unitEnd_of_forall_point_ne_zero hY hy hcov hft a fun z S hS hz h => by
    let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
      hoPreadditive (isStableCategory_moduleCategory S)
    obtain ⟨j⟩ := hM z hz
    obtain ⟨K, -, ⟨eK⟩, -⟩ := exists_pointFunctor_iso hY hS
    have h0 : K.map ((evaluationColours hY z).map a) = 0 := by
      have := (NatIso.naturality_1 eK a).trans h
      rwa [Functor.comp_map, Preadditive.IsIso.comp_left_eq_zero,
        Preadditive.IsIso.comp_right_eq_zero] at this
    refine hv z S hS hz ?_
    rw [← NatIso.naturality_1 eK (rightAct a M), Functor.comp_map,
      map_rightAct_eq_conj _ a j, Functor.map_comp, K.map_comp ((evaluationColours hY z).map a),
      h0, zero_comp, comp_zero, zero_comp, comp_zero]
  exact inferInstanceAs (IsIso ((ρ_ M).inv ≫ M ◁ a ≫ (ρ_ M).hom))

end PerfectStacks

end SatakeTheory.RankOne.DerivedGeometry

end
