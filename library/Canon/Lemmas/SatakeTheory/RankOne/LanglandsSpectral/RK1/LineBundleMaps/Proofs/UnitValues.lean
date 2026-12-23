import Canon.Lemmas.DerivedGeometry.InvertibleSheaf
import Canon.Lemmas.InfinityCat.FamilyTensor.GlobalSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.Seesaw

/-!
# Sheaves trivial on affine prestacks are line bundles

A sheaf whose pullback to every affine prestack has the class of the structure sheaf has values
isomorphic to those of the structure sheaf, so it is connective and dualisable, and hence
invertible, its inverse being trivial on affine prestacks as well.

See more: Lurie, *Higher algebra*, Section 7.2.4.

## Main results

* `LanglandsSpectral.LineBundleMaps.isLineBundle_of_forall_pullbackClass_spec_eq_one`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {Y : Prestack k} {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

omit [CharZero k] in
/-- Isomorphisms of modules are independent of the name of the algebra. -/
theorem nonempty_iso_of_algebra_eq {v v' : (DGAlgebra k) _⦋0⦌} (h : v' = v)
    {p q : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    {p' q' : (underlying (modProj v') : SSet.{u + 1}) _⦋0⦌}
    (hp : (DerivedGeometry.Mod v).ι.app _ p.1 = (DerivedGeometry.Mod v').ι.app _ p'.1)
    (hq : (DerivedGeometry.Mod v).ι.app _ q.1 = (DerivedGeometry.Mod v').ι.app _ q'.1)
    (i : Nonempty (hoObj p' ≅ hoObj q')) : Nonempty (hoObj p ≅ hoObj q) := by
  subst h
  obtain rfl : p = p' := Subtype.ext (Subtype.ext hp)
  obtain rfl : q = q' := Subtype.ext (Subtype.ext hq)
  exact i

/-- The value at a dg point of a sheaf trivial on affine prestacks is that of the structure
sheaf. -/
theorem nonempty_iso_evaluation_structureSheaf [Quasicategory (DGAlgebra k)]
    (hx : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f (sheafClass x) = 1)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Y y)
        (evaluation_proj Y y)).app _ x) ≅
      hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Y y)
        (evaluation_proj Y y)).app _ (structureSheaf Y))) := by
  obtain ⟨A, f, y', rfl⟩ := exists_dgPoint_spec y
  have hc : sheafClass ((underlyingPullback f).app (op ⦋0⦌) x) =
      sheafClass ((underlyingPullback f).app (op ⦋0⦌) (structureSheaf Y)) := by
    rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, hx A f, sheafClass_structureSheaf,
      map_one]
  obtain ⟨i⟩ := sheafClass_eq_iff.1 hc
  let G := InfinityCat.underlyingMap (Prestack.evaluation (Spec A) y') (evaluation_proj (Spec A) y')
  have hi : Nonempty (hoObj (G.app (op ⦋0⦌) ((underlyingPullback f).app (op ⦋0⦌) x)) ≅
      hoObj (G.app (op ⦋0⦌) ((underlyingPullback f).app (op ⦋0⦌) (structureSheaf Y)))) :=
    ZeroOnPoint.map_iso G ⟨i⟩
  have hval : ∀ z : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      (DerivedGeometry.Mod _).ι.app _ ((InfinityCat.underlyingMap (Prestack.evaluation Y
          ((dgPointsMap f).app _ y')) (evaluation_proj Y _)).app _ z).1 =
        (DerivedGeometry.Mod _).ι.app _ (G.app _ ((underlyingPullback f).app _ z)).1 := fun z => by
    have e := (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback_evaluation_ι f y') (op ⦋0⦌)) z.1).symm
    simp only [NatTrans.comp_app_apply] at e
    have e₂ : ((underlyingPullback f).app (op ⦋0⦌) z).1 =
        (Prestack.pullback f).app (op ⦋0⦌) z.1 := rfl
    refine (congrArg ((DerivedGeometry.Mod _).ι.app _) (underlyingMap_app_val _ _ z)).trans
      (Eq.trans e (congrArg ((DerivedGeometry.Mod _).ι.app _)
        ((underlyingMap_app_val _ _ _).trans (congrArg _ e₂)).symm))
  exact nonempty_iso_of_algebra_eq (v' := (dgPoints.algebra (Spec A)).app _ y')
    (v := (dgPoints.algebra Y).app _ ((dgPointsMap f).app _ y'))
    (p' := G.app _ ((underlyingPullback f).app _ x))
    (q' := G.app _ ((underlyingPullback f).app _ (structureSheaf Y)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra f) (op ⦋0⦌)) y').symm
    (hval x) (hval _) hi

/-- A sheaf trivial on affine prestacks is connective. -/
theorem isConnectiveSheaf_of_forall_spec
    (hx : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f (sheafClass x) = 1) :
    IsConnectiveSheaf Y x := by
  intro y
  obtain ⟨A, f, y', rfl⟩ := exists_dgPoint_spec y
  have h := hx A f
  rw [pullbackClass_sheafClass, ← sheafClass_structureSheaf] at h
  obtain ⟨i⟩ := sheafClass_eq_iff.1 h
  have hval := mem_connectiveSheaves_of_iso (F' := structureSheaf (Spec A)) i
    (isLineBundle_structureSheaf (Spec A)).1 y'
  have e₁ : (Prestack.evaluation (Spec A) y' ≫ (DerivedGeometry.Mod _).ι).app _
        ((underlyingPullback f).app (op ⦋0⦌) x).1 =
      (Prestack.evaluation Y ((dgPointsMap f).app _ y') ≫ (DerivedGeometry.Mod _).ι).app _ x.1 :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback_evaluation_ι f y') _) _)
  exact (congrArg (fun t => ∀ a, ∀ i : ℤ, i < 0 →
    ((tupleOf t).obj a).toDGModule.HomologyVanishes i) e₁).mp hval

/-- A sheaf trivial on affine prestacks is dualisable, its values being so. -/
theorem isDualisable_of_forall_spec
    (hx : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f (sheafClass x) = 1) :
    IsDualisable (qcohProj Y) x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  have h₁ : IsDualisable C.proj (structureSheaf Y) := by
    obtain ⟨j⟩ := nonempty_objColour_iso_unit (C := C)
      ((isUnitVertex_structureSheaf Y).isUnitObject C.isSymmetricMonoidal)
    refine (isDualisable_iff_exactPairing (C := C)).2 ⟨𝟙_ _, ⟨?_⟩⟩
    have : ExactPairing (𝟙_ (Colours (isOperatorCategory_homotopyIndex C)))
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := exactPairingUnit
    exact exactPairingCongrLeft (Y := 𝟙_ _) j
  refine familyOver.isDualisable_of_forall_value hq
    (D := fun y => ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩)
    (t := fun y => (DerivedGeometry.Mod ((dgPoints.algebra Y).app _ y)).ι)
    (fun y => isPullback_mod _) x fun y w hw => ?_
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩
  have hF := isSymMonFunctor_evaluation hq Y y
  have h₀ : Prestack.evaluation Y y ≫ (DerivedGeometry.Mod _).ι = coCartesianSectionsEval
      (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y := Subcomplex.lift_ι _ _
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) x.1
  simp only [NatTrans.comp_app_apply] at e
  have hwx : w = (InfinityCat.underlyingMap (Prestack.evaluation Y y) hF.1).app (op ⦋0⦌) x := by
    refine Subtype.ext ?_
    refine Eq.trans ?_ (underlyingMap_app_val _ _ x).symm
    exact Subtype.ext (hw.trans e.symm)
  rw [hwx]
  obtain ⟨i⟩ := nonempty_iso_evaluation_structureSheaf hx y
  exact isDualisable_of_iso (C := D) i (isDualisable_map (C := C) (D := D) hF h₁)

/-- **A sheaf trivial on every affine prestack is a line bundle.** -/
theorem isLineBundle_of_forall_pullbackClass_spec_eq_one
    (hx : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f (sheafClass x) = 1) :
    IsLineBundle Y x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  obtain ⟨x', ⟨e⟩⟩ := exists_tensorInverse_of_forall hq hv (isDualisable_of_forall_spec hx)
    (nonempty_iso_evaluation_structureSheaf hx)
  have hone : sheafClass x * sheafClass x' = 1 :=
    (Skeleton.toSkeleton_tensorObj _ _).symm.trans
      ((Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩).trans
      (sheafClass_structureSheaf Y))
  refine isLineBundle_iff_sheafClass.2 ⟨isConnectiveSheaf_of_forall_spec hx, x',
    isConnectiveSheaf_of_forall_spec fun A f => ?_, hone⟩
  have h := congrArg (pullbackClass f) hone
  rwa [map_mul, hx A f, one_mul, map_one] at h

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
