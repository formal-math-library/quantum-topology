import Canon.Lemmas.MicrolocalSheaf.Transform.Basic
import Canon.Lemmas.MicrolocalSheaf.Transform.Kernel
import Canon.Lemmas.MicrolocalSheaf.Transform.UnitBall

/-!
# The composite of the two transforms of the unit profile

For a Euclidean space of dimension `n`, the forward transform of the unit profile followed by the
backward one is the shift by `-n`: after changing coordinates it is the integral of a kernel whose
stalks vanish off the diagonal, where it is the integral over the open unit ball.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf.Transform

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type u} [TopologicalSpace P] [T2Space P]

variable (R E P) in
/-- The kernel of the composite of the unit transforms: over `(d, x, p)` the integral over the
points of the open unit ball in the closed one about `-d`. -/
def unitKernelSource : DPlus R (total E P) ⥤ DPlus R (total E (E × P)) :=
  inverseImagePlus R (fibreProj E (total E P)) ⋙ cutClosedPlus R (lensRegion E P) ⋙
    cutOpenPlus R (openRegion (0 : C((E × P) × E × E, ℝ)))

variable (R E P) in
/-- The kernel functor of the composite of the unit transforms. -/
def unitKernel : DPlus R (total E P) ⥤ DPlus R (total E P) :=
  unitKernelSource R E P ⋙ directImagePlus R (fibreProj E (total E P))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space P] in
/-- A cut to the open region of a profile bounded by one has bounded fibre support. -/
theorem hasFibreSupport_cutOpenRegion {ψ : C(P × E × E, ℝ)} (hψ : ∀ v, ψ v ≤ 1)
    (G : DPlus R (total E P)) :
    HasFibreSupport (Y := base E P) (Metric.closedBall (0 : E) 2)
      ((cutOpenPlus R (openRegion ψ)).obj G) :=
  fun z hz ↦ hasStalksIn_cutOpenPlus _ G z fun h ↦ hz (openRegion_subset hψ h).1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space P] in
/-- A cut to the closed region of a profile bounded by one has bounded fibre support. -/
theorem hasFibreSupport_cutClosedRegion {ψ : C(P × E × E, ℝ)} (hψ : ∀ v, ψ v ≤ 1)
    (G : DPlus R (total E P)) :
    HasFibreSupport (Y := base E P) (Metric.closedBall (0 : E) 2)
      ((cutClosedPlus R (closedRegion ψ)).obj G) :=
  fun z hz ↦ hasStalksIn_cutClosedPlus _ G z fun h ↦ hz (closedRegion_subset hψ h).1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space P] in
/-- The source of the kernel has bounded fibre support. -/
theorem hasFibreSupport_unitKernelSource (G : DPlus R (total E P)) :
    HasFibreSupport (Y := total E P) (Metric.closedBall (0 : E) 2)
      ((unitKernelSource R E P).obj G) :=
  hasFibreSupport_cutOpenRegion (P := E × P) (fun _ ↦ zero_le_one) _

/-- The stalks of the kernel vanish off the zero section. -/
theorem hasStalksIn_unitKernel (G : DPlus R (total E P)) :
    HasStalksInPlus (zeroRegion E P : Set (E × E × P)) ((unitKernel R E P).obj G) := by
  intro y hy
  let g : TopCat.of PUnit.{u + 1} ⟶ total E P := pointMap y
  have hpt : IsZero ((inverseImagePlus R g).obj ((unitKernel R E P).obj G)) := by
    refine IsZero.of_iso ?_ ((fibreBaseChangeIso (Y := total E P)
      (isCompact_closedBall (0 : E) 2) g (unitKernelSource R E P)
      hasFibreSupport_unitKernelSource).app G)
    refine (isZero_lens (Y := TopCat.of PUnit.{u + 1}) (d := y.1) hy
      ((inverseImagePlus R g).obj G)).of_iso ?_
    refine (directImagePlus R (fibreProj E (TopCat.of PUnit.{u + 1}))).mapIso ?_
    refine (cutOpenPlusPullbackIso (fibreMap E g)
      (openRegion (0 : C((E × P) × E × E, ℝ)))).app _ ≪≫ ?_
    refine (cutOpenPlus R _).mapIso ((cutClosedPlusPullbackIso (fibreMap E g)
      (lensRegion E P)).app _ ≪≫ (cutClosedPlus R _).mapIso
        ((inverseImagePlusSquareIso (fibreProj_comp E g).symm).app G)) ≪≫
      eqToIso (congrArg (fun U ↦ (cutOpenPlus R U).obj _) ?_)
    refine Opens.ext (Set.ext fun z ↦ ?_)
    change ‖z.1‖ ^ 2 < 1 + 0 ↔ ‖z.1‖ ^ 2 < 1
    rw [add_zero]
  exact (Functor.map_isZero (stalkPlus R (X := TopCat.of PUnit.{u + 1}) PUnit.unit) hpt).of_iso
    ((pointStalkIso (R := R) y).symm.app _)

variable (R E P) in
/-- The closed cut to the zero section is restriction followed by direct image. -/
def cutZeroRegionIso : cutClosedPlus R (zeroRegion E P) ≅
    inverseImagePlus R (zeroSection E P) ⋙ directImagePlus R (zeroSection E P) :=
  let χ : TopCat.of (zeroRegion E P : Set (E × E × P)) ≅ base E P := TopCat.isoOfHomeo
    { toFun := fun v ↦ v.1.2
      invFun := fun y ↦ ⟨((0 : E), y), rfl⟩
      left_inv := fun v ↦ Subtype.ext (Prod.ext v.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (Continuous.prodMk_right 0).subtype_mk _ }
  have h : closedIncl (zeroRegion E P) = χ.hom ≫ zeroSection E P :=
    ConcreteCategory.hom_ext _ _ fun v ↦ by
      change (v.1 : E × E × P) = ((0 : E), v.1.2)
      exact Prod.ext v.2 rfl
  cutClosedPlusIso R (zeroRegion E P) ≪≫
    Functor.isoWhiskerRight (inverseImagePlusCongr h ≪≫ (inverseImagePlusCompIso _ _).symm) _ ≪≫
    Functor.isoWhiskerLeft _ (directImagePlusCongr h ≪≫ directImageCompIso R _ _) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (zeroSection E P))
      (Functor.isoWhiskerRight (homeomorphImageIso χ) (directImagePlus R (zeroSection E P)))

variable (R E P) in
/-- On the zero section the kernel is the integral over the open unit ball. -/
def unitKernelRestrictIso :
    unitKernel R E P ⋙ inverseImagePlus R (zeroSection E P) ≅
      inverseImagePlus R (zeroSection E P) ⋙ unitBallFunctor R E (base E P) :=
  let U := openRegion (0 : C((E × P) × E × E, ℝ))
  have hU : (Opens.map (fibreMap E (zeroSection E P))).obj U = unitBallRegion E (base E P) :=
    Opens.ext (Set.ext fun z ↦ by
      change ‖z.1‖ ^ 2 < 1 + 0 ↔ ‖z.1‖ ^ 2 < 1
      rw [add_zero])
  fibreBaseChangeIso (Y := total E P) (Y' := base E P) (isCompact_closedBall (0 : E) 2)
      (zeroSection E P) (unitKernelSource R E P) hasFibreSupport_unitKernelSource ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (inverseImagePlus R (fibreProj E (total E P)))
          (Functor.isoWhiskerLeft (cutClosedPlus R (lensRegion E P))
              (cutOpenPlusPullbackIso (fibreMap E (zeroSection E P)) U) ≪≫
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (cutClosedPlusPullbackIso (fibreMap E (zeroSection E P))
              (lensRegion E P)) _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (inverseImagePlus R (fibreMap E (zeroSection E P)))
              ((cutOpenOfSubsetIso fun z hz ↦ openRegion_subset_lens E P
                (show z ∈ openRegion (0 : C(P × E × E, ℝ)) from hz)).symm ≪≫
                eqToIso (congrArg (cutOpenPlus R) hU))) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (inverseImagePlusSquareIso (fibreProj_comp E (zeroSection E P)).symm) _ ≪≫
        Functor.associator _ _ _)
      (directImagePlus R (fibreProj E (base E P)))

variable (R E P) in
/-- The kernel is the direct image of the integral over the ball along the zero section. -/
def unitKernelIso : unitKernel R E P ≅
    inverseImagePlus R (zeroSection E P) ⋙ unitBallFunctor R E (base E P) ⋙
      directImagePlus R (zeroSection E P) :=
  haveI : IsIso (Functor.whiskerLeft (unitKernel R E P) (cutClosedPlusMap R (zeroRegion E P))) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun G ↦
      isIso_cutClosedPlusMap _ (hasStalksIn_unitKernel G)
  (Functor.rightUnitor _).symm ≪≫
    asIso (Functor.whiskerLeft (unitKernel R E P) (cutClosedPlusMap R (zeroRegion E P))) ≪≫
    Functor.isoWhiskerLeft _ (cutZeroRegionIso R E P) ≪≫
    Functor.isoWhiskerRight (unitKernelRestrictIso R E P) (directImagePlus R (zeroSection E P))

variable (R E P) in
/-- The sources of the composite of the unit transforms, in the coordinates of the kernel. -/
def unitCompositeSourceIso :
    ((inverseImagePlus R (backwardShiftMap E P) ⋙
        cutOpenPlus R (openRegion (0 : C(P × E × E, ℝ)))) ⋙
      inverseImagePlus R (fibreMap E (forwardShiftMap E P))) ⋙
      cutClosedPlus R ((closedRegion (0 : C(P × E × E, ℝ))).preimage
        (fibreProj E (total E P)).hom.continuous) ≅
    (inverseImagePlus R (forwardShiftMap E P) ⋙ unitKernelSource R E P) ⋙
      inverseImagePlus R (differenceIso E P).hom :=
  let θ := (differenceIso E P).hom
  let U := openRegion (0 : C((E × P) × E × E, ℝ))
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (inverseImagePlus R (backwardShiftMap E P))
      (cutOpenPlusPullbackIso (fibreMap E (forwardShiftMap E P)) _ ≪≫
        Functor.isoWhiskerLeft _ (eqToIso (congrArg (cutOpenPlus R)
          (map_liftedShiftMap_openRegion E P)))))
    (cutClosedPlus R _) ≪≫
  Functor.isoWhiskerLeft
    (inverseImagePlus R (backwardShiftMap E P) ⋙
      inverseImagePlus R (fibreMap E (forwardShiftMap E P)))
    (cutOpenClosedPlusIso _ _ ≪≫ Functor.isoWhiskerRight
      (eqToIso (congrArg (cutClosedPlus R) (preimage_proj_closedRegion E P))) _) ≪≫
  Functor.isoWhiskerRight
    (inverseImagePlusCompIso _ _ ≪≫
      inverseImagePlusCongr (differenceIso_proj_forwardShiftMap E P).symm ≪≫
      (inverseImagePlusCompIso θ (proj E (E × P) ≫ forwardShiftMap E P)).symm ≪≫
      Functor.isoWhiskerRight
        (inverseImagePlusCompIso (proj E (E × P)) (forwardShiftMap E P)).symm _)
    (cutClosedPlus R ((lensRegion E P).preimage θ.hom.continuous) ⋙
      cutOpenPlus R ((Opens.map θ).obj U)) ≪≫
  Functor.isoWhiskerLeft
    (inverseImagePlus R (forwardShiftMap E P) ⋙ inverseImagePlus R (proj E (E × P)))
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cutClosedPlusPullbackIso θ (lensRegion E P)).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (cutClosedPlus R (lensRegion E P))
        (cutOpenPlusPullbackIso θ U).symm)

variable (R E P) in
/-- The composite of the unit transforms is the inverse image of the kernel integrated along the
difference. -/
def unitCompositeKernelIso :
    forwardTransform R (0 : C(P × E × E, ℝ)) ⋙ backwardTransform R (0 : C(P × E × E, ℝ)) ≅
      inverseImagePlus R (forwardShiftMap E P) ⋙ unitKernel R E P ⋙
        directImagePlus R (proj E P) :=
  let q₁ := fibreProj E (total E P)
  let F₀ := inverseImagePlus R (backwardShiftMap E P) ⋙
    cutOpenPlus R (openRegion (0 : C(P × E × E, ℝ)))
  have h₀ : ∀ c, HasFibreSupport (Y := base E P) (Metric.closedBall (0 : E) 2) (F₀.obj c) :=
    fun c ↦ hasFibreSupport_cutOpenRegion (fun _ ↦ zero_le_one) _
  let F₁ := F₀ ⋙ inverseImagePlus R (fibreMap E (forwardShiftMap E P))
  have h₁ : ∀ c, HasFibreSupport (Y := total E P) (Metric.closedBall (0 : E) 2) (F₁.obj c) :=
    fun c ↦ (h₀ c).inverseImage (forwardShiftMap E P)
  Functor.isoWhiskerRight
      (fibreBaseChangeIso (Y := base E P) (Y' := total E P) (isCompact_closedBall (0 : E) 2)
        (forwardShiftMap E P) F₀ h₀)
      (cutClosedPlus R (closedRegion (0 : C(P × E × E, ℝ))) ⋙ directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerRight
      (fibreCutClosedIso (Y := total E P) (isCompact_closedBall (0 : E) 2)
        (closedRegion (0 : C(P × E × E, ℝ))) F₁ h₁)
      (directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerRight (unitCompositeSourceIso R E P)
      (directImagePlus R q₁ ⋙ directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerLeft
      (inverseImagePlus R (forwardShiftMap E P) ⋙ unitKernelSource R E P)
      (Functor.isoWhiskerLeft (inverseImagePlus R (differenceIso E P).hom)
          ((directImageCompIso R q₁ (proj E P)).symm ≪≫
            directImagePlusCongr (differenceIso_proj_proj E P).symm ≪≫
            directImageCompIso R _ _ ≪≫
            Functor.isoWhiskerLeft _ (directImageCompIso R _ _)) ≪≫
        Functor.isoWhiskerRight (homeomorphImageIso (differenceIso E P))
          (directImagePlus R q₁ ⋙ directImagePlus R (proj E P)))

variable (R E P) in
/-- The forward transform of the unit profile followed by the backward one is the shift by minus
the dimension. -/
theorem nonempty_unitCompositeIso :
    Nonempty (forwardTransform R (0 : C(P × E × E, ℝ)) ⋙ backwardTransform R (0 : C(P × E × E, ℝ)) ≅
      shiftFunctor (DPlus R (base E P)) (-(Module.finrank ℝ E : ℤ))) := by
  obtain ⟨e⟩ := nonempty_unitBallIso R (E := E) (Y := base E P) (Module.finrank ℝ E) rfl
  exact ⟨unitCompositeKernelIso R E P ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (unitKernelIso R E P) _) ≪≫
    Functor.isoWhiskerRight (inverseImagePlusSectionIso (zeroSection_forwardShiftMap E P))
      (unitBallFunctor R E (base E P) ⋙ directImagePlus R (zeroSection E P) ⋙
        directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerLeft (unitBallFunctor R E (base E P))
      (directImagePlusSectionIso (zeroSection_proj E P)) ≪≫ Functor.rightUnitor _ ≪≫ e⟩

end MicrolocalSheaf.Transform
