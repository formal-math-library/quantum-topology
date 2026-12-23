import Canon.AlgebraicTopology.SingularHomology.Reduced
import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.Basic

/-!
# Reduced singular homology

The reduced singular homology `TopCat.reducedSingularHomology R X n` of a space is the homology of
its augmented singular chain complex.  This file compares it with the singular homology
`AlgebraicTopology.singularHomologyFunctor` of Mathlib:

* `TopCat.reducedSingularHomologySuccIso`: in a positive degree the two agree;
* `TopCat.reducedSingularHomologyZeroIso`: in degree zero the reduced homology is the kernel of
  the map `∐ R ⟶ R` that adds the coefficients of the path components;
* `TopCat.isZero_reducedSingularHomology_zero_of_pathConnectedSpace`: it vanishes in degree zero
  for a path-connected space;
* `TopCat.nonempty_reducedSingularHomology_zero_iso`: it is the coefficient module in degree
  zero for a space with exactly two path components;
* `TopCat.isZero_reducedSingularHomology_of_isEmpty`: it vanishes for the empty space;
* `TopCat.reducedSingularHomologyIsoOfIso`: homeomorphic spaces have isomorphic reduced homology.
-/

universe u

open CategoryTheory Limits AlgebraicTopology Simplicial

namespace TopCat

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- In a positive degree the reduced singular homology of a space is its singular homology. -/
noncomputable def reducedSingularHomologySuccIso (n : ℕ) :
    reducedSingularHomology R X (n + 1) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj (ModuleCat.of R R)).obj X :=
  ShortComplex.homologyMapIso
      ((augmentedSingularChainComplex R X).isoSc' (n + 3) (n + 2) (n + 1) (by simp)
        (by simp)) ≪≫
    (ShortComplex.homologyMapIso
      ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj X).isoSc'
        (n + 2) (n + 1) n (by simp) (by simp))).symm

/-- The augmentation of the singular chains of degree zero factors through the coproduct of
copies of the coefficients indexed by the path components, by the map that adds them. -/
theorem fromChainComplexXZero_comp_desc :
    SSet.π₀.fromChainComplexXZero (toSSet.obj X) (ModuleCat.of R R) ≫
        Sigma.desc (fun _ : (toSSet.obj X).π₀ => 𝟙 (ModuleCat.of R R)) =
      singularAugmentation R X := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [SSet.π₀.comp_fromChainComplexXZero_assoc, ιChainComplex_singularAugmentation]
  simp

/-- A kernel of a morphism is a kernel of every morphism equal to it. -/
noncomputable def isLimitKernelForkOfEq {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B K : C} {f f' : A ⟶ B} (h : f = f') {i : K ⟶ A} {w : i ≫ f = 0}
    (hi : IsLimit (KernelFork.ofι i w)) :
    IsLimit (KernelFork.ofι i (show i ≫ f' = 0 by rw [← h]; exact w)) := by
  subst h
  exact hi

/-- The map induced by the augmentation on the cokernel of the differential `C₁ ⟶ C₀` is the
map that adds the coefficients of the path components. -/
theorem desc_singularAugmentation
    (w : ((toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 ≫ singularAugmentation R X = 0) :
    (SSet.isColimitCokernelCoforkChainComplexDOneZero (toSSet.obj X) (ModuleCat.of R R)).desc
        (CokernelCofork.ofπ (singularAugmentation R X) w) =
      Sigma.desc fun _ : (toSSet.obj X).π₀ => 𝟙 (ModuleCat.of R R) :=
  Cofork.IsColimit.hom_ext (SSet.isColimitCokernelCoforkChainComplexDOneZero _ _)
    ((Cofork.IsColimit.π_desc _).trans (fromChainComplexXZero_comp_desc R X).symm)

/-- The right homology data of the last three terms `C₁ ⟶ C₀ ⟶ R` of the augmented singular
chain complex: the cokernel of the differential is the coproduct of copies of `R` indexed by the
path components, and the homology is the kernel of the map that adds the coefficients. -/
noncomputable def augmentedRightHomologyData :
    ((augmentedSingularChainComplex R X).sc' 2 1 0).RightHomologyData where
  Q := ∐ fun _ : (toSSet.obj X).π₀ => ModuleCat.of R R
  H := kernel (Sigma.desc fun _ : (toSSet.obj X).π₀ => 𝟙 (ModuleCat.of R R))
  p := SSet.π₀.fromChainComplexXZero (toSSet.obj X) (ModuleCat.of R R)
  ι := kernel.ι _
  wp := SSet.π₀.d_fromChainComplexXZero _ _ 1
  hp := SSet.isColimitCokernelCoforkChainComplexDOneZero _ _
  wι := (congrArg (kernel.ι _ ≫ ·)
    (desc_singularAugmentation R X ((augmentedSingularChainComplex R X).sc' 2 1 0).zero)).trans
      (kernel.condition _)
  hι := isLimitKernelForkOfEq (w := kernel.condition _)
    (desc_singularAugmentation R X ((augmentedSingularChainComplex R X).sc' 2 1 0).zero).symm
    (kernelIsKernel _)

/-- In degree zero the reduced singular homology of a space is the kernel of the map
`∐ R ⟶ R`, from the coproduct of copies of the coefficients indexed by the path components,
that adds the coefficients. -/
noncomputable def reducedSingularHomologyZeroIso :
    reducedSingularHomology R X 0 ≅
      kernel (Sigma.desc fun _ : (toSSet.obj X).π₀ => 𝟙 (ModuleCat.of R R)) :=
  (ShortComplex.homologyMapIso
      ((augmentedSingularChainComplex R X).isoSc' 2 1 0 (by simp) (by simp))).trans
    (augmentedRightHomologyData R X).homologyIso

/-- The reduced singular homology of a path-connected space vanishes in degree zero. -/
theorem isZero_reducedSingularHomology_zero_of_pathConnectedSpace [PathConnectedSpace X] :
    IsZero (reducedSingularHomology R X 0) := by
  obtain ⟨⟨a⟩, hs⟩ := pathConnectedSpace_iff_zerothHomotopy.1 ‹PathConnectedSpace X›
  have hsub : Subsingleton (toSSet.obj X).π₀ := zerothHomotopyEquiv.symm.subsingleton
  have : IsIso (Sigma.desc fun _ : (toSSet.obj X).π₀ => 𝟙 (ModuleCat.of R R)) := by
    refine ⟨Sigma.ι (fun _ => ModuleCat.of R R) (zerothHomotopyEquiv a), ?_, by simp⟩
    refine Sigma.hom_ext _ _ fun y => ?_
    obtain rfl : zerothHomotopyEquiv a = y := Subsingleton.elim _ _
    simp
  exact IsZero.of_iso (isZero_kernel_of_mono _) (reducedSingularHomologyZeroIso R X)

/-- The reduced singular homology in degree zero of a space with exactly two path components is
the module of coefficients. -/
theorem nonempty_reducedSingularHomology_zero_iso {a b : ZerothHomotopy X} (hab : a ≠ b)
    (h : ∀ c, c = a ∨ c = b) :
    Nonempty (reducedSingularHomology R X 0 ≅ ModuleCat.of R R) := by
  have hab' : (zerothHomotopyEquiv a : (toSSet.obj X).π₀) ≠ zerothHomotopyEquiv b :=
    fun e => hab (zerothHomotopyEquiv.injective e)
  have h' : ∀ c : (toSSet.obj X).π₀,
      c = zerothHomotopyEquiv a ∨ c = zerothHomotopyEquiv b := by
    intro c
    rcases h (zerothHomotopyEquiv.symm c) with e | e
    · exact Or.inl (by rw [← e, Equiv.apply_symm_apply])
    · exact Or.inr (by rw [← e, Equiv.apply_symm_apply])
  exact ⟨reducedSingularHomologyZeroIso R X ≪≫
    IsLimit.conePointUniqueUpToIso (kernelIsKernel _)
      (isLimitKernelForkSigmaDescId (ModuleCat.of R R) hab' h')⟩

/-- The reduced singular homology of the empty space vanishes in every degree. -/
theorem isZero_reducedSingularHomology_of_isEmpty [IsEmpty X] (n : ℕ) :
    IsZero (reducedSingularHomology R X n) := by
  have hzero : IsZero (((toSSet.obj X).chainComplex (ModuleCat.of R R)).X n) :=
    (IsZero.iff_id_eq_zero _).2 (SSet.chainComplex_hom_ext fun x =>
      isEmptyElim (X.toSSetObjEquiv _ x (Classical.arbitrary _)))
  exact ((augmentedSingularChainComplex R X).exactAt_iff (n + 1)).2
    (ShortComplex.exact_of_isZero_X₂ _ hzero) |>.isZero_homology

/-- The reduced singular homology of a totally disconnected space vanishes in positive
degrees. -/
theorem isZero_reducedSingularHomology_succ_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] (n : ℕ) : IsZero (reducedSingularHomology R X (n + 1)) :=
  IsZero.of_iso (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ (n + 1)
    (ModuleCat.of R R) X (Nat.succ_ne_zero n)) (reducedSingularHomologySuccIso R X n)

variable {R} in
/-- The map of augmented singular chain complexes induced by the identity is the identity. -/
theorem augmentedSingularChainMap_id :
    augmentedSingularChainMap (R := R) (𝟙 X) = 𝟙 _ := by
  ext i : 1
  cases i with
  | zero => rfl
  | succ n =>
    change (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
      (toSSet.map (𝟙 X))).f n = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl

variable {R} in
/-- The map of augmented singular chain complexes induced by a composite is the composite of
the induced maps. -/
theorem augmentedSingularChainMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    augmentedSingularChainMap (R := R) (f ≫ g) =
      augmentedSingularChainMap f ≫ augmentedSingularChainMap g := by
  ext i : 1
  cases i with
  | zero => exact (Category.comp_id _).symm
  | succ n =>
    change (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (toSSet.map (f ≫ g))).f n =
      (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
          (toSSet.map f)).f n ≫
        (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
          (toSSet.map g)).f n
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

variable {X} in
/-- Homeomorphic spaces have isomorphic reduced singular homology. -/
noncomputable def reducedSingularHomologyIsoOfIso {Y : TopCat.{u}} (e : X ≅ Y) (n : ℕ) :
    reducedSingularHomology R X n ≅ reducedSingularHomology R Y n where
  hom := reducedSingularHomologyMap e.hom n
  inv := reducedSingularHomologyMap e.inv n
  hom_inv_id := by
    change HomologicalComplex.homologyMap (augmentedSingularChainMap e.hom) (n + 1) ≫
      HomologicalComplex.homologyMap (augmentedSingularChainMap e.inv) (n + 1) =
        𝟙 ((augmentedSingularChainComplex R X).homology (n + 1))
    rw [← HomologicalComplex.homologyMap_comp, ← augmentedSingularChainMap_comp, e.hom_inv_id,
      augmentedSingularChainMap_id, HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    change HomologicalComplex.homologyMap (augmentedSingularChainMap e.inv) (n + 1) ≫
      HomologicalComplex.homologyMap (augmentedSingularChainMap e.hom) (n + 1) =
        𝟙 ((augmentedSingularChainComplex R Y).homology (n + 1))
    rw [← HomologicalComplex.homologyMap_comp, ← augmentedSingularChainMap_comp, e.inv_hom_id,
      augmentedSingularChainMap_id, HomologicalComplex.homologyMap_id]

end TopCat
