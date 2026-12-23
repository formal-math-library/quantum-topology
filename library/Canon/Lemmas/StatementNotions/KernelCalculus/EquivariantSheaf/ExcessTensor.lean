/-
Derived tensor products with one excess dimension.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.BarSequence
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SubquotientIdeal

/-!
# Derived tensor products with one excess dimension

The derived tensor product of two modules has cohomology in degrees at most zero, the tensor
product in degree zero.  If the first is the restriction of a trivialised subquotient to a closed
subscheme and the second is cyclic, degree minus one is the kernel of the map from the multiples by
the ideals times the second, and lower degrees vanish with the Tor of the two quotients.

## Main results

* `GradedRingDiagram.DerivedTensorOpen.nonempty_homology_zero_iso`
* `GradedRingDiagram.DerivedTensorOpen.isZero_homology_of_pos`
* `GradedRingDiagram.Subquotient.isZero_homology_derivedTensor_restrictTo`
* `GradedRingDiagram.Subquotient.nonempty_homology_neg_one_derivedTensor_restrictTo`
-/

open CategoryTheory CategoryTheory.Linear Limits MonoidalCategory ComplexShape

noncomputable section

namespace KernelCalculus.CategoryTheory.Linear.RightModule

open _root_.CategoryTheory.Linear.RightModule

universe v

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  (K : PreBimodule k C D) [IsLinearBimodule K]

/-- Degree zero of a bar complex is what the tensor product is. -/
theorem nonempty_homology_bar_zero_iso {T : RightModule k C ⥤ RightModule k D} {M : RightModule k C}
    {L : RightModule k D} {f : T.obj M ⟶ L} (hf : IsIso f) (hT : T = tensorWith K)
    {B : RightModule k C ⥤ CochainComplex (RightModule k D) ℤ} (hB : B = bar K) :
    Nonempty ((B.obj M).homology 0 ≅ L) := by
  subst hT hB
  exact ⟨(barHomologyZeroIso K).app M ≪≫ asIso f⟩

/-- Degree minus one of the bar complex of a quotient is the kernel of the map that the tensor
products are. -/
theorem nonempty_homology_bar_neg_one_iso {M₁ M₂ M₃ : RightModule k C} {f : M₁ ⟶ M₂} {g : M₂ ⟶ M₃}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) (h₂ : ((bar K).obj M₂).ExactAt (-1))
    {T : RightModule k C ⥤ RightModule k D} {W L₁ L₂ : RightModule k D} {u : W ⟶ L₁} {s : L₁ ⟶ L₂}
    {hu : u ≫ s = 0} {a : T.obj M₁ ⟶ L₁} (ha : IsIso a) {b : T.obj M₂ ⟶ L₂} (hb : IsIso b)
    (hc : T.map f ≫ b = a ≫ s) (hL : (ShortComplex.mk u s hu).Exact ∧ Mono u)
    (hT : T = tensorWith K) {B : RightModule k C ⥤ CochainComplex (RightModule k D) ℤ}
    (hB : B = bar K) :
    Nonempty ((B.obj M₃).homology (-1) ≅ W) := by
  subst hT hB
  obtain ⟨e⟩ := nonempty_homology_bar_neg_one_iso_kernel K hS h₂
  have : Mono (ShortComplex.mk u s hu).f := hL.2
  exact ⟨e ≪≫ kernel.mapIso _ _ (asIso a) (asIso b) hc ≪≫
    (IsLimit.conePointUniqueUpToIso hL.1.fIsKernel (kernelIsKernel _)).symm⟩

end KernelCalculus.CategoryTheory.Linear.RightModule

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

open _root_.KernelCalculus.CategoryTheory.Linear.RightModule
  _root_.CategoryTheory.Linear.RightModule

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The cohomology of a bifunctor at two objects whose value there is the class of a complex. -/
theorem nonempty_homology_iso_of_Q_iso {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (E : DerivedCategory A ⥤ DerivedCategory A ⥤ DerivedCategory A) (M N : A)
    {K : CochainComplex A ℤ} {σ : A ⥤ CochainComplex A ℤ}
    (hσ : σ = HomologicalComplex.single A (up ℤ) 0)
    (h : Nonempty ((E.obj (DerivedCategory.Q.obj (σ.obj M))).obj (DerivedCategory.Q.obj (σ.obj N)) ≅
      DerivedCategory.Q.obj K)) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor A n).obj
      ((E.obj ((DerivedCategory.singleFunctor A 0).obj M)).obj
        ((DerivedCategory.singleFunctor A 0).obj N)) ≅ K.homology n) := by
  subst hσ
  obtain ⟨e⟩ := h
  let eM := (DerivedCategory.singleFunctorIsoCompQ A 0).app M
  let eN := (DerivedCategory.singleFunctorIsoCompQ A 0).app N
  exact ⟨(DerivedCategory.homologyFunctor A n).mapIso
    ((E.mapIso eM).app _ ≪≫ (E.obj _).mapIso eN ≪≫ e) ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app _⟩

namespace DerivedTensorOpen

open _root_.AlgebraicGeometry.GradedRingDiagram.DerivedTensorOpen

variable (M N : X.Modules)

/-- The derived tensor product of two modules in degree zero. -/
@[reducible] def derivedTensorSingle : DerivedCategory X.Modules :=
  ((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj N)

/-- Its cohomology is that of the bar complex of the diagonal. -/
theorem nonempty_homology_single_iso (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules n).obj (derivedTensorSingle M N) ≅
      ((bar (Map.diagonal X).bimodule).obj
        (((GradedRingDiagram.externalProduct X X).obj M).obj N)).homology n) :=
  nonempty_homology_iso_of_Q_iso (derivedTensor X) M N
    (σ := HomologicalComplex.single X.Modules (up ℤ) 0) rfl
    (nonempty_derivedTensor_single_iso M N) n

/-- **In degree zero it is the tensor product.** -/
theorem nonempty_homology_zero_iso {L : X.Modules} (β : SectionPairing M N L)
    (hbij : ∀ U, Function.Bijective (TensorProduct.lift (β.bilin U))) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules 0).obj (derivedTensorSingle M N) ≅ L) := by
  obtain ⟨e⟩ := nonempty_homology_single_iso M N 0
  obtain ⟨e'⟩ := nonempty_homology_bar_zero_iso (Map.diagonal X).bimodule (β.isIso_descTensor hbij)
    rfl (B := bar (Map.diagonal X).bimodule) rfl
  exact ⟨e ≪≫ e'⟩

/-- It vanishes in positive degrees. -/
theorem isZero_homology_of_pos {n : ℤ} (hn : 0 < n) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj (derivedTensorSingle M N)) := by
  obtain ⟨e⟩ := nonempty_homology_single_iso M N n
  refine IsZero.of_iso ?_ e
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _ (isZero_bar_X _ _ hn)

/-- Where the first module is flat on every open the bar complex is exact away from degree zero. -/
theorem exactAt_bar_diagonal_of_flat
    (hM : ∀ U, Module.Flat (X.ring U) ((totFunctor U).obj M)) {n : ℤ} (hn : n ≠ 0) :
    ((bar (Map.diagonal X).bimodule).obj
      (((GradedRingDiagram.externalProduct X X).obj M).obj N)).ExactAt n := by
  refine exactAt_bar_diagonal_of_torIndependent fun U => ⟨_, inferInstance, fun p => ?_,
    𝟙 ((HomologicalComplex.single _ (up ℤ) 0).obj ((totFunctor U).obj M)), inferInstance, ?_⟩
  · by_cases hp : p = 0
    · subst hp
      have := hM U
      exact Module.Flat.of_linearEquiv (HomologicalComplex.singleObjXSelf (up ℤ) 0
        ((totFunctor U).obj M)).toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 ((totFunctor U).obj M) p hp)
      infer_instance
  · exact ShortComplex.exact_of_isZero_X₂ _ ((tensorRight _).map_isZero
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 ((totFunctor U).obj M) n hn))

end DerivedTensorOpen

namespace Subquotient

open DerivedTensorOpen

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : X.Subquotient ι} {T : X.Subquotient κ}
  (I : ∀ U, Ideal (X.ring U)) (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)

/-- **Degree minus one**: the kernel of the multiples times the second factor. -/
theorem nonempty_homology_neg_one_derivedTensor_restrictTo
    (hS : ∀ U, ∃ g φ η, S.IsTrivialisedBy U g φ η) (hc : ∀ U, HasComponents (I U))
    (hT : ∀ U, ∃ g φ η J, T.IsCyclicBy U g φ η J) {W : X.Modules}
    (u : W ⟶ ((S.idealPart I hI).tensorSpan T).toModule)
    (hu : u ≫ (idealPartTensorLin S T I hI).toHom = 0)
    (hinj : ∀ A, Function.Injective (u.hom.app A))
    (hex : ∀ A x, (idealPartTensorLin S T I hI).toHom.hom.app A x = 0 → ∃ y, u.hom.app A y = x) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules (-1)).obj
      (derivedTensorSingle (S.restrictTo I hI).toModule T.toModule) ≅ W) := by
  obtain ⟨e⟩ := nonempty_homology_single_iso (S.restrictTo I hI).toModule T.toModule (-1)
  let F := (GradedRingDiagram.externalProduct X X).flip.obj T.toModule
  have hflat : ∀ U, Module.Flat (X.ring U) ((totFunctor U).obj S.toModule) := fun U => by
    obtain ⟨g, φ, η, h⟩ := hS U
    exact Module.Flat.of_linearEquiv
      (h.isCyclicBy.totEquiv ≪≫ₗ Submodule.quotEquivOfEqBot ⊥ rfl)
  have : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  have : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  have ha : IsIso (tensorPairing (S.idealPart I hI) T).toPairing.descTensor :=
    SectionPairing.isIso_descTensor _ fun U => by
      obtain ⟨g, φ, η, h⟩ := hS U
      obtain ⟨g', φ', η', J, h'⟩ := hT U
      exact h.bijective_lift_idealPart I hI h' (hc U)
  have hb : IsIso (tensorPairing S T).toPairing.descTensor :=
    SectionPairing.isIso_descTensor _ fun U => by
      obtain ⟨g, φ, η, h⟩ := hS U
      obtain ⟨g', φ', η', J, h'⟩ := hT U
      exact h.isCyclicBy.bijective_lift_tensorPairing h'
  have hcomm := SectionPairing.map_comp_descTensor_left (tensorPairing (S.idealPart I hI) T)
    (tensorPairing S T) (idealPartLin S I hI).toHom (idealPartTensorLin S T I hI).toHom
    fun U => tensorPairing_idealPart S T I hI U
  let φ := ((GradedRingDiagram.externalProduct X X).map (idealPartLin S I hI).toHom).app T.toModule
  let ψ := ((GradedRingDiagram.externalProduct X X).map (restrictLin S I hI).toHom).app T.toModule
  let S₀ := ShortComplex.mk _ _ (idealPartLin_comp_restrictLin S I hI)
  have hF : (ShortComplex.mk φ ψ (S₀.map F).zero).ShortExact :=
    (shortExact_idealPart S I hI).map_of_exact F
  obtain ⟨e'⟩ := nonempty_homology_bar_neg_one_iso (Map.diagonal X).bimodule hF
    (exactAt_bar_diagonal_of_flat S.toModule T.toModule hflat (by omega))
    ha hb hcomm (exact_and_mono_of_forall (ShortComplex.mk u _ hu) hinj hex) rfl
    (B := bar (Map.diagonal X).bimodule) rfl
  exact ⟨e ≪≫ e'⟩

/-- **Below degree minus one** the cohomology vanishes with the Tor of the two quotients. -/
theorem isZero_homology_derivedTensor_restrictTo
    (hS : ∀ U, ∃ g φ η, S.IsTrivialisedBy U g φ η) (hc : ∀ U, HasComponents (I U))
    {n : ℤ} (hT : ∀ U, ∃ g φ η J, T.IsCyclicBy U g φ η J ∧
      ∀ (F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ) (_ : F.IsStrictlyLE 0)
        (_ : ∀ p, Module.Flat (X.ring U) (F.X p))
        (π : F ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj
          (ModuleCat.of (X.ring U) (X.ring U ⧸ I U))), QuasiIso π →
        (((tensorRight (ModuleCat.of (X.ring U) (X.ring U ⧸ J))).mapHomologicalComplex
          (up ℤ)).obj F).ExactAt n) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj
      (derivedTensorSingle (S.restrictTo I hI).toModule T.toModule)) := by
  obtain ⟨e⟩ := nonempty_homology_single_iso (S.restrictTo I hI).toModule T.toModule n
  refine IsZero.of_iso ?_ e
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  refine exactAt_bar_diagonal_of_torIndependent fun U => ?_
  obtain ⟨g, φ, η, h⟩ := hS U
  obtain ⟨g', φ', η', J, h', hTor⟩ := hT U
  let a : (totFunctor U).obj (S.restrictTo I hI).toModule ≅
      ModuleCat.of (X.ring U) (X.ring U ⧸ I U) :=
    (h.isCyclicBy_restrictTo I hI (hc U)).totEquiv.toModuleIso
  let b : (totFunctor U).obj T.toModule ≅ ModuleCat.of (X.ring U) (X.ring U ⧸ J) :=
    h'.totEquiv.toModuleIso
  let Q := projectiveResolution ((totFunctor U).obj (S.restrictTo I hI).toModule)
  let π : Q.cochainComplex ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj _ := Q.π'
  have : QuasiIso π := inferInstanceAs (QuasiIso Q.π')
  refine ⟨Q.cochainComplex, inferInstance, CochainComplex.flat_cochainComplex Q, π, this, ?_⟩
  exact (hTor Q.cochainComplex inferInstance (CochainComplex.flat_cochainComplex Q)
    (π ≫ (HomologicalComplex.single _ _ 0).map a.hom) inferInstance).of_iso
      (((NatIso.mapHomologicalComplex ((tensoringRight _).mapIso b.symm) _).app Q.cochainComplex))

end Subquotient

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
