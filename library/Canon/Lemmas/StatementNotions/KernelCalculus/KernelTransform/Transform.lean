/-
Transforms of represented kernels as induced functors.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelTransform.ExternalShift

/-!
# Transforms of represented kernels as induced functors

The pullback, the external product with a fixed complex and the pushforward are induced by functors
of complexes, so the transform of a kernel represented by a complex is their composite, and a map
of kernels represented by a map of complexes gives a step of towers, whose middle is the transform
of the cone of the kernels.

## Main definitions and results

* `KernelCalculus.KhovanovStudies.KernelTransform.transformInduced`, `representedInduced`
* `KernelCalculus.KhovanovStudies.KernelTransform.representedStep`, `nonempty_representedStep_iso`
-/

open CategoryTheory Category Limits Pretriangulated ComplexShape AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelTransform

open _root_.KhovanovStudies.KernelTransform

section Products

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The pullback is induced by the totalised bar complex. -/
def pullbackInduced (φ : Map X Y) : Induced (derivedPullback φ) :=
  Induced.ofTotalisation _ _
    (fun q =>
      have := Functor.preservesHomology_of_map_exact
        (Linear.RightModule.bar φ.bimodule ⋙ HomologicalComplex.eval X.Modules (up ℤ) q)
        fun _ h => Linear.RightModule.exact_map_bar_eval _ h q
      Functor.preservesFiniteLimits_of_preservesHomology _)
    (fun q =>
      have := Functor.preservesHomology_of_map_exact
        (Linear.RightModule.bar φ.bimodule ⋙ HomologicalComplex.eval X.Modules (up ℤ) q)
        fun _ h => Linear.RightModule.exact_map_bar_eval _ h q
      Functor.preservesFiniteColimits_of_preservesHomology _)

end Products

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

variable (X Y) in
/-- The Čech complexes induce the derived pushforward. -/
def pushforwardInduced : Induced (derivedPushforwardSnd X Y) :=
  Induced.ofTotalOn _ _

/-- **The transform of a complex of kernels is induced**, step by step. -/
def transformInduced (R : CochainComplex (X.prod Y).Modules ℤ) :
    Induced ((fourierMukai X Y).obj (DerivedCategory.Q.obj R)) :=
  (pullbackInduced (Map.fst X Y)).comp
    (((externalInduced (X.prod Y) R).comp (pullbackInduced (Map.diagonal (X.prod Y)))).comp
      (pushforwardInduced X Y))

/-- A map of complexes of kernels gives one of their transforms. -/
def transformMap {R R' : CochainComplex (X.prod Y).Modules ℤ} (f : R ⟶ R') :
    (transformInduced R).functor ⟶ (transformInduced R').functor :=
  (pullbackInduced (Map.fst X Y)).mapLeft (Induced.mapRight (Induced.mapRight
    (externalMap (X.prod Y) f) (pullbackInduced (Map.diagonal (X.prod Y))))
      (pushforwardInduced X Y))

theorem maps_transformMap {R R' : CochainComplex (X.prod Y).Modules ℤ} (f : R ⟶ R') :
    (transformInduced R).Maps (transformInduced R')
      ((fourierMukai X Y).map (DerivedCategory.Q.map f)) (transformMap f) :=
  (((maps_externalMap f).comp_right (pullbackInduced (Map.diagonal (X.prod Y)))).comp_right
    (pushforwardInduced X Y)).comp_left (r := pullbackInduced (Map.fst X Y))

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- A map of kernels is that of a map of complexes of isomorphic kernels. -/
theorem exists_complexes_map {R₀ R₁ : DerivedCategory (X.prod Y).Modules} (δ : R₀ ⟶ R₁) :
    ∃ (P₀ P₁ : CochainComplex (X.prod Y).Modules ℤ) (e₀ : DerivedCategory.Q.obj P₀ ≅ R₀)
      (e₁ : DerivedCategory.Q.obj P₁ ≅ R₁) (f : P₀ ⟶ P₁),
      DerivedCategory.Q.map f = e₀.hom ≫ δ ≫ e₁.inv := by
  let a₀ := DerivedCategory.Q.objObjPreimageIso R₀
  let a₁ := DerivedCategory.Q.objObjPreimageIso R₁
  obtain ⟨P₀, s, hs, g, hg⟩ := DerivedCategory.right_fac (a₀.hom ≫ δ ≫ a₁.inv)
  refine ⟨P₀, _, asIso (DerivedCategory.Q.map s) ≪≫ a₀, a₁, g, ?_⟩
  simp [hg]

theorem commShift_mapIso_symm {K K' : DerivedCategory (X.prod Y).Modules} (e : K ≅ K') :
    NatTrans.CommShift ((fourierMukai X Y).mapIso e).symm.hom ℤ :=
  commShift_fourierMukai_map e.inv

attribute [local instance] commShift_mapIso_symm

/-- The transform of a kernel isomorphic to a complex is induced. -/
def representedInduced {P : CochainComplex (X.prod Y).Modules ℤ}
    {R : DerivedCategory (X.prod Y).Modules} (e : DerivedCategory.Q.obj P ≅ R) :
    Induced ((fourierMukai X Y).obj R) :=
  (transformInduced P).ofIso ((fourierMukai X Y).mapIso e).symm

variable {P₀ P₁ : CochainComplex (X.prod Y).Modules ℤ}
  {R₀ R₁ : DerivedCategory (X.prod Y).Modules} (e₀ : DerivedCategory.Q.obj P₀ ≅ R₀)
  (e₁ : DerivedCategory.Q.obj P₁ ≅ R₁) (φ : P₀ ⟶ P₁) {δ : R₀ ⟶ R₁}
  (hφ : DerivedCategory.Q.map φ = e₀.hom ≫ δ ≫ e₁.inv)

include hφ in
/-- **The transform of a map of kernels is that of the map of complexes.** -/
theorem maps_representedInduced : (representedInduced e₀).Maps (representedInduced e₁)
    ((fourierMukai X Y).map δ) (transformMap φ) :=
  (maps_transformMap φ).ofIso _ _ (((fourierMukai X Y).map_comp δ e₁.inv).symm.trans
    ((congrArg (fourierMukai X Y).map ((Iso.eq_inv_comp e₀).2 hφ.symm)).trans
      ((fourierMukai X Y).map_comp e₀.inv (DerivedCategory.Q.map φ))))

/-- The step of a represented map of kernels. -/
def representedStep : FloerLinks.DerivedStep X.Modules Y.Modules :=
  (representedInduced e₀).derivedStep (representedInduced e₁) (commShift_fourierMukai_map δ)
    (maps_representedInduced e₀ e₁ φ hφ)

/-- **The middle of the step is the transform of the cone of the kernels.** -/
theorem nonempty_representedStep_iso {U : DerivedCategory (X.prod Y).Modules}
    (hδ : ∃ (j : R₁ ⟶ U⟦(1 : ℤ)⟧) (p : U⟦(1 : ℤ)⟧ ⟶ R₀⟦(1 : ℤ)⟧),
      Triangle.mk δ j p ∈ distTriang _)
    (K : CochainComplex X.Modules ℤ) :
    Nonempty (DerivedCategory.Q.obj ((representedStep e₀ e₁ φ hφ).step.GX.obj K) ≅
      ((fourierMukai X Y).obj U).obj (DerivedCategory.Q.obj K)) := by
  obtain ⟨j, p, hT⟩ := hδ
  obtain ⟨j', p', hT'⟩ := (representedStep e₀ e₁ φ hφ).exists_distTriang K
  let F := ((derivedTensor (X.prod Y)).obj
      ((derivedPullback (Map.fst X Y)).obj (DerivedCategory.Q.obj K))) ⋙ derivedPushforwardSnd X Y
  let e : F.mapTriangle.obj (Triangle.mk δ j p) ≅
      Triangle.mk (DerivedCategory.Q.map ((transformMap φ).app K)) j' p' :=
    isoTriangleOfIso₁₂ _ _ (F.map_distinguished _ hT) hT'
      ((representedInduced e₀).iso.app K) ((representedInduced e₁).iso.app K)
      (maps_representedInduced e₀ e₁ φ hφ K)
  exact ⟨((shiftFunctor _ (1 : ℤ)).preimageIso
    ((Triangle.π₃.mapIso e).symm ≪≫ (F.commShiftIso (1 : ℤ)).app U))⟩

end Transform

end KernelCalculus.KhovanovStudies.KernelTransform

end
