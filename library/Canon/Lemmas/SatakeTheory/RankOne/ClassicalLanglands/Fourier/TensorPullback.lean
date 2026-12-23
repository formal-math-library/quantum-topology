import Canon.Lemmas.ClassicalLanglands.Fourier.TensorExact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor

/-!
# The tensor product relative to a morphism as pullback and tensor product

For `p : Z ⟶ X` and a quasi-coherent module `P` on `Z`, the functor `M ↦ p⁻¹M ⊗ P` on
quasi-coherent modules is, naturally, the inverse image followed by the tensor product with `P`.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.qcTensorRight`: the tensor product with a fixed module.
* `ClassicalLanglands.moduleTensorComparison_naturality`: the comparison is natural.
* `ClassicalLanglands.relativeTensorPullbackIso`: the comparison of functors.
* `ClassicalLanglands.preservesHomology_qcTensorRight`: exactness for an invertible module.
-/

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite TopologicalSpace TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (P : X.Modules) [P.IsQuasicoherent]

/-- The tensor product with a fixed quasi-coherent module on the right. -/
def qcTensorRight : (qcProp X).FullSubcategory ⥤ (qcProp X).FullSubcategory :=
  (qcProp X).lift ((qcProp X).ι ⋙ (tensorFunctor X).flip.obj P) fun M =>
    have : M.obj.IsQuasicoherent := M.property
    isQuasicoherent_tensorObj M.obj P

instance : (qcTensorRight P).Additive where
  map_add {_ _ f g} := InducedCategory.hom_ext <|
    congrArg (fun t => t.app P) ((tensorFunctor X).map_add (f := f.hom) (g := g.hom))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
  (P : Z.left.Modules)

/-- The comparison with `p^* M ⊗ P` is natural in `M`. -/
theorem moduleTensorComparison_naturality {M N : X.left.Modules} (f : M ⟶ N) :
    (show relativeTensor p M P ⟶ relativeTensor p N P from
      (moduleBimodule p P).sheafTensor.map f.val) ≫ moduleTensorComparison p N P =
      moduleTensorComparison p M P ≫
        Scheme.Modules.tensorMap ((Scheme.Modules.pullback p.left).map f) (𝟙 P) := by
  refine ((PresheafOfModules.sheafificationAdjunction
    (𝟙 Z.left.ringCatSheaf.obj)).homEquiv ((moduleBimodule p P).tensorObj M.val) _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <| LinearMap.toAddMonoidHom_injective
    ((moduleBimodule p P).tensor_ext (M := M.val) fun V t m => ?_)
  change (moduleTensorComparison p N P).app W.unop (Scheme.Modules.Hom.app
      (M := relativeTensor p M P) (N := relativeTensor p N P)
      ((moduleBimodule p P).sheafTensor.map f.val) W.unop
      (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W.unop
        ((moduleBimodule p P).tmul (M := M.val) V t m))) =
    (Scheme.Modules.tensorMap ((Scheme.Modules.pullback p.left).map f) (𝟙 P)).app W.unop
      ((moduleTensorComparison p M P).app W.unop
        (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W.unop
          ((moduleBimodule p P).tmul (M := M.val) V t m)))
  refine (congrArg ((moduleTensorComparison p N P).app W.unop)
    ((Scheme.Modules.map_sheafificationSection
      ((moduleBimodule p P).tensorMap f.val) W.unop _).trans
      (congrArg _ ((moduleBimodule p P).tensorMapApp_tmul (M := M.val) f.val V t m)))).trans ?_
  refine (moduleTensorComparison_sheafificationSection p N P W.unop _).trans ?_
  refine (tensorComparisonApp_tmul p N P V t _).trans ?_
  refine Eq.trans ?_ (congrArg _
    ((moduleTensorComparison_sheafificationSection p M P W.unop _).trans
    (tensorComparisonApp_tmul p M P V t m))).symm
  refine Eq.trans ?_ (Scheme.Modules.tensorMap_tensorProductSection _ _ _ _ _).symm
  exact congrArg (fun x => Scheme.Modules.tensorProductSection _ P W.unop (x ⊗ₜ t))
    (Scheme.Modules.pullbackSection_naturality f V.2 m).symm

/-- `M ↦ p⁻¹M ⊗ P` is the inverse image followed by the tensor product with `P`. -/
def relativeTensorPullbackIso [P.IsQuasicoherent] :
    relativeTensorQuasicoherent p P ≅
      Scheme.Modules.qcPullback p.left ⋙ Scheme.Modules.qcTensorRight P :=
  NatIso.ofComponents
    (fun M =>
      have : M.obj.IsQuasicoherent := M.property
      have := isIso_moduleTensorComparison p M.obj P
      (Scheme.Modules.qcProp Z.left).isoMk (asIso (moduleTensorComparison p M.obj P)))
    fun f => InducedCategory.hom_ext (moduleTensorComparison_naturality p P f.hom)

/-- The tensor product with an invertible module is exact on quasi-coherent modules. -/
theorem preservesHomology_qcTensorRight (P : Z.left.Modules) [P.IsQuasicoherent]
    (hP : P.IsInvertible) : (Scheme.Modules.qcTensorRight P).PreservesHomology := by
  have : Flat (𝟙 Z : Z ⟶ Z).left := inferInstanceAs (Flat (𝟙 Z.left))
  have := preservesHomology_relativeTensorQuasicoherent (𝟙 Z) P this hP
  let e : Scheme.Modules.qcPullback (𝟙 Z : Z ⟶ Z).left ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun M => (Scheme.Modules.qcProp Z.left).isoMk
        ((Scheme.Modules.pullbackId Z.left).app M.obj))
      fun f => InducedCategory.hom_ext ((Scheme.Modules.pullbackId Z.left).hom.naturality f.hom)
  let e' : relativeTensorQuasicoherent (𝟙 Z) P ≅ Scheme.Modules.qcTensorRight P :=
    relativeTensorPullbackIso (𝟙 Z) P ≪≫ Functor.isoWhiskerRight e _ ≪≫ Functor.leftUnitor _
  exact { preservesKernels := fun _ _ f =>
            have := Functor.PreservesHomology.preservesKernel
              (relativeTensorQuasicoherent (𝟙 Z) P) f
            Limits.preservesLimit_of_natIso _ e'
          preservesCokernels := fun _ _ f =>
            have := Functor.PreservesHomology.preservesCokernel
              (relativeTensorQuasicoherent (𝟙 Z) P) f
            Limits.preservesColimit_of_natIso _ e' }

end SatakeTheory.RankOne.ClassicalLanglands

end
