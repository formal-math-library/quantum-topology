/-
The duals of the dual tensor category, and the dual tensor category of the regular module category.
-/
import Canon.Lemmas.TensorCat.ExactModuleEndRigid
import Canon.Published3.ModuleCategory.RegularDualMonoidal
import Canon.TensorCat.DualTensorCategory

/-!
# Duals in the dual tensor category

For a finite exact module category `M` over a multitensor category `C` the monoidal category `C*_M`
is rigid, as Etingof, Gelaki, Nikshych and Ostrik ask of their dual tensor category: the duals of a
module endofunctor are its adjoints.  For `M = C` it is `C` with the tensor product in the other
order.

## Main results

* `TensorCat.dualTensorCat.nonempty_rigidCategory_and_exists_adjoint`: the duals are the adjoints.
* `TensorCat.dualTensorCat.exists_monoidal_isEquivalence`: the functor `X ↦ (- ⊗ X)` is a monoidal
  equivalence.
-/

namespace TensorCat.dualTensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
  Published3.ModuleCategory

universe w v u₁ u

section Duals

variable (k : Type v) [Field k] (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [EnoughProjectives C]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsExactModuleCategory k C M] [IsFiniteAbelian k M]

/-- **The dual tensor category is rigid, and the duals are the adjoints.**  Let `M` be a finite
exact module category over a multitensor category with enough projective objects.  Then `C*_M` is
rigid.  Every object `F` has the left adjoint `L` and the right adjoint `G` as its duals, with the
units of the adjunctions as coevaluations and the counits as evaluations. -/
theorem nonempty_rigidCategory_and_exists_adjoint :
    Nonempty (RigidCategory (dualTensorCat k C M)) ∧ ∀ F : dualTensorCat k C M,
      ∃ (L G : dualTensorCat k C M) (p : ExactPairing F L) (q : ExactPairing G F)
        (a : ((toModuleEnd k C M).obj L).toFunctor ⊣ ((toModuleEnd k C M).obj F).toFunctor)
        (b : ((toModuleEnd k C M).obj F).toFunctor ⊣ ((toModuleEnd k C M).obj G).toFunctor),
        ∀ m, (ModuleEnd.natTrans ((toModuleEnd k C M).map p.coevaluation')).app m =
            a.unit.app m ∧
          (ModuleEnd.natTrans ((toModuleEnd k C M).map p.evaluation')).app m =
            a.counit.app m ∧
          (ModuleEnd.natTrans ((toModuleEnd k C M).map q.coevaluation')).app m =
            b.unit.app m ∧
          (ModuleEnd.natTrans ((toModuleEnd k C M).map q.evaluation')).app m =
            b.counit.app m := by
  refine ⟨ModuleEnd.nonempty_rigidCategory_of_isExact k, fun F => ?_⟩
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  let F' : ModuleEnd k C M := (toModuleEnd k C M).obj F
  obtain ⟨G, ⟨b⟩, _⟩ := ModuleEnd.exists_rightAdjoint k F'
  have := ModuleEnd.preservesFiniteLimits_toFunctor k F'
  obtain ⟨L, ⟨a⟩, -⟩ := IsFiniteAbelian.exists_leftAdjoint_of_preservesFiniteLimits (k := k)
    (F := F'.toFunctor) ⟨F'.additive, F'.linear, F'.preservesFiniteColimits⟩
  exact ⟨F'.leftAdjoint a, F'.rightAdjoint b, F'.exactPairingLeftAdjoint a,
    F'.exactPairingRightAdjoint b, a, b, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

end Duals

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- **The dual tensor category of the regular module category.**  The functor `X ↦ (- ⊗ X)` is a
monoidal equivalence from `C`, with the tensor product in the other order, to `C*_C`; the module
structure of `- ⊗ X` (`TensorCat.rightMul`) is the associativity constraint. -/
theorem exists_monoidal_isEquivalence :
    ∃ (R : Cᴹᵒᵖ ⥤ dualTensorCat k C C) (_ : R.Monoidal), R.IsEquivalence ∧
      ∀ X : C, (toModuleEnd k C C).obj (R.obj (mop X)) = rightMul k C X := by
  have h : (regularDual k C).IsEquivalence :=
    { faithful := ⟨fun {X Y} f g h => Quiver.Hom.unmop_inj
        ((rightMulFunctor k C).map_injective (congrArg Quiver.Hom.mop h))⟩
      full := ⟨fun {X Y} ν => by
        obtain ⟨f, hf⟩ := (rightMulFunctor k C).map_surjective (X := X.unmop) (Y := Y.unmop) ν.mop
        exact ⟨f.mop, congrArg Quiver.Hom.unmop hf⟩⟩
      essSurj := ⟨fun F => ⟨mop (F.toFunctor.obj (𝟙_ C)), ⟨rightMulObjIso k C F⟩⟩⟩ }
  exact ⟨regularDual k C, (regularDualMonoidal k C).toMonoidal, h, fun _ => rfl⟩

end Regular

end TensorCat.dualTensorCat
