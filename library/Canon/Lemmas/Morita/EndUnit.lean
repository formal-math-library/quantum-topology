import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Canon.Lemmas.Morita.ConstantHomomorphism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The endomorphisms of the unit of the Morita bicategory

For a commutative ring `k` the `(k, k)`-bimodules over `k`, under composition, are the `k`-modules
under the tensor product, and the interchange of two of them is the symmetry of modules.

## Main definitions

* `Morita.Alg2.endValues`: the monoidal functor from `End k` to modules, an equivalence.
* `Morita.Alg2.unitorsIso`: the left and right unitors agree at the unit.
-/

open CategoryTheory Bicategory Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace Morita.Alg2

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

universe u

variable {k : Type u} [CommRing k]

/-- The scalars act on a bimodule over `k` by the multiplication of the module. -/
theorem rsmul_eq (X : ground k ⟶ ground k) (b : kᵐᵒᵖ) (x : X.carrier) :
    X.str.rsmul b x = b.unop • x :=
  LinearMap.congr_fun (X.str.rsmul.commutes b.unop) x

/-- The scalars act on the left by the multiplication of the module. -/
theorem lsmul_eq (X : ground k ⟶ ground k) (a : k) (x : X.carrier) : X.str.lsmul a x = a • x :=
  LinearMap.congr_fun (X.str.lsmul.commutes a) x

variable (k) in
/-- The endomorphisms of the unit of the Morita bicategory as modules. -/
def endValues : EndMonoidal (ground k) ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k X.carrier
  map η := ModuleCat.ofHom η.1

/-- `X ⊗ Y ≅ X ⊗_k Y`. -/
def endValuesTensor (X Y : ground k ⟶ ground k) :
    X.carrier ⊗[k] Y.carrier ≃ₗ[k] Bimodule.Tensor X.str Y.str :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (Bimodule.tmul X.str Y.str))
    (Bimodule.Tensor.lift (TensorProduct.mk k X.carrier Y.carrier) fun (b : k) x y => by
      change (X.str.rsmul (MulOpposite.op b) x) ⊗ₜ[k] y = x ⊗ₜ[k] (Y.str.lsmul b y)
      exact (congrArg (· ⊗ₜ[k] y) (rsmul_eq X (MulOpposite.op b) x)).trans
        ((TensorProduct.smul_tmul b x y).trans (congrArg (x ⊗ₜ[k] ·) (lsmul_eq Y b y).symm)))
    (Bimodule.Tensor.ext (LinearMap.ext₂ fun _ _ => rfl))
    (TensorProduct.ext' fun _ _ => rfl)

instance : (endValues k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => (endValuesTensor X Y).toModuleIso
      μIso_hom_natural_left := fun f X => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
        rfl
      μIso_hom_natural_right := fun X f => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
        rfl
      associativity := fun X Y Z => by
        refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
        rfl
      left_unitality := fun X => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun a x => ?_)
        exact (lsmul_eq X a x).symm
      right_unitality := fun X => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun x a => ?_)
        exact (rsmul_eq X (MulOpposite.op a) x).symm }

/-- A module as a bimodule over `k`. -/
def toEnd (V : ModuleCat.{u} k) : Alg2.of k k ⟶ Alg2.of k k :=
  BimoduleCat.of (X := V)
    { lsmul := Algebra.lsmul k k V
      rsmul := (Algebra.lsmul k k V).comp (AlgEquiv.toOpposite k k).symm.toAlgHom
      lsmul_rsmul := fun a b x => smul_comm a b.unop x }

variable (k) in
/-- The endomorphisms of the unit of the Morita bicategory are the modules. -/
theorem endValues_isEquivalence : (endValues k).IsEquivalence :=
  { faithful := ⟨fun h => Subtype.ext (ModuleCat.hom_ext_iff.1 h)⟩
    full := ⟨fun {X Y} g => ⟨BimoduleCat.Hom.mk' g.hom
      ⟨fun a x => ((congrArg g.hom (lsmul_eq X a x)).trans (g.hom.map_smul a x)).trans
          (lsmul_eq Y a _).symm,
        fun b x => ((congrArg g.hom (rsmul_eq X b x)).trans (g.hom.map_smul b.unop x)).trans
          (rsmul_eq Y b _).symm⟩, rfl⟩⟩
    essSurj := ⟨fun V => ⟨toEnd V, ⟨Iso.refl _⟩⟩⟩ }

section

variable (R : Type u) [CommRing R]

/-- The two unitors at the unit agree. -/
def unitorsIso : (tensorUnit R).lApp (ground R) ≅ (tensorUnit R).rApp (ground R) :=
  Marking.cell
    (Marking.refl (f := (tensorUnit R).lApp (ground R)) (leftEquiv (k := R) (ground R)))
    (Marking.refl (f := (tensorUnit R).rApp (ground R)) (rightEquiv (k := R) (ground R)))
    (TensorProduct.ext' fun (a : R) (b : R) => mul_comm a b)

instance : Preserves (unitorsIso R).hom := by
  unfold unitorsIso
  exact Preserves.markingCell _ _ _

/-- The interchange carries `x ⊗ y` to `y ⊗ x`. -/
theorem preserves_endSwap (f g : ground R ⟶ ground R) [Based f] [Based g] :
    Preserves ((tensorUnit R).endSwap (unitorsIso R) f g).hom := by
  unfold TensorUnit.endSwap TensorUnit.endTensorLeftFirst TensorUnit.endTensorRightFirst
  infer_instance

end

variable (k) in
/-- The interchange of endomorphisms of the unit is the symmetry of modules. -/
theorem endValues_map_endSwap (f g : EndMonoidal (ground k)) :
    μ (endValues k) f g ≫
        (endValues k).map ((tensorUnit k).endSwap (unitorsIso k) f g).hom =
      (BraidedCategory.braiding ((endValues k).obj f) ((endValues k).obj g)).hom ≫
        μ (endValues k) g f := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  let : Based f := ⟨x⟩
  let : Based g := ⟨y⟩
  exact (preserves_endSwap k f g).map_base

variable (k) in
/-- The same functor on the bundled Morita bicategory. -/
def unitValues : EndMonoidal (symMonBicat.{u} k).monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k :=
  endValues k

instance : (unitValues k).Monoidal :=
  inferInstanceAs (endValues k).Monoidal

end Morita.Alg2
