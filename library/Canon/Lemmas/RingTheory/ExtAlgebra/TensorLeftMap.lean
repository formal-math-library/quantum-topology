/-
Functoriality of the tensor product of modules over a bialgebra in the right factor.
-/
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# The tensor product in the right factor

For a bialgebra `H` a map `g : M ⟶ M'` of `H`-modules gives a natural map `- ⊗ M ⟶ - ⊗ M'`, and
short exact sequences in the right factor stay short exact.

## Main definitions

* `Bialgebra.tensorLeftNatTrans g`: the natural transformation `id ⊗ g`.
* `Bialgebra.tensorTrivialNatTrans`: the natural map `N ⊗ k ⟶ N`.
-/

noncomputable section

universe u

open CategoryTheory Limits
open Coalgebra (counit comul)
open scoped TensorProduct ModuleCat

namespace Bialgebra

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The underlying linear map of `id_N ⊗ g`. -/
abbrev lTensorHom (N : ModuleCat.{u} H) {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    N ⊗[k] M →ₗ[k] N ⊗[k] M' :=
  (g.hom.restrictScalars k).lTensor N

/-- `id_N ⊗ g` commutes with the diagonal action. -/
theorem lTensorHom_tensorRep (N : ModuleCat.{u} H) {M M' : ModuleCat.{u} H} (g : M ⟶ M') (a : H) :
    lTensorHom (k := k) N g ∘ₗ Hopf.tensorRep (moduleRep N) (moduleRep M) a =
      Hopf.tensorRep (moduleRep N) (moduleRep M') a ∘ₗ lTensorHom N g := by
  have key : ∀ t : H ⊗[k] H, lTensorHom (k := k) N g ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := N) (N := M)
          (Algebra.TensorProduct.map (moduleRep N) (moduleRep M) t) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := N) (N := M')
          (Algebra.TensorProduct.map (moduleRep N) (moduleRep M') t) ∘ₗ lTensorHom N g := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      refine TensorProduct.ext' fun n m => ?_
      simp [lTensorHom, moduleRep, Module.endTensorEndAlgHom_apply]
    | add t t' h h' => simp [LinearMap.comp_add, LinearMap.add_comp, h, h']
  exact key _

variable (k) in
/-- The map `id_N ⊗ g` of `H`-modules. -/
def tensorLeftMap (N : ModuleCat.{u} H) {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    tensorObj k N M ⟶ tensorObj k N M' :=
  ModuleCat.ofHom (X := TensorCarrier k N M) (Y := TensorCarrier k N M')
    { toFun := lTensorHom (k := k) N g
      map_add' := map_add (lTensorHom (k := k) N g)
      map_smul' := fun a x => LinearMap.congr_fun (lTensorHom_tensorRep (k := k) N g a) x }

variable (k) in
/-- The natural transformation `- ⊗ M ⟶ - ⊗ M'` of a map `g : M ⟶ M'`. -/
def tensorLeftNatTrans {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    tensorRightFunctor k M ⟶ tensorRightFunctor k M' where
  app N := tensorLeftMap k N g
  naturality {N N'} f := ModuleCat.hom_ext (LinearMap.ext fun x => by
    have key : lTensorHom (k := k) N' g ∘ₗ rTensorHom f M =
        rTensorHom f M' ∘ₗ lTensorHom N g := TensorProduct.ext' fun n m => by
      simp [lTensorHom, rTensorHom]
    exact LinearMap.congr_fun key x)

/-- A composite of zero stays zero after tensoring on the left. -/
theorem tensorLeftMap_comp_eq_zero (N : ModuleCat.{u} H) {M₁ M₂ M₃ : ModuleCat.{u} H}
    {f : M₁ ⟶ M₂} {g : M₂ ⟶ M₃} (w : f ≫ g = 0) :
    tensorLeftMap k N f ≫ tensorLeftMap k N g = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have key : lTensorHom (k := k) N g ∘ₗ lTensorHom (k := k) N f = 0 :=
    TensorProduct.ext' fun n m => by
      have hm : g.hom (f.hom m) = 0 :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom w) m
      simp [lTensorHom, hm]
  exact LinearMap.congr_fun key x

variable (k) in
/-- The short complex `N ⊗ S`. -/
abbrev tensorLeftShortComplex (N : ModuleCat.{u} H) (S : ShortComplex (ModuleCat.{u} H)) :
    ShortComplex (ModuleCat.{u} H) :=
  ShortComplex.mk (tensorLeftMap k N S.f) (tensorLeftMap k N S.g)
    (tensorLeftMap_comp_eq_zero N S.zero)

/-- Tensoring on the left with a module over a field keeps short exact sequences short exact. -/
theorem shortExact_tensorLeftShortComplex (N : ModuleCat.{u} H)
    {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact) :
    (tensorLeftShortComplex k N S).ShortExact := by
  have hex : Function.Exact (S.f.hom.restrictScalars k) (S.g.hom.restrictScalars k) := fun y =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact y
  have hsurj : Function.Surjective (S.g.hom.restrictScalars k) :=
    (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hinj : Function.Injective (S.f.hom.restrictScalars k) :=
    (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y =>
      lTensor_exact N hex hsurj y
  · exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap (M := N) _ hinj)
  · exact (ModuleCat.epi_iff_surjective _).2 (LinearMap.lTensor_surjective N hsurj)

/-- The isomorphism `k ⊗ M ≅ M` is natural in `M`. -/
theorem tensorLeftMap_comp_trivialTensorIso {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    tensorLeftMap k (trivialModule k H) g ≫ (trivialTensorIso k M').hom =
      (trivialTensorIso k M).hom ≫ g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have key : (trivialTensorEquiv (k := k) M').toLinearMap ∘ₗ lTensorHom (trivialModule k H) g =
      g.hom.restrictScalars k ∘ₗ (trivialTensorEquiv (k := k) M).toLinearMap := by
    refine TensorProduct.ext' fun c m => ?_
    simp [lTensorHom]
  exact LinearMap.congr_fun key x

/-- The linear isomorphism `N ⊗ k ≅ N`. -/
abbrev tensorTrivialEquiv (N : ModuleCat.{u} H) : N ⊗[k] trivialModule k H ≃ₗ[k] N :=
  (_root_.TensorProduct.congr (LinearEquiv.refl k N) (trivialModuleEquiv k H)).trans
    (_root_.TensorProduct.rid k N)

/-- `N ⊗ k ≅ N` commutes with the action of `H`, by the counit law. -/
theorem tensorTrivialEquiv_tensorRep (N : ModuleCat.{u} H) (a : H) :
    (tensorTrivialEquiv (k := k) N).toLinearMap ∘ₗ
        Hopf.tensorRep (moduleRep N) (moduleRep (trivialModule k H)) a =
      moduleRep N a ∘ₗ (tensorTrivialEquiv (k := k) N).toLinearMap := by
  have key : ∀ t : H ⊗[k] H, (tensorTrivialEquiv (k := k) N).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := N) (N := trivialModule k H)
          (Algebra.TensorProduct.map (moduleRep N) (moduleRep (trivialModule k H)) t) =
      moduleRep N (_root_.TensorProduct.rid k H ((counit (R := k)).lTensor H t)) ∘ₗ
        (tensorTrivialEquiv (k := k) N).toLinearMap := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      refine TensorProduct.ext' fun n m => ?_
      simp [moduleRep, Module.endTensorEndAlgHom_apply, trivialModuleEquiv_smul, mul_smul,
        smul_comm b]
    | add t t' h h' => simp [LinearMap.comp_add, LinearMap.add_comp, h, h']
  refine (key (comul a)).trans ?_
  rw [Coalgebra.lTensor_counit_comul, _root_.TensorProduct.rid_tmul, one_smul]

variable (k H) in
/-- The natural map `N ⊗ k ⟶ N`. -/
def tensorTrivialNatTrans :
    tensorRightFunctor k (trivialModule k H) ⟶ 𝟭 (ModuleCat.{u} H) where
  app N := ModuleCat.ofHom (X := TensorCarrier k N (trivialModule k H)) (Y := N)
    { (tensorTrivialEquiv (k := k) N).toAddMonoidHom with
      map_smul' := fun a x => LinearMap.congr_fun (tensorTrivialEquiv_tensorRep (k := k) N a) x }
  naturality {N N'} f := ModuleCat.hom_ext (LinearMap.ext fun x => by
    have key : (tensorTrivialEquiv (k := k) N').toLinearMap ∘ₗ
          rTensorHom f (trivialModule k H) =
        f.hom.restrictScalars k ∘ₗ (tensorTrivialEquiv (k := k) N).toLinearMap := by
      refine TensorProduct.ext' fun n c => ?_
      simp [rTensorHom]
    exact LinearMap.congr_fun key x)

/-- On the trivial module `N ⊗ k ⟶ N` is the isomorphism `k ⊗ k ≅ k`. -/
theorem tensorTrivialNatTrans_app_trivialModule :
    (tensorTrivialNatTrans k H).app (trivialModule k H) =
      (trivialTensorIso k (trivialModule k H)).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have key : (tensorTrivialEquiv (k := k) (trivialModule k H)).toLinearMap =
      (trivialTensorEquiv (k := k) (trivialModule k H)).toLinearMap := by
    refine TensorProduct.ext' fun c d => ?_
    apply (trivialModuleEquiv k H).injective
    simp [mul_comm]
  exact LinearMap.congr_fun key x

end Bialgebra
