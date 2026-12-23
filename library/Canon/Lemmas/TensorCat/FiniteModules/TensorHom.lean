/-
The Hom formula for the tensor product of modules over two finite-dimensional algebras.
-/
import Canon.Lemmas.TensorCat.FiniteModules.TensorFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# The Hom formula for the tensor product of modules

Let `A` and `B` be finite-dimensional algebras over a field `k`. For finitely generated
modules `X`, `X'` over `A` and `Y`, `Y'` over `B`, the tensor product of morphisms gives a
linear map

`Hom_A(X, X') ⊗[k] Hom_B(Y, Y') → Hom_{A ⊗ B}(X ⊗ Y, X' ⊗ Y')`,

and this map is bijective (`tensorHomLinearMap_bijective`,
`exists_linearEquiv_hom_tensorFunctor`).

The proof is linear algebra. The linear maps `X ⊗ Y → X' ⊗ Y'` over `k` are the tensors of
linear maps `X → X'` and `Y → Y'` (Mathlib's `homTensorHomEquiv`). Such a tensor commutes
with the action of all `a ⊗ 1` exactly when it comes from `Hom_A(X, X') ⊗ Hom_k(Y, Y')`, and
then with the action of all `1 ⊗ b` exactly when it comes from `Hom_A(X, X') ⊗ Hom_B(Y, Y')`:
an element of `U ⊗ W` killed by `T ⊗ id` for a family of maps `T` has its coefficients on a
basis of `W` in the common kernel (`mem_range_rTensor_of_rTensor_eq_zero`).

`TensorCat.exists_linearEquiv_hom_of_iso` carries such a formula along a fully faithful
linear functor, for example an equivalence.
-/

open CategoryTheory TensorProduct

universe v w

namespace TensorCat

section Transfer

variable {k : Type w} [Field k] {M N P P' : Type*} [Category M] [Category N] [Category P]
  [Category P'] [Preadditive M] [Linear k M] [Preadditive N] [Linear k N] [Preadditive P]
  [Linear k P] [Preadditive P'] [Linear k P']

/-- The Hom formula passes along fully faithful linear functors: if the map
`Hom(m, m') ⊗ Hom(n, n') → Hom(F(m, n), F(m', n'))` of a functor of two variables `F` is a
linear equivalence, then so is the one of every functor isomorphic to the composite of `F`
with a fully faithful linear functor. -/
theorem exists_linearEquiv_hom_of_iso (F : M ⥤ N ⥤ P) (G : P ⥤ P') [G.Full] [G.Faithful]
    [G.Additive] [G.Linear k] (F' : M ⥤ N ⥤ P')
    (θ : F ⋙ (Functor.whiskeringRight N P P').obj G ≅ F') {m m' : M} {n n' : N}
    (e : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k] ((F.obj m).obj n ⟶ (F.obj m').obj n'))
    (he : ∀ (f : m ⟶ m') (g : n ⟶ n'), e (f ⊗ₜ[k] g) = (F.map f).app n ≫ (F.obj m').map g) :
    ∃ e' : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k] ((F'.obj m).obj n ⟶ (F'.obj m').obj n'),
      ∀ (f : m ⟶ m') (g : n ⟶ n'),
        e' (f ⊗ₜ[k] g) = (F'.map f).app n ≫ (F'.obj m').map g := by
  let eG : ((F.obj m).obj n ⟶ (F.obj m').obj n') ≃ₗ[k]
      (G.obj ((F.obj m).obj n) ⟶ G.obj ((F.obj m').obj n')) :=
    LinearEquiv.ofBijective (G.mapLinearMap k)
      ⟨fun _ _ h => G.map_injective h, G.map_surjective⟩
  have heG : ∀ φ, eG φ = G.map φ := fun φ => rfl
  refine ⟨e ≪≫ₗ eG ≪≫ₗ Linear.homCongr k ((θ.app m).app n) ((θ.app m').app n'),
    fun f g => ?_⟩
  have h1 : G.map ((F.map f).app n) ≫ (θ.hom.app m').app n =
      (θ.hom.app m).app n ≫ (F'.map f).app n :=
    congrArg (fun t => t.app n) (θ.hom.naturality f)
  have h2 : G.map ((F.obj m').map g) ≫ (θ.hom.app m').app n' =
      (θ.hom.app m').app n ≫ (F'.obj m').map g :=
    (θ.hom.app m').naturality g
  have h3 : (θ.inv.app m).app n ≫ (θ.hom.app m).app n = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id_app]
    rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, heG, Linear.homCongr_apply,
    G.map_comp]
  change ((θ.inv.app m).app n ≫ G.map ((F.map f).app n) ≫ G.map ((F.obj m').map g)) ≫
    (θ.hom.app m').app n' = _
  rw [Category.assoc, Category.assoc, h2, reassoc_of% h1, reassoc_of% h3]

end Transfer

namespace FiniteModules

section Generic

variable {k : Type*} [Field k] {ι K U W : Type*} {U' : ι → Type*} [AddCommGroup K] [Module k K]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] [∀ i, AddCommGroup (U' i)]
  [∀ i, Module k (U' i)]

/-- An element of `U ⊗ W` killed by `T i ⊗ id` for a family of linear maps `T i` on `U` comes
from `K ⊗ W`, for every linear map `K → U` whose range contains the common kernel of the
family. -/
theorem mem_range_rTensor_of_rTensor_eq_zero (T : ∀ i, U →ₗ[k] U' i) (j : K →ₗ[k] U)
    (hK : ∀ u, (∀ i, T i u = 0) → u ∈ LinearMap.range j) (z : U ⊗[k] W)
    (hz : ∀ i, (T i).rTensor W z = 0) : z ∈ LinearMap.range (j.rTensor W) := by
  classical
  let b := Module.Free.chooseBasis k W
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b z
  have h1 : ∀ i l, T i (c l) = 0 := by
    intro i l
    have h2 : (c.mapRange (T i) (map_zero _)).sum (fun l m => m ⊗ₜ[k] b l) = 0 := by
      rw [Finsupp.sum_mapRange_index (h := fun l m => m ⊗ₜ[k] b l) (fun l => zero_tmul _ _)]
      have := hz i
      rw [Finsupp.sum, map_sum] at this
      simpa [Finsupp.sum] using this
    have h3 := TensorProduct.sum_tmul_basis_right_eq_zero b _ h2
    have h4 := DFunLike.congr_fun h3 l
    simpa using h4
  have h2 : ∀ l, ∃ v : K, j v = c l := fun l => hK _ fun i => h1 i l
  choose v hv using h2
  refine ⟨∑ l ∈ c.support, v l ⊗ₜ[k] b l, ?_⟩
  rw [map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun l _ => by rw [LinearMap.rTensor_tmul, hv]

/-- An element of `W ⊗ U` killed by `id ⊗ T i` for a family of linear maps `T i` on `U` comes
from `W ⊗ K`, for every linear map `K → U` whose range contains the common kernel of the
family. -/
theorem mem_range_lTensor_of_lTensor_eq_zero (T : ∀ i, U →ₗ[k] U' i) (j : K →ₗ[k] U)
    (hK : ∀ u, (∀ i, T i u = 0) → u ∈ LinearMap.range j) (z : W ⊗[k] U)
    (hz : ∀ i, (T i).lTensor W z = 0) : z ∈ LinearMap.range (j.lTensor W) := by
  classical
  let b := Module.Free.chooseBasis k W
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  have h1 : ∀ i l, T i (c l) = 0 := by
    intro i l
    have h2 : (c.mapRange (T i) (map_zero _)).sum (fun l m => b l ⊗ₜ[k] m) = 0 := by
      rw [Finsupp.sum_mapRange_index (h := fun l m => b l ⊗ₜ[k] m) (fun l => tmul_zero _ _)]
      have := hz i
      rw [Finsupp.sum, map_sum] at this
      simpa [Finsupp.sum] using this
    have h3 := TensorProduct.sum_tmul_basis_left_eq_zero b _ h2
    have h4 := DFunLike.congr_fun h3 l
    simpa using h4
  have h2 : ∀ l, ∃ v : K, j v = c l := fun l => hK _ fun i => h1 i l
  choose v hv using h2
  refine ⟨∑ l ∈ c.support, b l ⊗ₜ[k] v l, ?_⟩
  rw [map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun l _ => by rw [LinearMap.lTensor_tmul, hv]

end Generic

section HomTensor

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable {M M' N N' : Type v}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
  [AddCommGroup N'] [Module k N'] [Module B N'] [IsScalarTower k B N']

/-- The defect of linearity over `A` of the `k`-linear maps between two `A`-modules, at an
element `a` of `A`: the linear map `f ↦ f ∘ a - a ∘ f`. -/
noncomputable def smulCommutator (a : A) : (M →ₗ[k] M') →ₗ[k] (M →ₗ[k] M') where
  toFun f := f ∘ₗ Algebra.lsmul k k M a - Algebra.lsmul k k M' a ∘ₗ f
  map_add' f g := by rw [LinearMap.add_comp, LinearMap.comp_add]; abel
  map_smul' c f := by rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply, smul_sub]

/-- The defect of linearity at `a`, on an element. -/
theorem smulCommutator_apply (a : A) (f : M →ₗ[k] M') (x : M) :
    smulCommutator k a f x = f (a • x) - a • f x := rfl

/-- A `k`-linear map between `A`-modules whose defects of linearity over `A` vanish is the
restriction of scalars of an `A`-linear map. -/
theorem mem_range_restrictScalars (f : M →ₗ[k] M') (h : ∀ a : A, smulCommutator k a f = 0) :
    f ∈ LinearMap.range (LinearMap.restrictScalarsₗ k A M M' k) :=
  ⟨{ toFun := f
     map_add' := f.map_add
     map_smul' := fun a x => sub_eq_zero.1 (LinearMap.congr_fun (h a) x) }, rfl⟩

section

attribute [local instance] tensorModule isScalarTower_tensor

/-- The element `a ⊗ 1` of `A ⊗ B` acts on `M ⊗ N` through the first factor. -/
theorem tmul_one_smul (a : A) (w : M ⊗[k] N) :
    (a ⊗ₜ[k] (1 : B)) • w = (Algebra.lsmul k k M a).rTensor N w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero]
  | tmul x y => rw [tmul_smul_tmul, one_smul]; rfl
  | add w w' hw hw' => rw [smul_add, map_add, hw, hw']

/-- The element `1 ⊗ b` of `A ⊗ B` acts on `M ⊗ N` through the second factor. -/
theorem one_tmul_smul (b : B) (w : M ⊗[k] N) :
    ((1 : A) ⊗ₜ[k] b) • w = (Algebra.lsmul k k N b).lTensor M w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero]
  | tmul x y => rw [tmul_smul_tmul, one_smul]; rfl
  | add w w' hw hw' => rw [smul_add, map_add, hw, hw']

end

variable (A B M M' N N') in
/-- The linear map from `Hom_A(M, M') ⊗ Hom_B(N, N')` to the `k`-linear maps
`M ⊗ N → M' ⊗ N'` that takes `f ⊗ g` to the tensor product of `f` and `g`. -/
noncomputable def homTensorRestrict :
    (M →ₗ[A] M') ⊗[k] (N →ₗ[B] N') →ₗ[k] (M ⊗[k] N →ₗ[k] M' ⊗[k] N') :=
  homTensorHomMap (.id k) M N M' N' ∘ₗ
    TensorProduct.map (LinearMap.restrictScalarsₗ k A M M' k)
      (LinearMap.restrictScalarsₗ k B N N' k)

/-- The map `homTensorRestrict` on a pure tensor. -/
theorem homTensorRestrict_tmul (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    homTensorRestrict k A B M M' N N' (f ⊗ₜ[k] g) =
      TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) := rfl

variable [Module.Finite k M] [Module.Finite k N]

/-- The map from `Hom_A(M, M') ⊗ Hom_B(N, N')` to the linear maps `M ⊗ N → M' ⊗ N'` is
injective, for finite-dimensional `M` and `N`. -/
theorem homTensorRestrict_injective : Function.Injective (homTensorRestrict k A B M M' N N') := by
  have h1 : Function.Injective (homTensorHomMap (.id k) M N M' N') := by
    rw [← homTensorHomEquiv_toLinearMap]
    exact (homTensorHomEquiv k M N M' N').injective
  exact h1.comp (TensorProduct.map_injective_of_flat_flat _ _
    (LinearMap.restrictScalars_injective k) (LinearMap.restrictScalars_injective k))

section

attribute [local instance] tensorModule isScalarTower_tensor

omit [Module.Finite k M] [Module.Finite k N] in
/-- The tensor product of linear maps takes the defect of linearity over `A` in the first
factor to the defect of commutation with the action of `a ⊗ 1`. -/
theorem homTensorHomMap_rTensor_smulCommutator (a : A)
    (z : (M →ₗ[k] M') ⊗[k] (N →ₗ[k] N')) :
    homTensorHomMap (.id k) M N M' N' ((smulCommutator k a).rTensor (N →ₗ[k] N') z) =
      homTensorHomMap (.id k) M N M' N' z ∘ₗ (Algebra.lsmul k k M a).rTensor N -
        (Algebra.lsmul k k M' a).rTensor N' ∘ₗ homTensorHomMap (.id k) M N M' N' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [LinearMap.rTensor_tmul, homTensorHomMap_apply, homTensorHomMap_apply]
    refine TensorProduct.ext' fun x y => ?_
    simp [smulCommutator_apply, sub_tmul]
  | add z z' hz hz' =>
    simp only [map_add, hz, hz', LinearMap.add_comp, LinearMap.comp_add]
    abel

omit [Module.Finite k M] [Module.Finite k N] in
/-- The tensor product of linear maps takes the defect of linearity over `B` in the second
factor to the defect of commutation with the action of `1 ⊗ b`. -/
theorem homTensorHomMap_lTensor_smulCommutator (b : B)
    (z : (M →ₗ[k] M') ⊗[k] (N →ₗ[k] N')) :
    homTensorHomMap (.id k) M N M' N' ((smulCommutator k b).lTensor (M →ₗ[k] M') z) =
      homTensorHomMap (.id k) M N M' N' z ∘ₗ (Algebra.lsmul k k N b).lTensor M -
        (Algebra.lsmul k k N' b).lTensor M' ∘ₗ homTensorHomMap (.id k) M N M' N' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [LinearMap.lTensor_tmul, homTensorHomMap_apply, homTensorHomMap_apply]
    refine TensorProduct.ext' fun x y => ?_
    simp [smulCommutator_apply, tmul_sub]
  | add z z' hz hz' =>
    simp only [map_add, hz, hz', LinearMap.add_comp, LinearMap.comp_add]
    abel

/-- Every map `M ⊗ N → M' ⊗ N'` that is linear over `A ⊗ B` is a sum of tensor products of
maps linear over `A` and maps linear over `B`, for finite-dimensional `M` and `N`. -/
theorem exists_homTensorRestrict_eq (φ : M ⊗[k] N →ₗ[A ⊗[k] B] M' ⊗[k] N') :
    ∃ t : (M →ₗ[A] M') ⊗[k] (N →ₗ[B] N'),
      homTensorRestrict k A B M M' N N' t = φ.restrictScalars k := by
  have hΨ : ∀ z, homTensorHomEquiv k M N M' N' z = homTensorHomMap (.id k) M N M' N' z :=
    homTensorHomEquiv_apply
  obtain ⟨z, hz⟩ : ∃ z, homTensorHomMap (.id k) M N M' N' z = φ.restrictScalars k :=
    ⟨(homTensorHomEquiv k M N M' N').symm (φ.restrictScalars k), by
      rw [← hΨ]
      exact (homTensorHomEquiv k M N M' N').apply_symm_apply _⟩
  have h1 : ∀ a : A, (smulCommutator k a).rTensor (N →ₗ[k] N') z = 0 := by
    intro a
    apply (homTensorHomEquiv k M N M' N').injective
    rw [hΨ, homTensorHomMap_rTensor_smulCommutator, hz, map_zero, sub_eq_zero]
    refine LinearMap.ext fun w => ?_
    have := φ.map_smul (a ⊗ₜ[k] (1 : B)) w
    rw [tmul_one_smul, tmul_one_smul] at this
    exact this
  obtain ⟨z₁, hz₁⟩ := mem_range_rTensor_of_rTensor_eq_zero (smulCommutator k)
    (LinearMap.restrictScalarsₗ k A M M' k) (mem_range_restrictScalars k) z h1
  have h2 : ∀ b : B, (smulCommutator k b).lTensor (M →ₗ[A] M') z₁ = 0 := by
    intro b
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := N →ₗ[k] N')
      (LinearMap.restrictScalarsₗ k A M M' k) (LinearMap.restrictScalars_injective k)
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hz₁]
    apply (homTensorHomEquiv k M N M' N').injective
    rw [hΨ, homTensorHomMap_lTensor_smulCommutator, hz, map_zero, sub_eq_zero]
    refine LinearMap.ext fun w => ?_
    have := φ.map_smul ((1 : A) ⊗ₜ[k] b) w
    rw [one_tmul_smul, one_tmul_smul] at this
    exact this
  obtain ⟨z₂, hz₂⟩ := mem_range_lTensor_of_lTensor_eq_zero (smulCommutator k)
    (LinearMap.restrictScalarsₗ k B N N' k) (mem_range_restrictScalars k) z₁ h2
  refine ⟨z₂, ?_⟩
  rw [homTensorRestrict, LinearMap.comp_apply, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, hz₂, hz₁, hz]

end

end HomTensor

section Categorical

open ModuleCat

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

/-- The morphisms between two finitely generated modules over an algebra are the linear
maps: a linear equivalence over the ground field. -/
noncomputable def homLinearEquiv (X X' : FGModuleCat.{v} A) : (X ⟶ X') ≃ₗ[k] (X →ₗ[A] X') where
  toFun f := f.hom.hom
  invFun l := FGModuleCat.ofHom l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (A) in
/-- The endomorphisms of the algebra `A`, as a module over itself, are the right
multiplications: evaluation at `1` is a linear equivalence onto `A`. -/
noncomputable def endRingLinearEquiv :
    (FGModuleCat.of A A ⟶ FGModuleCat.of A A) ≃ₗ[k] A where
  toFun f := f.hom.hom (1 : A)
  invFun a := mulRight a
  map_add' _ _ := rfl
  map_smul' c f := (Algebra.smul_def c (f.hom.hom (1 : A))).symm
  left_inv f := (eq_mulRight f).symm
  right_inv a := one_mul a

variable (A) in
omit [Module.Finite k A] in
/-- The endomorphisms of the algebra `A`, as a module over itself, form a space of the
dimension of `A`. -/
theorem finrank_end_ring :
    Module.finrank k (FGModuleCat.of A A ⟶ FGModuleCat.of A A) = Module.finrank k A :=
  (endRingLinearEquiv k A).finrank_eq

attribute [local instance] tensorModule isScalarTower_tensor

/-- The tensor product of morphisms of modules, as a linear map on the tensor product of the
morphism spaces. -/
noncomputable def tensorHomLinearMap (X X' : FGModuleCat.{v} A) (Y Y' : FGModuleCat.{v} B) :
    (X ⟶ X') ⊗[k] (Y ⟶ Y') →ₗ[k] (tensorObj k X Y ⟶ tensorObj k X' Y') :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun g => tensorHom k f g
          map_add' := fun g g' => tensorObj_hom_ext k fun x y =>
            TensorProduct.tmul_add (f.hom.hom x) (g.hom.hom y) (g'.hom.hom y)
          map_smul' := fun c g => tensorObj_hom_ext k fun x y =>
            (smul_tensorObj_tmul k c (f.hom.hom x) (g.hom.hom y)).symm }
      map_add' := fun f f' => LinearMap.ext fun g => tensorObj_hom_ext k fun x y =>
        TensorProduct.add_tmul (f.hom.hom x) (f'.hom.hom x) (g.hom.hom y)
      map_smul' := fun c f => LinearMap.ext fun g => tensorObj_hom_ext k fun x y =>
        ((smul_tensorObj_tmul k c (f.hom.hom x) (g.hom.hom y)).trans
          (TensorProduct.smul_tmul c (f.hom.hom x) (g.hom.hom y)).symm).symm }

/-- The linear map `tensorHomLinearMap` on a pure tensor. -/
theorem tensorHomLinearMap_tmul {X X' : FGModuleCat.{v} A} {Y Y' : FGModuleCat.{v} B}
    (f : X ⟶ X') (g : Y ⟶ Y') : tensorHomLinearMap k X X' Y Y' (f ⊗ₜ[k] g) = tensorHom k f g :=
  rfl

/-- The underlying `k`-linear map `X ⊗ Y → X' ⊗ Y'` of a morphism between tensor product
objects. -/
noncomputable def tensorObjHomRestrict {X X' : FGModuleCat.{v} A} {Y Y' : FGModuleCat.{v} B}
    (φ : tensorObj k X Y ⟶ tensorObj k X' Y') : X ⊗[k] Y →ₗ[k] X' ⊗[k] Y' :=
  LinearMap.restrictScalars k (show X ⊗[k] Y →ₗ[A ⊗[k] B] X' ⊗[k] Y' from φ.hom.hom)

/-- A morphism between tensor product objects is determined by its underlying `k`-linear
map. -/
theorem tensorObjHomRestrict_injective {X X' : FGModuleCat.{v} A} {Y Y' : FGModuleCat.{v} B} :
    Function.Injective
      (tensorObjHomRestrict k : (tensorObj k X Y ⟶ tensorObj k X' Y') → _) := by
  intro φ ψ h
  have h' : (show X ⊗[k] Y →ₗ[A ⊗[k] B] X' ⊗[k] Y' from φ.hom.hom) =
      (show X ⊗[k] Y →ₗ[A ⊗[k] B] X' ⊗[k] Y' from ψ.hom.hom) :=
    LinearMap.restrictScalars_injective k h
  apply FGModuleCat.hom_ext
  exact h'

/-- The underlying `k`-linear map of a tensor product of morphisms, extended linearly, is
the tensor product of the underlying linear maps. -/
theorem tensorObjHomRestrict_tensorHomLinearMap (X X' : FGModuleCat.{v} A)
    (Y Y' : FGModuleCat.{v} B) (t : (X ⟶ X') ⊗[k] (Y ⟶ Y')) :
    tensorObjHomRestrict k (tensorHomLinearMap k X X' Y Y' t) =
      homTensorRestrict k A B X X' Y Y'
        (TensorProduct.congr (homLinearEquiv k X X') (homLinearEquiv k Y Y') t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul f g => rfl
  | add t t' ht ht' =>
    rw [map_add, map_add, map_add, ← ht, ← ht']
    rfl

/-- The Hom formula for the tensor product of modules: the map
`Hom_A(X, X') ⊗ Hom_B(Y, Y') → Hom_{A ⊗ B}(X ⊗ Y, X' ⊗ Y')` that takes `f ⊗ g` to the tensor
product of `f` and `g` is bijective. -/
theorem tensorHomLinearMap_bijective (X X' : FGModuleCat.{v} A) (Y Y' : FGModuleCat.{v} B) :
    Function.Bijective (tensorHomLinearMap k X X' Y Y') := by
  have : Module.Finite k X := finite_of_fgModuleCat k A X
  have : Module.Finite k Y := finite_of_fgModuleCat k B Y
  constructor
  · intro t t' h
    have h' := congrArg (tensorObjHomRestrict k) h
    rw [tensorObjHomRestrict_tensorHomLinearMap, tensorObjHomRestrict_tensorHomLinearMap] at h'
    exact (TensorProduct.congr (homLinearEquiv k X X') (homLinearEquiv k Y Y')).injective
      (homTensorRestrict_injective k h')
  · intro φ
    obtain ⟨t₀, ht₀⟩ := exists_homTensorRestrict_eq k
      (show X ⊗[k] Y →ₗ[A ⊗[k] B] X' ⊗[k] Y' from φ.hom.hom)
    refine ⟨(TensorProduct.congr (homLinearEquiv k X X') (homLinearEquiv k Y Y')).symm t₀, ?_⟩
    apply tensorObjHomRestrict_injective k
    rw [tensorObjHomRestrict_tensorHomLinearMap, LinearEquiv.apply_symm_apply, ht₀]
    rfl


/-- The Hom formula for the tensor product functor of modules: there is a linear equivalence
`Hom_A(X, X') ⊗ Hom_B(Y, Y') ≃ Hom_{A ⊗ B}(X ⊗ Y, X' ⊗ Y')` that takes `f ⊗ g` to the value
of the tensor product functor at the pair `(f, g)`. -/
theorem exists_linearEquiv_hom_tensorFunctor (X X' : FGModuleCat.{v} A)
    (Y Y' : FGModuleCat.{v} B) :
    ∃ e : (X ⟶ X') ⊗[k] (Y ⟶ Y') ≃ₗ[k]
        (((tensorFunctor k).obj X).obj Y ⟶ ((tensorFunctor k).obj X').obj Y'),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'),
        e (f ⊗ₜ[k] g) = ((tensorFunctor k).map f).app Y ≫ ((tensorFunctor k).obj X').map g :=
  ⟨LinearEquiv.ofBijective (tensorHomLinearMap k X X' Y Y')
    (tensorHomLinearMap_bijective k X X' Y Y'), fun _ _ => tensorObj_hom_ext k fun _ _ => rfl⟩

end Categorical

end FiniteModules

end TensorCat
