/-
Coordinates of a morphism between pure tensors of a Deligne tensor product in a basis of the
morphisms of the second factor.
-/
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Morphisms between pure tensors of a Deligne tensor product

Let `T : M × N → P` be a Deligne tensor product of finite linear abelian categories over a
field. The morphisms `T (m, n) ⟶ T (m', n')` are the elements of
`Hom (m, m') ⊗ Hom (n, n')`.

* `TensorCat.IsDeligneTensorProduct.hom_induction`: every such morphism is a sum of morphisms
  `T (f, g)`.
* `TensorCat.IsDeligneTensorProduct.exists_coordinates`: for a basis of `Hom (n, n')` such a
  morphism has coordinates in `Hom (m, m')`, which determine it and are natural in `m` and `m'`.
* `TensorCat.IsDeligneTensorProduct.eq_zero_of_map_eq_zero`: an additive map between two such
  morphism groups that is `T (f, g) ↦ T' (φ f, ψ g)` for injective linear maps `φ`, `ψ` has
  trivial kernel.
* `TensorCat.exists_sum_comp_eq_id_of_injective`: a finite family of morphisms out of an
  injective object that is jointly monomorphic has a family of retractions.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v

namespace TensorCat

/-- A finite family of morphisms out of an injective object that only the zero morphism
annihilates can be completed to the identity: `∑ i, a i ≫ t i = 𝟙 x`. -/
theorem exists_sum_comp_eq_id_of_injective {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] {x : C} [Injective x] {r : ℕ} {y : Fin r → C}
    (a : ∀ i, x ⟶ y i) (h : ∀ (z : C) (g : z ⟶ x), (∀ i, g ≫ a i = 0) → g = 0) :
    ∃ t : ∀ i, y i ⟶ x, ∑ i, a i ≫ t i = 𝟙 x := by
  have : Mono (biproduct.lift a) := Preadditive.mono_of_cancel_zero _ fun {z} g hg =>
    h z g fun i => by
      rw [← biproduct.lift_π a i, ← Category.assoc, hg, zero_comp]
  obtain ⟨t, h'⟩ : ∃ t : ⨁ y ⟶ x, biproduct.lift a ≫ t = 𝟙 x :=
    ⟨_, Injective.comp_factorThru (𝟙 x) (biproduct.lift a)⟩
  refine ⟨fun i => biproduct.ι y i ≫ t, ?_⟩
  rw [biproduct.lift_eq, Preadditive.sum_comp] at h'
  simpa only [Category.assoc] using h'

namespace IsDeligneTensorProduct

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A property of the morphisms `T (m, n) ⟶ T (m', n')` that holds for zero and for the
morphisms `T (f, g)` and is stable under sums holds for all of them. -/
theorem hom_induction {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {m m' : M}
    {n n' : N} {motive : ((T.obj m).obj n ⟶ (T.obj m').obj n') → Prop}
    (u : (T.obj m).obj n ⟶ (T.obj m').obj n') (zero : motive 0)
    (pure : ∀ (f : m ⟶ m') (g : n ⟶ n'), motive ((T.map f).app n ≫ (T.obj m').map g))
    (add : ∀ u u', motive u → motive u' → motive (u + u')) : motive u := by
  obtain ⟨e, he⟩ := hT.exists_linearEquiv_hom m m' n n'
  obtain ⟨z, rfl⟩ := e.surjective u
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul f g => rw [he]; exact pure f g
  | add z z' hz hz' => rw [map_add]; exact add _ _ hz hz'

/-- For a basis `b` of `Hom (n, n')`, the morphisms `T (m, n) ⟶ T (m', n')` have coordinates
in `Hom (m, m')`: the `i`-th coordinate of `T (f, g)` is the `i`-th coordinate of `g` times
`f`. The coordinates determine the morphism and are natural in `m` and in `m'`. -/
theorem exists_coordinates {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {n n' : N}
    {r : ℕ} (b : Module.Basis (Fin r) k (n ⟶ n')) :
    ∃ S : ∀ m m' : M, ((T.obj m).obj n ⟶ (T.obj m').obj n') →ₗ[k] Fin r → (m ⟶ m'),
      (∀ {m m' : M} (f : m ⟶ m') (g : n ⟶ n') (i : Fin r),
        S m m' ((T.map f).app n ≫ (T.obj m').map g) i = b.repr g i • f) ∧
      (∀ {m m' m'' : M} (u : (T.obj m).obj n ⟶ (T.obj m').obj n') (f : m' ⟶ m'') (i : Fin r),
        S m m'' (u ≫ (T.map f).app n') i = S m m' u i ≫ f) ∧
      (∀ {m m' m'' : M} (f : m ⟶ m') (u : (T.obj m').obj n ⟶ (T.obj m'').obj n') (i : Fin r),
        S m m'' ((T.map f).app n ≫ u) i = f ≫ S m' m'' u i) ∧
      ∀ m m' : M, Function.Injective (S m m') := by
  classical
  choose e he using fun m m' => hT.exists_linearEquiv_hom m m' n n'
  let S : ∀ m m' : M, ((T.obj m).obj n ⟶ (T.obj m').obj n') ≃ₗ[k] (Fin r → (m ⟶ m')) :=
    fun m m' => (e m m').symm ≪≫ₗ TensorProduct.equivFinsuppOfBasisRight b ≪≫ₗ
      Finsupp.linearEquivFunOnFinite k (m ⟶ m') (Fin r)
  have hS : ∀ {m m' : M} (f : m ⟶ m') (g : n ⟶ n') (i : Fin r),
      S m m' ((T.map f).app n ≫ (T.obj m').map g) i = b.repr g i • f := by
    intro m m' f g i
    rw [← he m m' f g]
    simp [S]
  refine ⟨fun m m' => (S m m').toLinearMap, hS, ?_, ?_, fun m m' => (S m m').injective⟩
  · intro m m' m'' u f i
    change S m m'' (u ≫ (T.map f).app n') i = S m m' u i ≫ f
    induction u using hT.hom_induction with
    | zero => simp
    | pure a g =>
      have h : ((T.map a).app n ≫ (T.obj m').map g) ≫ (T.map f).app n' =
          (T.map (a ≫ f)).app n ≫ (T.obj m'').map g := by
        rw [Category.assoc, (T.map f).naturality g, T.map_comp, NatTrans.comp_app,
          Category.assoc]
      rw [h, hS, hS, Linear.smul_comp]
    | add u u' h h' =>
      simp only [Preadditive.add_comp, map_add, Pi.add_apply, h, h']
  · intro m m' m'' f u i
    change S m m'' ((T.map f).app n ≫ u) i = f ≫ S m' m'' u i
    induction u using hT.hom_induction with
    | zero => simp
    | pure a g =>
      have h : (T.map f).app n ≫ (T.map a).app n ≫ (T.obj m'').map g =
          (T.map (f ≫ a)).app n ≫ (T.obj m'').map g := by
        rw [T.map_comp, NatTrans.comp_app, Category.assoc]
      rw [h, hS, hS, Linear.comp_smul]
    | add u u' h h' =>
      simp only [Preadditive.comp_add, map_add, Pi.add_apply, h, h']

variable {M' : Type (v + 1)} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [IsFiniteAbelian k M']
variable {N' : Type (v + 1)} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [IsFiniteAbelian k N']
variable {P' : Type (v + 1)} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Let `T` and `T'` be Deligne tensor products and let `Γ` be an additive map between
morphisms of pure tensors with `Γ (T (f, g)) = T' (φ f, ψ g)`, for injective linear maps `φ`
and `ψ`. Then `Γ` kills only zero: the tensor product of two injective maps is injective. -/
theorem eq_zero_of_map_eq_zero {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    {T' : M' ⥤ N' ⥤ P'} (hT' : IsDeligneTensorProduct k T') {m m₁ : M} {n n₁ : N}
    {m' m₁' : M'} {n' n₁' : N'} (φ : (m ⟶ m₁) →ₗ[k] (m' ⟶ m₁'))
    (hφ : Function.Injective φ) (ψ : (n ⟶ n₁) →ₗ[k] (n' ⟶ n₁')) (hψ : Function.Injective ψ)
    (Γ : ((T.obj m).obj n ⟶ (T.obj m₁).obj n₁) →+ ((T'.obj m').obj n' ⟶ (T'.obj m₁').obj n₁'))
    (hΓ : ∀ (f : m ⟶ m₁) (g : n ⟶ n₁), Γ ((T.map f).app n ≫ (T.obj m₁).map g) =
      (T'.map (φ f)).app n' ≫ (T'.obj m₁').map (ψ g))
    {u : (T.obj m).obj n ⟶ (T.obj m₁).obj n₁} (hu : Γ u = 0) : u = 0 := by
  obtain ⟨e, he⟩ := hT.exists_linearEquiv_hom m m₁ n n₁
  obtain ⟨e', he'⟩ := hT'.exists_linearEquiv_hom m' m₁' n' n₁'
  obtain ⟨z, rfl⟩ := e.surjective u
  have h : ∀ x, Γ (e x) = e' (TensorProduct.map φ ψ x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => rw [he, hΓ, TensorProduct.map_tmul, he']
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinj : Function.Injective (TensorProduct.map φ ψ) := by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.coe_comp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap ψ hψ).comp
      (Module.Flat.rTensor_preserves_injective_linearMap φ hφ)
  rw [h, LinearEquiv.map_eq_zero_iff] at hu
  have hz : z = 0 := hinj (hu.trans (map_zero _).symm)
  rw [hz, map_zero]

end IsDeligneTensorProduct

end TensorCat
