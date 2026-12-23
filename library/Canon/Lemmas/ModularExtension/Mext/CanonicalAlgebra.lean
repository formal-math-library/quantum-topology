import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Separable
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Swap
import Canon.Lemmas.TensorCat.RevBraided
import Canon.TensorCat.Condensable
import Canon.TensorCat.ProdBraided

/-!
# The canonical algebra of a braided fusion category in a product of two extensions

Let `B` be a braided fusion category over `ℂ`, let `ι : B ⥤ N` and `ι' : B ⥤ N'` be braided
linear functors to braided linear monoidal categories, and let `T : N × N' ⥤ P` be a monoidal
functor of two variables that is braided for the product of the *reverse* braiding of `N` and
the braiding of `N'` (for instance the functor to the Deligne product of `N` with the reverse
braiding and `N'`).

* `TensorCat.RevBraided.toRev`: a functor to `N`, as a functor to `N` with the reverse braiding.
* `TensorCat.CanonicalAlgebra.pairFunctor ι ι' T`: the functor `(a, b) ↦ T (ι a, ι' b)` from
  `B × B` to `P`; it is monoidal, linear in each variable, and braided for the reverse braiding
  of the first factor and the braiding of the second one.
* `TensorCat.canonicalAlgebra ι ι' T`: the object `⨁ₓ T (ι x*, ι' x)` of `P`, the sum being
  over the classes of simple objects of `B`.  It is an algebra
  (`TensorCat.canonicalAlgebra.monObj`), commutative
  (`TensorCat.canonicalAlgebra.isCommMonObj`) and separable
  (`TensorCat.canonicalAlgebra.isSeparableAlgebra`): these are the results of
  `Canon.Lemmas.TensorCat.CanonicalAlgebra` for the functor `pairFunctor ι ι' T` and the
  family of the representatives of the simple objects.

The hypotheses that `T` exhibits a Deligne product and that it is braided for the product
braiding are taken as `Fact`s, so that the algebra structure is an instance.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

universe v₁ v u₁ u₂ u₃ u₄

namespace TensorCat

namespace RevBraided

variable {B : Type u₁} [Category.{v₁} B] {N : Type u₂} [Category.{v} N] (F : B ⥤ N)

/-- A functor `F : B ⥤ N`, as a functor to the category `N` with the reverse braiding. -/
def toRev : B ⥤ RevBraided N :=
  F

instance [F.Full] : (toRev F).Full :=
  inferInstanceAs F.Full

instance [Preadditive B] [Preadditive N] [F.Additive] : (toRev F).Additive :=
  inferInstanceAs F.Additive

variable [MonoidalCategory B] [MonoidalCategory N]

instance [F.Monoidal] : (toRev F).Monoidal :=
  inferInstanceAs F.Monoidal

/-- A braided functor `F : B ⥤ N` carries the inverse of the braiding of `B`, with the factors
exchanged, to the reverse braiding of `N`. -/
theorem μ_toRev_comp_map_braiding_inv [BraidedCategory B] [BraidedCategory N] [F.Braided]
    (a a' : B) :
    μ (toRev F) a a' ≫ (toRev F).map (β_ a' a).inv =
      (β_ ((toRev F).obj a) ((toRev F).obj a')).hom ≫ μ (toRev F) a' a := by
  have h := Functor.LaxBraided.braided (F := F) a' a
  change μ F a a' ≫ F.map (β_ a' a).inv =
    (@BraidedCategory.braiding N _ _ _ (F.obj a') (F.obj a)).inv ≫ μ F a' a
  rw [Iso.eq_inv_comp, ← reassoc_of% h, ← F.map_comp, Iso.hom_inv_id, F.map_id,
    Category.comp_id]

end RevBraided

namespace CanonicalAlgebra

section Pair

variable {B : Type u₁} [Category.{v₁} B] {N : Type u₂} [Category.{v} N]
  {N' : Type u₃} [Category.{v} N'] {P : Type u₄} [Category.{v} P]
  (ι : B ⥤ N) (ι' : B ⥤ N') (T : RevBraided N × N' ⥤ P)

/-- The functor `(a, b) ↦ T (ι a, ι' b)` of two variables. -/
def pairFunctor : B × B ⥤ P :=
  (RevBraided.toRev ι).prod ι' ⋙ T

variable [MonoidalCategory B] [MonoidalCategory N] [MonoidalCategory N'] [MonoidalCategory P]
  [ι.Monoidal] [ι'.Monoidal] [T.Monoidal]

instance : (pairFunctor ι ι' T).Monoidal :=
  inferInstanceAs ((RevBraided.toRev ι).prod ι' ⋙ T).Monoidal

end Pair

section Braided

variable {B : Type u₁} [Category.{v₁} B] {N : Type u₂} [Category.{v} N]
  {N' : Type u₃} [Category.{v} N'] {P : Type u₄} [Category.{v} P]
  [MonoidalCategory B] [MonoidalCategory N] [MonoidalCategory N'] [MonoidalCategory P]
  [BraidedCategory B] [BraidedCategory N] [BraidedCategory N'] [BraidedCategory P]
  (ι : B ⥤ N) (ι' : B ⥤ N') {T : RevBraided N × N' ⥤ P} [ι.Braided] [ι'.Braided] [T.Monoidal]

/-- The functor `(a, b) ↦ T (ι a, ι' b)` is braided for the reverse braiding of its first
variable and the braiding of its second variable, when `ι` and `ι'` are braided and `T` is
braided for the product braiding of `N` with the reverse braiding and `N'`. -/
theorem μ_pairFunctor_comp_emap_braiding (hb : IsProdBraided T) (a a' b b' : B) :
    μ (pairFunctor ι ι' T) (a, b) (a', b') ≫
        emap (pairFunctor ι ι' T) (β_ a' a).inv (β_ b b').hom =
      (β_ ((pairFunctor ι ι' T).obj (a, b)) ((pairFunctor ι ι' T).obj (a', b'))).hom ≫
        μ (pairFunctor ι ι' T) (a', b') (a, b) := by
  have h1 := RevBraided.μ_toRev_comp_map_braiding_inv ι a a'
  have h2 := Functor.LaxBraided.braided (F := ι') b b'
  have h3 := hb ((RevBraided.toRev ι).obj a) ((RevBraided.toRev ι).obj a') (ι'.obj b)
    (ι'.obj b')
  have key : Prod.mkHom (μ (RevBraided.toRev ι) a a') (μ ι' b b') ≫
      Prod.mkHom ((RevBraided.toRev ι).map (β_ a' a).inv) (ι'.map (β_ b b').hom) =
      Prod.mkHom (β_ ((RevBraided.toRev ι).obj a) ((RevBraided.toRev ι).obj a')).hom
        (β_ (ι'.obj b) (ι'.obj b')).hom ≫
        Prod.mkHom (μ (RevBraided.toRev ι) a' a) (μ ι' b' b) := by
    change Prod.mkHom (_ ≫ _) (_ ≫ _) = Prod.mkHom (_ ≫ _) (_ ≫ _)
    rw [h1, h2]
  change (μ T ((RevBraided.toRev ι).obj a, ι'.obj b) ((RevBraided.toRev ι).obj a', ι'.obj b') ≫
      T.map (Prod.mkHom (μ (RevBraided.toRev ι) a a') (μ ι' b b'))) ≫
      T.map (Prod.mkHom ((RevBraided.toRev ι).map (β_ a' a).inv) (ι'.map (β_ b b').hom)) =
    (β_ (T.obj ((RevBraided.toRev ι).obj a, ι'.obj b))
        (T.obj ((RevBraided.toRev ι).obj a', ι'.obj b'))).hom ≫
      μ T ((RevBraided.toRev ι).obj a', ι'.obj b') ((RevBraided.toRev ι).obj a, ι'.obj b) ≫
      T.map (Prod.mkHom (μ (RevBraided.toRev ι) a' a) (μ ι' b' b))
  rw [Category.assoc, ← T.map_comp, key, T.map_comp, reassoc_of% h3]

end Braided


section Linear

variable {k : Type*} [Field k] {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear k N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear k P]
  (ι : B ⥤ N) [ι.Additive] [ι.Linear k] (ι' : B ⥤ N') [ι'.Additive] [ι'.Linear k]
  {T : RevBraided N × N' ⥤ P}

/-- The functor `(a, b) ↦ T (ι a, ι' b)` is linear in each variable when `ι` and `ι'` are
linear and `T` exhibits a Deligne product. -/
theorem isBilinear_pairFunctor (hT : IsDeligneProduct k T) :
    IsBilinear (pairFunctor ι ι' T) k where
  map_add_left {A' B' Z W} a a' b := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((RevBraided.toRev ι).obj A')
      ((RevBraided.toRev ι).obj B') (ι'.obj Z) (ι'.obj W)
    change T.map (Prod.mkHom (ι.map (a + a')) (ι'.map b)) = _
    rw [ι.map_add]
    exact map_add_left_of_tmul e.toLinearMap he _ _ _
  map_add_right {A' B' Z W} a b b' := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((RevBraided.toRev ι).obj A')
      ((RevBraided.toRev ι).obj B') (ι'.obj Z) (ι'.obj W)
    change T.map (Prod.mkHom (ι.map a) (ι'.map (b + b'))) = _
    rw [ι'.map_add]
    exact map_add_right_of_tmul e.toLinearMap he _ _ _
  map_smul_left {A' B' Z W} c a b := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((RevBraided.toRev ι).obj A')
      ((RevBraided.toRev ι).obj B') (ι'.obj Z) (ι'.obj W)
    change T.map (Prod.mkHom (ι.map (c • a)) (ι'.map b)) = _
    rw [ι.map_smul]
    exact map_smul_left_of_tmul e.toLinearMap he _ _ _
  map_smul_right {A' B' Z W} c a b := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((RevBraided.toRev ι).obj A')
      ((RevBraided.toRev ι).obj B') (ι'.obj Z) (ι'.obj W)
    change T.map (Prod.mkHom (ι.map a) (ι'.map (c • b))) = _
    rw [ι'.map_smul]
    exact map_smul_right_of_tmul e.toLinearMap he _ _ _

end Linear

end CanonicalAlgebra

section Algebra

open CanonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal]

/-- The classes of simple objects of a fusion category over `ℂ` form a finite type. -/
@[instance_reducible]
noncomputable def CanonicalAlgebra.fintypeSimpleClass (B : Type u₁) [Category.{v₁} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [IsFusion ℂ B] :
    Fintype (SimpleClass B) :=
  @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian ℂ B)

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

/-- **The canonical algebra** of a braided fusion category `B` in the product of two
categories `N`, `N'` to which it maps: the object `⨁ₓ T (ι x*, ι' x)` of `P`, the sum being
over the representatives `x` of the classes of simple objects of `B`, where
`T : N × N' ⥤ P` is a functor of two variables. -/
noncomputable def canonicalAlgebra : P :=
  coendObj (pairFunctor ι ι' T) (fun c : SimpleClass B => c.out)
    (fun c : SimpleClass B => (c.out)ᘁ)

/-- The multiplication and the unit of the canonical algebra, when `T` exhibits `P` as the
Deligne product: the multiplication is given on the summands `x`, `y` by the canonical
morphism of `y ⊗ x` and the braiding of `B`. -/
noncomputable instance canonicalAlgebra.monObj [Fact (IsDeligneProduct ℂ T)] :
    MonObj (canonicalAlgebra ι ι' T) :=
  CanonicalAlgebra.monObj (pairFunctor ι ι' T) (fun c : SimpleClass B => (c.out)ᘁ)
    (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance)

/-- The canonical algebra is commutative, when `T` is braided for the product of the reverse
braiding of `N` and the braiding of `N'`. -/
instance canonicalAlgebra.isCommMonObj [Fact (IsDeligneProduct ℂ T)]
    [Fact (IsProdBraided T)] : IsCommMonObj (canonicalAlgebra ι ι' T) :=
  CanonicalAlgebra.isCommMonObj (fun c : SimpleClass B => (c.out)ᘁ)
    (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance)
    (fun a a' b b' => μ_pairFunctor_comp_emap_braiding ι ι' Fact.out a a' b b')

omit [BraidedCategory P] in
/-- **The canonical algebra is separable.**  The section of the multiplication is the
multiplication by the sum over the simple objects `x` of the coevaluations of `x`, weighted by
one of the two dimensions of `x`; the sum of the squared norms of the simple objects of `B` is
not zero. -/
theorem canonicalAlgebra.isSeparableAlgebra [MonoidalLinear ℂ P]
    [Fact (IsDeligneProduct ℂ T)] : IsSeparableAlgebra (canonicalAlgebra ι ι' T) := by
  classical
  have hC : IsFusion ℂ B := inferInstance
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ B))) := hC.unit_end
  have hsimple : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  let X : SimpleClass B → B := fun c => c.out
  let X' : SimpleClass B → B := fun c => (c.out)ᘁ
  let ψ : ∀ a : SimpleClass B, a.out ≅ ((a.outᘁ : B)ᘁ : B) := fun a =>
    (nonempty_iso_rightDual_rightDual ℂ a.out).some
  refine CanonicalAlgebra.isSeparableAlgebra X' (isBilinear_pairFunctor ι ι' Fact.out)
    (isSplitSemisimple_out ℂ inferInstance)
    ⟨SimpleClass.mk (𝟙_ B), SimpleClass.nonempty_out_mk_iso (𝟙_ B)⟩
    (fun i => SimpleClass.id_out_ne_zero i)
    (fun i => endScalar ℂ (η_ (X i) (X' i) ≫ (β_ (X' i) (X i)).inv ≫ ε_ (X i) (X' i)))
    (fun i => endScalar ℂ (η_ (X i) (X' i) ≫ (β_ (X i) (X' i)).hom ≫ ε_ (X i) (X' i)))
    (fun i => (endScalar_smul_id_eq hunit _).symm) (fun i => (endScalar_smul_id_eq hunit _).symm)
    ?_
  have key := sum_endScalar_quantumTrace_mul_ne_zero ℂ ψ
  intro h0
  apply key
  rw [← h0]
  refine Finset.sum_congr rfl fun a _ => ?_
  let _ : ExactPairing (X' a) (X a) := BraidedCategory.exactPairing_swap (X a) (X' a)
  rw [endScalar_quantumTrace_mul_eq_trace_mul ℂ (Iso.refl a.out) (ψ a) (Y₂ := X' a), mul_comm]
  congr 2
  · rw [leftTrace, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact Category.assoc _ _ _
  · rw [rightTrace, id_whiskerRight, Category.id_comp]
    rfl

end Algebra

end TensorCat
