/-
Condensing the diagonal boson of two fermions.
-/
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.IsingBraiding
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.LocalModule.FreeMonodromy
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.FourClasses
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.Lemmas.TensorCat.WittGroup.LagrangianCenter
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension
import Canon.TensorCat.WittRelation

/-!
# Condensing the diagonal boson of two fermions

Let `M` and `M'` be non-degenerate braided fusion categories of Frobenius–Perron dimension `4`,
with fermions `f` and `f'`, and `P` a braided Deligne product of the two.  Then `X = f ⊠ f'` is a
boson of order two and `A = 𝟙 ⊕ X` is condensable.  The local `A`-modules `L` are non-degenerate
of dimension `4`, Witt related to `P`, and have a fermion: the free module on `f ⊠ 𝟙`.

* `TensorCat.exists_isWittRelated_of_fermions_of_pointed`: if `a`, `a'` are invertible objects
  odd for the fermions, with self-braidings `ω`, `ω'`, then `L` has one with self-braiding
  `ω * ω'`.
* `TensorCat.exists_isWittRelated_of_ising`: if `M` and `M'` have the Ising fusion rules, `L`
  has an odd invertible object `a`.
* `TensorCat.exists_isWittRelated_self_of_ising`: for `M' = M` the self-braiding `ω` of `a` is a
  primitive eighth root of unity: `ω ^ 4 = -1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Semisimple MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u u₁ u₂ u₃

namespace TensorCat

section Product

variable {k : Type w} [Field k] {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalCategory M] [BraidedCategory M]
  {M' : Type u₂} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalCategory M']
  [BraidedCategory M']
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {T : M × M' ⥤ C} [T.Monoidal]

/-- In a braided Deligne product the braiding of `T (x, y)` with itself is the product of the
scalars of `x` and of `y`. -/
theorem IsProdBraided.braiding_self_obj_eq_smul (hT' : IsProdBraided T)
    (hT : IsDeligneProduct k T) {x : M} {y : M'} {a a' : k}
    (hx : (β_ x x).hom = a • 𝟙 (x ⊗ x)) (hy : (β_ y y).hom = a' • 𝟙 (y ⊗ y)) :
    (β_ (T.obj (x, y)) (T.obj (x, y))).hom = (a * a') • 𝟙 (T.obj (x, y) ⊗ T.obj (x, y)) := by
  have h1 := hT' x x y y
  rw [hx, hy, hT.map_smul_id_smul_id a a' (x ⊗ x) (y ⊗ y), Linear.comp_smul] at h1
  rw [← cancel_mono (Functor.LaxMonoidal.μ T (x, y) (x, y)), ← h1, Linear.smul_comp,
    Category.id_comp]
  exact congrArg _ (Category.comp_id _)

/-- In a braided Deligne product the braiding of `T (x, y)` with itself multiplies a morphism
coming from eigenvectors of the braidings of `x` and `y` by the product of the eigenvalues. -/
theorem IsProdBraided.comp_braiding_self_obj (hT' : IsProdBraided T)
    (hT : IsDeligneProduct k T) {x z : M} {y z' : M'} {s t : k} {g : z ⟶ x ⊗ x}
    {g' : z' ⟶ y ⊗ y} (hg : g ≫ (β_ x x).hom = s • g) (hg' : g' ≫ (β_ y y).hom = t • g') :
    (T.map (Prod.mkHom g g') ≫ δ T (x, y) (x, y)) ≫ (β_ (T.obj (x, y)) (T.obj (x, y))).hom =
      (s * t) • (T.map (Prod.mkHom g g') ≫ δ T (x, y) (x, y)) := by
  have h1 := hT' x x y y
  rw [← cancel_mono (Functor.LaxMonoidal.μ T (x, y) (x, y))]
  simp only [Category.assoc, Linear.smul_comp, Functor.Monoidal.δ_μ]
  rw [← h1, Functor.Monoidal.δ_μ_assoc, ← T.map_comp]
  erw [Category.comp_id]
  exact (congrArg T.map (Prod.ext hg hg')).trans (hT.map_smul_smul s t g g')

end Product

/-- In a fusion category the dimension of a binary direct sum is the sum of the dimensions. -/
private theorem FPdim_binaryBicone (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] {X Y : C}
    (b : BinaryBicone X Y) (hb : b.IsBilimit) : FPdim b.pt = FPdim X + FPdim Y := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hse := FrobeniusPerron.FPdim_shortExact k (ShortComplex.shortExact_of_binaryBicone b hb)
  change FPdim b.pt = FPdim X + FPdim Y at hse
  exact hse

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

section Free

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsFusion k (LocalMod A)]

omit [CharZero k] in
include k in
/-- The free module functor on the centralizer of the algebra preserves dimensions. -/
theorem LocalMod.FPdim_free_of_centralize {V : C} (hV : Centralize V A) :
    FPdim (LocalMod.free A V hV) = FPdim V := by
  have hD : IsFusion k (centralizer fun Y : C => Y = A).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  let _ := IsLocallyFinite.toAbelian k (LocalMod A)
  have := IsLocallyFinite.hasKernels k (centralizer fun Y : C => Y = A).FullSubcategory
  have := preservesFiniteLimits_of_isSemisimple k (LocalMod.freeFunctor (ObjectProperty.ι (centralizer fun Y => Y = A))
      fun d => ObjectProperty.FullSubcategory.property d A rfl)
  have := preservesFiniteColimits_of_isSemisimple k (LocalMod.freeFunctor (ObjectProperty.ι (centralizer fun Y => Y = A))
      fun d => ObjectProperty.FullSubcategory.property d A rfl)
  let d : (centralizer fun Y => Y = A).FullSubcategory := ⟨V, fun Y hY => (show Y = A from hY).symm ▸ hV⟩
  exact (FrobeniusPerron.FPdim_map_obj k k (LocalMod.freeFunctor (ObjectProperty.ι (centralizer fun Y => Y = A))
      fun d => ObjectProperty.FullSubcategory.property d A rfl) d).trans (FPdim_fullSubcategory k _ d)

omit [IsAlgClosed k] [CharZero k] [IsFusion k C] [IsFusion k (LocalMod A)] in
/-- The free module functor preserves the scalar self-braidings. -/
theorem LocalMod.braiding_self_free_of_centralize {V : C} (hV : Centralize V A) {s : k}
    (h : (β_ V V).hom = s • 𝟙 (V ⊗ V)) :
    (β_ (LocalMod.free A V hV) (LocalMod.free A V hV)).hom =
      s • 𝟙 _ :=
  let d : (centralizer fun Y => Y = A).FullSubcategory := ⟨V, fun Y hY => (show Y = A from hY).symm ▸ hV⟩
  map_braiding_self_eq_smul (LocalMod.freeFunctor (ObjectProperty.ι (centralizer fun Y => Y = A))
      fun d => ObjectProperty.FullSubcategory.property d A rfl) (X := d) (ObjectProperty.hom_ext _ h)

omit [IsAlgClosed k] [CharZero k] [IsFusion k C] [IsFusion k (LocalMod A)] in
/-- The free module functor preserves the scalar double braidings. -/
theorem LocalMod.doubleBraiding_free_of_centralize {V W : C} (hV : Centralize V A)
    (hW : Centralize W A) {s : k} (h : (β_ V W).hom ≫ (β_ W V).hom = s • 𝟙 (V ⊗ W)) :
    (β_ (LocalMod.free A V hV) (LocalMod.free A W hW)).hom ≫
      (β_ (LocalMod.free A W hW) (LocalMod.free A V hV)).hom =
      s • 𝟙 _ :=
  let d : (centralizer fun Y => Y = A).FullSubcategory := ⟨V, fun Y hY => (show Y = A from hY).symm ▸ hV⟩
  let d' : (centralizer fun Y => Y = A).FullSubcategory := ⟨W, fun Y hY => (show Y = A from hY).symm ▸ hW⟩
  doubleBraiding_map_eq_smul (LocalMod.freeFunctor (ObjectProperty.ι (centralizer fun Y => Y = A))
      fun d => ObjectProperty.FullSubcategory.property d A rfl) (X := d) (Y := d') (ObjectProperty.hom_ext _ h)

omit [CharZero k] in
include k in
/-- The free module on an invertible object is invertible. -/
theorem LocalMod.isInvertible_free_of_centralize {V : C} (hV : Centralize V A)
    (h : IsInvertible V) : IsInvertible (LocalMod.free A V hV) := by
  rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, LocalMod.FPdim_free_of_centralize k hV]
  exact (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k V).1 h

end Free

section Package

/-- The local modules over a condensable algebra of a non-degenerate braided fusion category are
Witt related to it. -/
theorem isWittRelated_localMod {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (hC : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) : IsWittRelated k C (LocalMod A) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  exact ⟨inferInstance, LocalMod.isFusion_of_isNondegenerate k hC hA, hC,
    LocalMod.hasTrivialMugerCenter k hC hA, DrinfeldCenter (ProjMod A), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, _, inferInstance,
    LocalMod.isDeligneProduct_central_prod_centerLift k hC hA,
    LocalMod.isProdBraided_central_prod_centerLift hA.2.1,
    ProjMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ProjMod.isFusion k hA, IsBraidedEquivalent.refl k _⟩

end Package

section Diagonal

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion k M]
  {M' : Type u₂} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalCategory M']
  [BraidedCategory M'] [IsFusion k M']
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {T : M × M' ⥤ C} [T.Monoidal] (hT : IsDeligneProduct k T) (hT' : IsProdBraided T)
  {f : M} (hf : IsInvertible f) (hff : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f))
  {f' : M'} (hf' : IsInvertible f') (hff' : (β_ f' f').hom = (-1 : k) • 𝟙 (f' ⊗ f'))

include hT hT' hf hff hf' hff' in
/-- **The algebra of the diagonal boson.** It has dimension `2`, every object centralizing
`T (f, f')` centralizes it, and `T (f, f')` maps to it non-trivially. -/
theorem exists_isCondensable_diagonalBoson (e : f ⊗ f ≅ 𝟙_ M) (e' : f' ⊗ f' ≅ 𝟙_ M') :
    ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable k A ∧ FPdim A = 2 ∧
      (∀ V : C, Centralize V (T.obj (f, f')) → Centralize V A) ∧
      ∃ x : T.obj (f, f') ⟶ A, x ≠ 0 := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsFusion.simple_unit k C
  have := IsFusion.simple_unit k M
  have hker := IsLocallyFinite.hasKernels k M
  have hβ : (β_ (T.obj (f, f')) (T.obj (f, f'))).hom = 𝟙 _ := by
    rw [hT'.braiding_self_obj_eq_smul hT hff hff']
    norm_num
  let ε : T.obj (f, f') ⊗ T.obj (f, f') ≅ 𝟙_ C :=
    Functor.Monoidal.μIso T (f, f') (f, f') ≪≫ T.mapIso (Iso.prod e e') ≪≫
      (Functor.Monoidal.εIso T).symm
  have hX : ∀ g : 𝟙_ C ⟶ T.obj (f, f'), g = 0 := fun g => by
    have h0 : ∀ g : 𝟙_ M ⟶ f, g = 0 := fun g => by
      by_contra hg
      have := hf.simple k
      have := isIso_of_hom_simple hg
      exact (isEmpty_fermion_iso_unit k hf hff two_ne_zero).false (asIso g).symm
    have h2 : Functor.OplaxMonoidal.η T ≫ g = 0 :=
      hT.eq_zero_of_left (X := 𝟙_ M) (Y := 𝟙_ M') h0 (Functor.OplaxMonoidal.η T ≫ g)
    rw [← Category.id_comp g, ← Functor.Monoidal.ε_η T, Category.assoc, h2, comp_zero]
  obtain ⟨A, hMon, hComm, hA, b, i, ⟨hb⟩, -, -⟩ := exists_isCondensable_of_boson k
    two_ne_zero _ ε hβ (IsLocallyFinite.exists_eq_smul_id_of_simple k _ inferInstance)
    (id_nonzero _) hX
  refine ⟨A, hMon, hComm, hA, ?_, fun V hV => ?_, b.inr ≫ i.inv, fun h => ?_⟩
  · have hX1 : FPdim (T.obj (f, f')) = 1 := by
      rw [hT.FPdim_map_prod f f', (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k f).1 hf,
        (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k f').1 hf', _root_.mul_one]
    rw [FrobeniusPerron.FPdim_eq_of_iso i, FPdim_binaryBicone k b hb,
      FrobeniusPerron.FPdim_unit k, hX1]
    norm_num
  · have hpt : Centralize b.pt V :=
      Centralize.of_isBilimit (b := b.toBicone) (b.toBiconeIsBilimit.symm hb) fun j => by
        rcases j with _ | _
        · exact centralize_unit_left V
        · exact hV.symm
    exact (hpt.of_iso_left i.symm).symm
  · have h' : b.inr = 0 := by rw [← Category.comp_id b.inr, ← i.inv_hom_id, ← Category.assoc, h,
      zero_comp]
    apply id_nonzero (𝟙_ C)
    have h1 : 𝟙 (T.obj (f, f')) = 0 := by rw [← b.inr_snd, h', zero_comp]
    have h2 : 𝟙 (T.obj (f, f') ⊗ T.obj (f, f')) = 0 := by
      rw [← id_tensorHom_id, h1]
      simp
    rw [← ε.inv_hom_id, ← Category.id_comp ε.hom, h2, zero_comp, comp_zero]

omit [IsAlgClosed k] [CharZero k] [IsFusion k M] [IsFusion k M'] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C] in
include hT hT' in
/-- Objects of scalar double braidings with product `1` give centralizing images. -/
theorem centralize_map_of_smul {x z : M} {y z' : M'} {s t : k} (hst : s * t = 1)
    (h : (β_ x z).hom ≫ (β_ z x).hom = s • 𝟙 (x ⊗ z))
    (h' : (β_ y z').hom ≫ (β_ z' y).hom = t • 𝟙 (y ⊗ z')) :
    Centralize (T.obj (x, y)) (T.obj (z, z')) := by
  have h1 := hT.doubleBraiding_eq_smul hT' h h'
  rw [hst, one_smul] at h1
  exact h1

end Diagonal

section Main

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion k M]
  {M' : Type u₂} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalCategory M']
  [BraidedCategory M'] [IsFusion k M']
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {T : M × M' ⥤ C} [T.Monoidal] (hT : IsDeligneProduct k T) (hT' : IsProdBraided T)
  (hC : HasTrivialMugerCenter C) (h4 : FPdimCat k M = 4) (h4' : FPdimCat k M' = 4)
  {f : M} (hf : IsInvertible f) (hff : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f))
  {f' : M'} (hf' : IsInvertible f') (hff' : (β_ f' f').hom = (-1 : k) • 𝟙 (f' ⊗ f'))

include hT hT' hC h4 h4' hf hff hf' hff' in
/-- **Condensing the diagonal boson of two pointed categories of dimension four.** If `a` and
`a'` are invertible and odd for the fermions `f` and `f'`, with self-braidings `ω` and `ω'`,
then the product is Witt related to a category of dimension `4` with a fermion and an odd
invertible object of self-braiding `ω * ω'`. -/
theorem exists_isWittRelated_of_fermions_of_pointed {a : M} {a' : M'} {ω ω' : k}
    (ha : IsInvertible a) (hfa : (β_ f a).hom ≫ (β_ a f).hom = (-1 : k) • 𝟙 (f ⊗ a))
    (hω : (β_ a a).hom = ω • 𝟙 (a ⊗ a)) (ha' : IsInvertible a')
    (hfa' : (β_ f' a').hom ≫ (β_ a' f').hom = (-1 : k) • 𝟙 (f' ⊗ a'))
    (hω' : (β_ a' a').hom = ω' • 𝟙 (a' ⊗ a')) :
    ∃ (L : Type (v + 1)) (_ : Category.{v} L) (_ : Preadditive L) (_ : Linear k L)
      (_ : MonoidalCategory L) (_ : BraidedCategory L) (_ : IsFusion k L),
      IsWittRelated k C L ∧ FPdimCat k L = 4 ∧
        ∃ F b : L, IsInvertible F ∧ (β_ F F).hom = (-1 : k) • 𝟙 (F ⊗ F) ∧ IsInvertible b ∧
          (β_ F b).hom ≫ (β_ b F).hom = (-1 : k) • 𝟙 (F ⊗ b) ∧
          (β_ b b).hom = (ω * ω') • 𝟙 (b ⊗ b) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := nonempty_tensor_self_iso_unit_of_FPdimCat_eq_four k hf hff ha hfa two_ne_zero h4
  obtain ⟨e'⟩ := nonempty_tensor_self_iso_unit_of_FPdimCat_eq_four k hf' hff' ha' hfa'
    two_ne_zero h4'
  obtain ⟨A, _, _, hA, hA2, hcent, -⟩ :=
    exists_isCondensable_diagonalBoson k hT hT' hf hff hf' hff' e e'
  let _ := IsLocallyFinite.toAbelian k C
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  have hL : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  have hinvT : ∀ {x : M} {y : M'}, IsInvertible x → IsInvertible y →
      IsInvertible (T.obj (x, y)) := fun {x y} hx hy => by
    rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, hT.FPdim_map_prod x y,
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k x).1 hx,
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k y).1 hy, _root_.mul_one]
  have hF : Centralize (T.obj (f, 𝟙_ M')) A := hcent _ (centralize_map_of_smul k hT hT'
    (_root_.mul_one 1) (doubleBraiding_fermion_self k hff)
    (doubleBraiding_swap_of_smul (doubleBraiding_unit_eq_smul k)))
  have hY : Centralize (T.obj (a, a')) A := hcent _ (centralize_map_of_smul k hT hT'
    (show (-1 : k) * -1 = 1 by norm_num) (doubleBraiding_swap_of_smul hfa)
    (doubleBraiding_swap_of_smul hfa'))
  refine ⟨LocalMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hL, isWittRelated_localMod k hC hA, ?_,
    LocalMod.free A _ hF,
    LocalMod.free A _ hY,
    LocalMod.isInvertible_free_of_centralize k hF (hinvT hf IsInvertible.unit), ?_,
    LocalMod.isInvertible_free_of_centralize k hY (hinvT ha ha'), ?_,
    LocalMod.braiding_self_free_of_centralize k hY (hT'.braiding_self_obj_eq_smul hT hω hω')⟩
  · have h := LocalMod.FPdimCat_mul_FPdim_sq k hC hA
    rw [hA2, hT.FPdimCat_eq_mul, h4, h4'] at h
    linarith
  · refine LocalMod.braiding_self_free_of_centralize k hF ?_
    rw [hT'.braiding_self_obj_eq_smul hT hff (show (β_ (𝟙_ M') (𝟙_ M')).hom = (1 : k) • 𝟙 _ by
      rw [one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]), _root_.mul_one]
  · refine LocalMod.doubleBraiding_free_of_centralize k hF hY ?_
    rw [hT.doubleBraiding_eq_smul hT' hfa
      (doubleBraiding_swap_of_smul (doubleBraiding_unit_eq_smul k (f := a'))), _root_.mul_one]

/-- The data of an Ising braiding: a fermion `ψ` and a simple object `σ` of dimension `√2`
absorbing it, with an eigenvector of the self-braiding of `σ` on `𝟙` and on `ψ`. -/
theorem IsIsing.exists_braidingData (h : IsIsing M) :
    ∃ (ψ σ : M) (r r' : k), IsInvertible ψ ∧ (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ) ∧
      Nonempty (ψ ⊗ ψ ≅ 𝟙_ M) ∧
      (β_ ψ σ).hom ≫ (β_ σ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ σ) ∧
      Nonempty (ψ ⊗ σ ≅ σ) ∧ FPdim σ * FPdim σ = 2 ∧ r ≠ 0 ∧ r' ^ 2 = -r ^ 2 ∧
      (∃ g : 𝟙_ M ⟶ σ ⊗ σ, g ≠ 0 ∧ g ≫ (β_ σ σ).hom = r • g) ∧
      ∃ g : ψ ⟶ σ ⊗ σ, g ≠ 0 ∧ g ≫ (β_ σ σ).hom = r' • g := by
  obtain ⟨h1, ψ, σ, hψ, hσ, hψ1, hall, hψψ, hψσ, hσψ', b, ⟨hb⟩, ⟨i⟩⟩ := h
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have hdψ : FPdim ψ = 1 := by
    have hsq : FPdim ψ * FPdim ψ = 1 := by
      rw [← FrobeniusPerron.FPdim_tensor k, FrobeniusPerron.FPdim_eq_of_iso hψψ.some,
        FrobeniusPerron.FPdim_unit k]
    nlinarith [FrobeniusPerron.FPdim_nonneg ψ]
  have hsq : FPdim σ * FPdim σ = 2 := by
    rw [← FrobeniusPerron.FPdim_tensor k, FrobeniusPerron.FPdim_eq_of_iso i,
      FPdim_binaryBicone k b hb, FrobeniusPerron.FPdim_unit k, hdψ]
    norm_num
  have hσ1 : IsEmpty (σ ≅ 𝟙_ M) := ⟨fun e => by
    rw [FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_unit k] at hsq
    norm_num at hsq⟩
  have hσψ : IsEmpty (σ ≅ ψ) := ⟨fun e => by
    rw [FrobeniusPerron.FPdim_eq_of_iso e, hdψ] at hsq
    norm_num at hsq⟩
  obtain ⟨hc, hm, r, r', hr, hr', hg, hg'⟩ := exists_isingBraidingScalars k hψ hσ hψ1 hσ1 hσψ
    hall hψψ hψσ hσψ' ⟨b, ⟨hb⟩, ⟨i⟩⟩
  refine ⟨ψ, σ, r, r', (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k ψ).2 hdψ, hc, hψψ, hm,
    hψσ, hsq, hr, hr', ⟨b.inl ≫ i.inv, fun h0 => ?_, hg _⟩, b.inr ≫ i.inv, fun h0 => ?_, hg' _⟩
  · exact id_nonzero (𝟙_ M) (by
      rw [← b.inl_fst, ← Category.comp_id b.inl, ← i.inv_hom_id, reassoc_of% h0, zero_comp,
        zero_comp])
  · exact id_nonzero ψ (by
      rw [← b.inr_snd, ← Category.comp_id b.inr, ← i.inv_hom_id, reassoc_of% h0, zero_comp,
        zero_comp])

include hT hT' hC h4 h4' hf hff hf' hff' in
/-- **Condensing the diagonal boson of two Ising categories.**  Let the fermions be absorbed by
odd objects `σ` and `σ'` of dimension `√2`, with eigenvalues `r`, `r'` and `s`, `s'` of their
self-braidings.  Then the condensed category has an odd invertible object, and its
self-braiding `ω` has `ω ^ 4 = -1` when `r * s ≠ r' * s'`. -/
theorem exists_isWittRelated_of_isingData (e : f ⊗ f ≅ 𝟙_ M) (e' : f' ⊗ f' ≅ 𝟙_ M')
    {σ : M} (hσ : (β_ f σ).hom ≫ (β_ σ f).hom = (-1 : k) • 𝟙 (f ⊗ σ)) (eσ : f ⊗ σ ≅ σ)
    (hσ2 : FPdim σ * FPdim σ = 2) {σ' : M'}
    (hσ' : (β_ f' σ').hom ≫ (β_ σ' f').hom = (-1 : k) • 𝟙 (f' ⊗ σ'))
    (hσ2' : FPdim σ' * FPdim σ' = 2)
    {r r' s s' : k} {g₁ : 𝟙_ M ⟶ σ ⊗ σ} (hg₁0 : g₁ ≠ 0) (hg₁ : g₁ ≫ (β_ σ σ).hom = r • g₁)
    {g₂ : f ⟶ σ ⊗ σ} (hg₂0 : g₂ ≠ 0) (hg₂ : g₂ ≫ (β_ σ σ).hom = r' • g₂)
    {g₁' : 𝟙_ M' ⟶ σ' ⊗ σ'} (hg₁0' : g₁' ≠ 0) (hg₁' : g₁' ≫ (β_ σ' σ').hom = s • g₁')
    {g₂' : f' ⟶ σ' ⊗ σ'} (hg₂0' : g₂' ≠ 0) (hg₂' : g₂' ≫ (β_ σ' σ').hom = s' • g₂') :
    ∃ (L : Type (v + 1)) (_ : Category.{v} L) (_ : Preadditive L) (_ : Linear k L)
      (_ : MonoidalCategory L) (_ : BraidedCategory L) (_ : IsFusion k L),
      IsWittRelated k C L ∧ FPdimCat k L = 4 ∧
        ∃ (F b : L) (ω : k), IsInvertible F ∧ (β_ F F).hom = (-1 : k) • 𝟙 (F ⊗ F) ∧
          IsInvertible b ∧ (β_ F b).hom ≫ (β_ b F).hom = (-1 : k) • 𝟙 (F ⊗ b) ∧
          (β_ b b).hom = ω • 𝟙 (b ⊗ b) ∧ (r * s ≠ r' * s' → ω ^ 4 = -1) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨A, _, _, hA, hA2, hcent, x, hx⟩ :=
    exists_isCondensable_diagonalBoson k hT hT' hf hff hf' hff' e e'
  let _ := IsLocallyFinite.toAbelian k C
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  have hL : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  let 𝓖 := LocalMod.freeFunctor (centralizer fun Y : C => Y = A).ι fun d => d.property A rfl
  have hX : Centralize (T.obj (f, f')) A := hcent _ (centralize_map_of_smul k hT hT'
    (_root_.mul_one 1) (doubleBraiding_fermion_self k hff) (doubleBraiding_fermion_self k hff'))
  have hF : Centralize (T.obj (f, 𝟙_ M')) A := hcent _ (centralize_map_of_smul k hT hT'
    (_root_.mul_one 1) (doubleBraiding_fermion_self k hff)
    (doubleBraiding_swap_of_smul (doubleBraiding_unit_eq_smul k)))
  have hS : Centralize (T.obj (σ, σ')) A := hcent _ (centralize_map_of_smul k hT hT'
    (show (-1 : k) * -1 = 1 by norm_num) (doubleBraiding_swap_of_smul hσ)
    (doubleBraiding_swap_of_smul hσ'))
  let d : (centralizer fun Y : C => Y = A).FullSubcategory :=
    ⟨_, fun Y hY => (show Y = A from hY).symm ▸ hS⟩
  let d₁ : (centralizer fun Y : C => Y = A).FullSubcategory :=
    ⟨_, fun Y hY => (show Y = A from hY).symm ▸ hF⟩
  let dX : (centralizer fun Y : C => Y = A).FullSubcategory :=
    ⟨_, fun Y hY => (show Y = A from hY).symm ▸ hX⟩
  have hF' : IsInvertible (T.obj (f, 𝟙_ M')) := by
    rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, hT.FPdim_map_prod f (𝟙_ M'),
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k f).1 hf, FrobeniusPerron.FPdim_unit k,
      _root_.mul_one]
  have hFi := LocalMod.isInvertible_free_of_centralize k hF hF'
  have hFF := LocalMod.braiding_self_free_of_centralize k hF (s := (-1 : k)) (by
    rw [hT'.braiding_self_obj_eq_smul hT hff (show (β_ (𝟙_ M') (𝟙_ M')).hom = (1 : k) • 𝟙 _ by
      rw [one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]), _root_.mul_one])
  have hFS := LocalMod.doubleBraiding_free_of_centralize k hF hS (s := (-1 : k)) (by
    rw [hT.doubleBraiding_eq_smul hT' hσ
      (doubleBraiding_swap_of_smul (doubleBraiding_unit_eq_smul k (f := σ'))), _root_.mul_one])
  have hS2 : FPdim (𝓖.obj d) = 2 := by
    change FPdim (LocalMod.free A _ hS) = 2
    rw [LocalMod.FPdim_free_of_centralize k hS, hT.FPdim_map_prod σ σ']
    nlinarith [mul_nonneg (FrobeniusPerron.FPdim_nonneg σ) (FrobeniusPerron.FPdim_nonneg σ')]
  have hL4 : FPdimCat k (LocalMod A) = 4 := by
    have h := LocalMod.FPdimCat_mul_FPdim_sq k hC hA
    rw [hA2, hT.FPdimCat_eq_mul, h4, h4'] at h
    linarith
  obtain ⟨b, hb, hFb⟩ :=
    exists_isInvertible_of_FPdim_eq_two k hFi hFF hFS two_ne_zero hL4 hS2
  obtain ⟨ω, hω⟩ := hb.exists_braiding_self_eq_smul k
  refine ⟨LocalMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hL, isWittRelated_localMod k hC hA, hL4, 𝓖.obj d₁, b, ω, hFi, hFF, hb, hFb, hω,
    fun hrs => ?_⟩
  -- the free module on `σ ⊠ σ'` absorbs the fermion
  let i : d₁ ⊗ d ≅ d := ObjectProperty.isoMk _ (Functor.Monoidal.μIso T (f, 𝟙_ M') (σ, σ') ≪≫
    T.mapIso (Iso.prod eσ (λ_ σ')))
  let i' : 𝓖.obj d₁ ⊗ 𝓖.obj d ≅ 𝓖.obj d := Functor.Monoidal.μIso 𝓖 d₁ d ≪≫ 𝓖.mapIso i
  -- the free module on the boson is the unit module
  have := IsFusion.simple_unit k (LocalMod A)
  have hXinv : IsInvertible (T.obj (f, f')) := by
    rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, hT.FPdim_map_prod f f',
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k f).1 hf,
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k f').1 hf', _root_.mul_one]
  have hXs := (LocalMod.isInvertible_free_of_centralize k hX hXinv).simple k
  obtain ⟨u, hu⟩ : ∃ u : 𝓖.obj dX ⟶ 𝟙_ (LocalMod A), IsIso u := by
    obtain ⟨u, hu⟩ : ∃ u : 𝓖.obj dX ⟶ 𝟙_ (LocalMod A),
        LocalMod.freeGen _ hX ≫ u.1 = x :=
      ⟨LocalMod.freeDesc hX (𝟙_ (LocalMod A)) x, LocalMod.freeGen_freeDesc hX (𝟙_ (LocalMod A)) x⟩
    let _ := IsLocallyFinite.toAbelian k (LocalMod A)
    have : Simple (𝓖.obj dX) := hXs
    refine ⟨u, isIso_of_hom_simple fun h0 => hx ?_⟩
    rw [← hu, h0]
    exact comp_zero
  -- the two eigenvectors
  let φ₀ : 𝟙_ (centralizer fun Y : C => Y = A).FullSubcategory ⟶ d ⊗ d :=
    ObjectProperty.homMk (Functor.LaxMonoidal.ε T ≫ T.map (Prod.mkHom g₁ g₁') ≫ δ T (σ, σ') (σ, σ'))
  let ψ₀ : dX ⟶ d ⊗ d :=
    ObjectProperty.homMk (T.map (Prod.mkHom g₂ g₂') ≫ δ T (σ, σ') (σ, σ'))
  have hφ₀ : φ₀ ≫ (β_ d d).hom = (r * s) • φ₀ := by
    refine ObjectProperty.hom_ext _ ?_
    change (Functor.LaxMonoidal.ε T ≫ T.map _ ≫ δ T _ _) ≫
        (β_ (T.obj (σ, σ')) (T.obj (σ, σ'))).hom =
      (r * s) • (Functor.LaxMonoidal.ε T ≫ T.map _ ≫ δ T _ _)
    rw [Category.assoc, hT'.comp_braiding_self_obj hT hg₁ hg₁', Linear.comp_smul]
  have hψ₀ : ψ₀ ≫ (β_ d d).hom = (r' * s') • ψ₀ :=
    ObjectProperty.hom_ext _ (hT'.comp_braiding_self_obj hT hg₂ hg₂')
  have hne : ∀ {y : M} {y' : M'} (g : y ⟶ σ ⊗ σ) (g' : y' ⟶ σ' ⊗ σ'), g ≠ 0 → g' ≠ 0 →
      T.map (Prod.mkHom g g') ≫ δ T (σ, σ') (σ, σ') ≠ 0 := by
    intro y y' g g' hg hg' h0
    obtain ⟨E, hE⟩ := hT.exists_homEquiv y (σ ⊗ σ) y' (σ' ⊗ σ')
    have h1 : T.map (Prod.mkHom g g') = 0 := by
      refine (cancel_mono (δ T (σ, σ') (σ, σ'))).1 ?_
      exact h0.trans zero_comp.symm
    exact TensorProduct.tmul_ne_zero_of_field hg hg'
      (E.map_eq_zero_iff.mp ((hE g g').trans h1))
  have hfree : ∀ {z w : (centralizer fun Y : C => Y = A).FullSubcategory} (g : z ⟶ w),
      g ≠ 0 → 𝓖.map g ≠ 0 := by
    have : IsFusion k (centralizer fun Y : C => Y = A).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k _
    have := faithful_of_monoidal k 𝓖 (id_nonzero (𝟙_ (LocalMod A)))
    exact fun {z w} g hg h => hg (𝓖.map_injective (h.trans (𝓖.map_zero _ _).symm))
  have hφ0 : φ₀ ≠ 0 := fun h => hne g₁ g₁' hg₁0 hg₁0' (by
    have h' : Functor.LaxMonoidal.ε T ≫ T.map (Prod.mkHom g₁ g₁') ≫ δ T (σ, σ') (σ, σ') = 0 :=
      congrArg InducedCategory.Hom.hom h
    rw [← cancel_epi (Functor.LaxMonoidal.ε T), h', comp_zero])
  have hψ0 : ψ₀ ≠ 0 := fun h => hne g₂ g₂' hg₂0 hg₂0' (congrArg InducedCategory.Hom.hom h)
  have key : ∀ {z : (centralizer fun Y : C => Y = A).FullSubcategory}
      (w : 𝟙_ (LocalMod A) ≅ 𝓖.obj z) (g : z ⟶ d ⊗ d) (c : k), g ≫ (β_ d d).hom = c • g →
      g ≠ 0 → (w.hom ≫ 𝓖.map g ≫ δ 𝓖 d d) ≫ (β_ (𝓖.obj d) (𝓖.obj d)).hom =
        c • (w.hom ≫ 𝓖.map g ≫ δ 𝓖 d d) ∧ w.hom ≫ 𝓖.map g ≫ δ 𝓖 d d ≠ 0 := by
    intro z w g c hg hg0
    refine ⟨?_, fun h0 => hfree g hg0 ?_⟩
    · have hb : δ 𝓖 d d ≫ (β_ (𝓖.obj d) (𝓖.obj d)).hom = 𝓖.map (β_ d d).hom ≫ δ 𝓖 d d := by
        rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
          Category.comp_id]
      simp only [Category.assoc]
      rw [hb, ← 𝓖.map_comp_assoc, hg, 𝓖.map_smul, Linear.smul_comp, Linear.comp_smul]
    · rw [← cancel_epi w.hom, comp_zero, ← Category.comp_id (w.hom ≫ 𝓖.map g),
        ← Functor.Monoidal.δ_μ 𝓖 d d, Category.assoc, reassoc_of% h0, zero_comp]
  obtain ⟨hφ, hφn⟩ := key (Functor.Monoidal.εIso 𝓖) φ₀ _ hφ₀ hφ0
  obtain ⟨hψ, hψn⟩ := key (asIso u).symm ψ₀ _ hψ₀ hψ0
  exact pow_four_eq_neg_one_of_eigenvectors k hFi hFF hFS hb hFb hω two_ne_zero hL4 hS2 i' hrs
    hφn hψn hφ hψ

omit h4 h4' hf hff hf' hff' in
include hT hT' hC in
/-- **Condensing two Ising categories gives a pointed one.** -/
theorem exists_isWittRelated_of_ising (hI : IsIsing M) (hI' : IsIsing M') :
    ∃ (L : Type (v + 1)) (_ : Category.{v} L) (_ : Preadditive L) (_ : Linear k L)
      (_ : MonoidalCategory L) (_ : BraidedCategory L) (_ : IsFusion k L),
      IsWittRelated k C L ∧ FPdimCat k L = 4 ∧
        ∃ (F b : L) (ω : k), IsInvertible F ∧ (β_ F F).hom = (-1 : k) • 𝟙 (F ⊗ F) ∧
          IsInvertible b ∧ (β_ F b).hom ≫ (β_ b F).hom = (-1 : k) • 𝟙 (F ⊗ b) ∧
          (β_ b b).hom = ω • 𝟙 (b ⊗ b) := by
  obtain ⟨ψ, σ, r, r', h1, h2, ⟨e⟩, h3, ⟨eσ⟩, h5, -, -, ⟨g₁, a1, a2⟩, g₂, a3, a4⟩ :=
    hI.exists_braidingData k
  obtain ⟨ψ', σ', s, s', h1', h2', ⟨e'⟩, h3', -, h5', -, -, ⟨g₁', b1, b2⟩, g₂', b3, b4⟩ :=
    hI'.exists_braidingData k
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, i₆, hW, hd, F, b, ω, c1, c2, c3, c4, c5, -⟩ :=
    exists_isWittRelated_of_isingData k hT hT' hC ((isIsing_iff_FPdimCat_eq_four k).1 hI).1
      ((isIsing_iff_FPdimCat_eq_four k).1 hI').1 h1 h2 h1' h2' e e' h3 eσ h5 h3' h5' a1 a2 a3 a4
      b1 b2 b3 b4
  exact ⟨L, i₁, i₂, i₃, i₄, i₅, i₆, hW, hd, F, b, ω, c1, c2, c3, c4, c5⟩

omit h4 h4' hf hff hf' hff' in
include hC in
/-- **The square of an Ising category.** It is Witt related to a category of dimension `4` with
a fermion and an odd invertible object whose self-braiding is a primitive eighth root of
unity. -/
theorem exists_isWittRelated_self_of_ising {T : M × M ⥤ C} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hT' : IsProdBraided T) (hI : IsIsing M) :
    ∃ (L : Type (v + 1)) (_ : Category.{v} L) (_ : Preadditive L) (_ : Linear k L)
      (_ : MonoidalCategory L) (_ : BraidedCategory L) (_ : IsFusion k L),
      IsWittRelated k C L ∧ FPdimCat k L = 4 ∧
        ∃ (F b : L) (ω : k), IsInvertible F ∧ (β_ F F).hom = (-1 : k) • 𝟙 (F ⊗ F) ∧
          IsInvertible b ∧ (β_ F b).hom ≫ (β_ b F).hom = (-1 : k) • 𝟙 (F ⊗ b) ∧
          (β_ b b).hom = ω • 𝟙 (b ⊗ b) ∧ ω ^ 4 = -1 := by
  obtain ⟨ψ, σ, r, r', h1, h2, ⟨e⟩, h3, ⟨eσ⟩, h5, hr, hrr, ⟨g₁, a1, a2⟩, g₂, a3, a4⟩ :=
    hI.exists_braidingData k
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, i₆, hW, hd, F, b, ω, c1, c2, c3, c4, c5, c6⟩ :=
    exists_isWittRelated_of_isingData k hT hT' hC ((isIsing_iff_FPdimCat_eq_four k).1 hI).1
      ((isIsing_iff_FPdimCat_eq_four k).1 hI).1 h1 h2 h1 h2 e e h3 eσ h5 h3 h5 a1 a2 a3 a4
      a1 a2 a3 a4
  refine ⟨L, i₁, i₂, i₃, i₄, i₅, i₆, hW, hd, F, b, ω, c1, c2, c3, c4, c5, c6 fun h => hr ?_⟩
  have h2r : (2 : k) * r ^ 2 = 0 := by linear_combination h + hrr
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h2r).resolve_left two_ne_zero)

end Main

end TensorCat
