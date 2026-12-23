import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.ModularExtension.Sixteen.Structure
import Canon.Lemmas.TensorCat.LocalModule.BosonCentralize
import Canon.Lemmas.TensorCat.LocalModule.FreeFullyFaithful
import Canon.Lemmas.TensorCat.ProdBraidedUnit

/-!
# The diagonal condensation of two minimal extensions of `sVec` is a minimal extension

Let `ι : sVec ⥤ M` and `ι' : sVec ⥤ K` be minimal extensions of super vector spaces,
`T : M × K ⥤ P` a Deligne product that is braided for the product braiding, and `A` the
condensable algebra on `𝟙 ⊕ T (ι f, ι' f)`.  The free module functor `c ↦ T (ι c, 𝟙) ⊗ A`
embeds `sVec` in the local `A`-modules.

* `TensorCat.IsDeligneProduct.freeFunctor_full_and_faithful`: the free module functor is full
  and faithful, for any full and faithful `ι` from any category: a module map between free
  modules is a morphism `T (ι c, 𝟙) ⟶ T (ι c', 𝟙) ⊗ A`, the second summand of `A` receives no
  non-zero morphism and `c ↦ T (ι c, 𝟙)` is full and faithful.
* `TensorCat.Sixteen.isMinimalExtension_freeFunctor`: the free module functor is a minimal
  extension of `sVec` as soon as the local modules have trivial Müger centre and the
  centralizer of the image of `sVec` is that image.
-/

universe w v v₄ u₁ u₂ u₃ u₄

namespace TensorCat

open CategoryTheory MonoidalCategory Limits MonObj

section FullyFaithful

variable {k : Type w} [Field k] {B : Type u₄} [Category.{v₄} B]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  {K : Type u₂} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] {T : M × K ⥤ P} [T.Monoidal]

/-- Let `T : M × K ⥤ P` be a Deligne product and `A` a commutative algebra of `P` on a direct
sum of the unit object and `T (X₁, Y₁)`, with unit the inclusion of the first summand, where
no non-zero morphism goes from the unit object of `K` to `Y₁` and the endomorphisms of that
unit object are the scalars.  For a full and faithful functor `ι : B ⥤ M` such that the objects
`T (ι c, 𝟙)` centralize `A`, the free module functor `c ↦ T (ι c, 𝟙) ⊗ A` to the local
`A`-modules is full and faithful. -/
theorem IsDeligneProduct.freeFunctor_full_and_faithful (hT : IsDeligneProduct k T) (ι : B ⥤ M)
    [ι.Full] [ι.Faithful] (hK : ∀ g : 𝟙_ K ⟶ 𝟙_ K, ∃ a : k, g = a • 𝟙 (𝟙_ K))
    (hK0 : 𝟙 (𝟙_ K) ≠ 0) {X₁ : M} {Y₁ : K} (hY : ∀ g : 𝟙_ K ⟶ Y₁, g = 0) {A : P} [MonObj A]
    [IsCommMonObj A] (h : ∀ c : B, Centralize (T.obj (ι.obj c, 𝟙_ K)) A)
    (b : BinaryBicone (𝟙_ P) (T.obj (X₁, Y₁))) (hb : b.IsBilimit) (e : A ≅ b.pt)
    (hη : η[A] ≫ e.hom = b.inl) :
    (LocalMod.freeFunctor (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h).Full ∧
      (LocalMod.freeFunctor (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h).Faithful := by
  have := hT.full_prod'_const_comp ι (𝟙_ K) hK
  have := hT.faithful_prod'_const_comp ι (𝟙_ K) hK0
  refine LocalMod.freeFunctor_full_and_faithful_of_binaryBicone _ h b hb e hη fun d d' q => ?_
  have h0 : ∀ g : 𝟙_ K ⟶ 𝟙_ K ⊗ Y₁, g = 0 := fun g => by
    rw [← Category.comp_id g, ← (λ_ Y₁).hom_inv_id, ← Category.assoc, hY (g ≫ (λ_ Y₁).hom),
      zero_comp]
  have hq : q ≫ Functor.LaxMonoidal.μ T (ι.obj d', 𝟙_ K) (X₁, Y₁) = 0 :=
    hT.eq_zero_of_forall_right_eq_zero (X := ι.obj d) (X' := ι.obj d' ⊗ X₁) h0 _
  rw [← cancel_mono (Functor.LaxMonoidal.μ T (ι.obj d', 𝟙_ K) (X₁, Y₁)), hq, zero_comp]

end FullyFaithful

namespace Sixteen

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {T : M × K ⥤ P} [T.Monoidal]

/-- **The diagonal condensation of two minimal extensions of `sVec` is a minimal extension.**
Let `ι : sVec ⥤ M` and `ι' : sVec ⥤ K` be minimal extensions of super vector spaces,
`T : M × K ⥤ P` a Deligne product that is braided for the product braiding, and `A` a
condensable algebra on a direct sum of the unit object and `X = T (ι f, ι' f)`, with unit the
inclusion of the unit object and multiplication on `X ⊗ X` an isomorphism `X ⊗ X ≅ 𝟙` followed
by the unit, that the objects `T (ι c, 𝟙)` centralize.  If the category of local `A`-modules
has trivial Müger centre and the centralizer in it of the free modules `T (ι c, 𝟙) ⊗ A` consists
of the objects isomorphic to these free modules, then the free module functor
`c ↦ T (ι c, 𝟙) ⊗ A` is a minimal extension of `sVec`. -/
theorem isMinimalExtension_freeFunctor (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T) (A : P) [MonObj A] [IsCommMonObj A]
    (h : ∀ c : SVec.1, Centralize (T.obj (ι.obj c, 𝟙_ K)) A) (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl)
    (φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
      T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A])
    (hM : HasTrivialMugerCenter (LocalMod A))
    (hc : centralizer ((mugerCenter SVec.1).map (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h)) =
      (LocalMod.freeFunctor
        (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h).essImage) :
    letI := Functor.constUnitMonoidalB SVec.1 (D := K)
    letI := prodConstCompBraided ι T hT'
    IsMinimalExtension (LocalMod.freeFunctor
      (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h) := by
  have := hι.isFusion
  have := hι'.isFusion
  have hP : IsFusion ℂ P := hT.isFusion
  have := hι.additive
  have := hι.linear
  have := hι.full
  have := hι.faithful
  let _ := Functor.constUnitMonoidalB SVec.1 (D := K)
  let _ := prodConstCompBraided ι T hT'
  have hadd := hT.additive_prod'_const_comp ι (𝟙_ K)
  have hlin := hT.linear_prod'_const_comp ι (𝟙_ K)
  have hs : Simple (𝟙_ K) := IsFusion.simple_unit ℂ K
  obtain ⟨hfull, hfaith⟩ := hT.freeFunctor_full_and_faithful ι
    (fun g => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ _ hs g) (id_nonzero _)
    hι'.hom_unit_fermion_eq_zero h b hb e hη
  exact
    { isFusion := LocalMod.isFusion_of_binaryBicone ℂ A hA b e hb φ hφ
      hasTrivialMugerCenter := hM
      additive := inferInstance
      linear := inferInstance
      full := hfull
      faithful := hfaith
      centralizer_map_mugerCenter := hc }

end Sixteen

end TensorCat
