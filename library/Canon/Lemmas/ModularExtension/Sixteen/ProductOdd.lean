import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.ModularExtension.Sixteen.ProductMinimal
import Canon.Lemmas.TensorCat.LocalModule.FreeMonodromy

/-!
# A local module that is odd for the diagonal condensation

Let `ι : sVec ⥤ M` and `ι' : sVec ⥤ K` be minimal extensions of super vector spaces,
`T : M × K ⥤ P` a Deligne product that is braided for the product braiding, and `A` the
algebra on `𝟙 ⊕ T (ι f, ι' f)`.  The free module functor `c ↦ T (ι c, 𝟙) ⊗ A` sends the
fermion to a local `A`-module; this file exhibits a local module that does not centralize it,
which is what makes the Müger centre of the local modules trivial.

* `TensorCat.IsMinimalExtension.exists_simple_isOdd`: a minimal extension of `sVec` has an odd
  simple object.
* `TensorCat.Sixteen.exists_localMod_not_centralize`: for odd simple objects `a` of `M` and
  `a'` of `K`, the free module on `T (a, a')` is local and does not centralize the free module
  on `T (ι f, 𝟙)`.
-/

universe u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits MonObj

namespace Sixteen

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {T : M × K ⥤ P} [T.Monoidal]

/-- A minimal extension of super vector spaces has an odd simple object. -/
theorem _root_.TensorCat.IsMinimalExtension.exists_simple_isOdd (hι : IsMinimalExtension ι) :
    ∃ a : M, Simple a ∧ IsOdd ι a := by
  have := hι.isFusion
  have := hι.simple_fermion
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  obtain ⟨a, ha, hoa⟩ :=
    exists_simple_anticentralize e hι.isEmpty_fermion_iso_unit hι.hasTrivialMugerCenter
  exact ⟨a, ha, (isOdd_iff_anticentralize a).2 hoa⟩

/-- **A local module that does not centralize the fermion of the diagonal condensation.**  Let
`ι : sVec ⥤ M` and `ι' : sVec ⥤ K` be minimal extensions of super vector spaces,
`T : M × K ⥤ P` a Deligne product that is braided for the product braiding, and `A` a
commutative algebra on a direct sum of the unit object and `T (ι f, ι' f)`, with unit the
inclusion of the unit object, that the objects `T (ι c, 𝟙)` centralize.  For odd simple objects
`a` of `M` and `a'` of `K`, the object `T (a, a')` centralizes `A`, and the free local module
`T (a, a') ⊗ A` does not centralize the free module `T (ι f, 𝟙) ⊗ A` on the fermion. -/
theorem exists_localMod_not_centralize (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T) (A : P) [MonObj A] [IsCommMonObj A]
    (h : ∀ c : SVec.1, Centralize (T.obj (ι.obj c, 𝟙_ K)) A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl) :
    ∃ L : LocalMod A, ¬Centralize ((LocalMod.freeFunctor
      (Functor.prod' ι ((Functor.const SVec.1).obj (𝟙_ K)) ⋙ T) h).obj SVec.fermion) L := by
  have := hι.isFusion
  have := hι'.isFusion
  have hP : IsFusion ℂ P := hT.isFusion
  obtain ⟨a, ha, hoa⟩ := hι.exists_simple_isOdd
  obtain ⟨a', ha', hoa'⟩ := hι'.exists_simple_isOdd
  rw [isOdd_iff_anticentralize] at hoa hoa'
  -- `T (a, a')` centralizes `A`
  have hX : Centralize (T.obj (a, a')) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)) := by
    have h1 := hT.doubleBraiding_eq_smul hT' (doubleBraiding_symm_of_smul hoa)
      (doubleBraiding_symm_of_smul hoa')
    rw [show ((-1 : ℂ) * -1) = 1 by norm_num, one_smul] at h1
    exact h1
  have hpt : Centralize b.pt (T.obj (a, a')) :=
    Centralize.of_isBilimit (b.toBiconeIsBilimit.symm hb) fun j => by
      rcases j with _ | _
      · exact centralize_unit_left _
      · exact hX.symm
  have hW : Centralize (T.obj (a, a')) A := (hpt.of_iso_left e.symm).symm
  refine ⟨LocalMod.free A (T.obj (a, a')) hW, fun hc => ?_⟩
  -- the underlying objects centralize each other
  have hc' : Centralize (T.obj (ι.obj SVec.fermion, 𝟙_ K)) (T.obj (a, a') ⊗ A) :=
    (LocalMod.centralize_free_iff (h SVec.fermion) (LocalMod.free A (T.obj (a, a')) hW)).1 hc
  -- `T (a, a')` is a retract of `T (a, a') ⊗ A`
  have hr : Retract (T.obj (a, a')) (T.obj (a, a') ⊗ A) :=
    { i := (ρ_ _).inv ≫ T.obj (a, a') ◁ η[A]
      r := T.obj (a, a') ◁ (e.hom ≫ b.fst) ≫ (ρ_ _).hom
      retract := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hη, b.inl_fst,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id] }
  have hc'' : Centralize (T.obj (ι.obj SVec.fermion, 𝟙_ K)) (T.obj (a, a')) :=
    (hc'.symm.of_retract hr).symm
  -- but their double braiding is `-1`
  have hu : (β_ (𝟙_ K) a').hom ≫ (β_ a' (𝟙_ K)).hom = (1 : ℂ) • 𝟙 (𝟙_ K ⊗ a') := by
    rw [one_smul]
    exact centralize_unit_left a'
  have h2 := hT.doubleBraiding_eq_smul hT' hoa hu
  rw [show (β_ (T.obj (ι.obj SVec.fermion, 𝟙_ K)) (T.obj (a, a'))).hom ≫
      (β_ (T.obj (a, a')) (T.obj (ι.obj SVec.fermion, 𝟙_ K))).hom = 𝟙 _ from hc'', _root_.mul_one,
    neg_smul, one_smul] at h2
  have h3 : 𝟙 (T.obj (ι.obj SVec.fermion, 𝟙_ K) ⊗ T.obj (a, a')) = 0 := by
    have h4 : (2 : ℂ) • 𝟙 (T.obj (ι.obj SVec.fermion, 𝟙_ K) ⊗ T.obj (a, a')) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have hs1 : Simple (T.obj (ι.obj SVec.fermion, 𝟙_ K)) :=
    hT.simple_obj hι.simple_fermion (IsFusion.simple_unit ℂ K)
  have hs2 : Simple (T.obj (a, a')) := hT.simple_obj ha ha'
  exact not_isZero_tensor_of_isFusion (k := ℂ) (Simple.not_isZero _) (Simple.not_isZero _)
    ((IsZero.iff_id_eq_zero _).2 h3)

end Sixteen

end TensorCat
