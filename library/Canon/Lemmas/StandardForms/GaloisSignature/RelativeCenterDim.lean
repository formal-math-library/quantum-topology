/-
The global dimension of a relative centre over super vector spaces.
-/
import Canon.Lemmas.ModularExtension.Minimal.CentralizingDimension
import Canon.Lemmas.ModularExtension.MinimalModular
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.StandardForms.GaloisSignature.SuperProductDim
import Canon.TensorCat.SuperWitt

/-!
# The global dimension of a relative centre over super vector spaces

Let `A` be a fusion category over `ℂ` with a braided linear functor `s` from super vector spaces
to its Drinfeld centre whose composite with the forgetful functor is full and faithful.  The
image of `s` has dimension `2`, and in a category with trivial Müger centre the dimensions of a
fusion subcategory and of its centralizer multiply to that of the category; so twice the global
dimension of the relative centre is `(dim A)²` (Drinfeld, Gelaki, Nikshych, Ostrik, Theorems 2.5
and 3.10).  No pivotal structure is used.

* `StandardForms.GaloisSignature.globalDim_eq_sum_image`: the dimension of the source of a linear
  monoidal full embedding as a sum over the simple objects of its image.
* `StandardForms.GaloisSignature.globalDim_superVec`: super vector spaces have dimension `2`.
* `StandardForms.GaloisSignature.two_mul_globalDim_relativeCenter`: the dimension of the relative
  centre.
* `StandardForms.GaloisSignature.exists_two_mul_globalDim_eq_sq`: the same for a category that is
  a relative centre up to equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u u₁ u₂

namespace StandardForms.GaloisSignature

section Image

variable (k : Type) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion k C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [RightRigidCategory M] [IsFusion k M]

open Classical in
/-- The global dimension of a fusion category is the sum of the squared norms of the simple
objects in its image under a monoidal linear full embedding. -/
theorem globalDim_eq_sum_image [Fintype (TensorCat.SimpleClass M)] (ι : C ⥤ M) [ι.Monoidal]
    [ι.Additive] [ι.Linear k] [ι.Full] [ι.Faithful] :
    globalDim k C = ∑ a ∈ Finset.univ.filter (fun a : TensorCat.SimpleClass M => ι.essImage a.out),
      squaredNorm k a.out := by
  have hfin : Finite (TensorCat.SimpleClass C) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have := IsLocallyFinite.hasKernels k C
  have hCfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hs : ∀ X : C, Simple X → Simple (ι.obj X) := fun X _ => simple_map_of_fullyFaithful k ι X
  let f : TensorCat.SimpleClass C → TensorCat.SimpleClass M := fun a =>
    TensorCat.SimpleClass.mk (h := hs a.out inferInstance) (ι.obj a.out)
  have hf : ∀ a, Nonempty ((f a).out ≅ ι.obj a.out) := fun a =>
    have := hs a.out inferInstance
    TensorCat.SimpleClass.nonempty_out_mk_iso _
  have hinj : Function.Injective f := fun a b h => by
    obtain ⟨i⟩ := hf a
    obtain ⟨j⟩ := hf b
    exact TensorCat.SimpleClass.eq_of_nonempty_out_iso
      ⟨ι.preimageIso (i.symm ≪≫ eqToIso (congrArg TensorCat.SimpleClass.out h) ≪≫ j)⟩
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun a _ => f a) (fun a _ => ?_) (fun a _ b _ h => hinj h)
    (fun w hw => ?_) fun a _ => ?_
  · obtain ⟨i⟩ := hf a
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.out, ⟨i.symm⟩⟩
  · obtain ⟨V, ⟨e⟩⟩ := (Finset.mem_filter.1 hw).2
    have hV : Simple V := simple_of_finrank_end_eq_one k V (by
      rw [(LinearEquiv.ofBijective (ι.mapLinearMap k (X := V) (Y := V))
        ⟨ι.map_injective, ι.map_surjective⟩).finrank_eq, (Linear.homCongr k e e).finrank_eq]
      have := IsLocallyFinite.hasKernels k M
      have hMfin := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
      exact finrank_endomorphism_simple_eq_one k w.out)
    obtain ⟨i⟩ := hf (TensorCat.SimpleClass.mk V)
    obtain ⟨t⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso V
    exact ⟨TensorCat.SimpleClass.mk V, Finset.mem_univ _,
      TensorCat.SimpleClass.eq_of_nonempty_out_iso ⟨i ≪≫ ι.mapIso t ≪≫ e⟩⟩
  · have := hs a.out inferInstance
    obtain ⟨i⟩ := hf a
    rw [squaredNorm_eq_of_iso k i, squaredNorm_map_eq k ι a.out]

end Image

/-- The super vector spaces over `ℂ` have global dimension `2`, for any choice of duals. -/
theorem globalDim_superVec [RightRigidCategory (SuperVec ℂ).1] :
    globalDim ℂ (SuperVec ℂ).1 = 2 := by
  have := SuperVec.isFusion ℂ
  exact (globalDim_eq_of_rightRigidCategory ℂ _ _).trans VecG.globalDim_sVec

variable {A : Type u} [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [RightRigidCategory A] [IsFusion ℂ A]
  (s : (SuperVec ℂ).1 ⥤ DrinfeldCenter A) [s.Braided] [s.Additive] [s.Linear ℂ]
  [(s ⋙ DrinfeldCenter.forget A).Full] [(s ⋙ DrinfeldCenter.forget A).Faithful]

omit [RightRigidCategory A] [s.Braided] [s.Additive] [s.Linear ℂ]
  [(s ⋙ DrinfeldCenter.forget A).Full] [(s ⋙ DrinfeldCenter.forget A).Faithful] in
/-- The relative centre is a fusion category. -/
theorem isFusion_relativeCenter :
    IsFusion ℂ (IsSuperWittEquivalent.relativeCenter s).FullSubcategory := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DrinfeldCenter A)
  exact IsThickMonoidal.isFusion_fullSubcategory ℂ (centralizer s.essImage)

/-- Twice the global dimension of the relative centre of a fusion category over super vector
spaces is the square of the global dimension of the category. -/
theorem two_mul_globalDim_relativeCenter
    [RightRigidCategory (IsSuperWittEquivalent.relativeCenter s).FullSubcategory] :
    2 * globalDim ℂ (IsSuperWittEquivalent.relativeCenter s).FullSubcategory =
      globalDim ℂ A ^ 2 := by
  classical
  have hK := isFusion_relativeCenter s
  have hS := SuperVec.isFusion ℂ
  let _ : RigidCategory (SuperVec ℂ).1 := IsMultitensor.rigidCategory ℂ _
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨hrig⟩ := IsMultitensor.rigid (k := ℂ) (C := DrinfeldCenter A)
  let _ : RightRigidCategory (DrinfeldCenter A) := hrig.toRightRigidCategory
  have hfin : Finite (TensorCat.SimpleClass (DrinfeldCenter A)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (TensorCat.SimpleClass (DrinfeldCenter A)) := Fintype.ofFinite _
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DrinfeldCenter A)
  have : s.Faithful := Functor.Faithful.of_comp s (DrinfeldCenter.forget A)
  have : s.Full := Functor.Full.of_comp_faithful s (DrinfeldCenter.forget A)
  have hM : HasTrivialMugerCenter (DrinfeldCenter A) := by
    let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
    exact DrinfeldCenter.hasTrivialMugerCenter_of_isFusion (C := A) ℂ inferInstance
  have : HasFiniteBiproducts (SuperVec ℂ).1 := IsLocallyFinite.hasFiniteBiproducts ℂ _
  let _ := IsLocallyFinite.toAbelian ℂ (SuperVec ℂ).1
  let _ := IsLocallyFinite.toAbelian ℂ (DrinfeldCenter A)
  have hT : IsThickMonoidal s.essImage := isThickMonoidal_essImage s
  have key := sum_squaredNorm_mul_sum_centralizer ℂ hM s.essImage
  rw [← globalDim_eq_sum_image ℂ s, globalDim_superVec,
    globalDim_drinfeldCenter_eq_sq ℂ A] at key
  let ι := (IsSuperWittEquivalent.relativeCenter s).ι
  have himage : ι.essImage = centralizer s.essImage := by
    ext X
    constructor
    · rintro ⟨Y, ⟨e⟩⟩
      exact centralizer_of_iso e Y.property
    · exact fun h => ⟨⟨X, h⟩, ⟨Iso.refl _⟩⟩
  rw [← key, globalDim_eq_sum_image ℂ ι, himage]

variable {Z : Type u} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [RightRigidCategory Z]

omit [MonoidalPreadditive A] [MonoidalLinear ℂ A] [RightRigidCategory A] [IsFusion ℂ A] in
/-- A category that is the relative centre of a fusion category over super vector spaces has half
the square of a totally positive number as its global dimension. -/
theorem exists_two_mul_globalDim_eq_sq [IsFusion ℂ Z] {f : (SuperVec ℂ).1 ⥤ Z} [f.Braided]
    (h : IsSuperWittEquivalent.IsRelativeCenter ℂ f) :
    ∃ a : ℂ, IsTotallyPositiveB a ∧ 2 * globalDim ℂ Z = a ^ 2 := by
  obtain ⟨A, _, _, _, _, _, _, s, _, F, _, hA, _, _, _, _, ⟨⟨hFa, hFl, -⟩, hF⟩, -⟩ := h
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  refine ⟨globalDim ℂ A, isTotallyPositive_globalDim ℂ A, ?_⟩
  have hK := isFusion_relativeCenter s
  let _ : RigidCategory (IsSuperWittEquivalent.relativeCenter s).FullSubcategory :=
    IsMultitensor.rigidCategory ℂ _
  rw [← globalDim_eq_of_equivalence ℂ F, two_mul_globalDim_relativeCenter s]

end StandardForms.GaloisSignature
