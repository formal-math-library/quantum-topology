/-
The global dimension of the Müger centre of a braided fusion category.
-/
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.GlobalDim
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.GlobalDimUnit
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# The global dimension of the Müger centre

The Müger centre of a braided fusion category `C` over an algebraically closed field is the
full subcategory `(TensorCat.mugerCenter C).FullSubcategory` of its transparent objects, with
the duals of `C`.

* `TensorCat.isFusion_mugerCenter`: it is a fusion category.
* `TensorCat.globalDim_mugerCenter_of_eq_top`: if every object of `C` is transparent, its
  global dimension is that of `C`.
* `TensorCat.globalDim_mugerCenter_of_hasTrivialMugerCenter`: if the Müger centre of `C` is
  trivial, its global dimension is `1`.
* `TensorCat.squaredNorm_mugerCenter`: the squared norm of a transparent simple object is the
  same in the Müger centre and in `C`.
* `TensorCat.globalDim_mugerCenter_eq_finsum`, `TensorCat.IsRibbon.globalDim_mugerCenter_eq_finsum`:
  the global dimension of the Müger centre is the sum over the classes of transparent simple
  objects of `C` of the squared norm, and, with a ribbon structure, of the square of the
  dimension.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- The Müger centre of a braided fusion category over an algebraically closed field is a
fusion category. -/
theorem isFusion_mugerCenter : IsFusion k (mugerCenter C).FullSubcategory := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  exact IsThickMonoidal.isFusion_fullSubcategory k (mugerCenter C)

variable [RightRigidCategory C]

/-- If every object of a braided fusion category is transparent, the Müger centre has the
global dimension of the category: the inclusion is an equivalence. -/
theorem globalDim_mugerCenter_of_eq_top (h : mugerCenter C = ⊤) :
    globalDim k (mugerCenter C).FullSubcategory = globalDim k C := by
  have := isFusion_mugerCenter k (C := C)
  have : (mugerCenter C).ι.EssSurj :=
    ⟨fun X => ⟨⟨X, by rw [h]; trivial⟩, ⟨Iso.refl _⟩⟩⟩
  have : (mugerCenter C).ι.IsEquivalence := { }
  exact (globalDim_eq_of_equivalence k (mugerCenter C).ι).symm

/-- The Müger centre of a braided fusion category whose only transparent objects are the sums
of copies of the unit object has global dimension `1`: its only simple object is the unit
object. -/
theorem globalDim_mugerCenter_of_hasTrivialMugerCenter (h : HasTrivialMugerCenter C) :
    globalDim k (mugerCenter C).FullSubcategory = 1 := by
  have := isFusion_mugerCenter k (C := C)
  have hs : Simple (𝟙_ C) := simple_unit_of_isSemisimple (k := k)
  refine globalDim_eq_one_of_forall_iso_unit k fun X hX => ?_
  have hX' : Simple X.obj :=
    (SemisimpleAbelian.simple_fullSubcategory_iff k (mugerCenter C) X).1 hX
  obtain ⟨e⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 h X.obj hX' X.property
  exact ⟨(mugerCenter C).isoMk e⟩

/-- The squared norm of a simple object of the Müger centre of a braided fusion category is the
squared norm of the underlying object of the category: a two-sided dual in the category is
one in the Müger centre, with the same traces. -/
theorem squaredNorm_mugerCenter (X : (mugerCenter C).FullSubcategory) [Simple X]
    [Simple X.obj] :
    haveI := isFusion_mugerCenter k (C := C)
    squaredNorm k X = squaredNorm k X.obj := by
  have := isFusion_mugerCenter k (C := C)
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X.obj
  let : ExactPairing (X.objᘁ : C) X.obj := exactPairingCongrRight ψ
  obtain ⟨dL, hL⟩ : ∃ d : k, Pivotal.leftTrace X.obj (X.objᘁ : C) (𝟙 X.obj) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  obtain ⟨dR, hR⟩ : ∃ d : k, Pivotal.rightTrace X.obj (X.objᘁ : C) (𝟙 X.obj) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  let Y : (mugerCenter C).FullSubcategory :=
    ⟨(X.objᘁ : C), centralizer_of_exactPairing X.property⟩
  let : ExactPairing X Y := (mugerCenter C).exactPairingFullSubcategory X Y
  let : ExactPairing Y X := (mugerCenter C).exactPairingFullSubcategory Y X
  have hL' : Pivotal.leftTrace X Y (𝟙 X) = dL • 𝟙 (𝟙_ _) := (mugerCenter C).hom_ext hL
  have hR' : Pivotal.rightTrace X Y (𝟙 X) = dR • 𝟙 (𝟙_ _) := (mugerCenter C).hom_ext hR
  rw [squaredNorm_eq_mul_of_exactPairing k X.obj (X.objᘁ : C) hL hR,
    squaredNorm_eq_mul_of_exactPairing k X Y hL' hR']

/-- The global dimension of the Müger centre of a braided fusion category is the sum of the
squared norms of the transparent simple objects, one for each isomorphism class. -/
theorem globalDim_mugerCenter_eq_finsum :
    globalDim k (mugerCenter C).FullSubcategory =
      ∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, squaredNorm k a.1.out := by
  have := isFusion_mugerCenter k (C := C)
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k (mugerCenter C)
  rw [globalDim_eq_finsum, ← finsum_comp_equiv e]
  refine finsum_congr fun a => ?_
  have hs : Simple a.out.obj :=
    (SemisimpleAbelian.simple_fullSubcategory_iff k (mugerCenter C) a.out).1 inferInstance
  rw [squaredNorm_mugerCenter k a.out]
  exact squaredNorm_eq_of_iso k (he a).some

/-- With a ribbon structure `θ`, the global dimension of the Müger centre of a braided fusion
category is the sum of the squares of the dimensions of the transparent simple objects, one
for each isomorphism class. -/
theorem IsRibbon.globalDim_mugerCenter_eq_finsum {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    globalDim k (mugerCenter C).FullSubcategory =
      ∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, ribbonScalarDim k θ a.1.out ^ 2 := by
  rw [TensorCat.globalDim_mugerCenter_eq_finsum]
  exact finsum_congr fun a => h.squaredNorm_eq k a.1.out

end TensorCat
