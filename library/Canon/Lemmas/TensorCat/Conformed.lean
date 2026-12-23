import Canon.Lemmas.CraneYetter.TracePairing
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.SMatrixRightRigid
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.Conformed

/-!
# The value of the Hopf link and conformed categories

Lemmas on `TensorCat.hopfValue`, the value `b = ∑_{s,t} dim(s) dim(t) S_{s,t}` of the Hopf link
labelled by `ω_C`, and on the conditions `TensorCat.IsThreeConformed` and
`TensorCat.IsFourConformed` of Crane, Kauffman and Yetter.

* The value is a finite double sum, can be computed on any complete family of pairwise
  non-isomorphic simple objects, and does not depend on the choice of the duals.
* In a pre-modular category whose simple objects have only scalar endomorphisms, no simple object
  has dimension `0`.
* In a modular category over an algebraically closed field, `b = N = a₊ a₋ ≠ 0`, so the
  category is 3-conformed and 4-conformed.
* Over an algebraically closed field of characteristic zero the two Gauss sums vanish
  together, so `a₊ ≠ 0` suffices for being 3-conformed.
* For finite-dimensional vector spaces with the trivial twist, `a₊ = a₋ = b = N = 1`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section Field

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

variable {k} in
/-- In a pre-modular category the value of the Hopf link is the sum
`∑ d(s) d(t) S_{s,t}` over the pairs of classes of simple objects. -/
theorem IsPremodular.hopfValue_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    hopfValue k θ = hopfValueAux k θ :=
  if_pos h

variable {k} in
/-- The value of the Hopf link is `0` when the category with its automorphism `θ` is not
pre-modular. -/
theorem hopfValue_of_not_isPremodular {θ : 𝟭 C ≅ 𝟭 C} (h : ¬ IsPremodular k θ) :
    hopfValue k θ = 0 :=
  if_neg h

/-- With finitely many classes of simple objects, the sum `∑ d(s) d(t) S_{s,t}` is a finite
double sum. -/
theorem hopfValueAux_eq_sum [Fintype (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) :
    hopfValueAux k θ = ∑ a : SimpleClass C, ∑ b : SimpleClass C,
      ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out * sMatrix k θ a b := by
  rw [hopfValueAux, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

/-- With finitely many classes of simple objects, the value of the Hopf link of a pre-modular
category is the finite double sum `∑ d(s) d(t) S_{s,t}`. -/
theorem IsPremodular.hopfValue_eq_sum [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) :
    hopfValue k θ = ∑ a : SimpleClass C, ∑ b : SimpleClass C,
      ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out * sMatrix k θ a b := by
  rw [h.hopfValue_eq, hopfValueAux_eq_sum]

/-- The entry of the S-matrix at the classes of two simple objects is the trace of their
double braiding, whatever the chosen representatives. -/
theorem sMatrix_mk_mk (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) [Simple X] [Simple Y] :
    sMatrix k θ (SimpleClass.mk X) (SimpleClass.mk Y) = endScalar k (sPairing θ X Y) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso Y
  exact congrArg (endScalar k) (sPairing_congr θ e e')

/-- The sum `∑ d(s) d(t) S_{s,t}` on a finite system of representatives of the simple objects:
a family of simple objects, pairwise non-isomorphic and containing an isomorphic copy of every
simple object. -/
theorem hopfValueAux_eq_sum_of_complete {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (θ : 𝟭 C ≅ 𝟭 C) :
    hopfValueAux k θ = ∑ i, ∑ j, ribbonScalarDim k θ (S i) * ribbonScalarDim k θ (S j) *
      endScalar k (sPairing θ (S i) (S j)) := by
  have hd : ∀ i, ribbonScalarDim k θ (SimpleClass.mk (S i)).out = ribbonScalarDim k θ (S i) :=
    fun i => by
      obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S i)
      exact ribbonScalarDim_eq_of_iso k θ e
  rw [hopfValueAux, ← finsum_comp_equiv
    ((SimpleClass.equivOfComplete S hinj hsurj).prodCongr
      (SimpleClass.equivOfComplete S hinj hsurj)),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ribbonScalarDim k θ (SimpleClass.mk (S i)).out *
    ribbonScalarDim k θ (SimpleClass.mk (S j)).out *
      sMatrix k θ (SimpleClass.mk (S i)) (SimpleClass.mk (S j)) = _
  rw [hd, hd, sMatrix_mk_mk]

/-- The value of the Hopf link of a pre-modular category on a finite system of representatives
of the simple objects. -/
theorem IsPremodular.hopfValue_eq_sum_of_complete {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    hopfValue k θ = ∑ i, ∑ j, ribbonScalarDim k θ (S i) * ribbonScalarDim k θ (S j) *
      endScalar k (sPairing θ (S i) (S j)) := by
  rw [h.hopfValue_eq, hopfValueAux_eq_sum_of_complete k S hinj hsurj θ]

variable {k} in
/-- In a pre-modular category whose simple objects have only scalar endomorphisms, the dimension of
a simple object is not zero. -/
theorem IsPremodular.ribbonScalarDim_ne_zero_of_isSimpleObject {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) (hE : ∀ X : C, Simple X → IsSimpleObject k X) (X : C) [Simple X] :
    ribbonScalarDim k θ X ≠ 0 := by
  have := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have hs : ∀ Y : C, Simple Y → ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y := fun Y _ =>
    exists_eq_smul_id_of_surjective_algebraMap (hE Y inferInstance).2
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (X ⊗ (Xᘁ : C))
  exact CraneYetter.ribbonScalarDim_ne_zero_of_decomposition IsTensor.unit_end θ
    SimpleClass.homOrthogonal_out (fun a => hs a.out inferInstance) SimpleClass.id_out_ne_zero e X
    (hs X inferInstance) (id_nonzero X) D

/-- A category is 3-conformed exactly when it is pre-modular, the endomorphisms of its simple
objects are the scalars and its two Gauss sums `a₊` and `a₋` are not zero. -/
theorem isThreeConformed_iff (θ : 𝟭 C ≅ 𝟭 C) :
    IsThreeConformed k θ ↔ IsPremodular k θ ∧ (∀ X : C, Simple X → IsSimpleObject k X) ∧
      gaussSum k θ 1 ≠ 0 ∧ gaussSum k θ (-1) ≠ 0 := by
  refine ⟨fun h => ⟨h.1, h.3.out, h.2 1, h.2 (-1)⟩, fun ⟨h, hE, h1, h2⟩ => ?_⟩
  have := Fact.mk hE
  exact ⟨h, fun ε => (Int.units_eq_one_or ε).elim (fun e => e ▸ h1) fun e => e ▸ h2⟩

/-- A category is 4-conformed exactly when it is pre-modular, the endomorphisms of its simple
objects are the scalars and its values `b` and `N` are not zero. -/
theorem isFourConformed_iff (θ : 𝟭 C ≅ 𝟭 C) :
    IsFourConformed k θ ↔ IsPremodular k θ ∧ (∀ X : C, Simple X → IsSimpleObject k X) ∧
      hopfValue k θ ≠ 0 ∧ premodularDim k θ ≠ 0 :=
  ⟨fun h => ⟨h.1, h.3.out, h.2⟩, fun ⟨h, hE, h'⟩ => have := Fact.mk hE; ⟨h, h'⟩⟩

end Field

section RightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The value of the Hopf link does not depend on the choice of the duals. -/
theorem hopfValue_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @hopfValue k _ C _ _ _ _ _ r₁ θ = @hopfValue k _ C _ _ _ _ _ r₂ θ := by
  have hA : @hopfValueAux k _ C _ _ _ _ _ r₁ θ = @hopfValueAux k _ C _ _ _ _ _ r₂ θ := by
    unfold hopfValueAux
    simp only [ribbonScalarDim_eq_of_rightRigid k r₁ r₂, sMatrix_eq_of_rightRigid k r₁ r₂]
  by_cases h : @IsPremodular k _ C _ _ _ _ _ r₁ θ
  · have h' := (isPremodular_iff_of_rightRigid k r₁ r₂ θ).1 h
    unfold hopfValue
    rw [if_pos h, if_pos h', hA]
  · have h' := fun h₂ => h ((isPremodular_iff_of_rightRigid k r₁ r₂ θ).2 h₂)
    unfold hopfValue
    rw [if_neg h, if_neg h']

/-- Being 3-conformed does not depend on the choice of the duals. -/
theorem isThreeConformed_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsThreeConformed k _ C _ _ _ _ _ r₁ θ ↔ @IsThreeConformed k _ C _ _ _ _ _ r₂ θ := by
  simp only [isThreeConformed_iff, isPremodular_iff_of_rightRigid k r₁ r₂ θ,
    gaussSum_eq_of_rightRigid k r₁ r₂ θ]

/-- Being 4-conformed does not depend on the choice of the duals. -/
theorem isFourConformed_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsFourConformed k _ C _ _ _ _ _ r₁ θ ↔ @IsFourConformed k _ C _ _ _ _ _ r₂ θ := by
  rw [isFourConformed_iff, isFourConformed_iff, isPremodular_iff_of_rightRigid k r₁ r₂ θ,
    hopfValue_eq_of_rightRigid k r₁ r₂ θ, premodularDim_eq_of_rightRigid k r₁ r₂ θ]

end RightRigid

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- Over an algebraically closed field the endomorphisms of the simple objects of a locally finite
category are the scalars. -/
instance [IsLocallyFinite k C] : Fact (∀ X : C, Simple X → IsSimpleObject k X) :=
  ⟨fun X _ => IsLocallyFinite.bijective_algebraMap_end k X⟩

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a modular category over an algebraically closed field the value of the Hopf link
labelled by `ω_C` is the dimension of the category: `b = N`. -/
theorem IsModular.hopfValue_eq_premodularDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    hopfValue k θ = premodularDim k θ := by
  classical
  have := h.1.1
  obtain ⟨hfin, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass C)
  have hkill := fun w => h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k) w
  rw [h.1.hopfValue_eq_sum, Finset.sum_comm]
  have h1 : ∀ b : SimpleClass C, ∑ a : SimpleClass C,
      ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out * sMatrix k θ a b =
        if b = SimpleClass.unit k C then premodularDim k θ else 0 := by
    intro b
    have h2 : ∑ a : SimpleClass C,
        ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out * sMatrix k θ a b =
          ribbonScalarDim k θ b.out *
            ∑ a : SimpleClass C, ribbonScalarDim k θ a.out * sMatrix k θ a b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h2, hkill b]
    split_ifs with hb
    · rw [hb, ribbonScalarDim_unit_out k θ h.1.2.1, one_mul]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_ite_eq' Finset.univ (SimpleClass.unit k C),
    if_pos (Finset.mem_univ _)]

/-- A modular category over an algebraically closed field is 3-conformed: the product of its
Gauss sums is its dimension, which is not zero. -/
theorem IsModular.isThreeConformed {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    IsThreeConformed k θ := by
  have := h.1.1
  have hN := h.premodularDim_ne_zero k
  rw [← h.gaussSum_mul_gaussSum k] at hN
  exact (isThreeConformed_iff k θ).2
    ⟨h.1, Fact.out, left_ne_zero_of_mul hN, right_ne_zero_of_mul hN⟩

/-- A modular category over an algebraically closed field is 4-conformed: the value of the Hopf
link is its dimension, which is not zero. -/
theorem IsModular.isFourConformed {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    IsFourConformed k θ := by
  have := h.1.1
  exact ⟨h.1, by rw [h.hopfValue_eq_premodularDim k]; exact h.premodularDim_ne_zero k,
    h.premodularDim_ne_zero k⟩

end Modular

section CharZero

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a pre-modular category over an algebraically closed field of characteristic zero the two
Gauss sums vanish together: they are exchanged by the complex conjugation of the maximal
cyclotomic subfield. -/
theorem IsPremodular.gaussSum_neg_ne_zero_iff {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (ε : ℤˣ) :
    gaussSum k θ (-ε) ≠ 0 ↔ gaussSum k θ ε ≠ 0 := by
  have hz := h.cyclotomicConj_gaussSum k ε
    (z := ⟨gaussSum k θ ε, h.gaussSum_mem_maxCyclotomic k ε⟩) rfl
  rw [← hz, Ne, Ne, ZeroMemClass.coe_eq_zero, map_eq_zero_iff _ (cyclotomicConj k).injective,
    ← ZeroMemClass.coe_eq_zero]

/-- Over an algebraically closed field of characteristic zero, a pre-modular category is
3-conformed as soon as its Gauss sum `a₊` is not zero. -/
theorem isThreeConformed_iff_of_charZero (θ : 𝟭 C ≅ 𝟭 C) :
    IsThreeConformed k θ ↔ IsPremodular k θ ∧ gaussSum k θ 1 ≠ 0 := by
  rw [isThreeConformed_iff]
  refine and_congr_right fun h => ⟨fun h' => h'.2.1, fun h' => ?_⟩
  have := h.1
  exact ⟨Fact.out, h', (h.gaussSum_neg_ne_zero_iff k 1).2 h'⟩

end CharZero

section Vec

variable (k : Type u) [Field k]

/-- The endomorphisms of a simple finite-dimensional vector space are the scalars. -/
instance : Fact (∀ V : FGModuleCat.{u} k, Simple V → IsSimpleObject k V) :=
  ⟨fun V _ => (fgModuleCat_bijective_algebraMap_end_iff V).2
    (fgModuleCat_finrank_eq_one_of_simple V)⟩

/-- Finite-dimensional vector spaces with the trivial twist form a pre-modular category. -/
theorem fgModuleCat_isPremodular_refl : IsPremodular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  (fgModuleCat_isModular_refl k).1

/-- Both Gauss sums of finite-dimensional vector spaces with the trivial twist are `1`. -/
theorem fgModuleCat_gaussSum_refl (ε : ℤˣ) :
    gaussSum k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ε = 1 := by
  let _ := fgModuleCatSimpleClassUnique k
  rw [(fgModuleCat_isPremodular_refl k).gaussSum_eq, gaussSumAux, finsum_unique]
  have h1 : twistScalar k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
      (default : SimpleClass (FGModuleCat.{u} k)).out = 1 :=
    endScalar_id k (id_nonzero (default : SimpleClass (FGModuleCat.{u} k)).out)
  have h2 : ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
      (default : SimpleClass (FGModuleCat.{u} k)).out = 1 := by
    rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl,
      fgModuleCat_finrank_simpleClass_out, Nat.cast_one]
  rw [h1, h2, one_zpow, one_pow, one_mul]

/-- The value of the Hopf link for finite-dimensional vector spaces with the trivial twist is
`1`. -/
theorem fgModuleCat_hopfValue_refl : hopfValue k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  let _ := fgModuleCatSimpleClassUnique k
  rw [(fgModuleCat_isPremodular_refl k).hopfValue_eq, hopfValueAux_eq_sum, Fintype.sum_unique,
    Fintype.sum_unique]
  have h2 : ∀ a : SimpleClass (FGModuleCat.{u} k),
      ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out = 1 := fun a => by
    rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl,
      fgModuleCat_finrank_simpleClass_out, Nat.cast_one]
  have h3 : ∀ a b : SimpleClass (FGModuleCat.{u} k),
      sMatrix k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a b = 1 := fun a b => by
    change endScalar k (sPairing _ a.out b.out) = 1
    rw [fgModuleCat_endScalar_sPairing_refl, fgModuleCat_finrank_simpleClass_out,
      fgModuleCat_finrank_simpleClass_out, Nat.cast_one, one_mul]
  rw [h2, h3, one_mul, one_mul]

/-- The dimension of the category of finite-dimensional vector spaces is `1`. -/
theorem fgModuleCat_premodularDim_refl :
    premodularDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  let _ := fgModuleCatSimpleClassUnique k
  rw [(fgModuleCat_isPremodular_refl k).premodularDim_eq, premodularDimAux, finsum_unique,
    ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_finrank_simpleClass_out,
    Nat.cast_one, one_pow]

end Vec

end TensorCat
