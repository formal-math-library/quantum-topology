/-
The group of non-degenerate braided fusion categories modulo Drinfeld centres.
-/
import Canon.Lemmas.TensorCat.WittGroup.CenterCancellation
import Canon.Lemmas.TensorCat.WittGroup.ClassMonoid
import Canon.TensorCat.FusionCenter
import Canon.TensorCat.Witt
import Canon.TensorCat.WittRelation

/-!
# The group of classes modulo Drinfeld centres

The classes of non-degenerate braided fusion categories modulo those of Drinfeld centres form a
group, as the centres cancel and the product of a category with its reverse is a centre.  Both
descriptions of Witt equivalence are equality in this group
(Davydov–Müger–Nikshych–Ostrik 2013, §5.1–§5.3).

This holds over every algebraically closed field `k` of characteristic zero that fits into the
universe of the morphisms, as it does whenever there is a fusion category over `k`
(`TensorCat.NondegenerateBraidedFusionCat.small`).

* `TensorCat.NondegenerateBraidedFusionCat.BraidedClass.mem_centers_of_mul_mem`: cancellation;
* `TensorCat.NondegenerateBraidedFusionCat.WittClass k`, `wittClass`: the group and the class map;
* `TensorCat.NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittRelated`,
  `TensorCat.NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent`: the two descriptions
  of its equality.
-/

open CategoryTheory MonoidalCategory

universe w v

noncomputable section

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory
  isFusion_obj monoidalPreadditive_obj monoidalLinear_obj

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C D P : NondegenerateBraidedFusionCat.{w, v} k}

omit [IsAlgClosed k] [CharZero k] in
/-- The field fits into the universe of the morphisms of a fusion category over it: its elements
are the endomorphisms of the unit object. -/
theorem small (C : NondegenerateBraidedFusionCat.{w, v} k) : Small.{v} k :=
  small_of_injective (isFusion_obj C).unit_end.1

/-- The category `C` with the reversed braiding, as a non-degenerate braided fusion category. -/
protected def reverse (C : NondegenerateBraidedFusionCat.{w, v} k) :
    NondegenerateBraidedFusionCat.{w, v} k :=
  ⟨RevBraided C.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, RevBraided.hasTrivialMugerCenter_iff.2 (hasTrivialMugerCenter_obj C)⟩

omit [IsAlgClosed k] [CharZero k] in
/-- A member of `NondegenerateBraidedFusionCat k` is a centre exactly when it is braided
equivalent to the centre of a fusion category. -/
theorem isCenter_iff_isFusionCenter : IsCenter P ↔ IsFusionCenter k P.Obj := by
  constructor
  · rintro ⟨A, a, p, l, m, mp, ml, hA, pA, lA, hI, hE⟩
    obtain rfl := hI.preadditive_eq
    obtain rfl := hI.linear_eq
    exact ⟨A, a, p, l, m, mp, ml, hA, hE⟩
  · rintro ⟨A, a, p, l, m, mp, ml, hA, hE⟩
    exact ⟨A, a, p, l, m, mp, ml, hA, inferInstance, inferInstance,
      DrinfeldCenter.isInherited k A, hE⟩

variable [Small.{v} k]

namespace BraidedClass

/-- **Centres cancel.** -/
theorem mem_centers_of_mul_mem {x t : BraidedClass.{w, v} k} (h : x * t ∈ centers k)
    (ht : t ∈ centers k) : x ∈ centers k := by
  obtain ⟨X, rfl⟩ := mk_surjective x
  obtain ⟨Z, rfl, hZ⟩ := ht
  obtain ⟨P, hP⟩ := exists_isProduct X Z
  rw [mk_mul_mk_eq_iff.2 hP, mk_mem_centers_iff, isCenter_iff_isFusionCenter] at h
  rw [mk_mem_centers_iff, isCenter_iff_isFusionCenter]
  rw [isCenter_iff_isFusionCenter] at hZ
  obtain ⟨A, _, _, _, _, _, _, hA, hPA⟩ := h
  obtain ⟨B, _, _, _, _, _, _, hB, hZB⟩ := hZ
  have : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k (DrinfeldCenter B) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := hP.exists_braided_pair
  have hdim : FPdimCat k X.Obj * FPdimCat k B ^ 2 = FPdimCat k A ^ 2 := by
    rw [← DrinfeldCenter.FPdimCat_eq_sq k, ← DrinfeldCenter.FPdimCat_eq_sq k,
      ← FPdimCat_eq_of_isTensorEquivalent k hZB.isTensorEquivalent, ← hd,
      FPdimCat_eq_of_isTensorEquivalent k hPA.isTensorEquivalent]
  obtain ⟨F, _, hF, _⟩ := hPA
  obtain ⟨G, _, hG, _⟩ := hZB.symm
  have := hF.additive; have := hF.linear
  have := hG.additive; have := hG.linear
  exact exists_isBraidedEquivalent_drinfeldCenter_of_centralize k (G ⋙ j ⋙ F)
    (hasTrivialMugerCenter_obj X) (i ⋙ F) (fun x z => (hij x (G.obj z)).map F) hdim

end BraidedClass

/-- Two classes agree modulo the centres when their products with some centres agree. -/
def wittCon (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k] :
    Con (BraidedClass.{w, v} k) where
  r x y := ∃ t ∈ BraidedClass.centers k, ∃ t' ∈ BraidedClass.centers k, x * t = y * t'
  iseqv :=
    { refl := fun x => ⟨1, one_mem _, 1, one_mem _, rfl⟩
      symm := fun ⟨t, ht, t', ht', h⟩ => ⟨t', ht', t, ht, h.symm⟩
      trans := fun {x y z} ⟨t, ht, t', ht', h⟩ ⟨s, hs, s', hs', h'⟩ =>
        ⟨t * s, mul_mem ht hs, s' * t', mul_mem hs' ht', by
          rw [← mul_assoc, h, mul_right_comm, h', mul_assoc]⟩ }
  mul' := fun {w x y z} ⟨t, ht, t', ht', h⟩ ⟨s, hs, s', hs', h'⟩ =>
    ⟨t * s, mul_mem ht hs, t' * s', mul_mem ht' hs', by
      rw [mul_mul_mul_comm, h, h', mul_mul_mul_comm]⟩

/-- The classes modulo Drinfeld centres. -/
abbrev WittClass (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k] :
    Type max w (v + 2) :=
  (wittCon.{w, v} k).Quotient

/-- The class of a category modulo Drinfeld centres. -/
def wittClass (C : NondegenerateBraidedFusionCat.{w, v} k) : WittClass.{w, v} k :=
  (BraidedClass.mk C : (wittCon.{w, v} k).Quotient)

/-- Every class is that of a category. -/
theorem wittClass_surjective : Function.Surjective (wittClass.{w, v} (k := k)) :=
  Quotient.mk_surjective.comp BraidedClass.mk_surjective

/-- The class of a product is the product of the classes. -/
theorem wittClass_eq_mul (h : IsProduct C D P) : wittClass P = wittClass C * wittClass D := by
  rw [wittClass, wittClass, wittClass, ← Con.coe_mul, BraidedClass.mk_mul_mk_eq_iff.2 h]

/-- A class is neutral exactly when the category is a centre. -/
theorem wittClass_eq_one_iff : wittClass C = 1 ↔ IsCenter C := by
  rw [wittClass, ← Con.coe_one, Con.eq, ← BraidedClass.mk_mem_centers_iff]
  refine ⟨fun ⟨t, ht, t', ht', h⟩ => BraidedClass.mem_centers_of_mul_mem ?_ ht,
    fun h => ⟨1, one_mem _, _, h, by rw [mul_one, one_mul]⟩⟩
  rw [h, one_mul]
  exact ht'

/-- The class of the reverse category is the inverse class. -/
private theorem wittClass_mul_reverse (C : NondegenerateBraidedFusionCat.{w, v} k) :
    wittClass C * wittClass C.reverse = 1 := by
  obtain ⟨P, hP⟩ := exists_isProduct C C.reverse
  rw [← wittClass_eq_mul hP, wittClass_eq_one_iff]
  exact isCenter_of_isProduct_revBraided (IsBraidedEquivalent.refl k _) hP

/-- The classes modulo Drinfeld centres form an abelian group. -/
instance : CommGroup (WittClass.{w, v} k) :=
  commGroupOfIsUnit fun x => by
    obtain ⟨C, rfl⟩ := wittClass_surjective x
    exact IsUnit.of_mul_eq_one _ (wittClass_mul_reverse C)

/-- The class of the reverse is the inverse class. -/
theorem wittClass_reverse (C : NondegenerateBraidedFusionCat.{w, v} k) :
    wittClass C.reverse = (wittClass C)⁻¹ :=
  eq_inv_of_mul_eq_one_right (wittClass_mul_reverse C)

/-- Braided equivalent categories have the same class. -/
theorem wittClass_eq_of_isBraidedEquivalent (h : IsBraidedEquivalent k C.Obj D.Obj) :
    wittClass C = wittClass D := by
  rw [wittClass, BraidedClass.mk_eq_mk.2 h, wittClass]

/-- **The relation `C ⊠ D^rev ≅ Z(A)` is equality of classes.** -/
theorem wittClass_eq_iff_isWittRelated :
    wittClass C = wittClass D ↔ IsWittRelated k C.Obj D.Obj := by
  rw [← mul_inv_eq_one, ← wittClass_reverse]
  constructor
  · intro h
    obtain ⟨P, hP⟩ := exists_isProduct C D.reverse
    rw [← wittClass_eq_mul hP, wittClass_eq_one_iff, isCenter_iff_isFusionCenter] at h
    obtain ⟨T, hTm, hT, hb⟩ := hP
    exact ⟨inferInstance, inferInstance, hasTrivialMugerCenter_obj C, hasTrivialMugerCenter_obj D,
      P.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, hTm,
      hT, hb, h⟩
  · rintro ⟨-, -, -, -, P, _, _, _, _, _, T, hTm, hT, hb, A, _, _, _, _, _, _, hA, hPA⟩
    have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    let _ := IsMultitensor.rigidCategory k A
    have hP : IsFusion k P := hPA.isTensorEquivalent.isFusion_iff.2 hZ
    have hM : HasTrivialMugerCenter P := hPA.hasTrivialMugerCenter_iff.2
      (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hA)
    let P₀ : NondegenerateBraidedFusionCat.{w, v} k :=
      ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hP, hM⟩
    have h : IsProduct C D.reverse P₀ := ⟨T, hTm, hT, hb⟩
    rw [← wittClass_eq_mul h, wittClass_eq_one_iff, isCenter_iff_isFusionCenter]
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hA, hPA⟩

/-- A product of `C` with a Drinfeld centre has the class of `C`. -/
theorem exists_wittClass_eq_of_isProductWithCenter {P : Type (v + 1)} [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
    (h : IsProductWithCenter k C.Obj P) :
    ∃ P₀ : NondegenerateBraidedFusionCat.{w, v} k,
      IsBraidedEquivalent k P₀.Obj P ∧ wittClass P₀ = wittClass C := by
  obtain ⟨A, _, _, _, _, _, _, hA, pA, lA, hI, T, hTm, hT, hb⟩ := h
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ := IsMultitensor.rigidCategory k A
  let Z : NondegenerateBraidedFusionCat.{w, v} k :=
    ⟨DrinfeldCenter A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hZ, DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hA⟩
  have hP : IsFusion k P := hT.isFusion
  have hM : HasTrivialMugerCenter P := by
    obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := exists_braided_pair_of_isDeligneProduct k hT hb
    exact (isDeligneProduct_of_FPdimCat_eq_mul k i j (hasTrivialMugerCenter_obj C)
      (hasTrivialMugerCenter_obj Z) hij hd).2.2
  let P₀ : NondegenerateBraidedFusionCat.{w, v} k :=
    ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hP, hM⟩
  refine ⟨P₀, IsBraidedEquivalent.refl k P, ?_⟩
  have hC : IsProduct C Z P₀ := ⟨T, hTm, hT, hb⟩
  have hZ1 : wittClass Z = 1 := wittClass_eq_one_iff.2 (isCenter_iff_isFusionCenter.2
    ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hA, IsBraidedEquivalent.refl k _⟩)
  rw [wittClass_eq_mul hC, hZ1, mul_one]

/-- **Witt equivalence is equality of classes.** -/
theorem wittClass_eq_iff_isWittEquivalent :
    wittClass C = wittClass D ↔ IsWittEquivalent k C.Obj D.Obj := by
  constructor
  · intro h
    rw [wittClass, wittClass, Con.eq] at h
    obtain ⟨_, ⟨Z, rfl, hZ⟩, _, ⟨Z', rfl, hZ'⟩, h⟩ := h
    obtain ⟨P, hP⟩ := exists_isProduct C Z
    obtain ⟨P', hP'⟩ := exists_isProduct D Z'
    rw [BraidedClass.mk_mul_mk_eq_iff.2 hP, BraidedClass.mk_mul_mk_eq_iff.2 hP',
      BraidedClass.mk_eq_mk] at h
    have key : ∀ {X W Q : NondegenerateBraidedFusionCat.{w, v} k}, IsProduct X W Q →
        IsCenter W → IsProductWithCenter k X.Obj Q.Obj := by
      rintro X W Q ⟨T, hTm, hT, hb⟩ hW
      obtain ⟨A, a, p, l, m, mp, ml, hA, pA, lA, hI, hE⟩ := hW
      obtain ⟨F, hFb, hF, hFe⟩ := hE.symm
      have := hF.additive; have := hF.linear
      exact ⟨A, a, p, l, m, mp, ml, hA, pA, lA, hI, (𝟭 X.Obj).prod F ⋙ T, inferInstance,
        hT.prod_comp k (𝟭 X.Obj) F, prod_braided_comp_braiding (𝟭 X.Obj) F T hb⟩
    exact ⟨inferInstance, inferInstance, P.Obj, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, P'.Obj, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      key hP hZ, key hP' hZ', h⟩
  · rintro ⟨-, -, P₁, _, _, _, _, _, _, _, P₂, _, _, _, _, _, _, _, h₁, h₂, h⟩
    obtain ⟨Q₁, e₁, hQ₁⟩ := exists_wittClass_eq_of_isProductWithCenter h₁
    obtain ⟨Q₂, e₂, hQ₂⟩ := exists_wittClass_eq_of_isProductWithCenter h₂
    rw [← hQ₁, ← hQ₂]
    exact wittClass_eq_of_isBraidedEquivalent ((e₁.trans h).trans e₂.symm)

end NondegenerateBraidedFusionCat

end TensorCat
