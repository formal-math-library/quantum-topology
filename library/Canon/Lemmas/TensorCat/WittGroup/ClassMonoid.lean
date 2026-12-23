/-
The monoid of non-degenerate braided fusion categories up to braided equivalence.
-/
import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.DrinfeldCenter.FactorizationPremodular
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.WittGroup.Products
import Canon.Lemmas.TensorCat.WittGroup.TrivialCategory
import Canon.Lemmas.TensorCat.WittRelation.CenterEmbeddings
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare
import Canon.Lemmas.TensorCat.WittRelation.ProductExists

/-!
# The monoid of non-degenerate braided fusion categories

Over an algebraically closed field of characteristic zero the non-degenerate braided fusion
categories up to braided equivalence form a commutative monoid under the Deligne product.  The
Drinfeld centres of fusion categories form a submonoid, which contains the product of every
category with its reverse.

* `TensorCat.NondegenerateBraidedFusionCat.BraidedClass k`: the monoid;
* `TensorCat.NondegenerateBraidedFusionCat.BraidedClass.mk_mul_mk_eq_iff`: the product of the
  classes of `C` and `D` is the class of `P` exactly when `P` is a Deligne product of `C` and `D`;
* `TensorCat.NondegenerateBraidedFusionCat.BraidedClass.centers k`: the submonoid of the centres;
* `TensorCat.NondegenerateBraidedFusionCat.isCenter_of_isProduct_revBraided`: a product of a
  category and its reverse is a centre.
-/

open CategoryTheory MonoidalCategory

universe w v

noncomputable section

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory

variable {k : Type w} [Field k]

variable [IsAlgClosed k] [CharZero k]
  {C C' D D' E P P' Q R : NondegenerateBraidedFusionCat.{w, v} k}

attribute [local instance] isFusion_obj monoidalPreadditive_obj monoidalLinear_obj

omit [CharZero k] in
/-- A product is given by two braided functors with centralizing images, and the dimensions
multiply. -/
theorem IsProduct.exists_braided_pair (h : IsProduct C D P) :
    ∃ (i : C.Obj ⥤ P.Obj) (_ : i.Braided) (_ : i.Additive) (_ : i.Linear k)
      (j : D.Obj ⥤ P.Obj) (_ : j.Braided) (_ : j.Additive) (_ : j.Linear k),
      (∀ X Y, Centralize (i.obj X) (j.obj Y)) ∧
      FPdimCat k P.Obj = FPdimCat k C.Obj * FPdimCat k D.Obj := by
  obtain ⟨T, hT, hD, hb⟩ := h
  exact exists_braided_pair_of_isDeligneProduct k hD hb

/-- Two braided functors with centralizing images exhibit a product when the dimensions
multiply. -/
theorem isProduct_of_braided_pair (i : C.Obj ⥤ P.Obj) [i.Braided] [i.Additive] [i.Linear k]
    (j : D.Obj ⥤ P.Obj) [j.Braided] [j.Additive] [j.Linear k]
    (h : ∀ X Y, Centralize (i.obj X) (j.obj Y))
    (hd : FPdimCat k P.Obj = FPdimCat k C.Obj * FPdimCat k D.Obj) : IsProduct C D P := by
  obtain ⟨hT, hb, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul k i j (hasTrivialMugerCenter_obj C)
    (hasTrivialMugerCenter_obj D) h hd
  exact ⟨_, inferInstance, hT, hb⟩

/-- A product is one of any braided equivalent categories. -/
theorem IsProduct.of_isBraidedEquivalent (h : IsProduct C D P)
    (hC : IsBraidedEquivalent k C'.Obj C.Obj) (hD : IsBraidedEquivalent k D'.Obj D.Obj)
    (hP : IsBraidedEquivalent k P.Obj P'.Obj) : IsProduct C' D' P' := by
  obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := h.exists_braided_pair
  have hd' : FPdimCat k P'.Obj = FPdimCat k C'.Obj * FPdimCat k D'.Obj := by
    rw [← FPdimCat_eq_of_isTensorEquivalent k hP.isTensorEquivalent, hd,
      FPdimCat_eq_of_isTensorEquivalent k hC.isTensorEquivalent,
      FPdimCat_eq_of_isTensorEquivalent k hD.isTensorEquivalent]
  obtain ⟨F, _, hF, _⟩ := hC
  obtain ⟨G, _, hG, _⟩ := hD
  obtain ⟨H, _, hH, _⟩ := hP
  have := hF.additive; have := hF.linear
  have := hG.additive; have := hG.linear
  have := hH.additive; have := hH.linear
  exact isProduct_of_braided_pair (F ⋙ i ⋙ H) (G ⋙ j ⋙ H) (fun X Y => (hij _ _).map H) hd'

omit [IsAlgClosed k] [CharZero k] in
/-- Two products of the same categories are braided equivalent. -/
theorem IsProduct.isBraidedEquivalent (h : IsProduct C D P) (h' : IsProduct C D Q) :
    IsBraidedEquivalent k P.Obj Q.Obj := by
  obtain ⟨T, _, hT, hb⟩ := h
  obtain ⟨T', _, hT', hb'⟩ := h'
  exact hT.isBraidedEquivalent hb hT' hb'

/-- A product of `C` and `D` is one of `D` and `C`. -/
theorem IsProduct.symm (h : IsProduct C D P) : IsProduct D C P := by
  obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := h.exists_braided_pair
  exact isProduct_of_braided_pair j i (fun X Y => (hij Y X).symm) (hd.trans (mul_comm _ _))

/-- Products associate: a product of `C ⊠ D` and `E` is one of `C` and `D ⊠ E`. -/
theorem IsProduct.assoc (h : IsProduct C D P) (h' : IsProduct P E Q) (h'' : IsProduct D E R) :
    IsProduct C R Q := by
  obtain ⟨i, _, _, _, j, _, _, _, hij, hdP⟩ := h.exists_braided_pair
  obtain ⟨a, _, _, _, b, _, _, _, hab, hdQ⟩ := h'.exists_braided_pair
  let c : C.Obj ⥤ Q.Obj := i ⋙ a
  -- the centralizer of the image of `C` in `Q`
  let K : ObjectProperty Q.Obj := centralizer c.essImage
  have hQ1 : 𝟙 (𝟙_ Q.Obj) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := Q.Obj)
    exact id_nonzero _
  have := faithful_of_monoidal k c hQ1
  have := full_of_hasTrivialMugerCenter k c (hasTrivialMugerCenter_obj C)
    (IsTensor.unit_end (k := k) (C := Q.Obj)).2
  obtain ⟨hcK, I, _, _, _, _, -⟩ := exists_isBraidedEquivalent_essImage k c
  have hI : IsFusion k c.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k c.essImage
  have hCI : IsBraidedEquivalent k C.Obj c.essImage.FullSubcategory :=
    ⟨I, inferInstance, IsTensorFunctor.of_isEquivalence I, inferInstance⟩
  obtain ⟨hT, hiff⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    c.essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr
      (hCI.hasTrivialMugerCenter_iff.mp (hasTrivialMugerCenter_obj C)))
  have hKF : IsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  have hKM : HasTrivialMugerCenter K.FullSubcategory :=
    (isNondegenerate_iff_hasTrivialMugerCenter k).mp
      (hiff.mp ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr (hasTrivialMugerCenter_obj Q)))
  have hdK : FPdimCat k K.FullSubcategory = FPdimCat k D.Obj * FPdimCat k E.Obj := by
    have h1 := hT.FPdimCat_eq_mul
    rw [← FPdimCat_eq_of_isTensorEquivalent k hCI.isTensorEquivalent, hdQ, hdP, mul_assoc] at h1
    exact (mul_left_cancel₀ (FPdimCat_pos k C.Obj).ne' h1).symm
  have hj : ∀ Y, K ((j ⋙ a).obj Y) := fun Y W ⟨X, ⟨e⟩⟩ =>
    Centralize.of_iso_right e ((hij X Y).map a).symm
  have hb : ∀ Z, K (b.obj Z) := fun Z W ⟨X, ⟨e⟩⟩ =>
    Centralize.of_iso_right e (hab (i.obj X) Z).symm
  let J : D.Obj ⥤ K.FullSubcategory := K.lift (j ⋙ a) hj
  let B : E.Obj ⥤ K.FullSubcategory := K.lift b hb
  let hJm : J.Monoidal := SubcategoryLift.monoidal _ _ hj
  let hJb : J.Braided :=
    { hJm with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := j ⋙ a) X Y }
  let hBm : B.Monoidal := SubcategoryLift.monoidal _ _ hb
  let hBb : B.Braided :=
    { hBm with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := b) X Y }
  have : J.Additive := SubcategoryLift.additive _ (j ⋙ a) _
  have : J.Linear k := SubcategoryLift.linear _ (j ⋙ a) _
  have : B.Additive := SubcategoryLift.additive _ b _
  have : B.Linear k := SubcategoryLift.linear _ b _
  obtain ⟨hJB, hJBb, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul k J B (hasTrivialMugerCenter_obj D)
    (hasTrivialMugerCenter_obj E)
    (fun X Y => Centralize.of_map K.ι (hab (j.obj X) Y)) hdK
  obtain ⟨T, _, hTR, hTRb⟩ := h''
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := K.FullSubcategory)
  obtain ⟨F, _, hF, _⟩ := hTR.isBraidedEquivalent hTRb hJB hJBb
  have := hF.additive; have := hF.linear
  refine isProduct_of_braided_pair c (F ⋙ K.ι)
    (fun X Z => ((F.obj Z).property _ (c.obj_mem_essImage X)).symm) ?_
  rw [hdQ, hdP, mul_assoc, hTR.FPdimCat_eq_mul]

/-- Multiplication by a category of dimension `1` is the identity. -/
theorem IsProduct.isBraidedEquivalent_of_FPdimCat_eq_one (h : IsProduct C D P)
    (hD : FPdimCat k D.Obj = 1) : IsBraidedEquivalent k C.Obj P.Obj := by
  obtain ⟨i, _, _, _, j, _, _, _, -, hd⟩ := h.exists_braided_pair
  have hP1 : 𝟙 (𝟙_ P.Obj) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := P.Obj)
    exact id_nonzero _
  have := faithful_of_monoidal k i hP1
  have := full_of_hasTrivialMugerCenter k i (hasTrivialMugerCenter_obj C)
    (IsTensor.unit_end (k := k) (C := P.Obj)).2
  have := essSurj_of_FPdimCat_le k i (by rw [hd, hD, mul_one])
  have : i.IsEquivalence := { }
  exact ⟨i, inferInstance, IsTensorFunctor.of_isEquivalence i, inferInstance⟩

/-- Braided equivalence of non-degenerate braided fusion categories. -/
@[reducible]
def braidedSetoid (k : Type w) [Field k] : Setoid (NondegenerateBraidedFusionCat.{w, v} k) where
  r C D := IsBraidedEquivalent k C.Obj D.Obj
  iseqv := ⟨fun _ => IsBraidedEquivalent.refl k _, IsBraidedEquivalent.symm,
    IsBraidedEquivalent.trans⟩

/-- The non-degenerate braided fusion categories up to braided equivalence. -/
def BraidedClass (k : Type w) [Field k] : Type max w (v + 2) :=
  Quotient (braidedSetoid.{w, v} k)

namespace BraidedClass

/-- The class of a non-degenerate braided fusion category. -/
def mk (C : NondegenerateBraidedFusionCat.{w, v} k) : BraidedClass.{w, v} k :=
  Quotient.mk _ C

omit [IsAlgClosed k] [CharZero k] in
/-- Two classes are equal exactly for braided equivalent categories. -/
theorem mk_eq_mk : mk C = mk D ↔ IsBraidedEquivalent k C.Obj D.Obj :=
  Quotient.eq (r := braidedSetoid k)

omit [IsAlgClosed k] [CharZero k] in
/-- Every class is that of a category. -/
theorem mk_surjective : Function.Surjective (mk (k := k)) := Quotient.mk_surjective

/-- The class of the Deligne product. -/
instance : Mul (BraidedClass.{w, v} k) :=
  ⟨Quotient.lift₂ (fun C D => mk (exists_isProduct C D).choose) fun C D C' D' hC hD =>
    mk_eq_mk.2 (((exists_isProduct C D).choose_spec.of_isBraidedEquivalent hC.symm hD.symm
      (IsBraidedEquivalent.refl k _)).isBraidedEquivalent (exists_isProduct C' D').choose_spec)⟩

/-- The class of the vector spaces, when `k` fits into the universe of the morphisms. -/
instance [Small.{v} k] : One (BraidedClass.{w, v} k) :=
  ⟨mk (exists_FPdimCat_eq_one k).choose⟩

/-- The product of the classes of `C` and `D` is the class of `P` exactly when `P` is a Deligne
product of `C` and `D`. -/
theorem mk_mul_mk_eq_iff : mk C * mk D = mk P ↔ IsProduct C D P := by
  change mk (exists_isProduct C D).choose = mk P ↔ _
  rw [mk_eq_mk]
  exact ⟨fun h => (exists_isProduct C D).choose_spec.of_isBraidedEquivalent
      (IsBraidedEquivalent.refl k _) (IsBraidedEquivalent.refl k _) h,
    (exists_isProduct C D).choose_spec.isBraidedEquivalent⟩

/-- The class of a category of dimension `1` is the neutral one. -/
theorem mul_mk_of_FPdimCat_eq_one (hD : FPdimCat k D.Obj = 1) (x : BraidedClass.{w, v} k) :
    x * mk D = x := by
  obtain ⟨C, rfl⟩ := mk_surjective x
  obtain ⟨P, hP⟩ := exists_isProduct C D
  rw [mk_mul_mk_eq_iff.2 hP]
  exact mk_eq_mk.2 (hP.isBraidedEquivalent_of_FPdimCat_eq_one hD).symm

/-- The product of classes is commutative. -/
private theorem mul_comm' (x y : BraidedClass.{w, v} k) : x * y = y * x := by
  obtain ⟨C, rfl⟩ := mk_surjective x
  obtain ⟨D, rfl⟩ := mk_surjective y
  obtain ⟨P, hP⟩ := exists_isProduct C D
  rw [mk_mul_mk_eq_iff.2 hP, mk_mul_mk_eq_iff.2 hP.symm]

/-- The product of classes is associative. -/
private theorem mul_assoc' (x y z : BraidedClass.{w, v} k) : x * y * z = x * (y * z) := by
  obtain ⟨C, rfl⟩ := mk_surjective x
  obtain ⟨D, rfl⟩ := mk_surjective y
  obtain ⟨E, rfl⟩ := mk_surjective z
  obtain ⟨P, hP⟩ := exists_isProduct C D
  obtain ⟨Q, hQ⟩ := exists_isProduct P E
  obtain ⟨R, hR⟩ := exists_isProduct D E
  rw [mk_mul_mk_eq_iff.2 hP, mk_mul_mk_eq_iff.2 hQ, mk_mul_mk_eq_iff.2 hR,
    mk_mul_mk_eq_iff.2 (hP.assoc hQ hR)]

variable [Small.{v} k]

/-- The class of the trivial category is neutral. -/
private theorem mul_one' (x : BraidedClass.{w, v} k) : x * 1 = x :=
  mul_mk_of_FPdimCat_eq_one (exists_FPdimCat_eq_one k).choose_spec x

/-- The classes form a commutative monoid under the Deligne product. -/
instance : CommMonoid (BraidedClass.{w, v} k) where
  mul_assoc := mul_assoc'
  one_mul x := (mul_comm' 1 x).trans (mul_one' x)
  mul_one := mul_one'
  mul_comm := mul_comm'

/-- The class of a category of dimension `1` is `1`. -/
theorem mk_eq_one_of_FPdimCat_eq_one (hD : FPdimCat k D.Obj = 1) : mk D = 1 := by
  rw [← mul_mk_of_FPdimCat_eq_one hD 1, one_mul]

end BraidedClass

omit [IsAlgClosed k] [CharZero k] in
/-- Being a centre depends only on the braided equivalence class. -/
theorem IsCenter.of_isBraidedEquivalent (h : IsCenter C)
    (e : IsBraidedEquivalent k C.Obj D.Obj) : IsCenter D := by
  obtain ⟨A, a, p, l, m, mp, ml, hA, pA, lA, hI, hE⟩ := h
  exact ⟨A, a, p, l, m, mp, ml, hA, pA, lA, hI, e.symm.trans hE⟩

/-- A product of two centres is a centre. -/
theorem IsProduct.isCenter (h : IsProduct C D P) (hC : IsCenter C) (hD : IsCenter D) :
    IsCenter P := by
  obtain ⟨A, _, _, _, _, _, _, hA, pA, lA, hIA, hEA⟩ := hC
  obtain rfl := hIA.preadditive_eq
  obtain rfl := hIA.linear_eq
  obtain ⟨B, _, _, _, _, _, _, hB, pB, lB, hIB, hEB⟩ := hD
  obtain rfl := hIB.preadditive_eq
  obtain rfl := hIB.linear_eq
  obtain ⟨E, _, _, _, _, _, _, hE, T, _, hT, hb, -⟩ :=
    TensorCat.exists_fusion_center_isDeligneProduct k A B
  have hZE : IsFusion k (DrinfeldCenter E) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨F, _, hF, _⟩ := hEA
  obtain ⟨G, _, hG, _⟩ := hEB
  have := hF.additive; have := hF.linear
  have := hG.additive; have := hG.linear
  obtain ⟨T', _, hT', hb'⟩ := h
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hE, inferInstance, inferInstance, DrinfeldCenter.isInherited k E,
    hT'.isBraidedEquivalent hb' (hT.prod_comp k F G) (prod_braided_comp_braiding F G T hb)⟩

/-- The product of a category and its reverse is a centre. -/
theorem isCenter_of_isProduct_revBraided
    (hD : IsBraidedEquivalent k D.Obj (RevBraided C.Obj)) (h : IsProduct C D P) :
    IsCenter P := by
  obtain ⟨G, _, hG, _⟩ := hD
  have := hG.additive; have := hG.linear
  obtain ⟨T', _, hT', hb'⟩ := h.symm
  have : IsFusion k (DrinfeldCenter C.Obj) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter C.Obj)
  have hT := DrinfeldCenter.isDeligneProduct_revTensor_of_hasTrivialMugerCenter (k := k)
    (hasTrivialMugerCenter_obj C)
  exact ⟨C.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, DrinfeldCenter.isInherited k C.Obj,
    hT'.isBraidedEquivalent hb' (hT.prod_comp k G (𝟭 C.Obj))
      (prod_braided_comp_braiding G (𝟭 C.Obj) _ (DrinfeldCenter.isProdBraided_revTensor C.Obj))⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Every category has a reverse among the members of `NondegenerateBraidedFusionCat k`. -/
theorem exists_isBraidedEquivalent_revBraided (C : NondegenerateBraidedFusionCat.{w, v} k) :
    ∃ D : NondegenerateBraidedFusionCat.{w, v} k,
      IsBraidedEquivalent k D.Obj (RevBraided C.Obj) := by
  obtain ⟨D, hD⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k (RevBraided C.Obj)
    (RevBraided.hasTrivialMugerCenter_iff.2 (hasTrivialMugerCenter_obj C))
  exact ⟨D, hD.symm⟩

namespace BraidedClass

/-- The classes of the Drinfeld centres of fusion categories. -/
def centers (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k] :
    Submonoid (BraidedClass.{w, v} k) where
  carrier := {x | ∃ C, mk C = x ∧ IsCenter C}
  mul_mem' := by
    rintro _ _ ⟨C, rfl, hC⟩ ⟨D, rfl, hD⟩
    obtain ⟨P, hP⟩ := exists_isProduct C D
    exact ⟨P, (mk_mul_mk_eq_iff.2 hP).symm, hP.isCenter hC hD⟩
  one_mem' := by
    obtain ⟨V, hV⟩ := exists_FPdimCat_eq_one k
    obtain ⟨W, hW⟩ := exists_isBraidedEquivalent_revBraided V
    obtain ⟨P, hP⟩ := exists_isProduct V W
    refine ⟨P, ?_, isCenter_of_isProduct_revBraided hW hP⟩
    have hW1 : FPdimCat k W.Obj = 1 := by
      rw [FPdimCat_eq_of_isTensorEquivalent k hW.isTensorEquivalent]
      exact hV
    rw [← mk_mul_mk_eq_iff.2 hP, mk_eq_one_of_FPdimCat_eq_one hV,
      mk_eq_one_of_FPdimCat_eq_one hW1, one_mul]

/-- The class of a category lies among those of the centres exactly when it is a centre. -/
theorem mk_mem_centers_iff [Small.{v} k] : mk C ∈ centers k ↔ IsCenter C :=
  ⟨fun ⟨_, h, hD⟩ => hD.of_isBraidedEquivalent (mk_eq_mk.1 h), fun h => ⟨C, rfl, h⟩⟩

end BraidedClass

end NondegenerateBraidedFusionCat

end TensorCat
