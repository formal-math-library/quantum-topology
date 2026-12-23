/-
The group of super Witt classes.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.WittGroup.RelativeCenters
import Canon.Lemmas.TensorCat.WittGroup.RelativeCentreProducts
import Canon.Lemmas.TensorCat.WittGroup.SuperClasses
import Canon.Lemmas.TensorCat.WittGroup.SuperReverse
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding

/-!
# The group of super Witt classes

The braided fusion categories over super vector spaces up to braided equivalence form a
commutative monoid under the tensor product over `sVec`, in which the relative centres are a
submonoid; the classes modulo this submonoid form a group, since `D ⊠_sVec D^rev` is a relative
centre.  Its equality is Witt equivalence over `sVec`, and the super Witt group given by
generators and relations is this group.

* `TensorCat.SuperBraidedFusionCat.SuperClass k`: the group;
* `TensorCat.SuperBraidedFusionCat.superClass_eq_iff`: equality of classes is
  `TensorCat.IsSuperWittEquivalent`;
* `TensorCat.SuperBraidedFusionCat.of_eq_of_iff`, `of_surjective`: the super Witt group given by
  generators and relations consists of the classes, with this equality.
-/

open CategoryTheory MonoidalCategory TensorCat.IsSuperWittEquivalent

universe v u

noncomputable section

namespace TensorCat

namespace SuperBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory embBraided
  isFusion embAdditive embLinear embFull embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C C' D D' E P P' Q R : SuperBraidedFusionCat.{v, v} k}

/-- A tensor product over `sVec` in the bundled form is braided equivalent to every tensor product
over `sVec` of the same categories. -/
theorem isBraidedEquivalent_of_isSuperTensorProduct_obj {X : Type (v + 1)} [Category.{v} X]
    [Preadditive X] [Linear k X] [MonoidalCategory X] [BraidedCategory X]
    (h : IsSuperTensorProduct k C.emb D.emb P.Obj) (h' : IsSuperTensorProduct k C.emb D.emb X) :
    IsBraidedEquivalent k P.Obj X := by
  have := h'.isFusion k
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hc, ⟨p⟩, -⟩ := h'.exists_pair k
  obtain ⟨Ψ, _, _, _, _, _⟩ := h.exists_fullyFaithful_of_pair k i j
    (essImage_emb_eq_mugerCenter C) hc p
  have := h.two_mul_FPdimCat k
  have := h'.two_mul_FPdimCat k
  have : Ψ.EssSurj := essSurj_of_FPdimCat_le k Ψ (by linarith)
  have : Ψ.IsEquivalence := { }
  exact ⟨Ψ, inferInstance, IsTensorFunctor.of_isEquivalence Ψ, inferInstance⟩

variable (k) in
/-- Super vector spaces are a relative centre that is a unit for the tensor product over them. -/
theorem exists_unit : ∃ V : SuperBraidedFusionCat.{v, v} k, IsRelativeCenter k V.emb ∧
    ∀ D P : SuperBraidedFusionCat.{v, v} k, IsSuperTensorProduct k D.emb V.emb P.Obj →
      IsBraidedEquivalent k D.Obj P.Obj := by
  obtain ⟨U, hU, h2⟩ := exists_isBraidedEquivalent_superVec k
  have := SuperVec.isFusion k
  have hf : (𝟭 (SuperVec k).1).essImage = mugerCenter (SuperVec k).1 := by
    ext X
    exact ⟨fun _ => (mugerCenter_iff (SuperVec k).1).2 fun Y =>
      SymmetricCategory.symmetry X Y, fun _ => Functor.obj_mem_essImage (𝟭 _) X⟩
  have hV : IsRelativeCenter k (𝟭 (SuperVec k).1) := exists_relativeCenter_superVec k
  exact ⟨U, hV.of_isBraidedEquivalent hU.symm hf (essImage_emb_eq_mugerCenter U).le,
    fun D P h => isBraidedEquivalent_of_FPdimCat_eq_two h h2⟩

/-- Braided equivalence of braided fusion categories over super vector spaces, forgetting the
embeddings. -/
@[reducible]
def braidedSetoid (k : Type v) [Field k] : Setoid (SuperBraidedFusionCat.{v, v} k) where
  r C D := IsBraidedEquivalent k C.Obj D.Obj
  iseqv := ⟨fun _ => IsBraidedEquivalent.refl k _, IsBraidedEquivalent.symm,
    IsBraidedEquivalent.trans⟩

/-- The braided fusion categories over super vector spaces up to braided equivalence. -/
def BraidedClass (k : Type v) [Field k] : Type (v + 2) :=
  Quotient (braidedSetoid k)

namespace BraidedClass

/-- The class of a braided fusion category over super vector spaces. -/
def mk (C : SuperBraidedFusionCat.{v, v} k) : BraidedClass k :=
  Quotient.mk _ C

omit [IsAlgClosed k] [CharZero k] in
/-- Two classes are equal exactly for braided equivalent categories. -/
theorem mk_eq_mk : mk C = mk D ↔ IsBraidedEquivalent k C.Obj D.Obj :=
  Quotient.eq (r := braidedSetoid k)

omit [IsAlgClosed k] [CharZero k] in
/-- Every class is that of a category. -/
theorem mk_surjective : Function.Surjective (mk (k := k)) := Quotient.mk_surjective

/-- The class of the tensor product over super vector spaces. -/
instance : Mul (BraidedClass k) :=
  ⟨Quotient.lift₂ (fun C D => mk (exists_isSuperTensorProduct C D).choose) fun C D C' D' hC hD =>
    mk_eq_mk.2 (isBraidedEquivalent_of_isSuperTensorProduct
      (isSuperTensorProduct_congr (exists_isSuperTensorProduct C D).choose_spec hC.symm
        hD.symm (IsBraidedEquivalent.refl k _)) (exists_isSuperTensorProduct C' D').choose_spec)⟩

/-- The class of super vector spaces. -/
instance : One (BraidedClass k) :=
  ⟨mk (exists_unit k).choose⟩

/-- The product of the classes of `C` and `D` is the class of `P` exactly when `P` is their tensor
product over super vector spaces. -/
theorem mk_mul_mk_eq_iff : mk C * mk D = mk P ↔ IsSuperTensorProduct k C.emb D.emb P.Obj := by
  change mk (exists_isSuperTensorProduct C D).choose = mk P ↔ _
  rw [mk_eq_mk]
  exact ⟨fun h => isSuperTensorProduct_congr (exists_isSuperTensorProduct C D).choose_spec
      (IsBraidedEquivalent.refl k _) (IsBraidedEquivalent.refl k _) h,
    isBraidedEquivalent_of_isSuperTensorProduct (exists_isSuperTensorProduct C D).choose_spec⟩

/-- The product of classes over `sVec` is commutative. -/
private theorem mul_comm' (x y : BraidedClass k) : x * y = y * x := by
  obtain ⟨C, rfl⟩ := mk_surjective x
  obtain ⟨D, rfl⟩ := mk_surjective y
  obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C D
  rw [mk_mul_mk_eq_iff.2 hP, mk_mul_mk_eq_iff.2 (isSuperTensorProduct_comm hP)]

/-- The product of classes over `sVec` is associative. -/
private theorem mul_assoc' (x y z : BraidedClass k) : x * y * z = x * (y * z) := by
  obtain ⟨C, rfl⟩ := mk_surjective x
  obtain ⟨D, rfl⟩ := mk_surjective y
  obtain ⟨E, rfl⟩ := mk_surjective z
  obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C D
  obtain ⟨Q, hQ⟩ := exists_isSuperTensorProduct P E
  obtain ⟨R, hR⟩ := exists_isSuperTensorProduct D E
  rw [mk_mul_mk_eq_iff.2 hP, mk_mul_mk_eq_iff.2 hQ, mk_mul_mk_eq_iff.2 hR,
    mk_mul_mk_eq_iff.2 (isSuperTensorProduct_assoc hP hQ hR)]

/-- The class of `sVec` is neutral. -/
private theorem mul_one' (x : BraidedClass k) : x * 1 = x := by
  obtain ⟨C, rfl⟩ := mk_surjective x
  change mk C * mk (exists_unit k).choose = mk C
  obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C (exists_unit k).choose
  rw [mk_mul_mk_eq_iff.2 hP]
  exact mk_eq_mk.2 ((exists_unit k).choose_spec.2 C P hP).symm

/-- The classes form a commutative monoid under the tensor product over super vector spaces. -/
instance : CommMonoid (BraidedClass k) where
  mul_assoc := mul_assoc'
  one_mul x := (mul_comm' 1 x).trans (mul_one' x)
  mul_one := mul_one'
  mul_comm := mul_comm'

/-- The submonoid generated by the relative centres: the classes of relative centres. -/
def centers (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] : Submonoid (BraidedClass k) where
  carrier := {x | ∃ Z, mk Z = x ∧ IsRelativeCenter k Z.emb}
  mul_mem' := by
    rintro _ _ ⟨C, rfl, hC⟩ ⟨D, rfl, hD⟩
    obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C D
    exact ⟨P, (mk_mul_mk_eq_iff.2 hP).symm, isRelativeCenter_of_isSuperTensorProduct hC hD hP⟩
  one_mem' := ⟨_, rfl, (exists_unit k).choose_spec.1⟩

end BraidedClass

/-- Two classes agree modulo the relative centres when their products with some relative
centres agree. -/
def superWittCon (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] : Con (BraidedClass k) where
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

/-- The classes modulo relative centres. -/
abbrev SuperClass (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] : Type (v + 2) :=
  (superWittCon k).Quotient

/-- The class of a category modulo relative centres. -/
def superClass (C : SuperBraidedFusionCat.{v, v} k) : SuperClass k :=
  ((BraidedClass.mk C : BraidedClass k) : (superWittCon k).Quotient)

/-- Every class is that of a category. -/
theorem superClass_surjective : Function.Surjective (superClass (k := k)) :=
  Quotient.mk_surjective.comp BraidedClass.mk_surjective

/-- The class of a tensor product is the product of the classes. -/
theorem superClass_eq_mul (h : IsSuperTensorProduct k C.emb D.emb P.Obj) :
    superClass P = superClass C * superClass D := by
  rw [superClass, superClass, superClass, ← Con.coe_mul, BraidedClass.mk_mul_mk_eq_iff.2 h]

/-- The class of a relative centre is neutral. -/
theorem superClass_eq_one (h : IsRelativeCenter k C.emb) : superClass C = 1 := by
  rw [superClass, ← Con.coe_one, Con.eq]
  exact ⟨1, one_mem _, _, ⟨C, rfl, h⟩, by rw [mul_one, one_mul]⟩

/-- Braided equivalent categories have the same class. -/
theorem superClass_eq_of_isBraidedEquivalent (h : IsBraidedEquivalent k C.Obj D.Obj) :
    superClass C = superClass D := by
  rw [superClass, BraidedClass.mk_eq_mk.2 h, superClass]

/-- A class times that of the reverse category is `1`. -/
private theorem superClass_mul_reverse (C : SuperBraidedFusionCat.{v, v} k) :
    superClass C * superClass C.reverse = 1 := by
  obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C C.reverse
  rw [← superClass_eq_mul hP]
  exact superClass_eq_one (isRelativeCenter_of_isSuperTensorProduct_reverse hP)

/-- The classes modulo relative centres form an abelian group. -/
instance : CommGroup (SuperClass k) :=
  commGroupOfIsUnit fun x => by
    obtain ⟨C, rfl⟩ := superClass_surjective x
    exact IsUnit.of_mul_eq_one _ (superClass_mul_reverse C)

/-- **Witt equivalence over super vector spaces is equality of classes.** -/
theorem superClass_eq_iff :
    superClass C = superClass D ↔ IsSuperWittEquivalent k C.emb D.emb := by
  constructor
  · intro h
    rw [superClass, superClass, Con.eq] at h
    obtain ⟨_, ⟨Z₁, rfl, hZ₁⟩, _, ⟨Z₂, rfl, hZ₂⟩, h⟩ := h
    obtain ⟨P₁, h₁⟩ := exists_isSuperTensorProduct C Z₁
    obtain ⟨P₂, h₂⟩ := exists_isSuperTensorProduct D Z₂
    rw [BraidedClass.mk_mul_mk_eq_iff.2 h₁, BraidedClass.mk_mul_mk_eq_iff.2 h₂,
      BraidedClass.mk_eq_mk] at h
    exact ⟨essImage_emb_eq_mugerCenter C, essImage_emb_eq_mugerCenter D,
      Z₁.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Z₁.emb, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance,
      Z₂.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Z₂.emb, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance,
      P₁.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      P₂.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hZ₁, hZ₂, h₁, h₂, h⟩
  · rintro ⟨-, -, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _,
      P₁, _, _, _, _, _, P₂, _, _, _, _, _, hZ₁, hZ₂, h₁, h₂, h⟩
    let W₁ : SuperBraidedFusionCat.{v, v} k :=
      ⟨Z₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f₁,
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        hZ₁.essImage_eq_mugerCenter⟩
    let W₂ : SuperBraidedFusionCat.{v, v} k :=
      ⟨Z₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f₂,
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        hZ₂.essImage_eq_mugerCenter⟩
    obtain ⟨Q₁, k₁⟩ := exists_isSuperTensorProduct C W₁
    obtain ⟨Q₂, k₂⟩ := exists_isSuperTensorProduct D W₂
    have e : IsBraidedEquivalent k Q₁.Obj Q₂.Obj :=
      ((isBraidedEquivalent_of_isSuperTensorProduct_obj k₁ h₁).trans h).trans
        (isBraidedEquivalent_of_isSuperTensorProduct_obj k₂ h₂).symm
    have hC : superClass Q₁ = superClass C := by
      rw [superClass_eq_mul k₁, superClass_eq_one (C := W₁) hZ₁, mul_one]
    have hD : superClass Q₂ = superClass D := by
      rw [superClass_eq_mul k₂, superClass_eq_one (C := W₂) hZ₂, mul_one]
    rw [← hC, ← hD]
    exact superClass_eq_of_isBraidedEquivalent e

/-- The map from the super Witt group given by generators and relations to the group of
classes. -/
def superClassHom (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    SuperWittGroup.{v, v} k →* SuperClass k :=
  PresentedGroup.toGroup (f := superClass) (by
    rintro r (⟨C, D, hCD, rfl⟩ | ⟨C, D, P, hP, rfl⟩)
    · simp [superClass_eq_iff.2 hCD]
    · simp [superClass_eq_mul hP])

/-- The class of `C` in the super Witt group goes to the class of `C`. -/
theorem superClassHom_of (C : SuperBraidedFusionCat.{v, v} k) :
    superClassHom k (PresentedGroup.of C) = superClass C :=
  PresentedGroup.toGroup.of _

/-- **Equality in the super Witt group given by generators and relations is Witt equivalence
over super vector spaces.** -/
theorem of_eq_of_iff :
    (PresentedGroup.of C : SuperWittGroup.{v, v} k) = PresentedGroup.of D ↔
      IsSuperWittEquivalent k C.emb D.emb := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← superClass_eq_iff, ← superClassHom_of, h, superClassHom_of]
  · exact mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inl ⟨C, D, h, rfl⟩))

/-- The class of a tensor product in the super Witt group given by generators and relations. -/
theorem of_eq_mul_of_isSuperTensorProduct (h : IsSuperTensorProduct k C.emb D.emb P.Obj) :
    (PresentedGroup.of P : SuperWittGroup.{v, v} k) =
      PresentedGroup.of C * PresentedGroup.of D :=
  mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inr ⟨C, D, P, h, rfl⟩))

/-- The class of a relative centre is neutral in the super Witt group. -/
theorem of_eq_one (h : IsRelativeCenter k C.emb) :
    (PresentedGroup.of C : SuperWittGroup.{v, v} k) = 1 := by
  obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C C
  have h1 : (PresentedGroup.of P : SuperWittGroup.{v, v} k) = PresentedGroup.of C := by
    rw [of_eq_of_iff, ← superClass_eq_iff, superClass_eq_mul hP, superClass_eq_one h, one_mul]
  rw [of_eq_mul_of_isSuperTensorProduct hP] at h1
  exact mul_eq_left.1 h1

/-- Every element of the super Witt group is the class of a category. -/
theorem of_surjective :
    Function.Surjective
      (PresentedGroup.of : SuperBraidedFusionCat.{v, v} k → SuperWittGroup.{v, v} k) := by
  intro x
  induction PresentedGroup.generated_by (superWittRelators k) (Subgroup.closure (Set.range
      (PresentedGroup.of : SuperBraidedFusionCat.{v, v} k → SuperWittGroup.{v, v} k)))
      (fun C => Subgroup.subset_closure ⟨C, rfl⟩) x using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one =>
    obtain ⟨V, hV, -⟩ := exists_unit k
    exact ⟨V, of_eq_one hV⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, rfl⟩ := hx
    obtain ⟨D, rfl⟩ := hy
    obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C D
    exact ⟨P, of_eq_mul_of_isSuperTensorProduct hP⟩
  | inv x _ hx =>
    obtain ⟨C, rfl⟩ := hx
    obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C C.reverse
    refine ⟨C.reverse, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← of_eq_mul_of_isSuperTensorProduct hP]
    exact of_eq_one (isRelativeCenter_of_isSuperTensorProduct_reverse hP)

end SuperBraidedFusionCat

end TensorCat
