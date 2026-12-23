import Canon.ModularExtension.Action
import Canon.ModularExtension.ProductGroup
import Canon.ModularExtension.Product.Sanity
import Canon.Lemmas.ModularExtension.Sixteen.ClassGroup

/-!
# Tests for the group structure on the modular extensions of super vector spaces

The group law is the only one whose products are the products over `sVec`.  Any two modular
extensions have a product, and its class depends only on the classes of the factors.  The
group is cyclic of order sixteen.  Its identity is exactly the class of the modular extensions
that are equivalent to the Drinfeld centre of `sVec` with its canonical embedding, and there
are such extensions.  Two modular extensions have the same class exactly when they are
equivalent as extensions.  The product of modular extensions is commutative and associative on
classes.  A class is the product of two classes exactly when its extensions are the products
over `sVec` of theirs, and exactly when its braiding invariant is the product of theirs.  A
group law or an additive group law whose products are the classes of the products over `sVec`,
as in the statements on `Mext(sVec)`, is this group law, and multiplication by a class is the
action of `Mext(sVec)` on the classes of the modular extensions of `sVec` itself.

Examples: in the toric code and the three fermion category, whose products are computed as
local modules over the condensed diagonal fermion, the toric code is the identity and the three
fermion category has order two. The sixteen standard extensions multiply as their sixteenth roots of unity; the
class of the standard extension of `-1` has order two; the class of the standard extension of
a primitive sixteenth root of unity, an Ising category, has order sixteen and generates the
group. Non-examples: the law translated by a class other than the identity, which
the products over `sVec` do not follow; and a group law with the same identity for which the
class of the standard extension of `-1` has a square other than the identity.
-/

namespace TensorCat.MextProductGroupSanity

open CategoryTheory Sixteen

/-- Property. Every commutative group law on `Mext(sVec)` whose products are the classes of the
products over `sVec` is this one. -/
theorem productCommGroup_unique (G : CommGroup (Mext SVec.1))
    (h : ∀ E₁ E₂ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ →
      G.mul (Mext.mk E₁) (Mext.mk E₂) = Mext.mk E₃) : G = Mext.productCommGroup := by
  refine CommGroup.ext ?_
  funext x y
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h₃⟩ := exists_isProductOverSVec E₁ E₂
  exact (h E₁ E₂ E₃ h₃).trans (Mext.productClass_mk h₃).symm

/-- Property. The group is the one carried from the sixteenth roots of unity along the braiding
invariant. -/
theorem productCommGroup_eq_classCommGroup : Mext.productCommGroup = classCommGroup :=
  (productCommGroup_unique classCommGroup fun _ _ _ h =>
    mk_mul_mk_eq_of_isProductOverSVec h).symm

/-- Property. The product is defined on all pairs: any two modular extensions of `sVec` have a
product over `sVec`. -/
theorem exists_product (E₁ E₂ : ModularExtension SVec.1) :
    ∃ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ :=
  exists_isProductOverSVec E₁ E₂

/-- Property. The class of a product depends only on the classes of its factors. -/
theorem mk_product_congr {E₁ E₂ E₃ E₁' E₂' E₃' : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) (h' : IsProductOverSVec E₁' E₂' E₃')
    (h₁ : Mext.mk E₁ = Mext.mk E₁') (h₂ : Mext.mk E₂ = Mext.mk E₂') :
    Mext.mk E₃ = Mext.mk E₃' :=
  h.mk_eq_mk h' h₁ h₂

/-- Property. The product is commutative on classes: the products of two modular extensions in
the two orders, for which `sVec` is embedded through the fermion of the first or of the second
factor, have the same class. -/
theorem mk_product_comm {E₁ E₂ E₃ E₃' : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) (h' : IsProductOverSVec E₂ E₁ E₃') :
    Mext.mk E₃ = Mext.mk E₃' := by
  rw [mk_eq_mk_iff_invariant_eq, invariant_eq_mul_of_isProductOverSVec h,
    invariant_eq_mul_of_isProductOverSVec h', mul_comm]

/-- Property. The product is associative on classes: the two ways of bracketing a product of
three modular extensions give the same class. -/
theorem mk_product_assoc {E₁ E₂ E₃ E₁₂ E₂₃ E E' : ModularExtension SVec.1}
    (h₁₂ : IsProductOverSVec E₁ E₂ E₁₂) (h : IsProductOverSVec E₁₂ E₃ E)
    (h₂₃ : IsProductOverSVec E₂ E₃ E₂₃) (h' : IsProductOverSVec E₁ E₂₃ E') :
    Mext.mk E = Mext.mk E' := by
  rw [mk_eq_mk_iff_invariant_eq, invariant_eq_mul_of_isProductOverSVec h,
    invariant_eq_mul_of_isProductOverSVec h₁₂, invariant_eq_mul_of_isProductOverSVec h',
    invariant_eq_mul_of_isProductOverSVec h₂₃, mul_assoc]

/-- Property. Two modular extensions of `sVec` have the same class exactly when they are
equivalent as extensions: some braided equivalence, which need not be unitary, carries one
embedding of `sVec` to the other. -/
theorem mk_eq_mk_iff (E₁ E₂ : ModularExtension SVec.1) :
    Mext.mk E₁ = Mext.mk E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  mk_eq_mk_iff_isEquivalentExtension E₁ E₂

/-- Example. Some modular extension of `sVec` is equivalent, as an extension, to the Drinfeld
centre of `sVec` with its canonical embedding: the standard extension of the root `1`.  So the
clause on the identity is about a class that exists. -/
theorem exists_isEquivalentExtension_ofBraided :
    ∃ E : ModularExtension SVec.1, IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι :=
  ⟨std ⟨1, one_pow 16⟩, (isMinimalExtension_ofBraided_sVec.isEquivalentExtension_std
    ⟨1, one_pow 16⟩ isInvariant_ofBraided_sVec).symm⟩

section

attribute [local instance] Mext.productCommGroup

/-- Property. The product of the classes of two modular extensions is the class of every product
of them over `sVec`. -/
theorem mk_mul_mk {E₁ E₂ E₃ : ModularExtension SVec.1} (h : IsProductOverSVec E₁ E₂ E₃) :
    Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃ :=
  Mext.productClass_mk h

/-- Property. The group law is the product of modular extensions, and nothing else: the class
of `E₃` is the product of the classes of `E₁` and `E₂` exactly when `E₃` is a product of `E₁`
and `E₂` over `sVec`. -/
theorem mk_mul_mk_eq_iff_isProductOverSVec (E₁ E₂ E₃ : ModularExtension SVec.1) :
    Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃ ↔ IsProductOverSVec E₁ E₂ E₃ := by
  rw [productCommGroup_eq_classCommGroup]
  exact Sixteen.mk_mul_mk_eq_iff_isProductOverSVec E₁ E₂ E₃

/-- Property. A class is the product of two classes exactly when its braiding invariant is the
product of their braiding invariants. -/
theorem mk_mul_mk_eq_iff_invariant (E₁ E₂ E₃ : ModularExtension SVec.1) :
    Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃ ↔ invariant E₃ = invariant E₁ * invariant E₂ := by
  rw [productCommGroup_eq_classCommGroup]
  exact mk_mul_mk_eq_iff E₁ E₂ E₃

/-- Property. The identity is exactly the class of the modular extensions that are equivalent,
as extensions, to the Drinfeld centre of `sVec` with its canonical embedding. -/
theorem mk_eq_one_iff_isEquivalentExtension (E : ModularExtension SVec.1) :
    Mext.mk E = 1 ↔ IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι := by
  refine ⟨fun h1 => ?_, fun hE => Mext.mk_eq_centreClass E hE⟩
  obtain ⟨E₀, h₀⟩ := exists_isEquivalentExtension_ofBraided
  exact h₀.trans ((mk_eq_mk_iff E₀ E).1 ((Mext.mk_eq_centreClass E₀ h₀).trans h1.symm))

/-- Property. The identity is the class of the extensions of braiding invariant `1`. -/
theorem mk_eq_one_iff_invariant (E : ModularExtension SVec.1) :
    Mext.mk E = 1 ↔ invariant E = 1 := by
  rw [productCommGroup_eq_classCommGroup]
  exact mk_eq_one_iff E

/-- Property. The group is cyclic of order sixteen: it is isomorphic to `ℤ/16`. -/
theorem nonempty_mulEquiv_zmod : Nonempty (Mext SVec.1 ≃* Multiplicative (ZMod 16)) := by
  rw [productCommGroup_eq_classCommGroup]
  exact nonempty_mulEquiv_zmod_sixteen

/-- Property. The group has sixteen elements. -/
theorem card_mext : Nat.card (Mext SVec.1) = 16 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  exact ZMod.card 16

/-- Example. The standard extensions multiply as their sixteenth roots of unity. -/
theorem mk_std_mul_mk_std (ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}) (hξ : ξ₃.1 = ξ₁.1 * ξ₂.1) :
    Mext.mk (std ξ₁) * Mext.mk (std ξ₂) = Mext.mk (std ξ₃) :=
  Mext.productClass_mk ((isProductOverSVec_std_iff ξ₁ ξ₂ ξ₃).2 hξ)

/-- Example. The class of the standard extension of the root `1` is the identity. -/
theorem mk_std_one : Mext.mk (std ⟨1, one_pow 16⟩) = 1 :=
  (mk_eq_one_iff_invariant _).2 (invariant_std _)

/-- Example. The class of the standard extension of the root `-1` has order two: it is not the
identity and its square is. -/
theorem mk_std_neg_one :
    Mext.mk (std ⟨-1, by norm_num⟩) ≠ 1 ∧
      Mext.mk (std ⟨-1, by norm_num⟩) * Mext.mk (std ⟨-1, by norm_num⟩) = 1 := by
  refine ⟨fun h1 => ?_, ?_⟩
  · have h2 := (mk_eq_one_iff_invariant _).1 h1
    rw [invariant_std] at h2
    norm_num at h2
  · rw [mk_std_mul_mk_std _ _ ⟨1, one_pow 16⟩ (by norm_num)]
    exact mk_std_one

/-- Example. The class of the standard extension of a primitive sixteenth root of unity, an
Ising category, has order sixteen, so it generates the group. -/
theorem orderOf_mk_std (ξ : {ξ : ℂ // ξ ^ 16 = 1}) (hξ : IsPrimitiveRoot ξ.1 16) :
    orderOf (Mext.mk (std ξ)) = 16 := by
  rw [productCommGroup_eq_classCommGroup, orderOf_mk, invariant_std]
  exact hξ.eq_orderOf.symm

/-- Property. The inverse of the class of a standard extension is the class of the standard
extension of the inverse root. -/
theorem inv_mk_std (ξ ξ' : {ξ : ℂ // ξ ^ 16 = 1}) (hξ : ξ.1 * ξ'.1 = 1) :
    (Mext.mk (std ξ))⁻¹ = Mext.mk (std ξ') := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mk_std_mul_mk_std ξ ξ' ⟨1, one_pow 16⟩ hξ.symm]
  exact mk_std_one

/-- Property. The additive group law of the central charge theorem is this group law: an
additive group structure on `Mext(sVec)` whose sums are the classes of the products over `sVec`
has the sums `x + y = x * y`. -/
theorem add_eq_mul (A : AddGroup (Mext SVec.1))
    (hA : ∀ (x y : Mext SVec.1) (E₁ E₂ E₃ : ModularExtension SVec.1), Mext.mk E₁ = x →
      Mext.mk E₂ = y → IsProductOverSVec E₁ E₂ E₃ → x + y = Mext.mk E₃) (x y : Mext SVec.1) :
    x + y = x * y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h₃⟩ := exists_isProductOverSVec E₁ E₂
  exact (hA _ _ E₁ E₂ E₃ rfl rfl h₃).trans (mk_mul_mk h₃).symm

/-- Property. The group law is that of the statement that `Mext(sVec)` is a group: a group
structure, not assumed commutative, whose products are the classes of the products over `sVec`
has the products of this one. -/
theorem mul_eq_mul_of_group (H : Group (Mext SVec.1))
    (hH : ∀ (x y : Mext SVec.1) (E₁ E₂ E₃ : ModularExtension SVec.1), Mext.mk E₁ = x →
      Mext.mk E₂ = y → IsProductOverSVec E₁ E₂ E₃ → H.mul x y = Mext.mk E₃) (x y : Mext SVec.1) :
    H.mul x y = Mext.productCommGroup.mul x y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h₃⟩ := exists_isProductOverSVec E₁ E₂
  exact (hH _ _ E₁ E₂ E₃ rfl rfl h₃).trans (mk_mul_mk h₃).symm

/-- Example. The toric code, its own square by the computation of the local modules over the
condensed fermion, is the identity; the three fermion category, with square the toric code, is
not the identity. -/
theorem mk_toric_eq_one :
    Mext.mk toricSVecExtension = 1 ∧ Mext.mk threeFermionSVecExtension ≠ 1 ∧
      Mext.mk threeFermionSVecExtension * Mext.mk threeFermionSVecExtension = 1 := by
  have h : Mext.mk toricSVecExtension = 1 :=
    mul_eq_left.1 (mk_mul_mk isProductOverSVec_toric_toric)
  refine ⟨h, fun h' => not_isProductOverSVec_toric_toric_threeFermion
    ((mk_mul_mk_eq_iff_isProductOverSVec _ _ _).1 ?_), ?_⟩
  · rw [h, h', one_mul]
  · exact (mk_mul_mk isProductOverSVec_threeFermion_threeFermion).trans h

/-- Property. Multiplication by a class is the action of that class on the classes of the modular
extensions of `sVec` (`TensorCat.IsMextAction`). -/
theorem isMextAction_mul : IsMextAction fun g x : Mext SVec.1 => g * x :=
  ⟨fun N M => exists_isProductOverSVec M N,
    fun _ _ _ hP => (mul_comm _ _).trans (mk_mul_mk hP)⟩

/-- Non-example. The products over `sVec` do not follow a law translated by a class `a` other
than the identity, for which the product of `x` and `y` is `a * x * y`. -/
theorem not_product_translate (a : Mext SVec.1) (ha : a ≠ 1) :
    ¬ ∀ E₁ E₂ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ →
      a * Mext.mk E₁ * Mext.mk E₂ = Mext.mk E₃ := by
  intro h
  obtain ⟨E₃, h₃⟩ := exists_product (std ⟨1, one_pow 16⟩) (std ⟨1, one_pow 16⟩)
  have h2 := h _ _ _ h₃
  rw [← mk_mul_mk h₃, mk_std_one] at h2
  simp only [mul_one] at h2
  exact ha h2

/-- Non-example. The identity does not determine the group: another commutative group law with
the same identity gives the class of the standard extension of `-1` a square other than the
identity, which is its square in this group. -/
theorem exists_one_eq_and_mul_ne :
    ∃ G : CommGroup (Mext SVec.1), G.one = Mext.productCommGroup.one ∧
      G.mul (Mext.mk (std ⟨-1, by norm_num⟩)) (Mext.mk (std ⟨-1, by norm_num⟩)) ≠
        Mext.productCommGroup.one ∧
      Mext.productCommGroup.mul (Mext.mk (std ⟨-1, by norm_num⟩))
        (Mext.mk (std ⟨-1, by norm_num⟩)) = Mext.productCommGroup.one := by
  obtain ⟨G, h1, h2⟩ := exists_commGroup_one_eq_and_mul_ne ⟨-1, by norm_num⟩ rfl
  rw [← productCommGroup_eq_classCommGroup] at h1
  rw [h1] at h2
  exact ⟨G, h1, h2, mk_std_neg_one.2⟩

end

end TensorCat.MextProductGroupSanity
