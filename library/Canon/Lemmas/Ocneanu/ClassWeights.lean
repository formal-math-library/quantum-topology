/-
Left characters of the endomorphisms of the unit object and averaging data with class weights.
-/
import Canon.Lemmas.Ocneanu.Averaging
import Canon.Lemmas.TensorCat.Component

/-!
# Class weights for averaging data

An endomorphism `g` of the unit object acts on every object `B` from the left,
`TensorCat.Ocneanu.leftAct g B : B ⟶ B`; on a split object it acts by a scalar, the value at `g`
of the left character `TensorCat.Ocneanu.leftChar k B`. For averaging data `d`:

* `AveragingData.zeta_eq_smul`: on a split object `B` the endomorphism `d.zeta B` is the scalar
  `∑ i, w i * leftChar k B (ltr i)`, with `ltr i` the left trace of the identity of `S i`;
* `AveragingData.sum_leftChar_eq_of_tensor_ne_zero`: these scalars agree on two split objects
  with nonzero tensor product (`zeta` is balanced: `zeta_tensor`, `zeta_tensor'`);
* `AveragingData.classData`: weights of the form `c (chi i) * rdim i`, a function of the left
  character `chi i` of `S i` times the value `rdim i` of `chi i` on the right trace of the
  identity of `S i`, satisfy the link condition;
* `AveragingData.classSum d p q`: the scalar of `zeta` on an object of left character `q` for
  the weights `rdim i` on the members of left character `p` and `0` elsewhere;
* `AveragingData.classSum_eq_self_of_ne_zero`: a class sum `classSum d p q` is `0` or
  `classSum d p p`;
* `AveragingData.exists_isIso_zeta`: if `classSum d (chi j) (chi j) ≠ 0` for all `j`, the
  weights `rdim i / classSum d (chi i) (chi i)` make `zeta` invertible in characteristic zero:
  on `S j` it is the number of classes `p` with `classSum d p (chi j) ≠ 0`.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory SquaredNorm Pivotal

universe w v u

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

section LeftAct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism of an object `B` induced by an endomorphism `g` of the unit object acting
on the left: `B ≅ 𝟙 ⊗ B ⟶ 𝟙 ⊗ B ≅ B`. -/
def leftAct (g : 𝟙_ C ⟶ 𝟙_ C) (B : C) : B ⟶ B :=
  (λ_ B).inv ≫ g ▷ B ≫ (λ_ B).hom

/-- The left action of an endomorphism of the unit object is natural. -/
theorem leftAct_naturality (g : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    leftAct g X ≫ f = f ≫ leftAct g Y :=
  leftUnitor_conj_naturality g f

/-- The identity of the unit object acts as the identity. -/
@[simp]
theorem leftAct_id (B : C) : leftAct (𝟙 (𝟙_ C)) B = 𝟙 B := by
  simp [leftAct]

/-- The left action of a composite is the composite of the left actions. -/
theorem leftAct_comp (f g : 𝟙_ C ⟶ 𝟙_ C) (B : C) :
    leftAct (f ≫ g) B = leftAct f B ≫ leftAct g B := by
  simp [leftAct]

/-- On a tensor product the left action is the left action on the first factor. -/
theorem leftAct_tensor (g : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    leftAct g (X ⊗ Y) = leftAct g X ▷ Y := by
  dsimp only [leftAct]
  monoidal

/-- On the unit object the left action of `g` is `g`. -/
theorem leftAct_unit (g : 𝟙_ C ⟶ 𝟙_ C) : leftAct g (𝟙_ C) = g := by
  simp [leftAct, unitors_equal, unitors_inv_equal]

end LeftAct

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left action is additive in the endomorphism of the unit object. -/
theorem leftAct_add (f g : 𝟙_ C ⟶ 𝟙_ C) (B : C) :
    leftAct (f + g) B = leftAct f B + leftAct g B := by
  simp [leftAct]

/-- The left action is linear in the endomorphism of the unit object. -/
theorem leftAct_smul (a : k) (g : 𝟙_ C ⟶ 𝟙_ C) (B : C) :
    leftAct (a • g) B = a • leftAct g B := by
  simp [leftAct]

variable (k) in
/-- The left character of an object `B`: the scalar by which an endomorphism of the unit
object acts on `B` from the left. For a split object it is a character of the algebra of
endomorphisms of the unit object. -/
noncomputable def leftChar (B : C) (g : 𝟙_ C ⟶ 𝟙_ C) : k :=
  coeff k (leftAct g B)

variable {B : C} (hB : IsSplit k B)

include hB

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a split object an endomorphism of the unit object acts by the value of the left
character. -/
theorem leftAct_eq_smul (g : 𝟙_ C ⟶ 𝟙_ C) : leftAct g B = leftChar k B g • 𝟙 B :=
  hB.eq_smul _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The left character of a split object is `1` on the identity. -/
theorem leftChar_id : leftChar k B (𝟙 (𝟙_ C)) = 1 := by
  rw [leftChar, leftAct_id, hB.coeff_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The left character of a split object is multiplicative. -/
theorem leftChar_comp (f g : 𝟙_ C ⟶ 𝟙_ C) :
    leftChar k B (f ≫ g) = leftChar k B f * leftChar k B g := by
  refine hB.coeff_eq ?_
  rw [leftAct_comp, leftAct_eq_smul hB f, leftAct_eq_smul hB g]
  simp [smul_smul, mul_comm]

omit [MonoidalLinear k C] in
/-- The left character of a split object is additive. -/
theorem leftChar_add (f g : 𝟙_ C ⟶ 𝟙_ C) :
    leftChar k B (f + g) = leftChar k B f + leftChar k B g := by
  rw [leftChar, leftAct_add, hB.coeff_add]
  rfl

/-- The left character of a split object is linear. -/
theorem leftChar_smul (a : k) (g : 𝟙_ C ⟶ 𝟙_ C) :
    leftChar k B (a • g) = a * leftChar k B g := by
  rw [leftChar, leftAct_smul, hB.coeff_smul]
  rfl

omit [MonoidalLinear k C] in
/-- The left character of a split object commutes with finite sums. -/
theorem leftChar_sum {J : Type*} (s : Finset J) (f : J → (𝟙_ C ⟶ 𝟙_ C)) :
    leftChar k B (∑ j ∈ s, f j) = ∑ j ∈ s, leftChar k B (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : leftAct (0 : 𝟙_ C ⟶ 𝟙_ C) B = 0 := by simp [leftAct]
    rw [Finset.sum_empty, Finset.sum_empty, leftChar, h0, hB.coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftChar_add hB, ih]

omit hB in
/-- Split objects linked by a nonzero morphism `A ⟶ B ⊗ X` have the same left character. -/
theorem leftChar_eq_of_hom_ne_zero {A B : C} (hA : IsSplit k A) (hB : IsSplit k B) (X : C)
    (f : A ⟶ B ⊗ X) (hf : f ≠ 0) : leftChar k A = leftChar k B := by
  funext g
  have h := leftAct_naturality g f
  rw [leftAct_tensor, leftAct_eq_smul hA, leftAct_eq_smul hB, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h
  by_contra hne
  have h0 : (leftChar k A g - leftChar k B g) • f = 0 := by rw [sub_smul, h, sub_self]
  exact hf ((smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne))

omit hB in
/-- The left trace of the identity of `X` is an eigenvector of the multiplication by
endomorphisms of the unit object, with the left character of the dual `X'`. -/
theorem leftTrace_comp_eq_smul (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
    (hX' : IsSplit k X') (g : 𝟙_ C ⟶ 𝟙_ C) :
    leftTrace X X' (𝟙 X) ≫ g = leftChar k X' g • leftTrace X X' (𝟙 X) := by
  have h := leftAct_naturality g (ε_ X X')
  rw [leftAct_unit, leftAct_tensor, leftAct_eq_smul hX', MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Category.id_comp] at h
  unfold leftTrace
  rw [Category.assoc, Category.assoc, ← h]
  simp

/-- If the left character of a split object `B` does not vanish on the left trace of the
identity of `X`, it is the left character of the dual `X'`. -/
theorem leftChar_eq_of_leftChar_leftTrace_ne_zero (X X' : C) [ExactPairing X X']
    [ExactPairing X' X] (hX' : IsSplit k X')
    (h : leftChar k B (leftTrace X X' (𝟙 X)) ≠ 0) : leftChar k B = leftChar k X' := by
  funext g
  have h1 := congrArg (leftChar k B) (leftTrace_comp_eq_smul X X' hX' g)
  rw [leftChar_comp hB, leftChar_smul hB] at h1
  exact mul_left_cancel₀ h (h1.trans (mul_comm _ _))

end Linear

namespace AveragingData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- The left character of a member of the frame. -/
noncomputable def chi (i : d.I) : (𝟙_ C ⟶ 𝟙_ C) → k :=
  leftChar k (d.S i)

/-- The left trace of the identity of a member of the frame. -/
def ltr (i : d.I) : 𝟙_ C ⟶ 𝟙_ C :=
  leftTrace (d.S i) (d.S' i) (𝟙 (d.S i))

/-- The right dimension of a member of the frame: the value of its left character on the
right trace of its identity. -/
noncomputable def rdim (i : d.I) : k :=
  d.chi i (rightTrace (d.S i) (d.S' i) (𝟙 (d.S i)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `zeta` is the weighted sum of the left actions of the left traces of the identities of the
members. -/
theorem zeta_eq_sum (B : C) : d.zeta B = ∑ i, d.w i • leftAct (d.ltr i) B :=
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a split object `zeta` is a scalar. -/
theorem zeta_eq_smul {B : C} (hB : IsSplit k B) :
    d.zeta B = (∑ i, d.w i * leftChar k B (d.ltr i)) • 𝟙 B := by
  rw [zeta_eq_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftAct_eq_smul hB, smul_smul]

/-- The scalars of `zeta` on two split objects with nonzero tensor product agree: `zeta` is
balanced. -/
theorem sum_leftChar_eq_of_tensor_ne_zero {X B : C} (hX : IsSplit k X) (hB : IsSplit k B)
    (h : 𝟙 (X ⊗ B) ≠ 0) :
    ∑ i, d.w i * leftChar k X (d.ltr i) = ∑ i, d.w i * leftChar k B (d.ltr i) := by
  have h1 := d.zeta_tensor X B
  have h2 := d.zeta_tensor' X B
  rw [d.zeta_eq_smul hX, MonoidalLinear.smul_whiskerRight, id_whiskerRight] at h1
  rw [d.zeta_eq_smul hB, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, h1] at h2
  by_contra hne
  have h0 : (∑ i, d.w i * leftChar k X (d.ltr i) - ∑ i, d.w i * leftChar k B (d.ltr i)) •
      𝟙 (X ⊗ B) = 0 := by rw [sub_smul, h2, sub_self]
  exact h ((smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne))

/-- The same frame with other weights satisfying the link condition. -/
def withWeights (w : d.I → k)
    (hw : ∀ (i j : d.I) (X : C) (f : d.S j ⟶ d.S i ⊗ X), f ≠ 0 → ∀ s t : k,
      s • rightTrace (d.S i) (d.S' i) (𝟙 (d.S i)) =
        t • rightTrace (d.S j) (d.S' j) (𝟙 (d.S j)) → w i * s = w j * t) :
    AveragingData k C :=
  { d with w := w, link := hw }

/-- Weights that are a function of the left character times the right dimension satisfy the
link condition. -/
noncomputable def classData (c : ((𝟙_ C ⟶ 𝟙_ C) → k) → k) : AveragingData k C :=
  d.withWeights (fun i => c (d.chi i) * d.rdim i) (by
    intro i j X f hf s t hst
    have hχ : d.chi j = d.chi i :=
      leftChar_eq_of_hom_ne_zero (d.frame.split j) (d.frame.split i) X f hf
    have h := congrArg (d.chi i) hst
    rw [chi, leftChar_smul (d.frame.split i), leftChar_smul (d.frame.split i)] at h
    change c (d.chi i) * d.rdim i * s = c (d.chi j) * d.rdim j * t
    have h' : s * d.rdim i = t * d.rdim j := by
      unfold rdim
      rw [hχ]
      exact h
    rw [hχ, mul_assoc, mul_assoc, mul_comm _ s, mul_comm _ t, h'])

/-- The scalar of `zeta` on a split object, for class weights. -/
theorem classData_zeta_eq_smul (c : ((𝟙_ C ⟶ 𝟙_ C) → k) → k) {B : C}
    (hB : IsSplit k B) :
    (d.classData c).zeta B =
      (∑ i, c (d.chi i) * d.rdim i * leftChar k B (d.ltr i)) • 𝟙 B :=
  (d.classData c).zeta_eq_smul hB

open Classical in
/-- The scalar of `zeta` for the weights supported on the members with left character `p`,
on an object with left character `q`: the sum over the members `i` with left character `p`
of the right dimension of `i` times `q` of the left trace of the identity of `i`. -/
noncomputable def classSum (p q : (𝟙_ C ⟶ 𝟙_ C) → k) : k :=
  ∑ i, if d.chi i = p then d.rdim i * q (d.ltr i) else 0

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
open Classical in
/-- The class sum as a sum over the members of left character `p`. -/
theorem classSum_eq_sum_filter (p q : (𝟙_ C ⟶ 𝟙_ C) → k) :
    d.classSum p q = ∑ i ∈ Finset.univ.filter (fun i => d.chi i = p), d.rdim i * q (d.ltr i) :=
  (Finset.sum_filter _ _).symm

/-- The class sums at the left characters of two split objects with nonzero tensor product
agree. -/
theorem classSum_eq_of_tensor_ne_zero (p : (𝟙_ C ⟶ 𝟙_ C) → k) {X B : C} (hX : IsSplit k X)
    (hB : IsSplit k B) (h : 𝟙 (X ⊗ B) ≠ 0) :
    d.classSum p (leftChar k X) = d.classSum p (leftChar k B) := by
  classical
  have key := (d.classData fun q => if q = p then 1 else 0).sum_leftChar_eq_of_tensor_ne_zero
    hX hB h
  have e : ∀ q : (𝟙_ C ⟶ 𝟙_ C) → k, d.classSum p q =
      ∑ i, (if d.chi i = p then 1 else 0) * d.rdim i * q (d.ltr i) := by
    intro q
    unfold classSum
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [e, e]
  exact key

end AveragingData

section Nonzero

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The tensor product of a nonzero object with a dual is not zero. -/
theorem id_tensor_ne_zero_of_exactPairing (X X' : C) [ExactPairing X X'] (h : 𝟙 X ≠ 0) :
    𝟙 (X ⊗ X') ≠ 0 := by
  intro h0
  apply h
  have hη : η_ X X' = 0 := by rw [← Category.comp_id (η_ X X'), h0, Limits.comp_zero]
  have hz := ExactPairing.evaluation_coevaluation X X'
  rw [hη, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hz
  calc 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
    _ = 0 := by rw [← hz]; simp

end Nonzero

section Iso

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {I : Type*} [Fintype I] {S : I → C}

/-- A natural endomorphism of the identity functor that is a nonzero scalar on every member of
a family is invertible on every direct sum of copies of members of the family. -/
theorem isIso_of_decomp (φ : ∀ B : C, B ⟶ B)
    (hφ : ∀ {X Y : C} (f : X ⟶ Y), φ X ≫ f = f ≫ φ Y) (z : I → k)
    (hz : ∀ i, φ (S i) = z i • 𝟙 (S i)) (hz0 : ∀ i, z i ≠ 0) {B : C}
    (D : Decomp S B) : IsIso (φ B) := by
  have key : ∀ i a, φ B ≫ D.π i a ≫ D.ι i a = z i • (D.π i a ≫ D.ι i a) := by
    intro i a
    rw [← Category.assoc, hφ, Category.assoc, hz]
    simp
  have key' : ∀ i a, D.π i a ≫ D.ι i a ≫ φ B = z i • (D.π i a ≫ D.ι i a) := by
    intro i a
    rw [← hφ, hz]
    simp
  refine ⟨⟨∑ i, ∑ a, (z i)⁻¹ • (D.π i a ≫ D.ι i a), ?_, ?_⟩⟩
  · rw [Preadditive.comp_sum]
    conv_rhs => rw [← D.total]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Linear.comp_smul, key, smul_smul, inv_mul_cancel₀ (hz0 i), one_smul]
  · rw [Preadditive.sum_comp]
    conv_rhs => rw [← D.total]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Linear.smul_comp, Category.assoc, key', smul_smul, inv_mul_cancel₀ (hz0 i), one_smul]

end Iso

namespace AveragingData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- A nonzero class sum at the left character of a split object is the class sum at the
class itself. -/
theorem classSum_eq_self_of_ne_zero (p : (𝟙_ C ⟶ 𝟙_ C) → k) {B : C} (hB : IsSplit k B)
    (h : d.classSum p (leftChar k B) ≠ 0) : d.classSum p (leftChar k B) = d.classSum p p := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp : d.chi i = p := by
    by_contra hne
    exact hi (if_neg hne)
  rw [if_pos hp] at hi
  have hl : leftChar k B (d.ltr i) ≠ 0 := right_ne_zero_of_mul hi
  have hB' : leftChar k B = leftChar k (d.S' i) :=
    leftChar_eq_of_leftChar_leftTrace_ne_zero hB (d.S i) (d.S' i) (d.frame'.split i) hl
  have hne : 𝟙 (d.S i ⊗ d.S' i) ≠ 0 :=
    id_tensor_ne_zero_of_exactPairing (d.S i) (d.S' i) (d.frame.split i).id_ne_zero
  rw [hB', ← d.classSum_eq_of_tensor_ne_zero p (d.frame.split i) (d.frame'.split i) hne]
  change d.classSum p (d.chi i) = _
  rw [hp]

open Classical in
/-- For the weights `rdim i / classSum (chi i) (chi i)` the scalar of `zeta` on a member of
the frame is the number of classes `p` with nonzero class sum at the member. -/
theorem sum_inv_classSum_eq_card (j : d.I) :
    ∑ i, (d.classSum (d.chi i) (d.chi i))⁻¹ * d.rdim i * d.chi j (d.ltr i) =
      (((Finset.univ.image d.chi).filter fun p => d.classSum p (d.chi j) ≠ 0).card : k) := by
  rw [← Finset.sum_boole, ← Finset.sum_fiberwise_of_maps_to (g := d.chi)
    (t := Finset.univ.image d.chi) fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => d.chi i = p),
      (d.classSum (d.chi i) (d.chi i))⁻¹ * d.rdim i * d.chi j (d.ltr i) =
      (d.classSum p p)⁻¹ * d.classSum p (d.chi j) := by
    rw [d.classSum_eq_sum_filter p (d.chi j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2, mul_assoc]
  rw [h1]
  split_ifs with h0
  · have h2 : d.classSum p (d.chi j) = d.classSum p p :=
      d.classSum_eq_self_of_ne_zero p (d.frame.split j) h0
    rw [h2] at h0 ⊢
    exact inv_mul_cancel₀ h0
  · rw [not_not.1 h0, mul_zero]

/-- **Class weights with invertible `zeta`.** In characteristic zero, if the class sum of every
member of the frame at its own class is not zero, then for the weights
`rdim i / classSum (chi i) (chi i)` on the same frame the natural endomorphism `zeta` is
invertible. -/
theorem exists_isIso_zeta [CharZero k]
    (h : ∀ j, d.classSum (d.chi j) (d.chi j) ≠ 0) :
    ∃ D : AveragingData k C, ∀ B : C, IsIso (D.zeta B) := by
  classical
  refine ⟨d.classData fun p => (d.classSum p p)⁻¹, fun B => ?_⟩
  obtain ⟨Dec⟩ := d.decomp B
  refine isIso_of_decomp (S := d.S) (fun B => (d.classData fun p => (d.classSum p p)⁻¹).zeta B)
    (fun f => ((d.classData fun p => (d.classSum p p)⁻¹).zeta_naturality f).symm)
    (fun j => ∑ i, (d.classSum (d.chi i) (d.chi i))⁻¹ * d.rdim i * d.chi j (d.ltr i))
    (fun j => d.classData_zeta_eq_smul _ (d.frame.split j)) (fun j => ?_) Dec
  rw [d.sum_inv_classSum_eq_card j]
  refine (Nat.cast_ne_zero (R := k)).2 (Finset.card_ne_zero_of_mem (a := d.chi j) ?_)
  exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), h j⟩

end AveragingData

end TensorCat.Ocneanu
