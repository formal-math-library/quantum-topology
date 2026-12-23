/-
Functions on a group that are finite in every slab of a height, and their classes at a stage.
-/
import Canon.Lemmas.TwistedAlexander.Detection.FiniteInverse
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Functions finite in slabs

For a height on a group, the functions with finitely many values in every slab are a module over
the group ring by convolution; they contain the formal series of both directions.  At a stage
with coset representatives `s` and an abelian quotient `f`, such a function has a sum over each
class of elements, and this sum carries convolutions to products with block matrices.

* `TwistedAlexanderB.Detection.conv`, `IsSlabFinite`
* `TwistedAlexanderB.Detection.classFun`, `classFun_conv`, `classVec_vecConv`
-/

noncomputable section

open MonoidAlgebra Matrix

namespace TwistedAlexanderB.Detection

variable {G : Type*} [Group G] {l m n : Type*}

/-- The convolution of a function with an element of the rational group ring. -/
def conv (u : G → ℚ) (a : MonoidAlgebra ℚ G) : G → ℚ :=
  fun g => a.coeff.sum fun h q => u (g * h⁻¹) * q

theorem conv_single (u : G → ℚ) (h : G) (q : ℚ) (g : G) :
    conv u (single h q) g = u (g * h⁻¹) * q := by
  simp [conv, coeff_single]

theorem conv_zero (u : G → ℚ) : conv u 0 = 0 := by
  funext g
  simp [conv]

theorem zero_conv (a : MonoidAlgebra ℚ G) : conv (0 : G → ℚ) a = 0 := by
  funext g
  simp [conv]

theorem conv_add (u : G → ℚ) (a b : MonoidAlgebra ℚ G) :
    conv u (a + b) = conv u a + conv u b := by
  funext g
  simp only [conv, coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun h => by simp) fun h x y => mul_add _ _ _

theorem add_conv (u v : G → ℚ) (a : MonoidAlgebra ℚ G) :
    conv (u + v) a = conv u a + conv v a := by
  funext g
  simp only [conv, Pi.add_apply, add_mul]
  exact Finsupp.sum_add

theorem conv_neg (u : G → ℚ) (a : MonoidAlgebra ℚ G) : conv (-u) a = -conv u a := by
  funext g
  simp only [conv, Pi.neg_apply, neg_mul]
  exact Finsupp.sum_neg

theorem sub_conv (u v : G → ℚ) (a : MonoidAlgebra ℚ G) :
    conv (u - v) a = conv u a - conv v a := by
  rw [sub_eq_add_neg, add_conv, conv_neg, sub_eq_add_neg]

theorem conv_sum {ι : Type*} (s : Finset ι) (u : G → ℚ) (a : ι → MonoidAlgebra ℚ G) :
    conv u (∑ i ∈ s, a i) = ∑ i ∈ s, conv u (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conv_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, conv_add, ih]

theorem sum_conv {ι : Type*} (s : Finset ι) (u : ι → G → ℚ) (a : MonoidAlgebra ℚ G) :
    conv (∑ i ∈ s, u i) a = ∑ i ∈ s, conv (u i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_conv]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_conv, ih]

theorem conv_mul (u : G → ℚ) (a b : MonoidAlgebra ℚ G) :
    conv u (a * b) = conv (conv u a) b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp [conv_zero]
  | add b b' hb hb' => rw [mul_add, conv_add, conv_add, hb, hb']
  | single k q =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [conv_zero, zero_conv]
    | add a a' ha ha' => rw [add_mul, conv_add, conv_add, add_conv, ha, ha']
    | single h p =>
      funext g
      simp only [single_mul_single, conv_single, _root_.mul_inv_rev, mul_assoc]

theorem conv_coeff (a b : MonoidAlgebra ℚ G) :
    conv (fun g => a.coeff g) b = fun g => (a * b).coeff g := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => funext g; simp [conv_zero]
  | add b b' hb hb' => funext g; simp [mul_add, conv_add, hb, hb']
  | single k q =>
    funext g
    rw [conv_single, MonoidAlgebra.coeff_mul_single_eq_coeff_mul (g * k⁻¹)
      fun _ _ => eq_mul_inv_iff_mul_eq.symm]

/-- The convolution of a row of functions with a matrix. -/
def vecConv [Fintype m] (u : m → G → ℚ) (M : Matrix m n (MonoidAlgebra ℚ G)) : n → G → ℚ :=
  fun j => ∑ r, conv (u r) (M r j)

theorem vecConv_mul [Fintype m] [Fintype n] (u : m → G → ℚ) (M : Matrix m n (MonoidAlgebra ℚ G))
    (N : Matrix n l (MonoidAlgebra ℚ G)) : vecConv u (M * N) = vecConv (vecConv u M) N := by
  funext i
  simp only [vecConv, Matrix.mul_apply, conv_sum, sum_conv, conv_mul]
  exact Finset.sum_comm

theorem vecConv_sub [Fintype m] (u v : m → G → ℚ) (M : Matrix m n (MonoidAlgebra ℚ G)) :
    vecConv (u - v) M = vecConv u M - vecConv v M := by
  funext i
  simp [vecConv, sub_conv]

theorem vecConv_add [Fintype m] (u : m → G → ℚ) (M N : Matrix m n (MonoidAlgebra ℚ G)) :
    vecConv u (M + N) = vecConv u M + vecConv u N := by
  funext i
  simp [vecConv, conv_add, Finset.sum_add_distrib]

theorem vecConv_matrix_zero [Fintype m] (u : m → G → ℚ) :
    vecConv u (0 : Matrix m n (MonoidAlgebra ℚ G)) = 0 := by
  funext i
  simp [vecConv, conv_zero]

theorem zero_vecConv [Fintype m] (M : Matrix m n (MonoidAlgebra ℚ G)) :
    vecConv (0 : m → G → ℚ) M = 0 := by
  funext i
  simp [vecConv, zero_conv]

/-- Only finitely many values in every slab of the height. -/
def IsSlabFinite (φ : G → ℝ) (u : G → ℚ) : Prop :=
  ∀ R : ℝ, {g | u g ≠ 0 ∧ |φ g| ≤ R}.Finite

variable {φ : G → ℝ}

omit [Group G] in
theorem IsSlabFinite.zero : IsSlabFinite φ (0 : G → ℚ) := fun R => by simp

omit [Group G] in
theorem IsSlabFinite.add {u v : G → ℚ} (hu : IsSlabFinite φ u) (hv : IsSlabFinite φ v) :
    IsSlabFinite φ (u + v) := fun R => ((hu R).union (hv R)).subset fun g ⟨h, hR⟩ => by
  by_cases h' : u g = 0
  · exact Or.inr ⟨fun hv' => h (by simp [h', hv']), hR⟩
  · exact Or.inl ⟨h', hR⟩

omit [Group G] in
theorem IsSlabFinite.neg {u : G → ℚ} (hu : IsSlabFinite φ u) : IsSlabFinite φ (-u) :=
  fun R => (hu R).subset fun g ⟨h, hR⟩ => ⟨fun h' => h (by simp [h']), hR⟩

omit [Group G] in
theorem IsSlabFinite.sum {ι : Type*} (s : Finset ι) {u : ι → G → ℚ}
    (hu : ∀ i ∈ s, IsSlabFinite φ (u i)) : IsSlabFinite φ (∑ i ∈ s, u i) :=
  Finset.sum_induction u (IsSlabFinite φ) (fun _ _ => IsSlabFinite.add) IsSlabFinite.zero hu

theorem IsSlabFinite.conv (hshift : ∀ h, ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C) {u : G → ℚ}
    (hu : IsSlabFinite φ u) (a : MonoidAlgebra ℚ G) : IsSlabFinite φ (conv u a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simpa [conv_zero] using IsSlabFinite.zero
  | add a b ha hb => simpa [conv_add] using ha.add hb
  | single h q =>
    intro R
    obtain ⟨C, hC⟩ := hshift h
    refine ((hu (R + C)).image (· * h)).subset fun g ⟨hg, hR⟩ =>
      ⟨g * h⁻¹, ⟨fun h' => hg (by simp [conv_single, h']), ?_⟩, inv_mul_cancel_right g h⟩
    have h1 := hC (g * h⁻¹)
    rw [inv_mul_cancel_right] at h1
    rw [abs_le] at h1 hR ⊢
    constructor <;> linarith [h1.1, h1.2, hR.1, hR.2]

theorem IsSlabFinite.vecConv [Fintype m] (hshift : ∀ h, ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C)
    {u : m → G → ℚ} (hu : ∀ r, IsSlabFinite φ (u r)) (M : Matrix m n (MonoidAlgebra ℚ G)) (j : n) :
    IsSlabFinite φ (vecConv u M j) :=
  IsSlabFinite.sum _ fun r _ => (hu r).conv hshift _

section Stage

variable {K : Subgroup G} [K.Normal] {H : Type*} [CommGroup H] {f : K →* H} {s : G ⧸ K → G}
  {hs : ∀ a, (s a : G ⧸ K) = a} {ψ : H → ℝ}

variable (f s hs) in
/-- The class of an element at the stage: its coset and its image in the abelian quotient. -/
def classOf (g : G) : (G ⧸ K) × H := ((g : G ⧸ K), f (shiftElt s hs 1 g))

variable (f s hs) in
/-- Right translation of classes. -/
def classShift (x : (G ⧸ K) × H) (g : G) : (G ⧸ K) × H :=
  (x.1 * (g : G ⧸ K), x.2 * f (shiftElt s hs x.1 g))

theorem classOf_mul (g h : G) :
    classOf f s hs (g * h) = classShift f s hs (classOf f s hs g) h := by
  simp [classOf, classShift, shiftElt_mul]

theorem classShift_mul (x : (G ⧸ K) × H) (g h : G) :
    classShift f s hs x (g * h) = classShift f s hs (classShift f s hs x g) h := by
  simp [classShift, shiftElt_mul, mul_assoc]

theorem classShift_one (x : (G ⧸ K) × H) : classShift f s hs x 1 = x := by
  simp [classShift, shiftElt_one]

variable (φ s ψ) in
/-- The height of a class. -/
def classHeight (x : (G ⧸ K) × H) : ℝ := ψ x.2 + φ (s x.1)

variable (h1 : s 1 = 1) (hadd : ∀ a b, ψ (a * b) = ψ a + ψ b)
  (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g)

include h1 hφ in
theorem classHeight_classOf (g : G) : classHeight φ s ψ (classOf f s hs g) = φ g :=
  (height_eq (hs := hs) h1 hφ g).symm

variable (f s hs) in
/-- The sum of a function over a class. -/
def classFun (u : G → ℚ) (x : (G ⧸ K) × H) : ℚ :=
  ∑ᶠ g ∈ {g | classOf f s hs g = x}, u g

include h1 hφ in
/-- A function finite in slabs has finite support in every class. -/
theorem finite_class {u : G → ℚ} (hu : IsSlabFinite φ u) (x : (G ⧸ K) × H) :
    ({g | classOf f s hs g = x} ∩ Function.support u).Finite :=
  (hu |classHeight φ s ψ x|).subset fun g ⟨hg, hg'⟩ =>
    ⟨hg', by rw [← classHeight_classOf (hs := hs) h1 hφ g, hg]⟩

include h1 hφ in
theorem classFun_add {u v : G → ℚ} (hu : IsSlabFinite φ u) (hv : IsSlabFinite φ v) :
    classFun f s hs (u + v) = classFun f s hs u + classFun f s hs v := by
  funext x
  exact finsum_mem_add_distrib' (finite_class h1 hφ hu x) (finite_class h1 hφ hv x)

theorem classFun_zero : classFun f s hs (0 : G → ℚ) = 0 := by
  funext x
  exact finsum_mem_eq_zero_of_forall_eq_zero fun _ _ => rfl

include h1 hφ in
theorem classFun_sum {ι : Type*} (t : Finset ι) {u : ι → G → ℚ}
    (hu : ∀ i ∈ t, IsSlabFinite φ (u i)) :
    classFun f s hs (∑ i ∈ t, u i) = ∑ i ∈ t, classFun f s hs (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [classFun_zero]
  | insert i t hi ih =>
    rw [Finset.forall_mem_insert] at hu
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      classFun_add h1 hφ hu.1 (IsSlabFinite.sum t hu.2), ih hu.2]

/-- Translation of a function translates the sums over classes. -/
theorem classFun_translate (u : G → ℚ) (h : G) (x : (G ⧸ K) × H) :
    classFun f s hs (fun g => u (g * h⁻¹)) x = classFun f s hs u (classShift f s hs x h⁻¹) := by
  have e : {g | classOf f s hs g = x} =
      (· * h) '' {g | classOf f s hs g = classShift f s hs x h⁻¹} := by
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · exact fun hg => ⟨g * h⁻¹, by rw [classOf_mul, hg], inv_mul_cancel_right g h⟩
    · rintro ⟨y, hy, rfl⟩
      rw [classOf_mul, hy, ← classShift_mul, inv_mul_cancel, classShift_one]
  rw [classFun, e, finsum_mem_image (mul_left_injective h).injOn, classFun]
  simp

omit [K.Normal] in
include hadd in
/-- Translations of the abelian quotient shift its height by a constant. -/
theorem exists_shift (h : H) : ∃ C, ∀ a, |ψ (a * h) - ψ a| ≤ C :=
  ⟨|ψ h|, fun a => by rw [hadd, add_sub_cancel_left]⟩

include h1 in
/-- Every class has an element. -/
theorem exists_classOf_eq (hf : Function.Surjective f) (x : (G ⧸ K) × H) :
    ∃ g, classOf f s hs g = x := by
  obtain ⟨b, h⟩ := x
  obtain ⟨k, rfl⟩ := hf h
  have e : ((k * s b : G) : G ⧸ K) = b := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 k.2, one_mul, hs]
  refine ⟨k * s b, Prod.ext e (congrArg f (Subtype.ext ?_))⟩
  simp [shiftElt, e, h1]

include h1 hφ in
/-- On an element that shares its class with no other point of the support, the sum over the class
is the value. -/
theorem classFun_classOf {u : G → ℚ} {g : G}
    (h : ∀ y, u y ≠ 0 → φ y = φ g → classOf f s hs y = classOf f s hs g → y = g) :
    classFun f s hs u (classOf f s hs g) = u g := by
  rw [classFun, finsum_mem_inter_support_eq u {y | classOf f s hs y = classOf f s hs g} {g},
    finsum_mem_singleton]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hy'⟩ => ⟨h y hy' ?_ hy, hy'⟩, fun ⟨hy, hy'⟩ => ⟨by rw [hy], hy'⟩⟩
  rw [← classHeight_classOf (hs := hs) h1 hφ y, hy, classHeight_classOf h1 hφ g]

include h1 hφ in
/-- A function on classes that is finite in the slabs of the abelian quotient has finitely many
values on the classes of a slab. -/
theorem finite_classes {X : (G ⧸ K) × H → ℚ} [Finite (G ⧸ K)]
    (hX : ∀ b, IsSlabFinite ψ fun h => X (b, h)) (R : ℝ) :
    {x | X x ≠ 0 ∧ ∃ g, classOf f s hs g = x ∧ |φ g| ≤ R}.Finite := by
  refine (Set.finite_iUnion fun b => ((hX b (R + |φ (s b)|)).image fun h => (b, h))).subset ?_
  rintro x ⟨hx, g, rfl, hg⟩
  refine Set.mem_iUnion.2 ⟨_, _, ⟨hx, ?_⟩, rfl⟩
  have e := classHeight_classOf (hs := hs) h1 hφ g
  simp only [classHeight] at e
  have h2 := abs_sub (φ g) (φ (s (classOf f s hs g).1))
  rw [show φ g - φ (s (classOf f s hs g).1) = ψ (classOf f s hs g).2 by linarith] at h2
  simp only [classOf] at h2 ⊢
  linarith

include h1 hφ in
/-- The sums over classes are finite in the slabs of the abelian quotient. -/
theorem IsSlabFinite.classFun {u : G → ℚ} (hu : IsSlabFinite φ u) (b : G ⧸ K) :
    IsSlabFinite ψ fun h => classFun f s hs u (b, h) := by
  intro R
  refine ((hu (R + |φ (s b)|)).image fun g => (classOf f s hs g).2).subset fun h ⟨hne, hR⟩ => ?_
  obtain ⟨g, hg, hg'⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
  have e := classHeight_classOf (hs := hs) h1 hφ g
  rw [hg] at e
  simp only [classHeight] at e
  refine ⟨g, ⟨hg', ?_⟩, congrArg Prod.snd hg⟩
  rw [← e]
  exact (abs_add_le _ _).trans (by linarith)

variable {l m n : Type*}

variable (f s hs) in
/-- The sums over classes of a row of functions. -/
def classVec (u : n → G → ℚ) : n × (G ⧸ K) → H → ℚ :=
  fun p h => classFun f s hs (u p.1) (p.2, h)

/-- A row of functions on the abelian quotient times a matrix over its group ring. -/
def rowMul [Fintype m] (X : m → H → ℚ) (M : Matrix m n (MonoidAlgebra ℚ H)) : n → H → ℚ :=
  fun j => ∑ r, conv (X r) (M r j)

theorem rowMul_mul [Fintype m] [Fintype n] (X : m → H → ℚ) (M : Matrix m n (MonoidAlgebra ℚ H))
    (N : Matrix n l (MonoidAlgebra ℚ H)) : rowMul X (M * N) = rowMul (rowMul X M) N :=
  vecConv_mul X M N

theorem rowMul_add [Fintype m] (X : m → H → ℚ) (M N : Matrix m n (MonoidAlgebra ℚ H)) :
    rowMul X (M + N) = rowMul X M + rowMul X N :=
  vecConv_add X M N

theorem zero_rowMul [Fintype m] (M : Matrix m n (MonoidAlgebra ℚ H)) :
    rowMul (0 : m → H → ℚ) M = 0 :=
  zero_vecConv M

theorem classVec_zero : classVec f s hs (0 : n → G → ℚ) = 0 := by
  funext p h
  exact congrFun classFun_zero (p.2, h)

variable [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)]

variable (f s hs) in
/-- A function on classes times an element of the group ring of `G`, by the block of the element. -/
def classConv (X : (G ⧸ K) × H → ℚ) (a : MonoidAlgebra ℚ G) (x : (G ⧸ K) × H) : ℚ :=
  ∑ b, conv (fun h => X (b, h)) (blockRep f s hs ℚ a b x.1) x.2

theorem classConv_zero (X : (G ⧸ K) × H → ℚ) : classConv f s hs X 0 = 0 := by
  funext x
  simp [classConv, conv_zero]

theorem classConv_add (X : (G ⧸ K) × H → ℚ) (a a' : MonoidAlgebra ℚ G) :
    classConv f s hs X (a + a') = classConv f s hs X a + classConv f s hs X a' := by
  funext x
  simp [classConv, conv_add, Finset.sum_add_distrib]

theorem classConv_mul (X : (G ⧸ K) × H → ℚ) (a a' : MonoidAlgebra ℚ G) :
    classConv f s hs X (a * a') = classConv f s hs (classConv f s hs X a) a' := by
  funext x
  simp only [classConv, map_mul, Matrix.mul_apply, conv_sum, conv_mul, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_apply, ← sum_conv]
  congr 2
  funext h
  rw [Finset.sum_apply]

/-- A monomial translates the classes. -/
theorem classConv_single (X : (G ⧸ K) × H → ℚ) (g : G) (q : ℚ) (x : (G ⧸ K) × H) :
    classConv f s hs X (single g q) x = X (classShift f s hs x g⁻¹) * q := by
  obtain ⟨b, h⟩ := x
  rw [classConv, Finset.sum_eq_single (b * (g : G ⧸ K)⁻¹)]
  · have hb : b * (g : G ⧸ K)⁻¹ * (g : G ⧸ K) = b := inv_mul_cancel_right b _
    have hinv : f (shiftElt s hs b g⁻¹) = (f (shiftElt s hs (b * (g : G ⧸ K)⁻¹) g))⁻¹ := by
      rw [← map_inv, ← QuotientGroup.mk_inv]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← shiftElt_mul, inv_mul_cancel, shiftElt_one]
    simp [blockRep, monomialRep_apply, hb, classShift, hinv, conv_single]
  · intro b' _ hne
    have hne' : b' * (g : G ⧸ K) ≠ b := fun h' => hne (by rw [← h', mul_inv_cancel_right])
    simp [blockRep, monomialRep_apply, hne', conv_zero]
  · simp

include h1 hφ in
/-- Sums over classes carry a convolution to the product with the block. -/
theorem classFun_conv (hshift : ∀ h, ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C) {u : G → ℚ}
    (hu : IsSlabFinite φ u) (a : MonoidAlgebra ℚ G) :
    classFun f s hs (conv u a) = classConv f s hs (classFun f s hs u) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [conv_zero, classFun_zero, classConv_zero]
  | add a a' ha ha' =>
    rw [conv_add, classFun_add h1 hφ (hu.conv hshift a) (hu.conv hshift a'), ha, ha', classConv_add]
  | single g q =>
    funext x
    have e : conv u (single g q) = fun y => (fun y => u y * q) (y * g⁻¹) := by
      funext y
      rw [conv_single]
    rw [e, classFun_translate (fun y => u y * q) g, classConv_single, classFun, classFun,
      finsum_mem_mul]

include h1 hφ in
/-- **Sums over classes carry convolutions to products with block matrices.** -/
theorem classVec_vecConv [Fintype m] (hshift : ∀ h, ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C)
    {u : m → G → ℚ} (hu : ∀ r, IsSlabFinite φ (u r)) (M : Matrix m n (MonoidAlgebra ℚ G)) :
    classVec f s hs (vecConv u M) = rowMul (classVec f s hs u) (blockMat f s hs ℚ M) := by
  funext ⟨j, b⟩ h
  rw [classVec, vecConv, classFun_sum h1 hφ _ fun r _ => (hu r).conv hshift _]
  simp only [Finset.sum_apply, rowMul, blockMat_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ => congrFun (classFun_conv h1 hφ hshift (hu r) _) (b, h)

end Stage

end TwistedAlexanderB.Detection
