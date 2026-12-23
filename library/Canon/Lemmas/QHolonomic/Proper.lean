import Mathlib.LinearAlgebra.Lagrange
import Canon.Lemmas.QHolonomic.Growth
import Canon.Lemmas.QHolonomic.Summation

/-!
# `q`-proper functions and their multisums

This file develops the class of functions from which the state sum of a coloured braid is built,
in four parts: the `q`-proper functions on a lattice and their closure properties; the
one-variable building blocks (Heaviside function, `q`-factorial and its inverse, sign, Kronecker
delta) and the bilinear power `v ^ (y * z)`; the functions built from these by affine forms; and
the multisums of `q`-proper functions, which have the growth that gives `q`-holonomicity.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

/-!
## `q`-proper functions

A function `F` on the lattice `ι → ℤ` with values in a field `K` is called `q`-proper (with
respect to a unit `v` of `K`) when there are constants `T` and `c` such that for every `m` all
shifts of `F` by vectors of the box of size `m` lie in a space of the form
`(Laurent polynomials of degree ≤ c (m + 1) in the v ^ x i) * span S`, with `S` a set of at most
`T` functions.  This is a division-free version of the proper `q`-hypergeometric terms of Wilf
and Zeilberger: the class is closed under products and under composition with affine maps of
lattices, and its members satisfy the growth bound `HasGrowth v (card ι)`.
-/

noncomputable section

open Finset
open scoped Pointwise

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- `F` is `q`-proper: for every `m` the shifts of `F` by the vectors of the box of size `m` lie
in `twistSpan v (c * (m + 1)) S` for a set `S` of at most `T` functions, where `T` and `c` do not
depend on `m`. -/
def IsQProper (v : Kˣ) (F : (ι → ℤ) → K) : Prop :=
  ∃ T c : ℕ, ∀ m : ℕ, ∃ S : Finset ((ι → ℤ) → K), S.card ≤ T ∧
    ∀ b ∈ box ι m, (fun x => F (x + b)) ∈ twistSpan v (c * (m + 1)) S

/-- A `q`-proper function of `d` variables has growth of degree `d`. -/
theorem IsQProper.hasGrowth {v : Kˣ} {F : (ι → ℤ) → K} (h : IsQProper v F) :
    HasGrowth v (Fintype.card ι) F := by
  obtain ⟨T, c, h⟩ := h
  refine ⟨(2 * c + 3) ^ Fintype.card ι * T, fun m => ?_⟩
  obtain ⟨S, hS, hb⟩ := h m
  have h1 := shiftSpan_le_twistSpan v hb
  have := finiteDimensional_twistSpan v (m + c * (m + 1)) S
  calc Module.finrank K (shiftSpan v m F)
      ≤ Module.finrank K (twistSpan v (m + c * (m + 1)) S) := Submodule.finrank_mono h1
    _ ≤ (2 * (m + c * (m + 1)) + 1) ^ Fintype.card ι * S.card := finrank_twistSpan_le v _ S
    _ ≤ ((2 * c + 3) * (m + 1)) ^ Fintype.card ι * T := by
        gcongr
        nlinarith
    _ = (2 * c + 3) ^ Fintype.card ι * T * (m + 1) ^ Fintype.card ι := by
        rw [mul_pow]
        ring

/-- The product of two `q`-proper functions is `q`-proper. -/
theorem IsQProper.mul {v : Kˣ} {F G : (ι → ℤ) → K} (hF : IsQProper v F) (hG : IsQProper v G) :
    IsQProper v (F * G) := by
  classical
  obtain ⟨T₁, c₁, h₁⟩ := hF
  obtain ⟨T₂, c₂, h₂⟩ := hG
  refine ⟨T₁ * T₂, c₁ + c₂, fun m => ?_⟩
  obtain ⟨S₁, hS₁, hb₁⟩ := h₁ m
  obtain ⟨S₂, hS₂, hb₂⟩ := h₂ m
  refine ⟨S₁ * S₂, (Finset.card_mul_le).trans (Nat.mul_le_mul hS₁ hS₂), fun b hb => ?_⟩
  have h := twistSpan_mul_le v (c₁ * (m + 1)) (c₂ * (m + 1)) S₁ S₂
    (Submodule.mul_mem_mul (hb₁ b hb) (hb₂ b hb))
  rw [← add_mul] at h
  exact h

/-- A constant function is `q`-proper. -/
theorem isQProper_const (v : Kˣ) (r : K) : IsQProper v (fun _ : ι → ℤ => r) := by
  classical
  refine ⟨1, 0, fun m => ⟨{1}, by simp, fun b _ => ?_⟩⟩
  have h : (fun _ : ι → ℤ => r) = r • ((1 : (ι → ℤ) → K) * 1) := by
    funext x
    simp
  rw [h]
  exact Submodule.smul_mem _ _ (mul_mem_twistSpan v (one_mem_polySpan v _) (by simp))

/-- A finite product of `q`-proper functions is `q`-proper. -/
theorem isQProper_prod {v : Kˣ} {α : Type*} (s : Finset α) (F : α → (ι → ℤ) → K)
    (h : ∀ i ∈ s, IsQProper v (F i)) : IsQProper v (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isQProper_const v (1 : K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The operator norm bound of an additive map of lattices: the sum of the absolute values of
the entries of its matrix. -/
def latticeNorm (A : (ι' → ℤ) →+ (ι → ℤ)) : ℕ :=
  ∑ i, ∑ j, (A (Pi.single j 1) i).natAbs

/-- The transpose of an additive map of lattices, applied to a vector. -/
def latticeTranspose (A : (ι' → ℤ) →+ (ι → ℤ)) (a : ι → ℤ) : ι' → ℤ :=
  fun j => ∑ i, a i * A (Pi.single j 1) i

omit [Fintype ι] [DecidableEq ι] in
/-- An additive map of lattices is given by its matrix: the coordinates of the image of `y` are the
sums of the coordinates of `y` times the entries of the images of the basis vectors. -/
theorem latticeMap_apply (A : (ι' → ℤ) →+ (ι → ℤ)) (y : ι' → ℤ) (i : ι) :
    A y i = ∑ j, y j * A (Pi.single j 1) i := by
  have h : y = ∑ j, y j • (Pi.single j (1 : ℤ) : ι' → ℤ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
/-- The pairing of a vector `a` with the image of `y` equals the pairing of the transpose applied to
`a` with `y`. -/
theorem sum_mul_latticeMap (A : (ι' → ℤ) →+ (ι → ℤ)) (a : ι → ℤ) (y : ι' → ℤ) :
    ∑ i, a i * A y i = ∑ j, latticeTranspose A a j * y j := by
  simp only [latticeMap_apply A y, latticeTranspose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq ι] in
/-- The norm bound of an additive map of lattices, as an integer, is the sum of the absolute values
of the entries of its matrix. -/
theorem latticeNorm_cast (A : (ι' → ℤ) →+ (ι → ℤ)) :
    (latticeNorm A : ℤ) = ∑ i, ∑ j, |A (Pi.single j 1) i| := by
  simp [latticeNorm]

/-- An additive map of lattices sends the box of size `m` into the box of size
`latticeNorm A * m`. -/
theorem latticeMap_mem_box (A : (ι' → ℤ) →+ (ι → ℤ)) {m : ℕ} {y : ι' → ℤ}
    (hy : y ∈ box ι' m) : A y ∈ box ι (latticeNorm A * m) := by
  rw [mem_box] at hy ⊢
  intro i
  rw [latticeMap_apply]
  calc |∑ j, y j * A (Pi.single j 1) i| ≤ ∑ j, |y j * A (Pi.single j 1) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (m : ℤ) * |A (Pi.single j 1) i| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _)
    _ = (m : ℤ) * ∑ j, |A (Pi.single j 1) i| := by rw [Finset.mul_sum]
    _ ≤ (m : ℤ) * (latticeNorm A : ℤ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [latticeNorm_cast]
        exact Finset.single_le_sum (f := fun i => ∑ j, |A (Pi.single j 1) i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ = ((latticeNorm A * m : ℕ) : ℤ) := by
        push_cast
        ring

/-- The transpose of an additive map of lattices sends the box of size `N` into the box of size
`latticeNorm A * N`. -/
theorem latticeTranspose_mem_box (A : (ι' → ℤ) →+ (ι → ℤ)) {N : ℕ} {a : ι → ℤ}
    (ha : a ∈ box ι N) : latticeTranspose A a ∈ box ι' (latticeNorm A * N) := by
  rw [mem_box] at ha ⊢
  intro j
  rw [latticeTranspose]
  calc |∑ i, a i * A (Pi.single j 1) i| ≤ ∑ i, |a i * A (Pi.single j 1) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (N : ℤ) * |A (Pi.single j 1) i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
    _ = (N : ℤ) * ∑ i, |A (Pi.single j 1) i| := by rw [Finset.mul_sum]
    _ ≤ (N : ℤ) * (latticeNorm A : ℤ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [latticeNorm_cast]
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (f := fun j => |A (Pi.single j 1) i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ = ((latticeNorm A * N : ℕ) : ℤ) := by
        push_cast
        ring

/-- Composition with the affine map `y ↦ A y + t`, as an algebra homomorphism of function
algebras. -/
def affineComap (K : Type*) [Field K] (A : (ι' → ℤ) →+ (ι → ℤ)) (t : ι → ℤ) :
    ((ι → ℤ) → K) →ₐ[K] ((ι' → ℤ) → K) :=
  AlgHom.pi fun y => Pi.evalAlgHom K (fun _ => K) (A y + t)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The value of the composition with the affine map `y ↦ A y + t` at a lattice point. -/
@[simp]
theorem affineComap_apply (A : (ι' → ℤ) →+ (ι → ℤ)) (t : ι → ℤ) (g : (ι → ℤ) → K)
    (y : ι' → ℤ) : affineComap K A t g y = g (A y + t) :=
  rfl

omit [DecidableEq ι] in
/-- Composing a character with the affine map `y ↦ A y + t` gives a constant times the character of
the transposed exponent vector. -/
theorem affineComap_qchar (v : Kˣ) (A : (ι' → ℤ) →+ (ι → ℤ)) (t a : ι → ℤ) :
    affineComap K A t (qchar v a) = qchar v a t • qchar v (latticeTranspose A a) := by
  funext y
  simp only [affineComap_apply, Pi.smul_apply, smul_eq_mul, qchar_add_right]
  rw [mul_comm]
  congr 1
  simp only [qchar, sum_mul_latticeMap]

/-- Composition with an affine map of lattices sends Laurent polynomials of degree at most `N` to
Laurent polynomials of degree at most `latticeNorm A * N`. -/
theorem map_affineComap_polySpan_le (v : Kˣ) (A : (ι' → ℤ) →+ (ι → ℤ)) (t : ι → ℤ) (N : ℕ) :
    (polySpan v ι N).map (affineComap K A t).toLinearMap ≤
      polySpan v ι' (latticeNorm A * N) := by
  classical
  rw [polySpan, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, rfl⟩
  simp only [charSet, coe_image, Set.mem_image, mem_coe] at hf
  obtain ⟨a, ha, rfl⟩ := hf
  simp only [AlgHom.toLinearMap_apply, affineComap_qchar]
  exact Submodule.smul_mem _ _ (qchar_mem_polySpan v (latticeTranspose_mem_box A ha))

open Classical in
/-- Composition with an affine map of lattices sends `twistSpan v N S` into the space `twistSpan` of
degree bound `latticeNorm A * N` and the image of `S`. -/
theorem map_affineComap_twistSpan_le (v : Kˣ) (A : (ι' → ℤ) →+ (ι → ℤ)) (t : ι → ℤ) (N : ℕ)
    (S : Finset ((ι → ℤ) → K)) :
    (twistSpan v N S).map (affineComap K A t).toLinearMap ≤
      twistSpan v (latticeNorm A * N) (S.image (affineComap K A t)) := by
  rw [twistSpan, Submodule.map_mul, twistSpan]
  refine mul_le_mul' (map_affineComap_polySpan_le v A t N) ?_
  rw [Submodule.map_span, Finset.coe_image]
  rfl

/-- The composition of a `q`-proper function with an affine map of lattices is `q`-proper. -/
theorem IsQProper.comp_affine {v : Kˣ} {F : (ι → ℤ) → K} (hF : IsQProper v F)
    (A : (ι' → ℤ) →+ (ι → ℤ)) (t : ι → ℤ) : IsQProper v (fun y => F (A y + t)) := by
  classical
  obtain ⟨T, c, h⟩ := hF
  set B := latticeNorm A with hB
  refine ⟨T, B * c * (B + 1), fun m => ?_⟩
  obtain ⟨S, hS, hb⟩ := h (B * m)
  refine ⟨S.image (affineComap K A t), (Finset.card_image_le).trans hS, fun b hb' => ?_⟩
  have h1 := hb (A b) (latticeMap_mem_box A hb')
  have h2 : (fun y => F (A (y + b) + t)) =
      affineComap K A t (fun x => F (x + A b)) := by
    funext y
    simp only [affineComap_apply, map_add]
    congr 1
    abel
  rw [h2]
  have h3 := map_affineComap_twistSpan_le v A t (c * (B * m + 1)) S
    (Submodule.mem_map_of_mem h1)
  refine twistSpan_mono_left v ?_ _ h3
  rw [← hB]
  nlinarith [Nat.zero_le B, Nat.zero_le c, Nat.zero_le m, Nat.zero_le (B * c * m),
    Nat.zero_le (B * c)]

/-- The composition of a `q`-proper function with a substitution of variables is
`q`-proper. -/
theorem IsQProper.comp_reindex {v : Kˣ} {F : (ι → ℤ) → K} (hF : IsQProper v F)
    (ρ : ι → ι') : IsQProper v (fun y : ι' → ℤ => F (y ∘ ρ)) := by
  have h := hF.comp_affine (LinearMap.funLeft ℤ ℤ ρ).toAddMonoidHom 0
  simpa [LinearMap.funLeft] using h

/-- The polynomial spans are invariant under translations. -/
theorem shift_mem_polySpan (v : Kˣ) {N : ℕ} {g : (ι → ℤ) → K} (hg : g ∈ polySpan v ι N)
    (t : ι → ℤ) : (fun x => g (x + t)) ∈ polySpan v ι N := by
  classical
  have h : ∀ f ∈ polySpan v ι N, (LinearMap.funLeft K K (fun x : ι → ℤ => x + t)) f ∈
      polySpan v ι N := by
    intro f hf
    rw [polySpan] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro f hf
      simp only [charSet, coe_image, Set.mem_image, mem_coe] at hf
      obtain ⟨a, ha, rfl⟩ := hf
      have : (LinearMap.funLeft K K (fun x : ι → ℤ => x + t)) (qchar v a) =
          qchar v a t • qchar v a := by
        funext x
        simp [LinearMap.funLeft, qchar_add_right, mul_comm]
      rw [this]
      exact Submodule.smul_mem _ _ (qchar_mem_polySpan v ha)
    · simp
    · intro f g _ _ hf hg
      rw [map_add]
      exact Submodule.add_mem _ hf hg
    · intro r f _ hf
      rw [map_smul]
      exact Submodule.smul_mem _ _ hf
  exact h g hg

/-- A product of `n` functions of degree at most `N` has degree at most `n * N`. -/
theorem prod_mem_polySpan (v : Kˣ) {α : Type*} (s : Finset α) (f : α → (ι → ℤ) → K) {N : ℕ}
    (h : ∀ i ∈ s, f i ∈ polySpan v ι N) : ∏ i ∈ s, f i ∈ polySpan v ι (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact one_mem_polySpan v _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact mul_mem_polySpan v (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end QHolonomic

end

/-!
## Building blocks of `q`-proper functions

The one-variable functions from which proper `q`-hypergeometric terms are built are `q`-proper:
the Heaviside function, the `q`-factorial `{N}! = ∏_{i=1}^N (w^i - w^{-i})` extended by zero to
negative `N`, its inverse extended by zero, the sign `(-1)^z` and the Kronecker delta; so is the
function `v ^ (y * z)` of two variables.  Composing with affine forms gives `q`-proper functions
of several variables.

The Heaviside function and the `q`-factorial are not proper in the naive sense near the point
where they start to vanish; there one uses Lagrange interpolation, which shows that every
function on an interval of `L` integers is a Laurent polynomial of degree at most `L` in `v^x`
(for `v` not a root of unity).
-/

noncomputable section

open Finset
open scoped Pointwise

namespace QHolonomic

variable {K : Type*} [Field K]

/-- A function of one integer variable is `q`-proper when the corresponding function on the
lattice `Unit → ℤ` is. -/
def IsQProperOne (v : Kˣ) (u : ℤ → K) : Prop :=
  IsQProper v (fun x : Unit → ℤ => u (x ()))

/-- The composition of a `q`-proper function of one variable with an affine form is
`q`-proper. -/
theorem IsQProperOne.comp_form {v : Kˣ} {u : ℤ → K} (hu : IsQProperOne v u) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (ℓ : (ι → ℤ) →+ ℤ) (t : ℤ) :
    IsQProper v (fun x : ι → ℤ => u (ℓ x + t)) :=
  hu.comp_affine (AddMonoidHom.pi fun _ : Unit => ℓ) (fun _ => t)

/-- The character of the lattice of one variable with exponent `a` is `x ↦ v ^ (a * x)`. -/
@[simp]
theorem qchar_unit (v : Kˣ) (a : ℤ) (x : Unit → ℤ) :
    qchar v (fun _ => a) x = ((v ^ (a * x ()) : Kˣ) : K) := by
  simp [qchar]

/-- In one variable the box of size `N` is the interval of the integers of absolute value at most
`N`. -/
theorem mem_box_unit {N : ℕ} {a : Unit → ℤ} : a ∈ box Unit N ↔ |a ()| ≤ N := by
  rw [mem_box]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- In one variable the function `x ↦ v ^ (a * x)` with `|a| ≤ N` is a Laurent polynomial of degree
at most `N`. -/
theorem qchar_unit_mem_polySpan (v : Kˣ) {N : ℕ} {a : ℤ} (ha : |a| ≤ N) :
    (fun x : Unit → ℤ => ((v ^ (a * x ()) : Kˣ) : K)) ∈ polySpan v Unit N := by
  have h := qchar_mem_polySpan v (a := fun _ : Unit => a) (mem_box_unit.2 ha)
  have h2 : qchar v (fun _ : Unit => a) = fun x : Unit → ℤ => ((v ^ (a * x ()) : Kˣ) : K) := by
    funext x
    simp
  rwa [h2] at h

/-- Lagrange interpolation: every function on an interval of `L` integers agrees there with a
Laurent polynomial of degree at most `L` in `v ^ x`, when `v` is not a root of unity. -/
theorem exists_interpolation (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (g : ℤ → K) (lo : ℤ)
    (L : ℕ) : ∃ p ∈ polySpan v Unit L, ∀ x : Unit → ℤ, lo ≤ x () → x () < lo + L →
      p x = g (x ()) := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨0, Submodule.zero_mem _, fun x h1 h2 => ?_⟩
    simp only [Nat.cast_zero, add_zero] at h2
    omega
  set node : ℤ → K := fun z => ((v ^ z : Kˣ) : K) with hnode
  have hinj : Function.Injective node := by
    intro z z' h
    by_contra hne
    have h1 : v ^ (z - z') = 1 := by
      have h2 : v ^ z = v ^ z' := Units.ext h
      rw [zpow_sub, h2, mul_inv_cancel]
    exact hv (z - z') (sub_ne_zero.2 hne) h1
  set s : Finset ℤ := Finset.Ico lo (lo + L) with hs
  have hcard : s.card = L := by simp [hs]
  set P := Lagrange.interpolate s node g with hP
  have hdeg : P.natDegree < L := by
    by_cases h0 : P = 0
    · simpa [h0] using hL
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0, ← hcard]
      exact Lagrange.degree_interpolate_lt _ hinj.injOn
  refine ⟨fun x => P.eval (node (x ())), ?_, fun x h1 h2 => ?_⟩
  · have h : (fun x : Unit → ℤ => P.eval (node (x ()))) =
        ∑ a ∈ Finset.range L, P.coeff a •
          (fun x : Unit → ℤ => ((v ^ ((a : ℤ) * x ()) : Kˣ) : K)) := by
      funext x
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, hnode]
      rw [mul_comm (a : ℤ), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [h]
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    refine qchar_unit_mem_polySpan v ?_
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Finset.mem_range.1 ha).le
  · exact Lagrange.eval_interpolate_at_node g hinj.injOn (by simp [hs, h1, h2])

/-- A function of one integer variable that vanishes on the negative integers and satisfies on the
non-negative integers a first-order recursion `u (x + 1) = ρ x * u x` with `ρ` a Laurent polynomial
in `v ^ x` is `q`-proper, when `v` is not a root of unity. -/
theorem isQProperOne_of_forward (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (u : ℤ → K)
    (c₀ : ℕ) (ρ : (Unit → ℤ) → K) (hρ : ρ ∈ polySpan v Unit c₀)
    (h0 : ∀ x : ℤ, x < 0 → u x = 0)
    (hrec : ∀ x : ℤ, 0 ≤ x → u (x + 1) = ρ (fun _ => x) * u x) : IsQProperOne v u := by
  classical
  have iter : ∀ (n : ℕ) (y : ℤ), 0 ≤ y →
      u (y + n) = (∏ i ∈ Finset.range n, ρ (fun _ => y + i)) * u y := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, hrec _ (by positivity), ih y hy]
      ring
  refine ⟨2, 2 * (c₀ + 1), fun m => ?_⟩
  set Φ₁ : (Unit → ℤ) → K := fun x => u (x () - m) with hΦ₁
  set Φ₂ : (Unit → ℤ) → K := fun x => if -(m : ℤ) ≤ x () ∧ x () < m then 1 else 0 with hΦ₂
  refine ⟨{Φ₁, Φ₂}, Finset.card_insert_le _ _, fun b hb => ?_⟩
  rw [mem_box_unit] at hb
  set j := b () with hj
  obtain ⟨hj1, hj2⟩ := abs_le.1 hb
  set n := (j + m).toNat with hn
  have hncast : (n : ℤ) = j + m := Int.toNat_of_nonneg (by linarith)
  have hnle : n ≤ 2 * m := by
    have : (n : ℤ) ≤ 2 * m := by linarith
    exact_mod_cast this
  set P : (Unit → ℤ) → K := ∏ i ∈ Finset.range n, fun x : Unit → ℤ => ρ (fun _ => x () - m + i)
    with hPdef
  have hP : P ∈ polySpan v Unit (n * c₀) := by
    have := prod_mem_polySpan v (Finset.range n)
      (fun i => fun x : Unit → ℤ => ρ (fun _ => x () - m + i)) (N := c₀) (fun i _ => by
        have h := shift_mem_polySpan v hρ (fun _ : Unit => -(m : ℤ) + i)
        have h2 : (fun x : Unit → ℤ => ρ (x + fun _ => -(m : ℤ) + i)) =
            fun x : Unit → ℤ => ρ (fun _ => x () - m + i) := by
          funext x
          congr 1
          funext t
          simp only [Pi.add_apply]
          ring
        rwa [h2] at h)
    simpa using this
  obtain ⟨p, hp, hpval⟩ := exists_interpolation v hv (fun z => u (z + j)) (-(m : ℤ)) (2 * m)
  have hdecomp : (fun x : Unit → ℤ => u ((x + b) ())) = P * Φ₁ + p * Φ₂ := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, ← hj, hΦ₁, hΦ₂, hPdef, Finset.prod_apply]
    by_cases hx1 : (m : ℤ) ≤ x ()
    · have h3 : ¬(-(m : ℤ) ≤ x () ∧ x () < m) := by
        intro h
        linarith [h.2]
      rw [if_neg h3, mul_zero, add_zero, ← iter n (x () - m) (by linarith), hncast]
      congr 1
      ring
    · by_cases hx2 : -(m : ℤ) ≤ x ()
      · rw [if_pos ⟨hx2, by linarith⟩, h0 (x () - m) (by linarith), mul_zero, zero_add, mul_one,
          hpval x hx2 (by push_cast; linarith)]
      · rw [if_neg (fun h => hx2 h.1), h0 (x () - m) (by linarith), h0 (x () + j) (by linarith)]
        simp
  rw [hdecomp]
  refine Submodule.add_mem _ ?_ ?_
  · refine twistSpan_mono_left v ?_ _ (mul_mem_twistSpan v hP (by simp))
    nlinarith
  · refine twistSpan_mono_left v ?_ _ (mul_mem_twistSpan v hp (by simp))
    nlinarith

/-- A function of one integer variable that satisfies on all integers a first-order recursion
`u x = ρ x * u (x + 1)` with `ρ` a Laurent polynomial in `v ^ x` is `q`-proper. -/
theorem isQProperOne_of_backward (v : Kˣ) (u : ℤ → K) (c₀ : ℕ) (ρ : (Unit → ℤ) → K)
    (hρ : ρ ∈ polySpan v Unit c₀) (hrec : ∀ x : ℤ, u x = ρ (fun _ => x) * u (x + 1)) :
    IsQProperOne v u := by
  classical
  have iter : ∀ (n : ℕ) (y : ℤ),
      u y = (∏ i ∈ Finset.range n, ρ (fun _ => y + i)) * u (y + n) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, ih y, hrec (y + n)]
      ring
  refine ⟨1, 2 * c₀, fun m => ?_⟩
  set Φ : (Unit → ℤ) → K := fun x => u (x () + m) with hΦ
  refine ⟨{Φ}, by simp, fun b hb => ?_⟩
  rw [mem_box_unit] at hb
  set j := b () with hj
  obtain ⟨hj1, hj2⟩ := abs_le.1 hb
  set n := (m - j).toNat with hn
  have hncast : (n : ℤ) = m - j := Int.toNat_of_nonneg (by linarith)
  have hnle : n ≤ 2 * m := by
    have : (n : ℤ) ≤ 2 * m := by linarith
    exact_mod_cast this
  set P : (Unit → ℤ) → K := ∏ i ∈ Finset.range n, fun x : Unit → ℤ => ρ (fun _ => x () + j + i)
    with hPdef
  have hP : P ∈ polySpan v Unit (n * c₀) := by
    have := prod_mem_polySpan v (Finset.range n)
      (fun i => fun x : Unit → ℤ => ρ (fun _ => x () + j + i)) (N := c₀) (fun i _ => by
        have h := shift_mem_polySpan v hρ (fun _ : Unit => j + i)
        have h2 : (fun x : Unit → ℤ => ρ (x + fun _ => j + i)) =
            fun x : Unit → ℤ => ρ (fun _ => x () + j + i) := by
          funext x
          congr 1
          funext t
          simp only [Pi.add_apply]
          ring
        rwa [h2] at h)
    simpa using this
  have hdecomp : (fun x : Unit → ℤ => u ((x + b) ())) = P * Φ := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, ← hj, hΦ, hPdef, Finset.prod_apply]
    rw [iter n (x () + j), hncast]
    congr 2
    ring
  rw [hdecomp]
  refine twistSpan_mono_left v ?_ _ (mul_mem_twistSpan v hP (by simp))
  nlinarith

/-- A function whose shifts are constant multiples of itself is `q`-proper. -/
theorem isQProperOne_of_quasiperiodic (v : Kˣ) (u : ℤ → K)
    (h : ∀ j : ℤ, ∃ r : K, ∀ z : ℤ, u (z + j) = r * u z) : IsQProperOne v u := by
  classical
  refine ⟨1, 0, fun m => ⟨{fun x : Unit → ℤ => u (x ())}, by simp, fun b _ => ?_⟩⟩
  obtain ⟨r, hr⟩ := h (b ())
  have h2 : (fun x : Unit → ℤ => u ((x + b) ())) =
      r • ((1 : (Unit → ℤ) → K) * fun x : Unit → ℤ => u (x ())) := by
    funext x
    simp [hr]
  rw [h2]
  exact Submodule.smul_mem _ _ (mul_mem_twistSpan v (one_mem_polySpan v _) (by simp))

/-- The Heaviside function: `1` on the non-negative integers and `0` on the negative ones. -/
def heav (K : Type*) [Field K] (x : ℤ) : K :=
  if 0 ≤ x then 1 else 0

/-- The Heaviside function is `q`-proper, when `v` is not a root of unity. -/
theorem isQProperOne_heav (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) :
    IsQProperOne v (heav K) := by
  refine isQProperOne_of_forward v hv (heav K) 0 1 (one_mem_polySpan v 0) ?_ ?_
  · intro x hx
    simp [heav, not_le.2 hx]
  · intro x hx
    simp [heav, hx, add_nonneg hx zero_le_one]

/-- The Kronecker delta at zero. -/
def kron (K : Type*) [Field K] (x : ℤ) : K :=
  if x = 0 then 1 else 0

/-- The Kronecker delta at zero is the product of the Heaviside functions of `x` and of `-x`. -/
theorem kron_eq (x : ℤ) : kron K x = heav K x * heav K (-x) := by
  unfold kron heav
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : ¬(0 ≤ x) := not_le.2 h
    simp [h.ne, h1]
  · simp [h]
  · have h1 : ¬(x ≤ 0) := not_le.2 h
    simp [h.ne', h1, h.le]

/-- The Kronecker delta at zero is `q`-proper, when `v` is not a root of unity. -/
theorem isQProperOne_kron (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) :
    IsQProperOne v (kron K) := by
  have h1 := (isQProperOne_heav (K := K) v hv).comp_form (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) 0
  have h2 := (isQProperOne_heav (K := K) v hv).comp_form (-Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) 0
  have h3 := h1.mul h2
  have h4 : (fun x : Unit → ℤ => kron K (x ())) =
      (fun x : Unit → ℤ => heav K (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) () x + 0)) *
        fun x : Unit → ℤ => heav K ((-Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) x + 0) := by
    funext x
    simp [kron_eq]
  rw [IsQProperOne, h4]
  exact h3

/-- The sign `(-1) ^ z`. -/
def sgn (K : Type*) [Field K] (z : ℤ) : K :=
  (((-1 : Kˣ) ^ z : Kˣ) : K)

/-- The sign `(-1) ^ z` is `q`-proper. -/
theorem isQProperOne_sgn (v : Kˣ) : IsQProperOne v (sgn K) := by
  refine isQProperOne_of_quasiperiodic v _ fun j => ⟨sgn K j, fun z => ?_⟩
  simp only [sgn, zpow_add, Units.val_mul]
  ring

/-- The bracket `{n} = w ^ n - w ^ (-n)`. -/
def brc (w : Kˣ) (n : ℤ) : K :=
  ((w ^ n : Kˣ) : K) - ((w ^ (-n) : Kˣ) : K)

/-- The bracket of zero vanishes. -/
theorem brc_zero (w : Kˣ) : brc w 0 = 0 := by
  simp [brc]

/-- The bracket `{n}` for the base `v ^ e` with `e ≠ 0` does not vanish for `n ≠ 0`, when `v` is not
a root of unity. -/
theorem brc_ne_zero (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {e : ℕ} (he : e ≠ 0) {n : ℤ}
    (hn : n ≠ 0) : brc (v ^ e) n ≠ 0 := by
  intro h
  rw [brc, sub_eq_zero] at h
  have h1 : (v ^ e) ^ n = (v ^ e) ^ (-n) := Units.ext h
  have h2 : v ^ ((e : ℤ) * (2 * n)) = 1 := by
    have h3 : (v ^ e) ^ (2 * n) = 1 := by
      rw [two_mul, zpow_add]
      nth_rewrite 2 [h1]
      rw [zpow_neg, mul_inv_cancel]
    rw [zpow_mul, zpow_natCast]
    exact h3
  refine hv _ ?_ h2
  have : (e : ℤ) ≠ 0 := by exact_mod_cast he
  exact mul_ne_zero this (mul_ne_zero two_ne_zero hn)

/-- The function `x ↦ {x + 1}` for the base `v ^ e` is a Laurent polynomial of degree at most `e` in
`v ^ x`. -/
theorem brc_succ_mem_polySpan (v : Kˣ) (e : ℕ) :
    (fun x : Unit → ℤ => brc (v ^ e) (x () + 1)) ∈ polySpan v Unit e := by
  have h1 := qchar_unit_mem_polySpan v (N := e) (a := (e : ℤ)) (by simp)
  have h2 := qchar_unit_mem_polySpan v (N := e) (a := -(e : ℤ)) (by simp)
  have h3 : (fun x : Unit → ℤ => brc (v ^ e) (x () + 1)) =
      ((v ^ (e : ℤ) : Kˣ) : K) • (fun x : Unit → ℤ => ((v ^ ((e : ℤ) * x ()) : Kˣ) : K)) -
        ((v ^ (-(e : ℤ)) : Kˣ) : K) • fun x : Unit → ℤ => ((v ^ (-(e : ℤ) * x ()) : Kˣ) : K) := by
    funext x
    simp only [brc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_natCast, ← zpow_mul]
    congr 3 <;> ring
  rw [h3]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- The `q`-factorial `{N}! = {1} {2} ⋯ {N}` for `N ≥ 0`, extended by zero to negative `N`. -/
def qFact (w : Kˣ) (N : ℤ) : K :=
  if 0 ≤ N then ∏ i ∈ Finset.range N.toNat, brc w ((i : ℤ) + 1) else 0

/-- The `q`-factorial vanishes on the negative integers. -/
theorem qFact_of_neg (w : Kˣ) {N : ℤ} (h : N < 0) : qFact w N = 0 := by
  simp [qFact, not_le.2 h]

/-- The `q`-factorial of zero is `1`. -/
theorem qFact_zero (w : Kˣ) : qFact w 0 = 1 := by
  simp [qFact]

/-- The recursion `{N + 1}! = {N + 1} {N}!` of the `q`-factorial for `N ≥ 0`. -/
theorem qFact_succ (w : Kˣ) {N : ℤ} (h : 0 ≤ N) : qFact w (N + 1) = brc w (N + 1) * qFact w N := by
  have h1 : (N + 1).toNat = N.toNat + 1 := by omega
  rw [qFact, qFact, if_pos h, if_pos (by linarith), h1, Finset.prod_range_succ,
    Int.toNat_of_nonneg h]
  ring

/-- The `q`-factorial for the base `v ^ e` with `e ≠ 0` does not vanish on the non-negative
integers, when `v` is not a root of unity. -/
theorem qFact_ne_zero (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {e : ℕ} (he : e ≠ 0) {N : ℤ}
    (h : 0 ≤ N) : qFact (v ^ e) N ≠ 0 := by
  rw [qFact, if_pos h]
  refine Finset.prod_ne_zero_iff.2 fun i _ => brc_ne_zero v hv he ?_
  positivity

/-- The `q`-factorial for the base `v ^ e`, extended by zero, is `q`-proper, when `v` is not a root
of unity. -/
theorem isQProperOne_qFact (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (e : ℕ) :
    IsQProperOne v (qFact (v ^ e)) :=
  isQProperOne_of_forward v hv _ e _ (brc_succ_mem_polySpan v e)
    (fun _ hx => qFact_of_neg _ hx) (fun _ hx => qFact_succ _ hx)

/-- The inverse `q`-factorial `1 / {N}!` for `N ≥ 0`, extended by zero to negative `N`. -/
def qFactInv (w : Kˣ) (N : ℤ) : K :=
  if 0 ≤ N then (qFact w N)⁻¹ else 0

/-- The inverse `q`-factorial vanishes on the negative integers. -/
theorem qFactInv_of_neg (w : Kˣ) {N : ℤ} (h : N < 0) : qFactInv w N = 0 := by
  simp [qFactInv, not_le.2 h]

/-- On the non-negative integers the inverse `q`-factorial for the base `v ^ e` with `e ≠ 0` is the
inverse of the `q`-factorial, when `v` is not a root of unity. -/
theorem qFact_mul_qFactInv (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {e : ℕ} (he : e ≠ 0)
    {N : ℤ} (h : 0 ≤ N) : qFact (v ^ e) N * qFactInv (v ^ e) N = 1 := by
  rw [qFactInv, if_pos h, mul_inv_cancel₀ (qFact_ne_zero v hv he h)]

/-- The inverse `q`-factorial for the base `v ^ e` with `e ≠ 0`, extended by zero, is `q`-proper,
when `v` is not a root of unity. -/
theorem isQProperOne_qFactInv (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {e : ℕ} (he : e ≠ 0) :
    IsQProperOne v (qFactInv (v ^ e)) := by
  refine isQProperOne_of_backward v _ e _ (brc_succ_mem_polySpan v e) fun x => ?_
  rcases lt_trichotomy x (-1) with hx | hx | hx
  · rw [qFactInv_of_neg _ (by linarith), qFactInv_of_neg _ (by linarith), mul_zero]
  · subst hx
    rw [qFactInv_of_neg _ (by norm_num)]
    simp [brc_zero]
  · have hx0 : 0 ≤ x := by linarith
    rw [qFactInv, qFactInv, if_pos hx0, if_pos (by linarith), qFact_succ _ hx0, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (brc_ne_zero v hv he (by linarith)), one_mul]

/-- The function `v ^ (y * z)` of two integer variables. -/
def bilin (v : Kˣ) (y : Fin 2 → ℤ) : K :=
  ((v ^ (y 0 * y 1) : Kˣ) : K)

/-- The function `v ^ (y * z)` of two integer variables is `q`-proper. -/
theorem isQProper_bilin (v : Kˣ) : IsQProper v (bilin v) := by
  classical
  refine ⟨1, 1, fun m => ⟨{bilin v}, by simp, fun b hb => ?_⟩⟩
  have h : (fun y : Fin 2 → ℤ => bilin v (y + b)) =
      ((v ^ (b 0 * b 1) : Kˣ) : K) • (qchar v ![b 1, b 0] * bilin v) := by
    funext y
    simp only [bilin, qchar, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  rw [h]
  refine Submodule.smul_mem _ _ (twistSpan_mono_left v (by omega : m ≤ 1 * (m + 1)) _
    (mul_mem_twistSpan v (qchar_mem_polySpan v ?_) (by simp)))
  rw [mem_box] at hb ⊢
  intro i
  fin_cases i
  · simpa using hb 1
  · simpa using hb 0

/-- For two affine forms `ℓ₁ + t₁` and `ℓ₂ + t₂` the function `v ^ ((ℓ₁ + t₁) * (ℓ₂ + t₂))` is
`q`-proper. -/
theorem isQProper_bilin_forms (v : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ₁ ℓ₂ : (ι → ℤ) →+ ℤ) (t₁ t₂ : ℤ) :
    IsQProper v (fun x : ι → ℤ => ((v ^ ((ℓ₁ x + t₁) * (ℓ₂ x + t₂)) : Kˣ) : K)) := by
  have h := (isQProper_bilin v).comp_affine (AddMonoidHom.pi ![ℓ₁, ℓ₂]) ![t₁, t₂]
  simpa [bilin] using h

end QHolonomic

end

/-!
## `q`-proper functions built from affine forms

An affine form on the lattice `ι → ℤ` is an integer-valued function `x ↦ ℓ x + t` with `ℓ`
additive.  A `q`-proper function of one variable composed with an affine form is `q`-proper, and
so is `v` raised to a product of two affine forms.  These lemmas reduce the properness of an
explicit product of `q`-factorials, Heaviside functions, Kronecker deltas, signs and powers of
`v` in linear expressions of the variables to a syntactic check.
-/

noncomputable section

open Finset

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*}

/-- An affine form on the lattice `ι → ℤ`: an additive map plus a constant. -/
def IsAff (f : (ι → ℤ) → ℤ) : Prop :=
  ∃ (ℓ : (ι → ℤ) →+ ℤ) (t : ℤ), ∀ x, f x = ℓ x + t

/-- A coordinate function is an affine form. -/
theorem isAff_coord (i : ι) : IsAff (fun x : ι → ℤ => x i) :=
  ⟨Pi.evalAddMonoidHom (fun _ => ℤ) i, 0, fun x => by simp⟩

/-- A constant function is an affine form. -/
theorem isAff_const (c : ℤ) : IsAff (fun _ : ι → ℤ => c) :=
  ⟨0, c, fun x => by simp⟩

/-- The sum of two affine forms is an affine form. -/
theorem IsAff.add {f g : (ι → ℤ) → ℤ} (hf : IsAff f) (hg : IsAff g) :
    IsAff (fun x => f x + g x) := by
  obtain ⟨ℓ, t, h⟩ := hf
  obtain ⟨ℓ', t', h'⟩ := hg
  exact ⟨ℓ + ℓ', t + t', fun x => by beta_reduce; rw [h, h', AddMonoidHom.add_apply]; ring⟩

/-- The negative of an affine form is an affine form. -/
theorem IsAff.neg {f : (ι → ℤ) → ℤ} (hf : IsAff f) : IsAff (fun x => -f x) := by
  obtain ⟨ℓ, t, h⟩ := hf
  exact ⟨-ℓ, -t, fun x => by beta_reduce; rw [h, AddMonoidHom.neg_apply]; ring⟩

/-- The difference of two affine forms is an affine form. -/
theorem IsAff.sub {f g : (ι → ℤ) → ℤ} (hf : IsAff f) (hg : IsAff g) :
    IsAff (fun x => f x - g x) := by
  obtain ⟨ℓ, t, h⟩ := hf
  obtain ⟨ℓ', t', h'⟩ := hg
  exact ⟨ℓ - ℓ', t - t', fun x => by beta_reduce; rw [h, h', AddMonoidHom.sub_apply]; ring⟩

/-- An integer multiple of an affine form is an affine form. -/
theorem IsAff.const_mul {f : (ι → ℤ) → ℤ} (c : ℤ) (hf : IsAff f) : IsAff (fun x => c * f x) := by
  obtain ⟨ℓ, t, h⟩ := hf
  exact ⟨c • ℓ, c * t, fun x => by beta_reduce; rw [h, AddMonoidHom.smul_apply, smul_eq_mul]; ring⟩

/-- A finite sum of affine forms is an affine form. -/
theorem isAff_sum {α : Type*} (s : Finset α) (f : α → (ι → ℤ) → ℤ)
    (h : ∀ i ∈ s, IsAff (f i)) : IsAff (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAff_const (ι := ι) 0
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h2 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x
      rw [Finset.sum_insert hi]
    rw [h2]
    exact h1

variable [Fintype ι] [DecidableEq ι]

/-- A `q`-proper function of one variable composed with an affine form is `q`-proper. -/
theorem IsQProperOne.comp_aff {v : Kˣ} {u : ℤ → K} (hu : IsQProperOne v u) {f : (ι → ℤ) → ℤ}
    (hf : IsAff f) : IsQProper v (fun x => u (f x)) := by
  obtain ⟨ℓ, t, h⟩ := hf
  have h1 := hu.comp_form ℓ t
  have h2 : (fun x => u (f x)) = fun x => u (ℓ x + t) := by
    funext x
    rw [h]
  rw [h2]
  exact h1

/-- `v` raised to the product of two affine forms is `q`-proper. -/
theorem isQProper_bilin_aff (v : Kˣ) {f g : (ι → ℤ) → ℤ} (hf : IsAff f) (hg : IsAff g) :
    IsQProper v (fun x => ((v ^ (f x * g x) : Kˣ) : K)) := by
  obtain ⟨ℓ, t, h⟩ := hf
  obtain ⟨ℓ', t', h'⟩ := hg
  have h1 := isQProper_bilin_forms (K := K) v ℓ ℓ' t t'
  have h2 : (fun x => ((v ^ (f x * g x) : Kˣ) : K)) =
      fun x => ((v ^ ((ℓ x + t) * (ℓ' x + t')) : Kˣ) : K) := by
    funext x
    rw [h, h']
  rw [h2]
  exact h1

/-- `v` raised to an affine form is `q`-proper. -/
theorem isQProper_exp_aff (v : Kˣ) {f : (ι → ℤ) → ℤ} (hf : IsAff f) :
    IsQProper v (fun x => ((v ^ (f x) : Kˣ) : K)) := by
  have h1 := isQProper_bilin_aff (K := K) v hf (isAff_const 1)
  simpa using h1

end QHolonomic

end

/-!
## Multisums of `q`-proper functions

A function `F` on a lattice `ι → ℤ` is a multisum of a `q`-proper function when
`F x = ∑ k, Ψ (x, k)` for a `q`-proper function `Ψ` of the variables `x` and of finitely many
further variables `k`, with finite support in `k` for every `x`.  This file shows that such
functions have growth of degree the number of their variables (the growth bound that gives
`q`-holonomicity), and that they are closed under the substitutions and summations that occur in
a state sum: a state sum is built by repeatedly multiplying by an explicit `q`-proper weight and
summing over the labels of the intermediate states.

### Main results

* `QHolonomic.IsQMultisum.hasGrowth`: a multisum in `d` variables has growth of degree `d`.
* `QHolonomic.IsQProper.isQMultisum`, `QHolonomic.IsQMultisum.comp_reindex`,
  `QHolonomic.IsQMultisum.finsum_mul`: the closure properties.
-/

noncomputable section

open Finset

namespace QHolonomic

variable {K : Type*} [Field K]

/-- A function of the variables in `α ⊕ β` has finite support when it vanishes unless the
`α`-part lies in a finite set and, for each `α`-part, it has finite support in the `β`-part. -/
theorem finite_support_sumElim {α β M : Type*} [Zero M] (G : (α ⊕ β → ℤ) → M)
    (S : Set (α → ℤ)) (hS : S.Finite) (h0 : ∀ a k, a ∉ S → G (Sum.elim a k) = 0)
    (h1 : ∀ a, (Function.support fun k : β → ℤ => G (Sum.elim a k)).Finite) :
    (Function.support G).Finite := by
  have h2 : (⋃ a ∈ S, (fun k : β → ℤ => (Sum.elim a k : α ⊕ β → ℤ)) ''
      (Function.support fun k : β → ℤ => G (Sum.elim a k))).Finite :=
    hS.biUnion fun a _ => (h1 a).image _
  refine h2.subset fun f hf => ?_
  have hf' : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := (Sum.elim_comp_inl_inr f).symm
  rw [Function.mem_support, hf'] at hf
  have ha : f ∘ Sum.inl ∈ S := by
    by_contra hcon
    exact hf (h0 _ _ hcon)
  refine Set.mem_biUnion ha ⟨f ∘ Sum.inr, hf, ?_⟩
  exact hf'.symm

/-- A sum over the functions on `α ⊕ β` is an iterated sum. -/
theorem finsum_sumElim {α β M : Type*} [AddCommMonoid M] (G : (α ⊕ β → ℤ) → M)
    (h : (Function.support G).Finite) :
    ∑ᶠ f, G f = ∑ᶠ a : α → ℤ, ∑ᶠ k : β → ℤ, G (Sum.elim a k) := by
  have h1 : ∑ᶠ p : (α → ℤ) × (β → ℤ), G ((Equiv.sumArrowEquivProdArrow α β ℤ).symm p) =
      ∑ᶠ f, G f :=
    finsum_comp_equiv (Equiv.sumArrowEquivProdArrow α β ℤ).symm (f := G)
  have h2 : (Function.support fun p : (α → ℤ) × (β → ℤ) =>
      G ((Equiv.sumArrowEquivProdArrow α β ℤ).symm p)).Finite :=
    h.preimage (Equiv.sumArrowEquivProdArrow α β ℤ).symm.injective.injOn
  rw [← h1, finsum_curry _ h2]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- `F` is a multisum of a `q`-proper function: `F x = ∑ k, Ψ (x, k)`, where `Ψ` is a `q`-proper
function of `x` and of further variables `k` indexed by a finite type, and the sum over
`k : κ → ℤ` has finite support for every `x`. -/
def IsQMultisum (v : Kˣ) (F : (ι → ℤ) → K) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (Ψ : (ι ⊕ κ → ℤ) → K),
    IsQProper v Ψ ∧
      (∀ x : ι → ℤ, (Function.support fun k : κ → ℤ => Ψ (Sum.elim x k)).Finite) ∧
        ∀ x : ι → ℤ, F x = ∑ᶠ k : κ → ℤ, Ψ (Sum.elim x k)

/-- A multisum of a `q`-proper function in `d` variables has growth of degree `d`. -/
theorem IsQMultisum.hasGrowth {v : Kˣ} {F : (ι → ℤ) → K} (h : IsQMultisum v F) :
    HasGrowth v (Fintype.card ι) F := by
  obtain ⟨κ, _, _, Ψ, hΨ, hfin, hF⟩ := h
  have h1 := hΨ.hasGrowth
  rw [Fintype.card_sum] at h1
  have h2 := HasGrowth.finsum_sumElim h1 hfin
  have h3 : F = fun n : ι → ℤ => ∑ᶠ k : κ → ℤ, Ψ (Sum.elim n k) := funext hF
  rw [h3]
  exact h2

/-- A `q`-proper function is a multisum, with no summation variable. -/
theorem IsQProper.isQMultisum {v : Kˣ} {F : (ι → ℤ) → K} (h : IsQProper v F) :
    IsQMultisum v F := by
  refine ⟨PEmpty, inferInstance, inferInstance, fun z => F (z ∘ Sum.inl), h.comp_reindex Sum.inl,
    fun x => Set.toFinite _, fun x => ?_⟩
  rw [finsum_unique]
  simp

/-- A multisum composed with a substitution of variables is a multisum. -/
theorem IsQMultisum.comp_reindex {v : Kˣ} {F : (ι → ℤ) → K} (h : IsQMultisum v F)
    (ρ : ι → ι') : IsQMultisum v (fun y : ι' → ℤ => F (y ∘ ρ)) := by
  obtain ⟨κ, _, _, Ψ, hΨ, hfin, hF⟩ := h
  have hval : ∀ (y : ι' → ℤ) (k : κ → ℤ),
      (Sum.elim y k : ι' ⊕ κ → ℤ) ∘ Sum.map ρ id = Sum.elim (y ∘ ρ) k := by
    intro y k
    funext i
    rcases i with i | i <;> rfl
  refine ⟨κ, inferInstance, inferInstance, fun z => Ψ (z ∘ Sum.map ρ id),
    hΨ.comp_reindex (Sum.map ρ id), fun y => ?_, fun y => ?_⟩
  · simp only [hval]
    exact hfin (y ∘ ρ)
  · simp only [hval]
    exact hF (y ∘ ρ)

/-- The product of a multisum with a `q`-proper function is a multisum. -/
theorem IsQMultisum.mul_isQProper {v : Kˣ} {F C : (ι → ℤ) → K} (hF : IsQMultisum v F)
    (hC : IsQProper v C) : IsQMultisum v (fun x : ι → ℤ => F x * C x) := by
  obtain ⟨κ, _, _, Ψ, hΨ, hfin, hFΨ⟩ := hF
  refine ⟨κ, inferInstance, inferInstance, fun z => Ψ z * C (z ∘ Sum.inl),
    hΨ.mul (hC.comp_reindex Sum.inl), fun x => ?_, fun x => ?_⟩
  · refine (hfin x).subset fun k hk => ?_
    rw [Function.mem_support] at hk ⊢
    exact left_ne_zero_of_mul hk
  · change F x * C x = ∑ᶠ k : κ → ℤ, Ψ (Sum.elim x k) * C x
    rw [hFΨ, _root_.finsum_mul]

/-- Summation of a multisum against a `q`-proper weight: if `F` is a multisum in the variables
`ι ⊕ W` and `C` is a `q`-proper function of these variables with finite support in the variables
of `W` for each value of the others, then the sum of `F * C` over the variables of `W` is a
multisum in the variables of `ι`. -/
theorem IsQMultisum.finsum_mul {v : Kˣ} {W : Type} [Fintype W] [DecidableEq W]
    {F C : (ι ⊕ W → ℤ) → K} (hF : IsQMultisum v F) (hC : IsQProper v C)
    (hfinC : ∀ x : ι → ℤ, (Function.support fun y : W → ℤ => C (Sum.elim x y)).Finite) :
    IsQMultisum v (fun x : ι → ℤ => ∑ᶠ y : W → ℤ, F (Sum.elim x y) * C (Sum.elim x y)) := by
  obtain ⟨κ, _, _, Ψ, hΨ, hfin, hFΨ⟩ := hF
  have hval1 : ∀ (x : ι → ℤ) (y : W → ℤ) (k : κ → ℤ),
      (Sum.elim x (Sum.elim y k) : ι ⊕ (W ⊕ κ) → ℤ) ∘ (Equiv.sumAssoc ι W κ) =
        Sum.elim (Sum.elim x y) k := by
    intro x y k
    funext i
    rcases i with (i | i) | i <;> rfl
  have hval2 : ∀ (x : ι → ℤ) (y : W → ℤ) (k : κ → ℤ),
      (Sum.elim x (Sum.elim y k) : ι ⊕ (W ⊕ κ) → ℤ) ∘ Sum.map id Sum.inl = Sum.elim x y := by
    intro x y k
    funext i
    rcases i with i | i <;> rfl
  have hsupp : ∀ x : ι → ℤ, (Function.support fun yk : W ⊕ κ → ℤ =>
      Ψ ((Sum.elim x yk : ι ⊕ (W ⊕ κ) → ℤ) ∘ (Equiv.sumAssoc ι W κ)) *
        C ((Sum.elim x yk : ι ⊕ (W ⊕ κ) → ℤ) ∘ Sum.map id Sum.inl)).Finite := by
    intro x
    refine finite_support_sumElim _ _ (hfinC x) (fun y k hy => ?_) (fun y => ?_)
    · rw [Function.mem_support, not_not] at hy
      rw [hval2, hy, mul_zero]
    · refine (hfin (Sum.elim x y)).subset fun k hk => ?_
      rw [Function.mem_support] at hk ⊢
      rw [hval1] at hk
      exact left_ne_zero_of_mul hk
  refine ⟨W ⊕ κ, inferInstance, inferInstance,
    fun z => Ψ (z ∘ (Equiv.sumAssoc ι W κ)) * C (z ∘ Sum.map id Sum.inl),
    (hΨ.comp_reindex _).mul (hC.comp_reindex _), hsupp, fun x => ?_⟩
  rw [finsum_sumElim _ (hsupp x)]
  refine finsum_congr fun y => ?_
  simp only [hval1, hval2]
  rw [hFΨ, _root_.finsum_mul]

end QHolonomic

end
