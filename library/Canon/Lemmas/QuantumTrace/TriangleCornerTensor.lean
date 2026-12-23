/-
The two corner subalgebras of Lê's presented algebra of the ideal triangle, and their product.
-/
import Canon.Lemmas.QuantumTrace.TrianglePresentation
import Canon.Lemmas.Skein.BigonOfCounit

/-!
# The presented algebra of the triangle as a product of two copies of `O_{q²}(SL(2))`

In Lê's presented algebra of the ideal triangle (`Skein.TriangleAlgebra R r`) the four corner
arcs at one corner satisfy the relations of `O_{q²}(SL(2))`, so every corner gives an algebra
map from `O_{q²}(SL(2))`.  The corner arcs at the corner `0` are combinations of products of a
corner arc at the corner `1` and one at the corner `2` (relation (44)), and a product of an arc
at the corner `2` and one at the corner `1` can be reordered (relation (41)); so the products of
a word in the arcs at the corner `1` and a word in the arcs at the corner `2` span the algebra.
Hence the linear map from the tensor square of `O_{q²}(SL(2))` that multiplies the images of
the two factors at these two corners is onto, and an algebra map on the presented algebra is
bijective as soon as its composition with this map has a linear left inverse and is onto.

## Main definitions

* `Skein.TriangleAlgebra.cornerAlgHom R r k`: the algebra map from `O_{q²}(SL(2))` that sends
  the generator with the signs `s`, `t` to the corner arc `α_k(s, t)`.
* `Skein.TriangleAlgebra.cornerAlgHomSwap R r k`: the same with the two signs exchanged.
* `Skein.TriangleAlgebra.cornerTensor R r`: the product of `cornerAlgHom R r 1` on the first
  factor and `cornerAlgHomSwap R r 2` on the second factor of the tensor square.

## Main results

* `Skein.TriangleAlgebra.span_wordProd_mul_wordProd`: the products of a word at the corner `1`
  and a word at the corner `2` span the presented algebra.
* `Skein.TriangleAlgebra.cornerTensor_surjective`: `cornerTensor R r` is onto.
* `Skein.TriangleAlgebra.bijective_of_cornerTensor`: the criterion for an algebra map on the
  presented algebra to be bijective.
-/

open scoped TensorProduct
open QuantumGroup

noncomputable section

namespace Skein

namespace TriangleAlgebra

variable (R : Type*) [CommRing R] (r : Rˣ)

/-! ### The defining relations as equalities -/

/-- Relation (41) in the presented algebra. -/
theorem gen_mul_gen_exchange (k : Fin 3) (μ ε μ' ε' : ℤˣ) :
    gen R r (k + 1, μ, ε) * gen R r (k, μ', ε') =
      ((r ^ 2 : Rˣ) : R) • (gen R r (k, ε, ε') * gen R r (k + 1, μ, μ')) -
        (((r ^ 4 : Rˣ) : R) * cup R r ε μ') • gen R r (k + 2, ε', μ) := by
  have h := RingQuot.mkAlgHom_rel R (Rel.exchange (R := R) (r := r) k μ ε μ' ε')
  simp only [map_mul, map_sub, map_smul] at h
  exact h

/-- Relation (42) in the presented algebra. -/
theorem gen_mul_gen_first (k : Fin 3) (ε ε' : ℤˣ) :
    gen R r (k, -1, ε) * gen R r (k, 1, ε') =
      ((r ^ 4 : Rˣ) : R) • (gen R r (k, 1, ε) * gen R r (k, -1, ε')) -
        algebraMap R (TriangleAlgebra R r) (((r ^ 5 : Rˣ) : R) * cup R r ε ε') := by
  have h := RingQuot.mkAlgHom_rel R (Rel.first (R := R) (r := r) k ε ε')
  simp only [map_mul, map_sub, map_smul, AlgHom.commutes] at h
  rw [map_mul]
  exact h

/-- Relation (43) in the presented algebra. -/
theorem gen_mul_gen_second (k : Fin 3) (ε ε' : ℤˣ) :
    gen R r (k, ε, -1) * gen R r (k, ε', 1) =
      ((r ^ 4 : Rˣ) : R) • (gen R r (k, ε, 1) * gen R r (k, ε', -1)) -
        algebraMap R (TriangleAlgebra R r) (((r ^ 5 : Rˣ) : R) * cup R r ε ε') := by
  have h := RingQuot.mkAlgHom_rel R (Rel.second (R := R) (r := r) k ε ε')
  simp only [map_mul, map_sub, map_smul, AlgHom.commutes] at h
  rw [map_mul]
  exact h

/-- Relation (44) in the presented algebra. -/
theorem gen_mul_gen_third (k : Fin 3) (ε ε' : ℤˣ) :
    gen R r (k, -1, ε) * gen R r (k + 1, ε', 1) =
      ((r ^ 4 : Rˣ) : R) • (gen R r (k, 1, ε) * gen R r (k + 1, ε', -1)) -
        ((r ^ 5 : Rˣ) : R) • gen R r (k + 2, ε, ε') := by
  have h := RingQuot.mkAlgHom_rel R (Rel.third (R := R) (r := r) k ε ε')
  simp only [map_mul, map_sub, map_smul] at h
  exact h

/-! ### The values of the constants -/

theorem cup_self (ε : ℤˣ) : cup R r ε ε = 0 := by
  simp [cup]

theorem cup_one_neg_one : cup R r 1 (-1) = ((r⁻¹ : Rˣ) : R) := by
  rw [cup, if_neg (by decide), if_pos rfl]

theorem cup_neg_one_one : cup R r (-1) 1 = -((r⁻¹ ^ 5 : Rˣ) : R) := by
  rw [cup, if_neg (by decide), if_neg (by decide)]

/-- The constant of the relations (42) and (43) for the states `+`, `-`. -/
theorem pow_five_mul_cup_one_neg_one :
    ((r ^ 5 : Rˣ) : R) * cup R r 1 (-1) = ((r ^ 4 : Rˣ) : R) := by
  rw [cup_one_neg_one, ← Units.val_mul]
  congr 1
  group

/-- The constant of the relations (42) and (43) for the states `-`, `+`. -/
theorem pow_five_mul_cup_neg_one_one : ((r ^ 5 : Rˣ) : R) * cup R r (-1) 1 = -1 := by
  rw [cup_neg_one_one, mul_neg, ← Units.val_mul]
  have e : (r ^ 5 * r⁻¹ ^ 5 : Rˣ) = 1 := by group
  rw [e, Units.val_one]

/-! ### The corner subalgebras -/

/-- Two arcs at one corner with the states `+`, `-` on one side and `-`, `+` on the other
commute. -/
theorem gen_one_neg_one_mul_gen_neg_one_one (k : Fin 3) :
    gen R r (k, 1, -1) * gen R r (k, -1, 1) = gen R r (k, -1, 1) * gen R r (k, 1, -1) := by
  rw [gen_mul_gen_second, gen_mul_gen_first]

/-- The product `b c` of two arcs at one corner in terms of the product `a d`. -/
theorem gen_one_neg_one_mul_gen_neg_one_one_eq (k : Fin 3) :
    gen R r (k, 1, -1) * gen R r (k, -1, 1) =
      ((r ^ 4 : Rˣ) : R) • (gen R r (k, 1, 1) * gen R r (k, -1, -1) - 1) := by
  rw [gen_mul_gen_second, pow_five_mul_cup_one_neg_one, smul_sub,
    Algebra.algebraMap_eq_smul_one]

/-- The product `d a` of two arcs at one corner in terms of the product `b c`. -/
theorem gen_neg_one_neg_one_mul_gen_one_one (k : Fin 3) :
    gen R r (k, -1, -1) * gen R r (k, 1, 1) =
      ((r ^ 4 : Rˣ) : R) • (gen R r (k, 1, -1) * gen R r (k, -1, 1)) + 1 := by
  rw [gen_mul_gen_first, pow_five_mul_cup_neg_one_one, map_neg, map_one, sub_neg_eq_add]

/-- The relation `a d - q⁻¹ b c = 1` for the arcs at one corner. -/
theorem gen_one_one_mul_gen_neg_one_neg_one_sub (k : Fin 3) :
    gen R r (k, 1, 1) * gen R r (k, -1, -1) -
      (r ^ 4)⁻¹ • (gen R r (k, 1, -1) * gen R r (k, -1, 1)) = 1 := by
  rw [gen_one_neg_one_mul_gen_neg_one_one_eq, Units.smul_def, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul, sub_sub_cancel]

/-- **The corner subalgebra.**  The algebra map from `O_{q²}(SL(2))` to the presented algebra of
the triangle that sends the generator with the signs `s`, `t` to the corner arc `α_k(s, t)`:
the relations (42) and (43) at the corner `k` are the defining relations of `O_{q²}(SL(2))`. -/
def cornerAlgHom (k : Fin 3) : OqSL2 R (r ^ 4) →ₐ[R] TriangleAlgebra R r :=
  OqSL2.lift (r ^ 4) (gen R r (k, 1, 1)) (gen R r (k, 1, -1)) (gen R r (k, -1, 1))
    (gen R r (k, -1, -1))
    (by rw [gen_mul_gen_first, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (by rw [gen_mul_gen_first, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (by rw [gen_mul_gen_second, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (by rw [gen_mul_gen_second, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (gen_one_neg_one_mul_gen_neg_one_one R r k)
    (gen_one_one_mul_gen_neg_one_neg_one_sub R r k)
    (by rw [gen_neg_one_neg_one_mul_gen_one_one, ← gen_one_neg_one_mul_gen_neg_one_one,
      Units.smul_def, add_sub_cancel_left])

/-- The corner subalgebra with the two sides exchanged: the algebra map from `O_{q²}(SL(2))`
that sends the generator with the signs `s`, `t` to the corner arc `α_k(t, s)`. -/
def cornerAlgHomSwap (k : Fin 3) : OqSL2 R (r ^ 4) →ₐ[R] TriangleAlgebra R r :=
  OqSL2.lift (r ^ 4) (gen R r (k, 1, 1)) (gen R r (k, -1, 1)) (gen R r (k, 1, -1))
    (gen R r (k, -1, -1))
    (by rw [gen_mul_gen_second, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (by rw [gen_mul_gen_second, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (by rw [gen_mul_gen_first, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (by rw [gen_mul_gen_first, cup_self, mul_zero, map_zero, sub_zero, Units.smul_def])
    (gen_one_neg_one_mul_gen_neg_one_one R r k).symm
    (by rw [← gen_one_neg_one_mul_gen_neg_one_one]
        exact gen_one_one_mul_gen_neg_one_neg_one_sub R r k)
    (by rw [gen_neg_one_neg_one_mul_gen_one_one, Units.smul_def, add_sub_cancel_left])

variable {R r}

/-- The corner subalgebra sends the generator with the signs `s`, `t` to the corner arc
`α_k(s, t)`. -/
theorem cornerAlgHom_signGen (k : Fin 3) (s t : ℤˣ) :
    cornerAlgHom R r k (OqSL2.signGen s t) = gen R r (k, s, t) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · exact OqSL2.lift_a ..
  · exact OqSL2.lift_b ..
  · exact OqSL2.lift_c ..
  · exact OqSL2.lift_d ..

/-- The corner subalgebra with the sides exchanged sends the generator with the signs `s`, `t`
to the corner arc `α_k(t, s)`. -/
theorem cornerAlgHomSwap_signGen (k : Fin 3) (s t : ℤˣ) :
    cornerAlgHomSwap R r k (OqSL2.signGen s t) = gen R r (k, t, s) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · exact OqSL2.lift_a ..
  · exact OqSL2.lift_b ..
  · exact OqSL2.lift_c ..
  · exact OqSL2.lift_d ..

/-- A word in the arcs at the corner `k` is the image of a product of generators of
`O_{q²}(SL(2))` in the corner subalgebra. -/
theorem wordProd_map_eq_cornerAlgHom (k : Fin 3) (B : List (ℤˣ × ℤˣ)) :
    wordProd R r (B.map fun e => (k, e)) =
      cornerAlgHom R r k (B.map fun e => (OqSL2.signGen e.1 e.2 : OqSL2 R (r ^ 4))).prod := by
  induction B with
  | nil => simp
  | cons e B ih =>
    rw [List.map_cons, wordProd_cons, ih, List.map_cons, List.prod_cons, map_mul,
      cornerAlgHom_signGen]

/-- A word in the arcs at the corner `k` is the image of a product of generators of
`O_{q²}(SL(2))` in the corner subalgebra with the sides exchanged. -/
theorem wordProd_map_eq_cornerAlgHomSwap (k : Fin 3) (C : List (ℤˣ × ℤˣ)) :
    wordProd R r (C.map fun e => (k, e)) =
      cornerAlgHomSwap R r k
        (C.map fun e => (OqSL2.signGen e.2 e.1 : OqSL2 R (r ^ 4))).prod := by
  induction C with
  | nil => simp
  | cons e C ih =>
    rw [List.map_cons, wordProd_cons, ih, List.map_cons, List.prod_cons, map_mul,
      cornerAlgHomSwap_signGen]

/-! ### Products of a word at the corner `1` and a word at the corner `2` -/

variable (R r)

/-- The span of the products of a word in the arcs at the corner `1` and a word in the arcs at
the corner `2`. -/
def cornerSpan : Submodule R (TriangleAlgebra R r) :=
  Submodule.span R {x | ∃ B C : List (ℤˣ × ℤˣ),
    x = wordProd R r (B.map fun e => ((1 : Fin 3), e)) *
      wordProd R r (C.map fun e => ((2 : Fin 3), e))}

variable {R r}

theorem wordProd_mul_wordProd_mem_cornerSpan (B C : List (ℤˣ × ℤˣ)) :
    wordProd R r (B.map fun e => ((1 : Fin 3), e)) *
      wordProd R r (C.map fun e => ((2 : Fin 3), e)) ∈ cornerSpan R r :=
  Submodule.subset_span ⟨B, C, rfl⟩

/-- The span is stable under multiplication on the left by an arc at the corner `1`. -/
theorem gen_one_mul_mem_cornerSpan (e : ℤˣ × ℤˣ) {x : TriangleAlgebra R r}
    (hx : x ∈ cornerSpan R r) : gen R r (1, e) * x ∈ cornerSpan R r := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨B, C, rfl⟩
    rw [← mul_assoc, ← wordProd_cons]
    exact wordProd_mul_wordProd_mem_cornerSpan (e :: B) C
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

/-- An arc at the corner `0` is a combination of two products of an arc at the corner `1` and
an arc at the corner `2`: relation (44). -/
theorem gen_zero_eq (ε ε' : ℤˣ) :
    gen R r (0, ε, ε') =
      ((r⁻¹ : Rˣ) : R) • (gen R r (1, 1, ε) * gen R r (2, ε', -1)) -
        ((r⁻¹ ^ 5 : Rˣ) : R) • (gen R r (1, -1, ε) * gen R r (2, ε', 1)) := by
  have h := gen_mul_gen_third R r 1 ε ε'
  have h2 : ((1 : Fin 3) + 1) = 2 := rfl
  have h0 : ((1 : Fin 3) + 2) = 0 := rfl
  rw [h2, h0] at h
  rw [h, smul_sub, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
  have e1 : (r⁻¹ ^ 5 * r ^ 4 : Rˣ) = r⁻¹ := by group
  have e2 : (r⁻¹ ^ 5 * r ^ 5 : Rˣ) = 1 := by group
  rw [e1, e2, Units.val_one, one_smul, sub_sub_cancel]

/-- The product of an arc at the corner `2`, words at the corners `1` and `2` lies in the
span: the arc is moved to the right of the word at the corner `1` by relation (41). -/
theorem gen_two_mul_wordProd_mul_wordProd_mem_cornerSpan (B C : List (ℤˣ × ℤˣ))
    (e : ℤˣ × ℤˣ) :
    gen R r (2, e) * (wordProd R r (B.map fun e => ((1 : Fin 3), e)) *
      wordProd R r (C.map fun e => ((2 : Fin 3), e))) ∈ cornerSpan R r := by
  induction B generalizing e with
  | nil =>
    rw [List.map_nil, wordProd_nil, one_mul, ← wordProd_cons]
    have h := wordProd_mul_wordProd_mem_cornerSpan (R := R) (r := r) [] (e :: C)
    simpa using h
  | cons y B ih =>
    obtain ⟨μ, ε⟩ := e
    obtain ⟨μ', ε'⟩ := y
    have h := gen_mul_gen_exchange R r 1 μ ε μ' ε'
    have h2 : ((1 : Fin 3) + 1) = 2 := rfl
    have h0 : ((1 : Fin 3) + 2) = 0 := rfl
    rw [h2, h0] at h
    rw [List.map_cons, wordProd_cons, mul_assoc, ← mul_assoc (gen R r (2, μ, ε)), h, sub_mul,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, gen_zero_eq, sub_mul, smul_mul_assoc,
      smul_mul_assoc, mul_assoc, mul_assoc]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact gen_one_mul_mem_cornerSpan (ε, ε') (ih (μ, μ'))
    · exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (gen_one_mul_mem_cornerSpan (1, ε') (ih (μ, -1))))
        (Submodule.smul_mem _ _ (gen_one_mul_mem_cornerSpan (-1, ε') (ih (μ, 1))))

/-- The span is stable under multiplication on the left by an arc at the corner `2`. -/
theorem gen_two_mul_mem_cornerSpan (e : ℤˣ × ℤˣ) {x : TriangleAlgebra R r}
    (hx : x ∈ cornerSpan R r) : gen R r (2, e) * x ∈ cornerSpan R r := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨B, C, rfl⟩
    exact gen_two_mul_wordProd_mul_wordProd_mem_cornerSpan B C e
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

/-- The span is stable under multiplication on the left by a generator. -/
theorem gen_mul_mem_cornerSpan (g : TriangleGen) {x : TriangleAlgebra R r}
    (hx : x ∈ cornerSpan R r) : gen R r g * x ∈ cornerSpan R r := by
  obtain ⟨k, e⟩ := g
  fin_cases k
  · obtain ⟨ε, ε'⟩ := e
    change gen R r (0, ε, ε') * x ∈ _
    rw [gen_zero_eq, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (gen_one_mul_mem_cornerSpan _ (gen_two_mul_mem_cornerSpan _ hx)))
      (Submodule.smul_mem _ _ (gen_one_mul_mem_cornerSpan _ (gen_two_mul_mem_cornerSpan _ hx)))
  · exact gen_one_mul_mem_cornerSpan e hx
  · exact gen_two_mul_mem_cornerSpan e hx

variable (R r)

/-- **The products of a word in the arcs at the corner `1` and a word in the arcs at the corner
`2` span Lê's presented algebra of the ideal triangle.** -/
theorem span_wordProd_mul_wordProd : cornerSpan R r = ⊤ := by
  rw [eq_top_iff, ← span_wordProd R r, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  induction u with
  | nil =>
    have h := wordProd_mul_wordProd_mem_cornerSpan (R := R) (r := r) [] []
    simpa using h
  | cons g u ih =>
    rw [wordProd_cons]
    exact gen_mul_mem_cornerSpan g ih

/-! ### The tensor square of `O_{q²}(SL(2))` -/

/-- The linear map from the tensor square of `O_{q²}(SL(2))` to the presented algebra of the
triangle: the product of the image of the first factor in the corner subalgebra at the corner
`1` and the image of the second factor in the corner subalgebra at the corner `2` with the
sides exchanged. -/
def cornerTensor : OqSL2 R (r ^ 4) ⊗[R] OqSL2 R (r ^ 4) →ₗ[R] TriangleAlgebra R r :=
  LinearMap.mul' R (TriangleAlgebra R r) ∘ₗ
    TensorProduct.map (cornerAlgHom R r 1).toLinearMap (cornerAlgHomSwap R r 2).toLinearMap

variable {R r}

@[simp]
theorem cornerTensor_tmul (b a : OqSL2 R (r ^ 4)) :
    cornerTensor R r (b ⊗ₜ[R] a) = cornerAlgHom R r 1 b * cornerAlgHomSwap R r 2 a := by
  simp [cornerTensor]

variable (R r)

/-- **The tensor square of `O_{q²}(SL(2))` maps onto the presented algebra of the triangle.** -/
theorem cornerTensor_surjective : Function.Surjective (cornerTensor R r) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_wordProd_mul_wordProd R r, cornerSpan,
    Submodule.span_le]
  rintro _ ⟨B, C, rfl⟩
  refine ⟨(B.map fun e => (OqSL2.signGen e.1 e.2 : OqSL2 R (r ^ 4))).prod ⊗ₜ[R]
    (C.map fun e => (OqSL2.signGen e.2 e.1 : OqSL2 R (r ^ 4))).prod, ?_⟩
  rw [cornerTensor_tmul, ← wordProd_map_eq_cornerAlgHom, ← wordProd_map_eq_cornerAlgHomSwap]

variable {R r}

/-- **A criterion for an algebra map on the presented algebra of the triangle to be
bijective.**  Let `ψ` be an algebra map from Lê's presented algebra of the ideal triangle and
`Ψ` a linear map from its target to the tensor square of `O_{q²}(SL(2))`.  If `Ψ` sends the
image under `ψ` of the product of two words, one in each of the two corner subalgebras at the
corners `1` and `2`, to the tensor product of the two words, and these images span the target,
then `ψ` is bijective. -/
theorem bijective_of_cornerTensor {A : Type*} [Ring A] [Algebra R A]
    (ψ : TriangleAlgebra R r →ₐ[R] A) (Ψ : A →ₗ[R] OqSL2 R (r ^ 4) ⊗[R] OqSL2 R (r ^ 4))
    (hΨ : ∀ (n m : ℕ) (η μ : Fin n → ℤˣ) (η' μ' : Fin m → ℤˣ),
      Ψ (ψ (cornerAlgHom R r 1 (OqSL2.signWord η μ) *
          cornerAlgHomSwap R r 2 (OqSL2.signWord η' μ'))) =
        OqSL2.signWord η μ ⊗ₜ[R] OqSL2.signWord η' μ')
    (hspan : Submodule.span R {x : A | ∃ (n m : ℕ) (η μ : Fin n → ℤˣ) (η' μ' : Fin m → ℤˣ),
      x = ψ (cornerAlgHom R r 1 (OqSL2.signWord η μ) *
        cornerAlgHomSwap R r 2 (OqSL2.signWord η' μ'))} = ⊤) :
    Function.Bijective ψ := by
  -- the composition with the tensor square has the left inverse `Ψ`
  have h1 : Ψ ∘ₗ ψ.toLinearMap ∘ₗ cornerTensor R r = LinearMap.id := by
    refine TensorProduct.ext' fun b a => ?_
    have hb : b ∈ Submodule.span R {x : OqSL2 R (r ^ 4) |
        ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = OqSL2.signWord η μ} := by
      rw [OqSL2.span_signWord]
      exact Submodule.mem_top
    have ha : a ∈ Submodule.span R {x : OqSL2 R (r ^ 4) |
        ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = OqSL2.signWord η μ} := by
      rw [OqSL2.span_signWord]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨n, η, μ, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨m, η', μ', rfl⟩
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, cornerTensor_tmul,
          LinearMap.id_apply]
        exact hΨ n m η μ η' μ'
      · simp
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
      · intro c x _ hx
        rw [TensorProduct.tmul_smul, map_smul, hx, map_smul]
    · simp
    · intro x y _ _ hx hy
      rw [TensorProduct.add_tmul, map_add, hx, hy, map_add]
    · intro c x _ hx
      rw [← TensorProduct.smul_tmul', map_smul, hx, map_smul]
  have hinj : Function.Injective (ψ.toLinearMap ∘ₗ cornerTensor R r) := by
    intro x y hxy
    have hx := LinearMap.congr_fun h1 x
    have hy := LinearMap.congr_fun h1 y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨x', rfl⟩ := cornerTensor_surjective R r x
    obtain ⟨y', rfl⟩ := cornerTensor_surjective R r y
    rw [hinj hxy]
  · have hz : z ∈ LinearMap.range ψ.toLinearMap := by
      have hle : Submodule.span R {x : A | ∃ (n m : ℕ) (η μ : Fin n → ℤˣ) (η' μ' : Fin m → ℤˣ),
          x = ψ (cornerAlgHom R r 1 (OqSL2.signWord η μ) *
            cornerAlgHomSwap R r 2 (OqSL2.signWord η' μ'))} ≤ LinearMap.range ψ.toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨n, m, η, μ, η', μ', rfl⟩
        exact ⟨_, rfl⟩
      exact hle (hspan ▸ Submodule.mem_top)
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, hx⟩

end TriangleAlgebra

end Skein
