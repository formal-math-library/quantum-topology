/-
The grading of `k[e] / (e ^ 2 - a)` with `e` odd.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.OrderOperations
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# The grading of `k[e] / (e ^ 2 - a)` with `e` odd

For `a` in a field `k`, the algebra `k[e] / (e ^ 2 - a)` (Mathlib's `QuadraticAlgebra k a 0`) is
graded by `ZMod 2` with `e` odd. When `a ≠ 0` its homogeneous ideals are `⊥` and `⊤`, and when
moreover `2 ≠ 0` its supercentre consists of the scalars. Its super-opposite is
`k[e] / (e ^ 2 + a)`.

## Main definitions

* `BrauerWall.twoParts E O`: the family of subspaces indexed by `ZMod 2` with parts `E` and `O`.
* `BrauerWall.cliffordGrading a`: the grading, with its `GradedAlgebra` instance.

## Main results

* `BrauerWall.eq_bot_or_eq_top_of_isUnit`: a superalgebra whose homogeneous elements other than
  `0` are invertible has no homogeneous ideals besides `⊥` and `⊤`.
* `BrauerWall.cliffordGrading_eq_bot_or_eq_top`, `BrauerWall.cliffordGrading_supercentral`: the
  two halves of central simplicity.
* `BrauerWall.exists_algEquiv_superOpposite_cliffordGrading`: the super-opposite.
-/

universe u

namespace BrauerWall

variable {k : Type u} [Field k]

/-- The two elements of `ZMod 2`. -/
theorem univ_zmod_two : (Set.univ : Set (ZMod 2)) = {0, 1} :=
  Set.ext fun x => ⟨fun _ => (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x, fun _ => trivial⟩

section TwoParts

variable {M : Type u} [AddCommGroup M] [Module k M] (E O : Submodule k M)

/-- The family of subspaces indexed by `ZMod 2` with even part `E` and odd part `O`. -/
def twoParts (i : ZMod 2) : Submodule k M :=
  if i = 0 then E else O

/-- The even part of `twoParts E O` is `E`. -/
theorem twoParts_zero : twoParts E O 0 = E :=
  if_pos rfl

/-- The odd part of `twoParts E O` is `O`. -/
theorem twoParts_one : twoParts E O 1 = O :=
  if_neg (by decide)

variable {E O}

/-- Complementary subspaces decompose the space. -/
theorem isInternal_twoParts (h : IsCompl E O) : DirectSum.IsInternal (twoParts E O) := by
  rw [DirectSum.isInternal_submodule_iff_isCompl (twoParts E O) (i := 0) (j := 1) (by decide)
    univ_zmod_two, twoParts_zero, twoParts_one]
  exact h

end TwoParts

section Simple

variable {A : Type u} [Ring A] [Algebra k A] (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- A superalgebra in which every homogeneous element that is not zero is invertible has no
homogeneous ideals besides `⊥` and `⊤`. -/
theorem eq_bot_or_eq_top_of_isUnit (h : ∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have : ∃ i, (DirectSum.decompose 𝒜 x i : A) ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hx0 ((DirectSum.decompose 𝒜).injective (DFinsupp.ext fun i => Subtype.ext ?_))
      rw [hall i, DirectSum.decompose_zero]
      rfl
    obtain ⟨i, hi⟩ := this
    exact Or.inr (Ideal.eq_top_of_isUnit_mem _ (hI i hx) (h i _ (SetLike.coe_mem _) hi))

end Simple

section Clifford

variable (a : k)

/-- The even part of `k[e] / (e ^ 2 - a)`: the multiples of `1`. -/
def cliffordEven : Submodule k (QuadraticAlgebra k a 0) where
  carrier := {x | x.im = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, QuadraticAlgebra.im_add] at hx hy ⊢
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, QuadraticAlgebra.im_smul] at hx ⊢
    rw [hx, smul_zero]

/-- The odd part of `k[e] / (e ^ 2 - a)`: the multiples of `e`. -/
def cliffordOdd : Submodule k (QuadraticAlgebra k a 0) where
  carrier := {x | x.re = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, QuadraticAlgebra.re_add] at hx hy ⊢
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, QuadraticAlgebra.re_smul] at hx ⊢
    rw [hx, smul_zero]

/-- The multiples of `1` and the multiples of `e` are complementary. -/
theorem isCompl_clifford : IsCompl (cliffordEven a) (cliffordOdd a) := by
  refine ⟨Submodule.disjoint_def.2 fun x h0 h1 => QuadraticAlgebra.ext h1 h0,
    Submodule.codisjoint_iff_exists_add_eq.2 fun x => ⟨⟨x.re, 0⟩, ⟨0, x.im⟩, rfl, rfl, ?_⟩⟩
  ext <;> simp

/-- The grading of `k[e] / (e ^ 2 - a)` with `e` odd. -/
def cliffordGrading : ZMod 2 → Submodule k (QuadraticAlgebra k a 0) :=
  twoParts (cliffordEven a) (cliffordOdd a)

variable {a}

/-- The even elements of `k[e] / (e ^ 2 - a)` are those without a multiple of `e`. -/
theorem mem_cliffordGrading_zero {x : QuadraticAlgebra k a 0} :
    x ∈ cliffordGrading a 0 ↔ x.im = 0 := by
  rw [cliffordGrading, twoParts_zero]
  exact Iff.rfl

/-- The odd elements of `k[e] / (e ^ 2 - a)` are the multiples of `e`. -/
theorem mem_cliffordGrading_one {x : QuadraticAlgebra k a 0} :
    x ∈ cliffordGrading a 1 ↔ x.re = 0 := by
  rw [cliffordGrading, twoParts_one]
  exact Iff.rfl

variable (a)

/-- The grading of `k[e] / (e ^ 2 - a)` is multiplicative. -/
instance cliffordGrading.gradedMonoid : SetLike.GradedMonoid (cliffordGrading a) where
  one_mem := mem_cliffordGrading_zero.2 rfl
  mul_mem i j x y hx hy := by
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j <;>
      simp only [mem_cliffordGrading_zero, mem_cliffordGrading_one,
        show (0 : ZMod 2) + 0 = 0 from rfl, show (0 : ZMod 2) + 1 = 1 from rfl,
        show (1 : ZMod 2) + 0 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hx hy ⊢ <;>
      simp [hx, hy]

/-- The algebra `k[e] / (e ^ 2 - a)` with `e` odd is a superalgebra. -/
noncomputable instance cliffordGrading.gradedAlgebra : GradedAlgebra (cliffordGrading a) :=
  { (inferInstance : SetLike.GradedMonoid (cliffordGrading a)),
    (isInternal_twoParts (isCompl_clifford a)).chooseDecomposition with }

variable {a}

/-- The superalgebra `k[e] / (e ^ 2 - a)` with `e` odd has no homogeneous ideals besides `⊥` and
`⊤` when `a ≠ 0`: its homogeneous elements other than `0` are invertible. -/
theorem cliffordGrading_eq_bot_or_eq_top (ha : a ≠ 0) (I : Ideal (QuadraticAlgebra k a 0))
    (hI : I.IsHomogeneous (cliffordGrading a)) : I = ⊥ ∨ I = ⊤ := by
  refine eq_bot_or_eq_top_of_isUnit (cliffordGrading a) (fun i x hx hx0 => ?_) I hI
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · rw [mem_cliffordGrading_zero] at hx
    have hre : x.re ≠ 0 := fun h => hx0 (QuadraticAlgebra.ext h hx)
    refine IsUnit.of_mul_eq_one ⟨x.re⁻¹, 0⟩ (QuadraticAlgebra.ext ?_ ?_)
    · change (x * ⟨x.re⁻¹, 0⟩).re = 1
      simp [hre]
    · change (x * ⟨x.re⁻¹, 0⟩).im = 0
      simp [hx]
  · rw [mem_cliffordGrading_one] at hx
    have him : x.im ≠ 0 := fun h => hx0 (QuadraticAlgebra.ext hx h)
    refine IsUnit.of_mul_eq_one ⟨0, (a * x.im)⁻¹⟩ (QuadraticAlgebra.ext ?_ ?_)
    · change (x * ⟨0, (a * x.im)⁻¹⟩).re = 1
      simp only [QuadraticAlgebra.re_mul, hx, zero_mul, zero_add]
      field_simp
    · change (x * ⟨0, (a * x.im)⁻¹⟩).im = 0
      simp [hx]

/-- The supercentre of `k[e] / (e ^ 2 - a)` with `e` odd consists of the scalars when `a ≠ 0`
and `2 ≠ 0`: an odd element that supercommutes with `e` is zero. -/
theorem cliffordGrading_supercentral (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) (i : ZMod 2)
    (z : QuadraticAlgebra k a 0) (hz : Algebra.IsSupercentral (cliffordGrading a) i z) :
    z ∈ Set.range (algebraMap k (QuadraticAlgebra k a 0)) := by
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · exact ⟨z.re, QuadraticAlgebra.ext rfl (mem_cliffordGrading_zero.1 hz.1).symm⟩
  · have hre := mem_cliffordGrading_one.1 hz.1
    have h := congrArg QuadraticAlgebra.re
      (hz.2 1 (QuadraticAlgebra.omega) (mem_cliffordGrading_one.2 rfl))
    simp [hre, show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl] at h
    have him : z.im = 0 := by
      have h' : (2 * a) * z.im = 0 := by linear_combination h
      exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero h2 ha)
    exact ⟨0, QuadraticAlgebra.ext (by simp [hre]) (by simp [him])⟩

variable (a)

/-- The odd component of an element of `k[e] / (e ^ 2 - a)`. -/
theorem proj_one_cliffordGrading (x : QuadraticAlgebra k a 0) :
    GradedAlgebra.proj (cliffordGrading a) 1 x = ⟨0, x.im⟩ := by
  have hx : x = (⟨x.re, 0⟩ : QuadraticAlgebra k a 0) + ⟨0, x.im⟩ := by ext <;> simp
  have h0 : (⟨x.re, 0⟩ : QuadraticAlgebra k a 0) ∈ cliffordGrading a 0 :=
    mem_cliffordGrading_zero.2 rfl
  have h1 : (⟨0, x.im⟩ : QuadraticAlgebra k a 0) ∈ cliffordGrading a 1 :=
    mem_cliffordGrading_one.2 rfl
  conv_lhs => rw [hx]
  rw [map_add, Algebra.SuperOpposite.proj_of_mem _ h0, Algebra.SuperOpposite.proj_of_mem _ h1,
    if_neg (by decide), if_pos rfl, zero_add]

/-- The product of the super-opposite of `k[e] / (e ^ 2 - a)`: the odd generator squares to
`-a`. -/
theorem superMul_cliffordGrading (x y : QuadraticAlgebra k a 0) :
    Algebra.superMul (cliffordGrading a) x y =
      ⟨x.re * y.re - a * x.im * y.im, x.re * y.im + x.im * y.re⟩ := by
  simp only [Algebra.superMul, proj_one_cliffordGrading, two_nsmul]
  ext <;> simp <;> ring

/-- The super-opposite of `k[e] / (e ^ 2 - a)` is `k[e] / (e ^ 2 + a)`, by an algebra
isomorphism that preserves the degrees. -/
theorem exists_algEquiv_superOpposite_cliffordGrading :
    ∃ e : Algebra.SuperOpposite (cliffordGrading a) ≃ₐ[k] QuadraticAlgebra k (-a) 0,
      ∀ i, ∀ x ∈ Algebra.SuperOpposite.grading (cliffordGrading a) i,
        e x ∈ cliffordGrading (-a) i := by
  have key : ∀ x y : QuadraticAlgebra k a 0,
      (⟨(Algebra.superMul (cliffordGrading a) x y).re,
        (Algebra.superMul (cliffordGrading a) x y).im⟩ : QuadraticAlgebra k (-a) 0) =
        ⟨x.re, x.im⟩ * ⟨y.re, y.im⟩ := fun x y => by
    rw [superMul_cliffordGrading]
    ext <;> simp
    all_goals ring
  refine ⟨AlgEquiv.ofLinearEquiv
    ((Algebra.SuperOpposite.toSuperOpposite (cliffordGrading a)).symm ≪≫ₗ
      (QuadraticAlgebra.linearEquivTuple a 0) ≪≫ₗ (QuadraticAlgebra.linearEquivTuple (-a) 0).symm)
    rfl key, fun i x hx => ?_⟩
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · exact mem_cliffordGrading_zero.2 (mem_cliffordGrading_zero.1 hx)
  · exact mem_cliffordGrading_one.2 (mem_cliffordGrading_one.1 hx)

end Clifford

end BrauerWall
