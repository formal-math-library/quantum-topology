import Canon.LinearAlgebra.CliffordAlgebra.InnerProduct
import Canon.Lemmas.CliffordAlgebra.Injective
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs

/-!
# Tests for the Clifford algebra of a real inner product space
-/

namespace InnerProductSpace.Clifford

noncomputable section Tests

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The form of `Cl(V)` takes the value `-‖v‖²` at `v`. -/
theorem cliffordForm_apply (v : V) : cliffordForm V v = -‖v‖ ^ 2 := by
  simp only [cliffordForm, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    innerₗ_apply_apply, real_inner_self_eq_norm_sq]

/-- The form of `Cl(V)` is the form `negNormSq V` under the spin groups. -/
theorem cliffordForm_eq_negNormSq : cliffordForm V = negNormSq V :=
  rfl

/-- The defining relation: a vector squares to `-‖v‖²` in `Cl(V)`. -/
theorem ι_mul_ι_self (v : V) :
    ι (cliffordForm V) v * ι (cliffordForm V) v = algebraMap ℝ (Clifford V) (-‖v‖ ^ 2) := by
  rw [ι_sq_scalar, cliffordForm_apply]

/-- A unit vector squares to `-1` in `Cl(V)`. -/
theorem ι_mul_ι_self_of_norm_eq_one (v : V) (hv : ‖v‖ = 1) :
    ι (cliffordForm V) v * ι (cliffordForm V) v = (-1 : Clifford V) := by
  rw [ι_mul_ι_self, hv, one_pow, map_neg, map_one]

/-- Two vectors satisfy `v w + w v = -2 ⟪v, w⟫` in `Cl(V)`. -/
theorem ι_mul_ι_add_swap_eq (v w : V) :
    ι (cliffordForm V) v * ι (cliffordForm V) w + ι (cliffordForm V) w * ι (cliffordForm V) v =
      algebraMap ℝ (Clifford V) (-2 * inner ℝ v w) := by
  rw [ι_mul_ι_add_swap]
  congr 1
  simp only [QuadraticMap.polar, cliffordForm, neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply, inner_add_left, inner_add_right,
    real_inner_comm w v]
  ring

/-- Orthogonal vectors anticommute in `Cl(V)`. -/
theorem ι_mul_ι_eq_neg_of_inner_eq_zero (v w : V) (h : inner ℝ v w = 0) :
    ι (cliffordForm V) v * ι (cliffordForm V) w =
      -(ι (cliffordForm V) w * ι (cliffordForm V) v : Clifford V) := by
  rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap_eq, h, mul_zero, map_zero]

/-- The scalars embed into `Cl(V)`. -/
theorem algebraMap_injective : Function.Injective (algebraMap ℝ (Clifford V)) :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  algebraMap_injective_of_invertible_two (cliffordForm V)

/-- The vectors embed into `Cl(V)`. -/
theorem ι_injective : Function.Injective (ι (cliffordForm V)) :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  ι_injective_of_invertible_two (cliffordForm V)

/-- A non-zero vector does not square to `+‖v‖²`: the form of `Cl(V)` is not the positive one. -/
theorem ι_mul_ι_self_ne (v : V) (hv : v ≠ 0) :
    ι (cliffordForm V) v * ι (cliffordForm V) v ≠ algebraMap ℝ (Clifford V) (‖v‖ ^ 2) := by
  rw [ι_mul_ι_self]
  intro h
  have h2 : -‖v‖ ^ 2 = ‖v‖ ^ 2 := algebraMap_injective h
  have h3 : ‖v‖ ^ 2 = 0 := by linarith
  exact hv (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

/-- The unit of `Cl(V)` is even. -/
theorem one_mem_evenOdd_zero : (1 : Clifford V) ∈ cliffordGradedAlgebra.evenOdd V 0 :=
  SetLike.GradedOne.one_mem (A := evenOdd (cliffordForm V))

/-- A vector of `Cl(V)` is odd. -/
theorem ι_mem_evenOdd_one (v : V) : ι (cliffordForm V) v ∈ cliffordGradedAlgebra.evenOdd V 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ v

/-- A product of two vectors of `Cl(V)` is even. -/
theorem ι_mul_ι_mem_evenOdd_zero (v w : V) :
    ι (cliffordForm V) v * ι (cliffordForm V) w ∈ cliffordGradedAlgebra.evenOdd V 0 :=
  CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ v w

/-- The parts of `Cl(V)` multiply by adding degrees in `ℤ/2`. -/
theorem mul_mem_evenOdd {i j : ZMod 2} {x y : Clifford V}
    (hx : x ∈ cliffordGradedAlgebra.evenOdd V i) (hy : y ∈ cliffordGradedAlgebra.evenOdd V j) :
    x * y ∈ cliffordGradedAlgebra.evenOdd V (i + j) :=
  SetLike.GradedMul.mul_mem (A := evenOdd (cliffordForm V)) hx hy

/-- `Cl(V)` is the direct sum of its even and odd parts. -/
theorem isCompl_evenOdd :
    IsCompl (cliffordGradedAlgebra.evenOdd V 0) (cliffordGradedAlgebra.evenOdd V 1) :=
  evenOdd_isCompl _

/-- `Cl(V)` is the internal direct sum of its even and odd parts. -/
theorem isInternal_evenOdd : DirectSum.IsInternal (cliffordGradedAlgebra.evenOdd V) :=
  DirectSum.Decomposition.isInternal _

/-- The even component of `1 + v` in the graded algebra `Cl(V)` is `1`. -/
theorem proj_zero_one_add_ι (v : V) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 0 (1 + ι (cliffordForm V) v) = 1 := by
  rw [map_add, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same _ one_mem_evenOdd_zero,
    DirectSum.decompose_of_mem_ne _ (ι_mem_evenOdd_one v) (by decide), add_zero]

/-- The square of a vector is even: its even component in the graded algebra `Cl(V)` is the
scalar `-‖v‖²`. -/
theorem proj_zero_ι_mul_ι_self (v : V) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 0
        (ι (cliffordForm V) v * ι (cliffordForm V) v) =
      algebraMap ℝ (Clifford V) (-‖v‖ ^ 2) := by
  rw [GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same _ (ι_mul_ι_mem_evenOdd_zero v v), ι_mul_ι_self]

/-- The odd component of `1 + v` in the graded algebra `Cl(V)` is `v`. -/
theorem proj_one_one_add_ι (v : V) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 1 (1 + ι (cliffordForm V) v) =
      ι (cliffordForm V) v := by
  rw [map_add, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_ne _ one_mem_evenOdd_zero (by decide),
    DirectSum.decompose_of_mem_same _ (ι_mem_evenOdd_one v), zero_add]

/-- The part of degree `i` is spanned by the products of `n` vectors with `n ≡ i` modulo `2`. -/
theorem evenOdd_eq_iSup (i : ZMod 2) :
    cliffordGradedAlgebra.evenOdd V i =
      ⨆ n : {n : ℕ // (n : ZMod 2) = i}, LinearMap.range (ι (cliffordForm V)) ^ (n : ℕ) :=
  rfl

/-- A non-zero vector of `Cl(V)` is not even. -/
theorem ι_notMem_evenOdd_zero (v : V) (hv : v ≠ 0) :
    ι (cliffordForm V) v ∉ cliffordGradedAlgebra.evenOdd V 0 :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  CliffordAlgebra.ι_notMem_evenOdd_zero _ hv

/-- The unit of `Cl(V)` is not odd. -/
theorem one_notMem_evenOdd_one : (1 : Clifford V) ∉ cliffordGradedAlgebra.evenOdd V 1 :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  CliffordAlgebra.one_notMem_evenOdd_one _

/-- `Cl(ℝ)` is the field of complex numbers, the vector `r` going to `r • i`. -/
theorem exists_algEquiv_complex :
    ∃ e : Clifford ℝ ≃ₐ[ℝ] ℂ, ∀ r : ℝ, e (ι (cliffordForm ℝ) r) = r • Complex.I := by
  have h : ∀ r : ℝ, CliffordAlgebraComplex.Q r = cliffordForm ℝ r := fun r => by
    rw [cliffordForm_apply, CliffordAlgebraComplex.Q_apply, Real.norm_eq_abs, sq_abs, sq]
  refine ⟨(equivOfIsometry ⟨LinearEquiv.refl ℝ ℝ, h⟩).trans CliffordAlgebraComplex.equiv,
    fun r => ?_⟩
  rw [AlgEquiv.trans_apply]
  change CliffordAlgebraComplex.toComplex (map _ (ι (cliffordForm ℝ) r)) = _
  rw [map_apply_ι]
  exact CliffordAlgebraComplex.toComplex_ι r

/-- For `V = 0` the scalars are all of `Cl(V)`. -/
theorem algebraMap_surjective_of_subsingleton [Subsingleton V] :
    Function.Surjective (algebraMap ℝ (Clifford V)) := fun x => by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | ι v => exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, map_mul _ r s⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, map_add _ r s⟩

/-- A vector has no even component in the graded algebra `Cl(V)`. -/
theorem proj_zero_ι (v : V) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 0 (ι (cliffordForm V) v) = 0 := by
  rw [GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_ne _ (ι_mem_evenOdd_one v) (by decide)]

/-- A non-zero vector is not even: it differs from its even component in the graded algebra
`Cl(V)`. -/
theorem proj_zero_ι_ne (v : V) (hv : v ≠ 0) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 0 (ι (cliffordForm V) v) ≠
      ι (cliffordForm V) v := by
  rw [proj_zero_ι]
  exact fun h => hv (ι_injective (h.symm.trans (map_zero _).symm))

/-- The even component of the square of a non-zero vector is not `+‖v‖²`: the graded algebra
`Cl(V)` is not that of the positive form. -/
theorem proj_zero_ι_mul_ι_self_ne (v : V) (hv : v ≠ 0) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 0
        (ι (cliffordForm V) v * ι (cliffordForm V) v) ≠
      algebraMap ℝ (Clifford V) (‖v‖ ^ 2) := by
  rw [GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same _ (ι_mul_ι_mem_evenOdd_zero v v)]
  exact ι_mul_ι_self_ne v hv

/-- A product of two vectors has no odd component in the graded algebra `Cl(V)`. -/
theorem proj_one_ι_mul_ι (v w : V) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 1
        (ι (cliffordForm V) v * ι (cliffordForm V) w) =
      0 := by
  rw [GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_ne _ (ι_mul_ι_mem_evenOdd_zero v w) (by decide)]

/-- The even component of `v w + w v` in the graded algebra `Cl(V)` is the scalar
`-2 ⟪v, w⟫`. -/
theorem proj_zero_ι_mul_ι_add_swap (v w : V) :
    GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd V) 0
        (ι (cliffordForm V) v * ι (cliffordForm V) w +
          ι (cliffordForm V) w * ι (cliffordForm V) v) =
      algebraMap ℝ (Clifford V) (-2 * inner ℝ v w) := by
  rw [map_add, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same _ (ι_mul_ι_mem_evenOdd_zero v w),
    DirectSum.decompose_of_mem_same _ (ι_mul_ι_mem_evenOdd_zero w v),
    ι_mul_ι_add_swap_eq]

/-- The vectors embed into the odd part of `Cl(V)`: the map `v ↦ [v]` into the odd part is
injective. -/
theorem injective_ι_evenOdd_one :
    Function.Injective fun v : V =>
      (⟨ι (cliffordForm V) v, ι_mem_evenOdd_one v⟩ : cliffordGradedAlgebra.evenOdd V 1) :=
  fun _ _ h => ι_injective (congrArg Subtype.val h)

/-- The grading of `Cl(V)` is the even-odd grading of the Clifford algebra of the form
`negNormSq V` under the spin groups. -/
theorem evenOdd_eq_evenOdd_negNormSq :
    cliffordGradedAlgebra.evenOdd V = evenOdd (negNormSq V) :=
  rfl

/-- For `V = 0` the algebra `Cl(V)` is even: its odd part is zero. -/
theorem evenOdd_one_eq_bot_of_subsingleton [Subsingleton V] :
    cliffordGradedAlgebra.evenOdd V 1 = ⊥ := by
  have h : cliffordGradedAlgebra.evenOdd V 0 = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨r, rfl⟩ := algebraMap_surjective_of_subsingleton x
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r one_mem_evenOdd_zero
  exact eq_bot_of_isCompl_top (h ▸ (isCompl_evenOdd (V := V)).symm)

/-- `Cl(ℝ)` is the field of complex numbers as a graded algebra: under an isomorphism sending
the vector `r` to `r • i`, the even component of an element is its real part and the odd
component is its imaginary part. -/
theorem exists_algEquiv_complex_proj :
    ∃ e : Clifford ℝ ≃ₐ[ℝ] ℂ, (∀ r : ℝ, e (ι (cliffordForm ℝ) r) = r • Complex.I) ∧
      ∀ x : Clifford ℝ,
        e (GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd ℝ) 0 x) = ((e x).re : ℂ) ∧
        e (GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd ℝ) 1 x) = (e x).im • Complex.I := by
  obtain ⟨e, he⟩ := exists_algEquiv_complex
  refine ⟨e, he, fun x => ?_⟩
  have hI : e (ι (cliffordForm ℝ) (1 : ℝ)) = Complex.I := by rw [he, one_smul]
  have hx : x = (e x).re • (1 : Clifford ℝ) + (e x).im • ι (cliffordForm ℝ) (1 : ℝ) := by
    apply e.injective
    rw [map_add, map_smul, map_smul, map_one, hI]
    apply Complex.ext <;> simp
  have h0 : GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd ℝ) 0 x =
      (e x).re • (1 : Clifford ℝ) := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same _ one_mem_evenOdd_zero,
      DirectSum.decompose_of_mem_ne _ (ι_mem_evenOdd_one (1 : ℝ)) (by decide), smul_zero,
      add_zero]
  have h1 : GradedAlgebra.proj (cliffordGradedAlgebra.evenOdd ℝ) 1 x =
      (e x).im • ι (cliffordForm ℝ) (1 : ℝ) := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_ne _ one_mem_evenOdd_zero (by decide),
      DirectSum.decompose_of_mem_same _ (ι_mem_evenOdd_one (1 : ℝ)), smul_zero,
      zero_add]
  refine ⟨?_, ?_⟩
  · rw [h0, map_smul, map_one]
    apply Complex.ext <;> simp
  · rw [h1, map_smul, hI]

end Tests

end InnerProductSpace.Clifford
