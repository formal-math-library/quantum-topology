import Mathlib.LinearAlgebra.FreeAlgebra
import Canon.RingTheory.GradedCompletion

/-!
# Words in the free algebra

The free algebra `FreeAlgebra K X` has the words in the letters `X` as a basis
(`FreeAlgebra.basisFreeMonoid`). This file relates that basis to the homogeneous parts
`FreeAlgebra.gradedPart K X d`: the part of degree `d` is spanned by the words of length `d`,
and the coefficient of a word in a product with a homogeneous left factor is found by cutting
the word.
-/

namespace FreeAlgebra

variable (K : Type*) [CommSemiring K] (X : Type*)

/-- The basis vector of `FreeAlgebra K X` attached to a word is the product of its letters. -/
theorem basisFreeMonoid_apply (w : FreeMonoid X) :
    basisFreeMonoid K X w = FreeMonoid.lift (ι K) w := by
  simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid]

variable {K X} in
/-- The product of two words is the word obtained by concatenation. -/
theorem basisFreeMonoid_mul (u v : FreeMonoid X) :
    basisFreeMonoid K X u * basisFreeMonoid K X v = basisFreeMonoid K X (u * v) := by
  simp [basisFreeMonoid_apply]

/-- The homogeneous part of degree `d` of the free algebra is spanned by the words of
length `d`. -/
theorem gradedPart_eq_span_basis (d : ℕ) :
    gradedPart K X d = Submodule.span K (basisFreeMonoid K X '' {w | w.length = d}) := by
  induction d with
  | zero =>
    rw [gradedPart, pow_zero, Submodule.one_eq_span]
    congr 1
    ext a
    simp only [Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨1, rfl, by simp [basisFreeMonoid_apply]⟩
    · rintro ⟨w, hw, rfl⟩
      have : w = 1 := FreeMonoid.length_eq_zero.mp hw
      subst this
      simp [basisFreeMonoid_apply]
  | succ d ih =>
    rw [gradedPart, Submodule.pow_succ]
    rw [gradedPart] at ih
    rw [ih, Submodule.span_mul_span]
    congr 1
    ext a
    simp only [Set.mem_mul, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨w * FreeMonoid.of x, by simp [hw], by simp [basisFreeMonoid_apply]⟩
    · rintro ⟨w, hw, rfl⟩
      rcases List.eq_nil_or_concat (FreeMonoid.toList w) with h | ⟨l, x, h⟩
      · have : w = 1 := h
        subst this
        simp at hw
      · have hwl : w = FreeMonoid.ofList l * FreeMonoid.of x := by
          rw [List.concat_eq_append] at h
          exact h
        subst hwl
        refine ⟨_, ⟨FreeMonoid.ofList l, ?_, rfl⟩, _, ⟨x, rfl⟩, by simp [basisFreeMonoid_apply]⟩
        simpa using hw

/-- A noncommutative polynomial is homogeneous of degree `d` exactly when only words of
length `d` occur in it. -/
theorem mem_gradedPart_iff {d : ℕ} {a : FreeAlgebra K X} :
    a ∈ gradedPart K X d ↔ ∀ w, (basisFreeMonoid K X).repr a w ≠ 0 → w.length = d := by
  rw [gradedPart_eq_span_basis, Module.Basis.mem_span_image]
  constructor
  · intro h w hw
    exact h (Finsupp.mem_support_iff.mpr hw)
  · intro h w hw
    exact h w (Finsupp.mem_support_iff.mp hw)

variable {K X}

/-- A word of length `d` is homogeneous of degree `d`. -/
theorem basisFreeMonoid_mem_gradedPart (w : FreeMonoid X) :
    basisFreeMonoid K X w ∈ gradedPart K X w.length := by
  rw [gradedPart_eq_span_basis]
  exact Submodule.subset_span ⟨w, rfl, rfl⟩

/-- In a homogeneous polynomial of degree `d`, words of another length have coefficient zero. -/
theorem repr_eq_zero_of_mem_gradedPart {d : ℕ} {a : FreeAlgebra K X} (ha : a ∈ gradedPart K X d)
    {w : FreeMonoid X} (hw : w.length ≠ d) : (basisFreeMonoid K X).repr a w = 0 := by
  by_contra h
  exact hw ((mem_gradedPart_iff K X).mp ha w h)

/-- The coefficient of a word `w` in a product `a * b` whose left factor is homogeneous of
degree `i`: cut `w` after its first `i` letters and multiply the coefficient of the first piece
in `a` by that of the second piece in `b`. -/
theorem repr_mul_of_mem_gradedPart {i : ℕ} {a : FreeAlgebra K X} (ha : a ∈ gradedPart K X i)
    (b : FreeAlgebra K X) (w : FreeMonoid X) :
    (basisFreeMonoid K X).repr (a * b) w =
      (basisFreeMonoid K X).repr a (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) *
        (basisFreeMonoid K X).repr b (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) := by
  classical
  rw [gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, hu, rfl⟩ := ha
    have hu : u.length = i := hu
    have key : ((basisFreeMonoid K X).coord w).comp
          (LinearMap.mulLeft K (basisFreeMonoid K X u)) =
        ((basisFreeMonoid K X).repr (basisFreeMonoid K X u)
            (FreeMonoid.ofList ((FreeMonoid.toList w).take i))) •
          (basisFreeMonoid K X).coord (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) := by
      apply (basisFreeMonoid K X).ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, basisFreeMonoid_mul,
        Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.smul_apply, smul_eq_mul]
      rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : u * v = w
      · subst h
        have h1 : u = FreeMonoid.ofList ((FreeMonoid.toList (u * v)).take i) := by
          subst hu
          exact (List.take_left (l₁ := FreeMonoid.toList u) (l₂ := FreeMonoid.toList v)).symm
        have h2 : v = FreeMonoid.ofList ((FreeMonoid.toList (u * v)).drop i) := by
          subst hu
          exact (List.drop_left (l₁ := FreeMonoid.toList u) (l₂ := FreeMonoid.toList v)).symm
        rw [if_pos rfl, if_pos h1, if_pos h2, mul_one]
      · rw [if_neg h]
        by_cases h1 : u = FreeMonoid.ofList ((FreeMonoid.toList w).take i)
        · rw [if_pos h1, one_mul, if_neg]
          rintro rfl
          apply h
          rw [h1]
          exact List.take_append_drop i (FreeMonoid.toList w)
        · rw [if_neg h1, zero_mul]
    exact LinearMap.congr_fun key b
  | zero => simp
  | add a a' _ _ iha iha' =>
    rw [add_mul, map_add, Finsupp.add_apply, iha, iha', map_add, Finsupp.add_apply, add_mul]
  | smul r a _ iha =>
    rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, iha, map_smul, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The coefficient of a word `w` in a product of two noncommutative polynomials: the sum over
the ways of cutting `w` in two of the products of the coefficients of the two pieces. -/
theorem repr_mul (a b : FreeAlgebra K X) (w : FreeMonoid X) :
    (basisFreeMonoid K X).repr (a * b) w =
      ∑ i ∈ Finset.range (w.length + 1),
        (basisFreeMonoid K X).repr a (FreeMonoid.ofList ((FreeMonoid.toList w).take i)) *
          (basisFreeMonoid K X).repr b (FreeMonoid.ofList ((FreeMonoid.toList w).drop i)) := by
  classical
  have key : (LinearMap.mul K (FreeAlgebra K X)).compr₂ ((basisFreeMonoid K X).coord w) =
      ∑ i ∈ Finset.range (w.length + 1),
        ((basisFreeMonoid K X).coord (FreeMonoid.ofList ((FreeMonoid.toList w).take i))).smulRight
          ((basisFreeMonoid K X).coord (FreeMonoid.ofList ((FreeMonoid.toList w).drop i))) := by
    apply (basisFreeMonoid K X).ext
    intro u
    apply (basisFreeMonoid K X).ext
    intro v
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', basisFreeMonoid_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h : u * v = w
    · subst h
      rw [if_pos rfl, Finset.sum_eq_single u.length]
      · have h1 : u = FreeMonoid.ofList ((FreeMonoid.toList (u * v)).take u.length) :=
          (List.take_left (l₁ := FreeMonoid.toList u) (l₂ := FreeMonoid.toList v)).symm
        have h2 : v = FreeMonoid.ofList ((FreeMonoid.toList (u * v)).drop u.length) :=
          (List.drop_left (l₁ := FreeMonoid.toList u) (l₂ := FreeMonoid.toList v)).symm
        rw [if_pos h1, if_pos h2, mul_one]
      · intro i hi hne
        rw [if_neg, zero_mul]
        intro hu
        apply hne
        have h3 : (FreeMonoid.toList u).length =
            ((FreeMonoid.toList (u * v)).take i).length := congrArg List.length hu
        rw [Finset.mem_range, FreeMonoid.length_mul] at hi
        rw [List.length_take, FreeMonoid.toList_mul, List.length_append] at h3
        have h4 : u.length = (FreeMonoid.toList u).length := rfl
        have h5 : v.length = (FreeMonoid.toList v).length := rfl
        omega
      · intro hn
        exfalso
        apply hn
        rw [Finset.mem_range, FreeMonoid.length_mul]
        omega
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : u = FreeMonoid.ofList ((FreeMonoid.toList w).take i)
      · rw [if_pos h1, one_mul, if_neg]
        rintro rfl
        apply h
        rw [h1]
        exact List.take_append_drop i (FreeMonoid.toList w)
      · rw [if_neg h1, zero_mul]
  have h := LinearMap.congr_fun (LinearMap.congr_fun key a) b
  simpa using h

end FreeAlgebra
