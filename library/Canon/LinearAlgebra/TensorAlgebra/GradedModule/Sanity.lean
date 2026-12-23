import Canon.LinearAlgebra.TensorAlgebra.GradedModule
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Span

/-!
# Tests for the tensor algebra of a graded module

The algebra of `TensorAlgebra.ofGradedModule` is the free algebra on `M`: its algebra maps to an
algebra `B` are the linear maps from `M` to `B`. It is the internal direct sum of its pieces; a
scalar has degree `0`, a homogeneous element of `M` keeps its degree, and the decomposition of a
generator `ι m` is the sum of the `ι m_d`. When `ℳ 0 = 0` the piece of degree `0` is `R`, and
not otherwise. For a module placed in one degree `d₀` the piece of degree `d₀ k` is the `k`-th
tensor power and the other pieces vanish; in degree `1` this is the grading by the length of
tensors. On one generator `x` of degree `2` the piece of degree `2k` is the line of `x^k ≠ 0`.
For the plane with one axis in degree `1` and the other in degree `2` the generator `ι (1, 1)`
has two homogeneous parts `x` and `y`, the tensors `x ⊗ y ≠ y ⊗ x` have degree `3`, and the piece
of degree `2` holds the independent elements `x ⊗ x` and `y`.
-/

namespace TensorAlgebra.GradingSanity

open TensorAlgebra TensorAlgebra.ofGradedModule

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  (ℳ : ℕ → Submodule R M)

section Decomposition

variable [DirectSum.Decomposition ℳ]

/-- The algebra of the tensor algebra of a graded module is the free algebra on `M`: every linear
map from `M` to an `R`-algebra `B` extends to exactly one algebra map. -/
theorem existsUnique_algHom_ofGradedModule {B : Type*} [Ring B] [Algebra R B] (f : M →ₗ[R] B) :
    ∃! F : (ofGradedModule ℳ).1 →ₐ[R] B, ∀ m, F (ι R m) = f m :=
  ⟨lift R f, fun m => lift_ι_apply f m, fun F hF => by
    refine (lift (M := M) R).symm.injective ?_
    ext m
    exact (hF m).trans (lift_ι_apply f m).symm⟩

/-- The tensor algebra of a graded module is the internal direct sum of its pieces. -/
theorem isInternal_ofGradedModule : DirectSum.IsInternal (ofGradedModule ℳ).2.1 :=
  DirectSum.Decomposition.isInternal (piece ℳ)

/-- The decomposition of a generator `ι m` with `m` homogeneous of degree `d` is `ι m` placed in
degree `d`. -/
theorem decompose_ι_of_mem {d : ℕ} {m : M} (hm : m ∈ ℳ d) :
    DirectSum.decompose (piece ℳ) (ι R m) =
      DirectSum.of (fun i => piece ℳ i) d ⟨ι R m, ι_mem_piece ℳ hm⟩ :=
  DirectSum.decompose_of_mem (piece ℳ) (ι_mem_piece ℳ hm)

/-- The component of degree `d` of a generator `ι m` is `ι m_d`, where `m_d` is the component
of `m` of degree `d`. -/
theorem decompose_ι_apply (m : M) (d : ℕ) :
    (DirectSum.decompose (piece ℳ) (ι R m) d : TensorAlgebra R M) =
      ι R (DirectSum.decompose ℳ m d : M) := by
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous i m =>
    rw [decompose_ι_of_mem ℳ m.2, DirectSum.decompose_coe]
    by_cases h : i = d
    · subst h
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      simp
  | add m m' hm hm' =>
    simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hm, hm']

end Decomposition

/-- A scalar has degree `0`: the summand `R` sits in degree `0`. -/
theorem algebraMap_mem_piece_zero (r : R) : algebraMap R (TensorAlgebra R M) r ∈ piece ℳ 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_piece ℳ)

/-- Juxtaposition adds degrees: the tensor `m ⊗ m'` of homogeneous elements of degrees `d` and
`d'` has degree `d + d'`. -/
theorem ι_mul_ι_mem_piece {d d' : ℕ} {m m' : M} (hm : m ∈ ℳ d) (hm' : m' ∈ ℳ d') :
    ι R m * ι R m' ∈ piece ℳ (d + d') :=
  mul_mem_piece ℳ (ι_mem_piece ℳ hm) (ι_mem_piece ℳ hm')

/-- When `ℳ 0 = 0`, the piece of degree `0` of the tensor algebra is the summand `R`. -/
theorem mem_piece_zero_iff (h0 : ℳ 0 = ⊥) (x : TensorAlgebra R M) :
    x ∈ piece ℳ 0 ↔ ∃ r : R, algebraMap R (TensorAlgebra R M) r = x := by
  constructor
  · intro hx
    have hle : piece ℳ 0 ≤ (1 : Submodule R (TensorAlgebra R M)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      cases l with
      | nil => exact Submodule.one_le.1 le_rfl
      | cons p l =>
        obtain ⟨d, m, hm⟩ := p
        have hd : d = 0 := by
          simp only [List.map_cons, List.sum_cons] at hl
          omega
        subst hd
        rw [h0, Submodule.mem_bot] at hm
        subst hm
        simp
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hle hx)
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (one_mem_piece ℳ)

/-- The module `M` placed in the single degree `d₀`. -/
def concentrated (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (d₀ : ℕ) :
    ℕ → Submodule R M :=
  fun d => if d = d₀ then ⊤ else ⊥

/-- For a module placed in degree `d₀`, the `k`-th tensor power has degree `d₀ k`. -/
theorem range_ι_pow_le_piece_concentrated (d₀ k : ℕ) :
    LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ k ≤
      piece (concentrated R M d₀) (d₀ * k) := by
  induction k with
  | zero => exact Submodule.one_le.2 (one_mem_piece _)
  | succ k ih =>
    have h1 : LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ≤
        piece (concentrated R M d₀) d₀ := by
      rintro _ ⟨m, rfl⟩
      exact ι_mem_piece _ (show m ∈ concentrated R M d₀ d₀ by simp [concentrated])
    rw [pow_succ, Nat.mul_succ]
    exact (mul_le_mul' ih h1).trans (piece_mul_le _ _ _)

/-- For a module placed in degree `d₀`, a product of `k` homogeneous generators is zero or has
degree `d₀ k` and lies in the `k`-th tensor power. -/
theorem prod_concentrated (d₀ : ℕ) (l : List (Σ d : ℕ, concentrated R M d₀ d)) :
    (l.map fun p => ι R (p.2 : M)).prod = 0 ∨ ((l.map Sigma.fst).sum = d₀ * l.length ∧
      (l.map fun p => ι R (p.2 : M)).prod ∈
        LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ l.length) := by
  induction l with
  | nil => exact Or.inr ⟨rfl, Submodule.one_le.1 le_rfl⟩
  | cons p l ih =>
    obtain ⟨d, m, hm⟩ := p
    by_cases hd : d = d₀
    · subst hd
      rcases ih with h | ⟨h1, h2⟩
      · left
        simp [h]
      · right
        refine ⟨by simp only [List.map_cons, List.sum_cons, List.length_cons, h1]; ring, ?_⟩
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact Submodule.mul_mem_mul ⟨m, rfl⟩ h2
    · left
      simp only [concentrated, if_neg hd, Submodule.mem_bot] at hm
      subst hm
      simp

/-- A module placed in degree `d₀ ≥ 1`: the piece of degree `d₀ k` of its tensor algebra is the
`k`-th tensor power. -/
theorem piece_concentrated_mul (d₀ k : ℕ) (hd : 0 < d₀) :
    piece (concentrated R M d₀) (d₀ * k) =
      LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ k := by
  refine le_antisymm (Submodule.span_le.2 ?_) (range_ι_pow_le_piece_concentrated d₀ k)
  rintro _ ⟨l, hl, rfl⟩
  rcases prod_concentrated d₀ l with h | ⟨h1, h2⟩
  · rw [h]
    exact Submodule.zero_mem _
  · rw [h1] at hl
    rw [← Nat.eq_of_mul_eq_mul_left hd hl]
    exact h2

/-- A module placed in degree `d₀`: the pieces of its tensor algebra in degrees not divisible by
`d₀` vanish. -/
theorem piece_concentrated_eq_bot (d₀ n : ℕ) (hn : ¬d₀ ∣ n) :
    piece (concentrated R M d₀) n = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨l, hl, rfl⟩
  rcases prod_concentrated d₀ l with h | ⟨h1, -⟩
  · exact h
  · exact absurd ⟨l.length, hl.symm.trans h1⟩ hn

/-- Without the hypothesis `ℳ 0 = 0` the piece of degree `0` is larger than `R`: for `ℚ` placed
in degree `0`, the generator `ι 1` has degree `0` and is not a scalar. -/
theorem not_forall_mem_piece_zero_scalar :
    ¬∀ x ∈ piece (concentrated ℚ ℚ 0) 0, ∃ r : ℚ, algebraMap ℚ (TensorAlgebra ℚ ℚ) r = x :=
  fun h => by
    obtain ⟨r, hr⟩ := h (ι ℚ (1 : ℚ))
      (ι_mem_piece _ (show (1 : ℚ) ∈ concentrated ℚ ℚ 0 0 by simp [concentrated]))
    exact one_ne_zero ((ι_eq_algebraMap_iff (1 : ℚ) r).1 hr.symm).1

/-- The powers of the generator of the tensor algebra of `ℚ` are not zero. -/
theorem ι_one_pow_ne_zero (k : ℕ) : ι ℚ (1 : ℚ) ^ k ≠ 0 := fun h => by
  have h2 := congrArg (lift ℚ (LinearMap.toSpanSingleton ℚ (Polynomial ℚ) Polynomial.X)) h
  rw [map_pow, lift_ι_apply, LinearMap.toSpanSingleton_apply, one_smul, map_zero] at h2
  exact pow_ne_zero k Polynomial.X_ne_zero h2

/-- One generator `x = ι 1` of degree `2` over `ℚ`: the piece of degree `2k` is the line
spanned by `x^k`. -/
theorem piece_concentrated_rat_even (k : ℕ) :
    piece (concentrated ℚ ℚ 2) (2 * k) = Submodule.span ℚ {ι ℚ (1 : ℚ) ^ k} := by
  have hr : LinearMap.range (ι ℚ : ℚ →ₗ[ℚ] TensorAlgebra ℚ ℚ) = Submodule.span ℚ {ι ℚ (1 : ℚ)} := by
    rw [← Submodule.map_top, ← Ideal.span_singleton_one, Ideal.span, Submodule.map_span,
      Set.image_singleton]
  rw [piece_concentrated_mul 2 k two_pos, hr, Submodule.span_pow, Set.singleton_pow]

/-- One generator of degree `2` over `ℚ`: the pieces of odd degree vanish. -/
theorem piece_concentrated_rat_odd (k : ℕ) :
    piece (concentrated ℚ ℚ 2) (2 * k + 1) = ⊥ :=
  piece_concentrated_eq_bot 2 _ (by omega)

/-- A module placed in degree `1`: the piece of degree `k` is the `k`-th tensor power, the piece
of Mathlib's grading of the tensor algebra by the length of tensors. -/
theorem piece_concentrated_one (k : ℕ) :
    piece (concentrated R M 1) k = LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ k := by
  have h := piece_concentrated_mul (R := R) (M := M) 1 k one_pos
  rwa [one_mul] at h

section TwoDegrees

/-- The plane `ℚ × ℚ` as a graded module with two nonzero degrees: the first coordinate axis in
degree `1`, the second in degree `2`, and nothing in the other degrees. -/
def twoDegrees : ℕ → Submodule ℚ (ℚ × ℚ) := fun d =>
  if d = 1 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if d = 2 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else ⊥

/-- The vectors of the first axis have degree `1`. -/
theorem mem_twoDegrees_one (a : ℚ) : ((a, 0) : ℚ × ℚ) ∈ twoDegrees 1 :=
  ⟨a, rfl⟩

/-- The vectors of the second axis have degree `2`. -/
theorem mem_twoDegrees_two (b : ℚ) : ((0, b) : ℚ × ℚ) ∈ twoDegrees 2 :=
  ⟨b, rfl⟩

/-- The part of degree `1` of a vector of the plane. -/
def twoDegreesFst : (ℚ × ℚ) →+ twoDegrees 1 where
  toFun m := ⟨(m.1, 0), mem_twoDegrees_one m.1⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero (0 : ℚ)).symm)

/-- The part of degree `2` of a vector of the plane. -/
def twoDegreesSnd : (ℚ × ℚ) →+ twoDegrees 2 where
  toFun m := ⟨(0, m.2), mem_twoDegrees_two m.2⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero (0 : ℚ)).symm rfl)

/-- The two axes decompose the plane: `(a, b)` has the part `(a, 0)` of degree `1` and the part
`(0, b)` of degree `2`. -/
noncomputable instance twoDegreesDecomposition : DirectSum.Decomposition twoDegrees :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun d => twoDegrees d) 1).comp twoDegreesFst +
      (DirectSum.of (fun d => twoDegrees d) 2).comp twoDegreesSnd)
    (by
      ext m
      · simp
        exact add_zero _
      · simp
        exact zero_add _)
    (by
      refine DirectSum.addHom_ext fun i x => ?_
      obtain ⟨x, hx⟩ := x
      by_cases h1 : i = 1
      · subst h1
        obtain ⟨a, rfl⟩ := hx
        have h : twoDegreesSnd (LinearMap.inl ℚ ℚ ℚ a) = 0 := rfl
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, DirectSum.coeAddMonoidHom_of,
          AddMonoidHom.id_apply, h, map_zero, add_zero]
        rfl
      · by_cases h2 : i = 2
        · subst h2
          obtain ⟨b, rfl⟩ := hx
          have h : twoDegreesFst (LinearMap.inr ℚ ℚ ℚ b) = 0 := rfl
          simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, DirectSum.coeAddMonoidHom_of,
            AddMonoidHom.id_apply, h, map_zero, zero_add]
          rfl
        · simp only [twoDegrees, if_neg h1, if_neg h2, Submodule.mem_bot] at hx
          subst hx
          have h : (⟨0, hx⟩ : twoDegrees i) = 0 := rfl
          rw [h, map_zero, map_zero, map_zero])

/-- The generator `ι (1, 1)` of the tensor algebra of the plane is not homogeneous: its part of
degree `1` is `x = ι (1, 0)`, its part of degree `2` is `y = ι (0, 1)`, the others vanish. -/
theorem decompose_ι_twoDegrees (d : ℕ) :
    (DirectSum.decompose (piece twoDegrees) (ι ℚ ((1, 1) : ℚ × ℚ)) d :
        TensorAlgebra ℚ (ℚ × ℚ)) =
      if d = 1 then ι ℚ ((1, 0) : ℚ × ℚ) else if d = 2 then ι ℚ ((0, 1) : ℚ × ℚ) else 0 := by
  have h : ι ℚ ((1, 1) : ℚ × ℚ) = ι ℚ ((1, 0) : ℚ × ℚ) + ι ℚ ((0, 1) : ℚ × ℚ) := by
    rw [← map_add]
    congr 1
    simp
  have hx := ι_mem_piece twoDegrees (mem_twoDegrees_one 1)
  have hy := ι_mem_piece twoDegrees (mem_twoDegrees_two 1)
  rw [h, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  by_cases h1 : d = 1
  · subst h1
    rw [DirectSum.decompose_of_mem_same _ hx, DirectSum.decompose_of_mem_ne _ hy (by decide),
      add_zero, if_pos rfl]
  · rw [DirectSum.decompose_of_mem_ne _ hx (Ne.symm h1), zero_add, if_neg h1]
    by_cases h2 : d = 2
    · subst h2
      rw [DirectSum.decompose_of_mem_same _ hy, if_pos rfl]
    · rw [DirectSum.decompose_of_mem_ne _ hy (Ne.symm h2), if_neg h2]

/-- The product of the tensor algebra of the plane is juxtaposition and not a commutative
product: `x ⊗ y ≠ y ⊗ x` for `x = ι (1, 0)` and `y = ι (0, 1)`. -/
theorem ι_mul_ι_ne_twoDegrees :
    ι ℚ ((1, 0) : ℚ × ℚ) * ι ℚ ((0, 1) : ℚ × ℚ) ≠
      ι ℚ ((0, 1) : ℚ × ℚ) * ι ℚ ((1, 0) : ℚ × ℚ) := fun h => by
  let f : ℚ × ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (LinearMap.toSpanSingleton ℚ _ !![0, 1; 0, 0]).comp (LinearMap.fst ℚ ℚ ℚ) +
      (LinearMap.toSpanSingleton ℚ _ !![0, 0; 1, 0]).comp (LinearMap.snd ℚ ℚ ℚ)
  have h2 := congrFun (congrFun (congrArg (lift ℚ f) h) 0) 0
  simp [f, Matrix.mul_apply, Fin.sum_univ_two] at h2

/-- In the tensor algebra of the plane the tensors `x ⊗ y` and `y ⊗ x`, for `x = ι (1, 0)` of
degree `1` and `y = ι (0, 1)` of degree `2`, are two different elements of the piece of degree
`3`. -/
theorem ι_mul_ι_mem_ofGradedModule_twoDegrees :
    ι ℚ ((1, 0) : ℚ × ℚ) * ι ℚ ((0, 1) : ℚ × ℚ) ∈ (ofGradedModule twoDegrees).2.1 3 ∧
      ι ℚ ((0, 1) : ℚ × ℚ) * ι ℚ ((1, 0) : ℚ × ℚ) ∈ (ofGradedModule twoDegrees).2.1 3 ∧
      ι ℚ ((1, 0) : ℚ × ℚ) * ι ℚ ((0, 1) : ℚ × ℚ) ≠
        ι ℚ ((0, 1) : ℚ × ℚ) * ι ℚ ((1, 0) : ℚ × ℚ) := by
  have hx := ι_mem_piece twoDegrees (mem_twoDegrees_one 1)
  have hy := ι_mem_piece twoDegrees (mem_twoDegrees_two 1)
  have hxy := mul_mem_piece twoDegrees hx hy
  have hyx := mul_mem_piece twoDegrees hy hx
  exact ⟨hxy, hyx, ι_mul_ι_ne_twoDegrees⟩

/-- The piece of degree `2` of the tensor algebra of the plane holds both the tensor `x ⊗ x` of
two elements of degree `1` and the element `y` of degree `2`, and these are linearly
independent. -/
theorem ι_sq_and_ι_mem_ofGradedModule_twoDegrees :
    ι ℚ ((1, 0) : ℚ × ℚ) * ι ℚ ((1, 0) : ℚ × ℚ) ∈ (ofGradedModule twoDegrees).2.1 2 ∧
      ι ℚ ((0, 1) : ℚ × ℚ) ∈ (ofGradedModule twoDegrees).2.1 2 ∧
      ∀ a b : ℚ, a • (ι ℚ ((1, 0) : ℚ × ℚ) * ι ℚ ((1, 0) : ℚ × ℚ)) +
        b • ι ℚ ((0, 1) : ℚ × ℚ) = 0 → a = 0 ∧ b = 0 := by
  have hx := ι_mem_piece twoDegrees (mem_twoDegrees_one 1)
  have hxx := mul_mem_piece twoDegrees hx hx
  refine ⟨hxx, ι_mem_piece twoDegrees (mem_twoDegrees_two 1), fun a b h => ⟨?_, ?_⟩⟩
  · have h2 := congrArg (lift ℚ (LinearMap.fst ℚ ℚ ℚ)) h
    simpa using h2
  · have h2 := congrArg (lift ℚ (LinearMap.snd ℚ ℚ ℚ)) h
    simpa using h2

end TwoDegrees

end TensorAlgebra.GradingSanity
