import Canon.LieSuper.Form
import Canon.LieSuper.Basic.Sanity
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tests for bilinear forms on Lie superalgebras

The example is the supertrace form `(x, y) ↦ sTr (x y)` on `gl(1|1)`, which is even,
supersymmetric, invariant and non-degenerate.  The ordinary trace form on `gl(1|1)` is even but
neither supersymmetric nor invariant.
-/

namespace LieSuperalgebraB.FormSanity

open Matrix LieSuperalgebraB.Witness LieSuperalgebraB.Sanity

/-! ### The supertrace form of `gl(1|1)` -/

/-- The supertrace form of `gl(1|1)`: `(x, y) ↦ sTr (x y)`. -/
def strForm : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂ (supertrace deg11)

/-- The supertrace form in terms of the entries. -/
theorem strForm_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) :
    strForm x y = x 0 0 * y 0 0 + x 0 1 * y 1 0 - x 1 0 * y 0 1 - x 1 1 * y 1 1 := by
  simp [strForm, supertrace_apply, Matrix.mul_apply, Fin.sum_univ_two, deg11, ZMod.val_one]
  ring

/-- `sTr (H H) = 0`: the identity matrix has supertrace zero. -/
theorem strForm_H_H : strForm H H = 0 := by
  simp [strForm_apply, H]

/-- `sTr (H G) = -1`. -/
theorem strForm_H_G : strForm H G = -1 := by
  simp [strForm_apply, H, G]

/-- `sTr (Q₊ Q₋) = -1`. -/
theorem strForm_Qp_Qm : strForm Qp Qm = -1 := by
  simp [strForm_apply, Qp, Qm]

/-- `sTr (Q₋ Q₊) = 1`: on the odd part the form is antisymmetric. -/
theorem strForm_Qm_Qp : strForm Qm Qp = 1 := by
  simp [strForm_apply, Qp, Qm]

/-- The supertrace form of `gl(1|1)` is even. -/
theorem gl11_isEvenForm_strForm : gl11.IsEvenForm strForm := by
  intro x hx y hy
  obtain ⟨hx1, hx2⟩ := apply_eq_zero_of_mem_even hx
  obtain ⟨hy1, hy2⟩ := apply_eq_zero_of_mem_odd hy
  simp [strForm_apply, hx1, hx2, hy1, hy2]

/-- The supertrace form of `gl(1|1)` is supersymmetric. -/
theorem gl11_isSupersymmetricForm_strForm : gl11.IsSupersymmetricForm strForm := by
  intro i j x y hx hy
  have h := supertrace_mul_comm (R := ℚ) deg11 hx hy
  simpa [strForm] using h

/-- The supertrace form of `gl(1|1)` is invariant. -/
theorem gl11_isInvariantForm_strForm : gl11.IsInvariantForm strForm := by
  intro x y z
  simp only [strForm_apply, gl11, gl11Bracket_apply, gl11Br]
  simp
  ring

/-- The supertrace form of `gl(1|1)` is non-degenerate. -/
theorem strForm_nondegenerate : strForm.Nondegenerate := by
  constructor
  · intro x hx
    have h1 := hx !![1, 0; 0, 0]
    have h2 := hx !![0, 1; 0, 0]
    have h3 := hx !![0, 0; 1, 0]
    have h4 := hx !![0, 0; 0, 1]
    simp [strForm_apply] at h1 h2 h3 h4
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h4]
  · intro y hy
    have h1 := hy !![1, 0; 0, 0]
    have h2 := hy !![0, 1; 0, 0]
    have h3 := hy !![0, 0; 1, 0]
    have h4 := hy !![0, 0; 0, 1]
    simp [strForm_apply] at h1 h2 h3 h4
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h4]

/-! ### Forms that fail -/

/-- The ordinary trace form of `gl(1|1)`: `(x, y) ↦ Tr (x y)`. -/
def trForm : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℚ ℚ)

/-- The trace form in terms of the entries. -/
theorem trForm_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) :
    trForm x y = x 0 0 * y 0 0 + x 0 1 * y 1 0 + x 1 0 * y 0 1 + x 1 1 * y 1 1 := by
  simp [trForm, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The trace form of `gl(1|1)` is even. -/
theorem gl11_isEvenForm_trForm : gl11.IsEvenForm trForm := by
  intro x hx y hy
  obtain ⟨hx1, hx2⟩ := apply_eq_zero_of_mem_even hx
  obtain ⟨hy1, hy2⟩ := apply_eq_zero_of_mem_odd hy
  simp [trForm_apply, hx1, hx2, hy1, hy2]

/-- The trace form of `gl(1|1)` is not supersymmetric: it is symmetric on the odd part, where
`Tr (Q₊ Q₋) = Tr (Q₋ Q₊) = 1`. -/
theorem gl11_not_isSupersymmetricForm_trForm : ¬gl11.IsSupersymmetricForm trForm := by
  intro h
  have h1 := h 1 1 Qp Qm Qp_mem_odd Qm_mem_odd
  simp [trForm_apply, Qp, Qm, ZMod.val_one] at h1
  norm_num at h1

/-- The trace form of `gl(1|1)` is not invariant: `Tr ([Q₊, Q₋] H) = 2` but
`Tr (Q₊ [Q₋, H]) = 0`. -/
theorem gl11_not_isInvariantForm_trForm : ¬gl11.IsInvariantForm trForm := by
  intro h
  have h1 := h Qp Qm H
  rw [gl11_bracket_Qp_Qm, gl11_bracket_H] at h1
  simp [trForm_apply, H] at h1

/-- The form `(x, y) ↦ x₁₀ y₀₀` on `gl(1|1)` pairs the odd matrix `Q₊` with the even matrix `H`. -/
def mixedForm : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 1 0 * y 0 0) (fun x x' y => by simp [add_mul])
    (fun c x y => by simp [mul_assoc]) (fun x y y' => by simp [mul_add])
    (fun c x y => by simp [mul_left_comm])

/-- The form `mixedForm` is not even, although it vanishes on pairs of an even and an odd matrix
in this order. -/
theorem gl11_not_isEvenForm_mixedForm : ¬gl11.IsEvenForm mixedForm := by
  intro h
  have h1 := (h H H_mem_even Qp Qp_mem_odd).2
  simp [mixedForm, H, Qp] at h1

/-! ### General properties -/

section General

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A supersymmetric form is symmetric on the even part. -/
theorem IsSupersymmetricForm.symm_of_even {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
    (h : g.IsSupersymmetricForm B) {x y : L} (hx : x ∈ g.part 0) (hy : y ∈ g.part 0) :
    B x y = B y x := by
  simpa using h 0 0 x y hx hy

/-- A supersymmetric form is antisymmetric on the odd part. -/
theorem IsSupersymmetricForm.antisymm_of_odd {g : LieSuperalgebraB R L}
    {B : LinearMap.BilinForm R L} (h : g.IsSupersymmetricForm B) {x y : L} (hx : x ∈ g.part 1)
    (hy : y ∈ g.part 1) : B x y = -B y x := by
  simpa [ZMod.val_one] using h 1 1 x y hx hy

/-- For an invariant form, `B [x, y] z = -(-1)^(i j) B y [x, z]` for `x` of degree `i` and `y` of
degree `j`: the bracket with `x` is skew for the form, up to the sign of the degrees. -/
theorem IsInvariantForm.apply_bracket_left {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
    (h : g.IsInvariantForm B) {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j)
    (z : L) : B (g.bracket x y) z = -((-1 : R) ^ (i.val * j.val) * B y (g.bracket x z)) := by
  rw [g.bracket_skew i j x y hx hy, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    h y x z, smul_eq_mul]

/-- The zero form is even, supersymmetric and invariant. -/
theorem isInvariantForm_zero (g : LieSuperalgebraB R L) :
    g.IsEvenForm 0 ∧ g.IsSupersymmetricForm 0 ∧ g.IsInvariantForm 0 := by
  refine ⟨fun x _ y _ => ?_, fun i j x y _ _ => ?_, fun x y z => ?_⟩ <;> simp

end General

section Lie

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- On a Lie algebra, invariance is the invariance of bilinear forms on Lie modules. -/
theorem ofLie_isInvariantForm_iff (B : LinearMap.BilinForm R L) :
    (ofLie R L).IsInvariantForm B ↔ B.lieInvariant L := by
  constructor
  · intro h x y z
    have h1 := h y x z
    rw [ofLie_bracket, ofLie_bracket] at h1
    rw [← h1, ← lie_skew x y, map_neg, LinearMap.neg_apply]
  · intro h x y z
    have h1 := h y x z
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply] at h1
    rw [ofLie_bracket, ofLie_bracket]
    exact neg_injective h1

/-- On a Lie algebra, a form is supersymmetric exactly when it is symmetric. -/
theorem ofLie_isSupersymmetricForm_iff (B : LinearMap.BilinForm R L) :
    (ofLie R L).IsSupersymmetricForm B ↔ ∀ x y : L, B x y = B y x := by
  constructor
  · intro h x y
    simpa using h 0 0 x y (by simp [ofLie]) (by simp [ofLie])
  · intro h i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rcases ZMod.two_eq_zero_or_one j with rfl | rfl
      · simpa using h x y
      · have hy0 : y = 0 := by simpa [ofLie] using hy
        simp [hy0]
    · have hx0 : x = 0 := by simpa [ofLie] using hx
      simp [hx0]

/-- On a Lie algebra every form is even. -/
theorem ofLie_isEvenForm (B : LinearMap.BilinForm R L) : (ofLie R L).IsEvenForm B := by
  intro x _ y hy
  have hy0 : y = 0 := by simpa [ofLie] using hy
  simp [hy0]

end Lie

/-! ### Invariant forms on Lie algebras -/

section LieExamples

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance] LieRing.ofAssociativeRing

/-- The trace form `(x, y) ↦ Tr (x y)` of the Lie algebra `gl_N` of all square matrices, with the
commutator as bracket, is invariant. -/
theorem ofLie_isInvariantForm_trace_mul (n : Type*) [Fintype n] [DecidableEq n] :
    (ofLie R (Matrix n n R)).IsInvariantForm
      ((LinearMap.mul R (Matrix n n R)).compr₂ (Matrix.traceLinearMap n R R)) := by
  intro x y z
  simp only [ofLie_bracket, LinearMap.compr₂_apply, LinearMap.mul_apply',
    Matrix.traceLinearMap_apply, Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm y (x * z), Matrix.mul_assoc]

/-- The Killing form of a Lie algebra is invariant. -/
theorem ofLie_isInvariantForm_killingForm : (ofLie R L).IsInvariantForm (killingForm R L) :=
  (ofLie_isInvariantForm_iff R L _).mpr (LieModule.traceForm_lieInvariant R L L)

/-- On an abelian Lie algebra every bilinear form is invariant. -/
theorem ofLie_isInvariantForm_of_isLieAbelian [IsLieAbelian L] (B : LinearMap.BilinForm R L) :
    (ofLie R L).IsInvariantForm B := by
  intro x y z
  simp [ofLie_bracket, trivial_lie_zero L L]

/-- For a symmetric invariant form on a Lie algebra the trilinear form `(x, y, z) ↦ B [x, y] z` is
antisymmetric in its first two arguments and invariant under cyclic permutations. -/
theorem ofLie_isInvariantForm_apply_lie_cyclic (B : LinearMap.BilinForm R L)
    (h : (ofLie R L).IsInvariantForm B) (hs : ∀ x y : L, B x y = B y x) (x y z : L) :
    B ⁅x, y⁆ z = -B ⁅y, x⁆ z ∧ B ⁅x, y⁆ z = B ⁅y, z⁆ x := by
  refine ⟨by rw [← lie_skew x y, map_neg, LinearMap.neg_apply], ?_⟩
  have h1 := h x y z
  rw [ofLie_bracket, ofLie_bracket] at h1
  rw [h1, hs]

/-- The lemma on structure constants: in a basis `e` that is orthonormal for an invariant form,
the structure constants `c i j k`, the coordinates of `[e i, e j]`, are antisymmetric under the
permutations of the indices: `c i j k = -c j i k` and `c i j k = c j k i`. -/
theorem ofLie_isInvariantForm_repr_lie {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm R L) (h : (ofLie R L).IsInvariantForm B) (e : Module.Basis ι R L)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (i j k : ι) :
    e.repr ⁅e i, e j⁆ k = -e.repr ⁅e j, e i⁆ k ∧ e.repr ⁅e i, e j⁆ k = e.repr ⁅e j, e k⁆ i := by
  have hl : ∀ (x : L) (k : ι), B x (e k) = e.repr x k := fun x k => by
    nth_rewrite 1 [← e.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : ∀ (x : L) (k : ι), B (e k) x = e.repr x k := fun x k => by
    nth_rewrite 1 [← e.sum_repr x]
    simp only [map_sum, map_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨by rw [← lie_skew (e i) (e j), map_neg, Finsupp.neg_apply], ?_⟩
  have h1 := h (e i) (e j) (e k)
  rw [ofLie_bracket, ofLie_bracket] at h1
  rw [← hl, h1, hr]

open TensorProduct in
/-- The quadratic Casimir tensor of an invariant form is invariant: for bases `e` and `e'` of a
Lie algebra that are dual to each other for an invariant form,
`∑ i, ([x, e i] ⊗ e' i + e i ⊗ [x, e' i]) = 0` for every `x`. -/
theorem ofLie_isInvariantForm_casimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm R L) (h : (ofLie R L).IsInvariantForm B) (e e' : Module.Basis ι R L)
    (he : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0) (x : L) :
    ∑ i, (⁅x, e i⁆ ⊗ₜ[R] e' i + e i ⊗ₜ[R] ⁅x, e' i⁆) = 0 := by
  have hl : ∀ (v : L) (k : ι), B v (e' k) = e.repr v k := fun v k => by
    nth_rewrite 1 [← e.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : ∀ (v : L) (k : ι), B (e k) v = e'.repr v k := fun v k => by
    nth_rewrite 1 [← e'.sum_repr v]
    simp only [map_sum, map_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hanti : ∀ i k, e.repr ⁅x, e i⁆ k = -e'.repr ⁅x, e' k⁆ i := fun i k => by
    have h1 := h (e i) x (e' k)
    rw [ofLie_bracket, ofLie_bracket] at h1
    rw [← hl, ← hr, ← h1, ← lie_skew x (e i), map_neg, LinearMap.neg_apply]
  have h1 : ∑ i, ⁅x, e i⁆ ⊗ₜ[R] e' i = ∑ i, ∑ k, e.repr ⁅x, e i⁆ k • (e k ⊗ₜ[R] e' i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← e.sum_repr ⁅x, e i⁆]
    rw [TensorProduct.sum_tmul]
    simp [TensorProduct.smul_tmul']
  have h2 : ∑ i, e i ⊗ₜ[R] ⁅x, e' i⁆ = ∑ i, ∑ k, e'.repr ⁅x, e' i⁆ k • (e i ⊗ₜ[R] e' k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← e'.sum_repr ⁅x, e' i⁆]
    rw [TensorProduct.tmul_sum]
    simp [TensorProduct.tmul_smul]
  rw [Finset.sum_add_distrib, h1, h2, Finset.sum_comm (f := fun i k => e'.repr ⁅x, e' i⁆ k • _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hanti i k, neg_smul, neg_add_cancel]

/-- The trace form `(x, y) ↦ Tr (x y)` of the Lie algebra `gl_N` is invariant and
non-degenerate. -/
theorem ofLie_isInvariantForm_trace_mul_nondegenerate (n : Type*) [Fintype n] [DecidableEq n] :
    (ofLie R (Matrix n n R)).IsInvariantForm
        ((LinearMap.mul R (Matrix n n R)).compr₂ (Matrix.traceLinearMap n R R)) ∧
      ((LinearMap.mul R (Matrix n n R)).compr₂ (Matrix.traceLinearMap n R R)).Nondegenerate := by
  refine ⟨ofLie_isInvariantForm_trace_mul R n, fun x hx => ?_, fun y hy => ?_⟩
  · ext i j
    have h1 := hx (Matrix.single j i 1)
    simpa [Matrix.trace_mul_single] using h1
  · ext i j
    have h1 := hy (Matrix.single j i 1)
    simpa [Matrix.trace_single_mul] using h1

end LieExamples

/-! ### Even forms are orthogonal sums, supersymmetric forms are symmetric against even elements -/

section Further

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- An even form is the orthogonal sum of its restrictions to the even and to the odd part:
`B (a + b) (c + d) = B a c + B b d` for even `a`, `c` and odd `b`, `d`. -/
theorem IsEvenForm.apply_add_add {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
    (h : g.IsEvenForm B) {a b c d : L} (ha : a ∈ g.part 0) (hb : b ∈ g.part 1) (hc : c ∈ g.part 0)
    (hd : d ∈ g.part 1) : B (a + b) (c + d) = B a c + B b d := by
  simp [(h a ha d hd).1, (h c hc b hb).2]

/-- A non-degenerate even form is non-degenerate on the even part: an even element orthogonal to
all even elements is zero. -/
theorem IsEvenForm.eq_zero_of_forall_even {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
    (h : g.IsEvenForm B) (hB : B.Nondegenerate) {x : L} (hx : x ∈ g.part 0)
    (h0 : ∀ y ∈ g.part 0, B x y = 0) : x = 0 := by
  refine hB.1 x fun y => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_even_add_odd g y
  rw [map_add, h0 a ha, (h x hx b hb).1, add_zero]

/-- Evenness does not see the order of the two arguments: a form is even exactly when the form
with the arguments exchanged is. -/
theorem isEvenForm_flip_iff (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) :
    g.IsEvenForm B.flip ↔ g.IsEvenForm B := by
  constructor <;> intro h x hx y hy <;> exact ⟨(h x hx y hy).2, (h x hx y hy).1⟩

/-- A supersymmetric form is symmetric as soon as one argument is even: `B x y = B y x` for even
`x` and every `y`. -/
theorem IsSupersymmetricForm.apply_comm_of_even {g : LieSuperalgebraB R L}
    {B : LinearMap.BilinForm R L} (h : g.IsSupersymmetricForm B) {x : L} (hx : x ∈ g.part 0)
    (y : L) : B x y = B y x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_even_add_odd g y
  have h0 := h 0 0 x a hx ha
  have h1 := h 0 1 x b hx hb
  simp only [ZMod.val_zero, zero_mul, pow_zero, one_mul] at h0 h1
  rw [map_add, map_add, LinearMap.add_apply, h0, h1]

/-- A form is supersymmetric exactly when it is symmetric against even elements and antisymmetric
on the odd part. -/
theorem isSupersymmetricForm_iff (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) :
    g.IsSupersymmetricForm B ↔ (∀ x ∈ g.part 0, ∀ y : L, B x y = B y x) ∧
      ∀ x ∈ g.part 1, ∀ y ∈ g.part 1, B x y = -B y x := by
  constructor
  · exact fun h => ⟨fun x hx y => IsSupersymmetricForm.apply_comm_of_even h hx y,
      fun x hx y hy => IsSupersymmetricForm.antisymm_of_odd h hx hy⟩
  · rintro ⟨h0, h1⟩ i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simpa using h0 x hx y
    · rcases ZMod.two_eq_zero_or_one j with rfl | rfl
      · simpa using (h0 y hy x).symm
      · simpa [ZMod.val_one] using h1 x hx y hy

end Further

/-- Over the rationals a supersymmetric form vanishes on `(x, x)` for odd `x`. -/
theorem IsSupersymmetricForm.apply_self_of_odd {L : Type*} [AddCommGroup L] [Module ℚ L]
    {g : LieSuperalgebraB ℚ L} {B : LinearMap.BilinForm ℚ L} (h : g.IsSupersymmetricForm B) {x : L}
    (hx : x ∈ g.part 1) : B x x = 0 := by
  have h1 := IsSupersymmetricForm.antisymm_of_odd h hx hx
  linarith

/-! ### Two more forms that fail -/

/-- The form `(x, y) ↦ x₀₀ y₁₁ - x₁₁ y₀₀` on `gl(1|1)`, antisymmetric on the diagonal matrices. -/
def skewForm : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 0 * y 1 1 - x 1 1 * y 0 0) (fun x x' y => by simp; ring)
    (fun c x y => by simp; ring) (fun x y y' => by simp; ring) (fun c x y => by simp; ring)

/-- The form `skewForm` is even but not supersymmetric: it is antisymmetric and non-zero on the
even part, where `skewForm G H = -1` and `skewForm H G = 1`. -/
theorem gl11_not_isSupersymmetricForm_skewForm :
    gl11.IsEvenForm skewForm ∧ ¬gl11.IsSupersymmetricForm skewForm := by
  refine ⟨fun x hx y hy => ?_, fun h => ?_⟩
  · obtain ⟨hy1, hy2⟩ := apply_eq_zero_of_mem_odd hy
    simp [skewForm, hy1, hy2]
  · have h1 := h 0 0 G H G_mem_even H_mem_even
    simp [skewForm, G, H] at h1
    norm_num at h1

/-- The hyperbolic form `((a, b), (c, d)) ↦ a d + b c` on the abelian Lie superalgebra of dimension
`1 + 1`, which pairs the even line with the odd line. -/
def hyperbolicForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.2 + x.2 * y.1) (fun x x' y => by simp; ring)
    (fun c x y => by simp; ring) (fun x y y' => by simp; ring) (fun c x y => by simp; ring)

/-- The hyperbolic form is symmetric and non-degenerate but not even: it is an odd form, with the
value `1` on the even vector `(1, 0)` and the odd vector `(0, 1)`. -/
theorem abelian11_not_isEvenForm_hyperbolicForm :
    hyperbolicForm.Nondegenerate ∧ ¬abelian11.IsEvenForm hyperbolicForm := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun h => ?_⟩
  · have h1 := hx (1, 0)
    have h2 := hx (0, 1)
    simp [hyperbolicForm] at h1 h2
    exact Prod.ext h2 h1
  · have h1 := hy (1, 0)
    have h2 := hy (0, 1)
    simp [hyperbolicForm] at h1 h2
    exact Prod.ext h2 h1
  · have h1 := (h (1, 0) (by simp [abelian11]) (0, 1) (by simp [abelian11])).1
    simp [hyperbolicForm] at h1

end LieSuperalgebraB.FormSanity
