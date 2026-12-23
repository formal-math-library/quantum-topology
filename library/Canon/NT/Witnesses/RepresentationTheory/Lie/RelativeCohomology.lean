import Canon.RepresentationTheory.Lie.RelativeCohomology
import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NT.Witnesses.RepresentationTheory.Lie.RelativeCohomology

open LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.Orthogonal Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n R : Type*) [DecidableEq n] [Fintype n] [CommRing R]

/-- The negative transpose `X ↦ -Xᵀ` as a Lie algebra automorphism of `𝔤𝔩_n(R)`. -/
def negTranspose : Matrix n n R ≃ₗ⁅R⁆ Matrix n n R where
  toFun A := -Aᵀ
  invFun A := -Aᵀ
  map_add' A B := by simp [add_comm]
  map_smul' c A := by simp
  map_lie' {A B} := by
    simp only [Ring.lie_def, transpose_sub, transpose_mul, neg_sub, neg_mul_neg]
  left_inv A := by simp
  right_inv A := by simp

theorem negTranspose_apply (A : Matrix n n R) : negTranspose n R A = -Aᵀ := rfl

/-- `θ(X) = -Xᵀ` is an involution of `𝔤𝔩_n(R)`. -/
theorem negTranspose_involutive (A : Matrix n n R) :
    negTranspose n R (negTranspose n R A) = A := by
  simp [negTranspose_apply]

/-- The fixed points of `θ(X) = -Xᵀ` on `𝔤𝔩_n(R)` are exactly `𝔰𝔬_n(R)`. -/
theorem mem_so_iff_negTranspose (A : Matrix n n R) :
    A ∈ so n R ↔ negTranspose n R A = A := by
  rw [mem_so, negTranspose_apply, neg_eq_iff_eq_neg]

theorem mem_sl_iff (A : Matrix n n R) : A ∈ sl n R ↔ trace A = 0 := LinearMap.mem_ker

/-- `θ(X) = -Xᵀ` restricted to `𝔰𝔩_n(R)`, which it preserves since `tr (-Xᵀ) = -tr X`. -/
def slNegTranspose : sl n R ≃ₗ⁅R⁆ sl n R :=
  have hmem : ∀ A : sl n R, -(A : Matrix n n R)ᵀ ∈ sl n R := fun A => by
    have := (mem_sl_iff n R (A : Matrix n n R)).1 A.2
    exact (mem_sl_iff n R _).2 (by simp [trace_neg, this])
  { toFun A := ⟨-(A : Matrix n n R)ᵀ, hmem A⟩
    invFun A := ⟨-(A : Matrix n n R)ᵀ, hmem A⟩
    map_add' A B := Subtype.ext ((negTranspose n R).map_add A B)
    map_smul' c A := Subtype.ext ((negTranspose n R).map_smul c A)
    map_lie' {A B} := Subtype.ext ((negTranspose n R).map_lie A B)
    left_inv A := Subtype.ext (show -(-(A : Matrix n n R)ᵀ)ᵀ = A by simp)
    right_inv A := Subtype.ext (show -(-(A : Matrix n n R)ᵀ)ᵀ = A by simp) }

theorem slNegTranspose_coe (A : sl n R) :
    ((slNegTranspose n R A : sl n R) : Matrix n n R) = -(A : Matrix n n R)ᵀ := rfl

/-- The orthogonal Lie algebra `𝔰𝔬_n(R) = 𝔰𝔬_n(R) ∩ 𝔰𝔩_n(R)` as a Lie subalgebra of `𝔰𝔩_n(R)`. -/
def slSo : LieSubalgebra R (sl n R) := (so n R).comap (sl n R).incl

/-- `θ(X) = -Xᵀ` is an involution of `𝔰𝔩_n(R)`. -/
theorem slNegTranspose_involutive (A : sl n R) :
    slNegTranspose n R (slNegTranspose n R A) = A :=
  Subtype.ext (by simp [slNegTranspose_coe])

/-- The fixed points of `θ(X) = -Xᵀ` on `𝔰𝔩_n(R)` are exactly `𝔰𝔬_n(R)`. -/
theorem mem_slSo_iff (A : sl n R) : A ∈ slSo n R ↔ slNegTranspose n R A = A := by
  rw [slSo, LieSubalgebra.mem_comap, LieSubalgebra.coe_incl, mem_so, Subtype.ext_iff]
  rw [slNegTranspose_coe]
  rw [neg_eq_iff_eq_neg]

/-- The elements with real coordinates, as a real subspace of a three-dimensional complex Lie
algebra. -/
noncomputable def realForm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ[ℂ] (Fin 3 → ℂ)) : Submodule ℝ L where
  carrier := {x | ∀ i, (e x i).im = 0}
  add_mem' := by
    intro x y hx hy i
    have h1 : (e x i).im = 0 := hx i
    have h2 : (e y i).im = 0 := hy i
    show (e (x + y) i).im = 0
    rw [map_add, Pi.add_apply, Complex.add_im, h1, h2, add_zero]
  zero_mem' := by
    intro i
    show (e 0 i).im = 0
    simp
  smul_mem' := by
    intro r x hx i
    have h1 : (e x i).im = 0 := hx i
    have h2 : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
    show (e (r • x) i).im = 0
    rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, h1, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero]

theorem mem_realForm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ[ℂ] (Fin 3 → ℂ)) (x : L) :
    x ∈ realForm e ↔ (e x 0).im = 0 ∧ (e x 1).im = 0 ∧ (e x 2).im = 0 := by
  change (∀ i, (e x i).im = 0) ↔ _
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    exacts [h0, h1, h2]

/-- The trace of an endomorphism in coordinates. -/
theorem trace_coord {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ[ℂ] (Fin 3 → ℂ)) (T : L →ₗ[ℂ] L) :
    LinearMap.trace ℂ L T = ∑ i : Fin 3, e (T (e.symm (Pi.single i 1))) i := by
  have hb : ∀ i, Module.Basis.ofEquivFun e i = e.symm (Pi.single i 1) :=
    fun i => congrFun (Module.Basis.coe_ofEquivFun e) i
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun e), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, Module.Basis.ofEquivFun_repr_apply]

/-- The Killing form of a Lie algebra with the bracket of `𝔰𝔩₂` in coordinates. -/
theorem killingForm_coord {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ[ℂ] (Fin 3 → ℂ))
    (h : ∀ x y : L, e ⁅x, y⁆ 0 = e x 1 * e y 2 - e y 1 * e x 2 ∧
      e ⁅x, y⁆ 1 = 2 * (e x 0 * e y 1 - e x 1 * e y 0) ∧
      e ⁅x, y⁆ 2 = 2 * (e x 2 * e y 0 - e x 0 * e y 2)) (x y : L) :
    killingForm ℂ L x y =
      8 * (e x 0 * e y 0) + 4 * (e x 1 * e y 2 + e x 2 * e y 1) := by
  have h0 := fun a b : L => (h a b).1
  have h1 := fun a b : L => (h a b).2.1
  have h2 := fun a b : L => (h a b).2.2
  have hk : killingForm ℂ L x y =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ∘ₗ LieAlgebra.ad ℂ L y) := by
    first
      | exact killingForm_apply_apply ℂ L x y
      | exact LieModule.traceForm_apply_apply ℂ L L x y
      | rfl
  have htr : killingForm ℂ L x y =
      ∑ i : Fin 3, e ⁅x, ⁅y, e.symm (Pi.single i 1)⁆⁆ i := hk.trans (trace_coord e _)
  rw [htr, Fin.sum_univ_three]
  first
    | (simp only [h0, h1, h2, LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
       ring)
    | (simp [h0, h1, h2, Pi.single_apply]
       ring)

/-- A criterion for Cartan involutions of a Lie algebra with the bracket of `𝔰𝔩₂` in
coordinates, relative to the real form of real coordinates. -/
theorem isCartanInvolution_of_coord {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ[ℂ] (Fin 3 → ℂ))
    (h : ∀ x y : L, e ⁅x, y⁆ 0 = e x 1 * e y 2 - e y 1 * e x 2 ∧
      e ⁅x, y⁆ 1 = 2 * (e x 0 * e y 1 - e x 1 * e y 0) ∧
      e ⁅x, y⁆ 2 = 2 * (e x 2 * e y 0 - e x 0 * e y 2))
    {𝔨 : LieSubalgebra ℂ L} {θ : L ≃ₗ⁅ℂ⁆ L}
    (hinv : ∀ x, θ (θ x) = x) (hmem : ∀ x, x ∈ 𝔨 ↔ θ x = x)
    (hθ : ∀ x, e (θ x) 0 = -e x 0 ∧ e (θ x) 1 = -e x 2 ∧ e (θ x) 2 = -e x 1) :
    IsCartanInvolution (realForm e) 𝔨 θ where
  lie_mem x hx y hy := by
    obtain ⟨a0, a1, a2⟩ := (mem_realForm e x).1 hx
    obtain ⟨b0, b1, b2⟩ := (mem_realForm e y).1 hy
    obtain ⟨l0, l1, l2⟩ := h x y
    refine (mem_realForm e _).2 ⟨?_, ?_, ?_⟩
    · rw [l0]
      simp [a0, a1, a2, b0, b1, b2]
    · rw [l1]
      simp [a0, a1, a2, b0, b1, b2]
    · rw [l2]
      simp [a0, a1, a2, b0, b1, b2]
  span_eq_top := by
    refine eq_top_iff.2 fun x _ => ?_
    have hu : ∀ r : Fin 3 → ℝ, e.symm (fun i => (r i : ℂ)) ∈
        Submodule.span ℂ (realForm e : Set L) := fun r => Submodule.subset_span (by
      change ∀ i, (e (e.symm (fun i => (r i : ℂ))) i).im = 0
      intro i
      rw [e.apply_symm_apply]
      exact Complex.ofReal_im _)
    have hx : x = e.symm (fun i => ((e x i).re : ℂ)) +
        Complex.I • e.symm (fun i => ((e x i).im : ℂ)) := by
      apply e.injective
      rw [map_add, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      funext i
      change e x i = ((e x i).re : ℂ) + Complex.I * ((e x i).im : ℂ)
      rw [mul_comm]
      exact (Complex.re_add_im _).symm
    rw [hx]
    exact Submodule.add_mem _ (hu fun i => (e x i).re)
      (Submodule.smul_mem _ _ (hu fun i => (e x i).im))
  involutive := hinv
  mem_iff := hmem
  map_mem x hx := by
    obtain ⟨a0, a1, a2⟩ := (mem_realForm e x).1 hx
    obtain ⟨t0, t1, t2⟩ := hθ x
    refine (mem_realForm e _).2 ⟨?_, ?_, ?_⟩
    · rw [t0, Complex.neg_im, a0, neg_zero]
    · rw [t1, Complex.neg_im, a2, neg_zero]
    · rw [t2, Complex.neg_im, a1, neg_zero]
  re_killingForm_neg x hx hne := by
    obtain ⟨a0, a1, a2⟩ := (mem_realForm e x).1 hx
    obtain ⟨t0, t1, t2⟩ := hθ x
    have real : ∀ z : ℂ, z.im = 0 → ∃ p : ℝ, z = (p : ℂ) := fun z hz =>
      ⟨z.re, Complex.ext (Complex.ofReal_re _).symm (hz.trans (Complex.ofReal_im _).symm)⟩
    obtain ⟨p, hp⟩ := real _ a0
    obtain ⟨q, hq⟩ := real _ a1
    obtain ⟨r, hr⟩ := real _ a2
    have hc : 8 * ((p : ℂ) * -(p : ℂ)) + 4 * ((q : ℂ) * -(q : ℂ) + (r : ℂ) * -(r : ℂ)) =
        ((-(8 * p ^ 2 + 4 * q ^ 2 + 4 * r ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [killingForm_coord e h, t0, t1, t2, hp, hq, hr, hc, Complex.ofReal_re]
    by_contra hle
    have hle' := not_lt.1 hle
    have sp := sq_nonneg p
    have sq := sq_nonneg q
    have sr := sq_nonneg r
    have p2 : p ^ 2 = 0 := by linarith
    have q2 : q ^ 2 = 0 := by linarith
    have r2 : r ^ 2 = 0 := by linarith
    have p0 : p = 0 := (pow_eq_zero_iff two_ne_zero).1 p2
    have q0 : q = 0 := (pow_eq_zero_iff two_ne_zero).1 q2
    have r0 : r = 0 := (pow_eq_zero_iff two_ne_zero).1 r2
    have w0 : e x 0 = 0 := by rw [hp, p0, Complex.ofReal_zero]
    have w1 : e x 1 = 0 := by rw [hq, q0, Complex.ofReal_zero]
    have w2 : e x 2 = 0 := by rw [hr, r0, Complex.ofReal_zero]
    apply hne
    apply e.injective
    rw [map_zero]
    funext i
    fin_cases i
    exacts [w0, w1, w2]

theorem sl2_apply_one_one (x : sl (Fin 2) ℂ) : x.1 1 1 = -x.1 0 0 := by
  have h := (mem_sl_iff (Fin 2) ℂ x.1).1 x.2
  rw [trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The coordinates `(a, b, c)` of the matrix `!![a, b; c, -a]` in `𝔰𝔩₂(ℂ)`. -/
noncomputable def sl2Coord : sl (Fin 2) ℂ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun A := ![A.1 0 0, A.1 0 1, A.1 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0],
    (mem_sl_iff (Fin 2) ℂ _).2 (by simp [trace_fin_two])⟩
  map_add' A B := by
    funext i
    fin_cases i <;> first | rfl | simp
  map_smul' c A := by
    funext i
    fin_cases i <;> first | rfl | simp
  left_inv A := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j
    exacts [rfl, rfl, rfl, (sl2_apply_one_one A).symm]
  right_inv v := by
    funext i
    fin_cases i <;> rfl

theorem sl2Coord_zero (x : sl (Fin 2) ℂ) : sl2Coord x 0 = x.1 0 0 := rfl

theorem sl2Coord_one (x : sl (Fin 2) ℂ) : sl2Coord x 1 = x.1 0 1 := rfl

theorem sl2Coord_two (x : sl (Fin 2) ℂ) : sl2Coord x 2 = x.1 1 0 := rfl

/-- The bracket of `𝔰𝔩₂(ℂ)` in coordinates. -/
theorem sl2Coord_lie (x y : sl (Fin 2) ℂ) :
    sl2Coord ⁅x, y⁆ 0 = sl2Coord x 1 * sl2Coord y 2 - sl2Coord y 1 * sl2Coord x 2 ∧
    sl2Coord ⁅x, y⁆ 1 = 2 * (sl2Coord x 0 * sl2Coord y 1 - sl2Coord x 1 * sl2Coord y 0) ∧
    sl2Coord ⁅x, y⁆ 2 = 2 * (sl2Coord x 2 * sl2Coord y 0 - sl2Coord x 0 * sl2Coord y 2) := by
  have hx := sl2_apply_one_one x
  have hy := sl2_apply_one_one y
  have hb : (⁅x, y⁆ : sl (Fin 2) ℂ).1 = x.1 * y.1 - y.1 * x.1 := rfl
  have h : ∀ i j, (⁅x, y⁆ : sl (Fin 2) ℂ).1 i j =
      x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j - (y.1 i 0 * x.1 0 j + y.1 i 1 * x.1 1 j) := by
    intro i j
    simp only [hb, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [sl2Coord_zero, sl2Coord_one, sl2Coord_two, sl2Coord_one, sl2Coord_two, h]
    ring
  · rw [sl2Coord_one, sl2Coord_zero, sl2Coord_one, sl2Coord_one, sl2Coord_zero, h, hx, hy]
    ring
  · rw [sl2Coord_two, sl2Coord_two, sl2Coord_zero, sl2Coord_zero, sl2Coord_two, h, hx, hy]
    ring

/--
The Cartan involution `θ(X) = -Xᵀ` of `𝔰𝔩₂(ℂ)`, the complexified Lie algebra of
`SL₂(ℝ)`, whose fixed points are `𝔨 = 𝔰𝔬₂(ℂ)`, the complexified Lie algebra of `K_∞ = SO(2)`
(getz-hahn, §15.9). The real form is `𝔰𝔩₂(ℝ)`, the matrices with real entries. -/
theorem isCartanInvolution_sl2C :
    IsCartanInvolution (L := sl (Fin 2) ℂ) (realForm (L := sl (Fin 2) ℂ) sl2Coord)
      (slSo (Fin 2) ℂ) (slNegTranspose (Fin 2) ℂ) :=
  isCartanInvolution_of_coord (L := sl (Fin 2) ℂ) sl2Coord sl2Coord_lie
    (slNegTranspose_involutive (Fin 2) ℂ) (mem_slSo_iff (Fin 2) ℂ)
    (fun _ => ⟨rfl, rfl, rfl⟩)

/-- The model is non-degenerate: `θ` is not the identity on `𝔰𝔩₂(ℂ)`. -/
theorem slNegTranspose_sl2C_ne_refl : slNegTranspose (Fin 2) ℂ ≠ LieEquiv.refl := by
  intro h
  have hmem : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ sl (Fin 2) ℂ := by
    rw [mem_sl_iff]
    simp [trace_fin_two]
  have := congrArg (fun f : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ =>
    ((f ⟨_, hmem⟩ : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [slNegTranspose_coe] at this
  norm_num at this

end NT.Witnesses.RepresentationTheory.Lie.RelativeCohomology
