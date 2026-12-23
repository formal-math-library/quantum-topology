import Canon.Other.Proofs.Manifold.Hyperbolic.Space
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The isometries of hyperbolic three-space

Special linear matrices act transitively; every distance-preserving map is a Poincaré extension,
possibly after complex conjugation of the horizontal coordinate.
-/

noncomputable section

open Real Set
open scoped ComplexConjugate MatrixGroups Matrix

namespace Canon.UpperHalfSpace3

variable (p q : UpperHalfSpace3)

/-- The translation matrix `!![1, w; 0, 1]`. -/
def translationMatrix (w : ℂ) : SL(2, ℂ) :=
  ⟨!![1, w; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The dilation matrix `!![a, 0; 0, a⁻¹]`. -/
def dilationMatrix (a : ℂˣ) : SL(2, ℂ) :=
  ⟨!![(a : ℂ), 0; 0, ((a⁻¹ : ℂˣ) : ℂ)], by simp [Matrix.det_fin_two]⟩

/-- The inversion matrix `!![0, -1; 1, 0]`. -/
def inversionMatrix : SL(2, ℂ) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

@[simp]
theorem translationMatrix_smul_base (w : ℂ) : (translationMatrix w • p).base = p.base + w := by
  rw [smul_def]
  simp [poincareExtension, heightFactor, translationMatrix]

@[simp]
theorem translationMatrix_smul_height (w : ℂ) : (translationMatrix w • p).height = p.height := by
  rw [smul_def]
  simp [poincareExtension, heightFactor, translationMatrix]

theorem dilationMatrix_smul_base (a : ℂˣ) :
    (dilationMatrix a • p).base = (a : ℂ) ^ 2 * p.base := by
  have h : (a : ℂ) ≠ 0 := a.ne_zero
  rw [smul_def]
  simp [poincareExtension, heightFactor, dilationMatrix, Complex.normSq_eq_conj_mul_self]
  field_simp

theorem dilationMatrix_smul_height (a : ℂˣ) :
    (dilationMatrix a • p).height = Complex.normSq a * p.height := by
  rw [smul_def]
  simp [poincareExtension, heightFactor, dilationMatrix]
  field_simp

theorem inversionMatrix_smul_height : (inversionMatrix • p).height =
    p.height / (Complex.normSq p.base + p.height ^ 2) := by
  rw [smul_def]
  simp [poincareExtension, heightFactor, inversionMatrix]

theorem inversionMatrix_smul_base : (inversionMatrix • p).base =
    -conj p.base / ((Complex.normSq p.base + p.height ^ 2 : ℝ) : ℂ) := by
  rw [smul_def]
  simp [poincareExtension, heightFactor, inversionMatrix]

/-- The vertical point `(0, h)`. -/
def axisPoint (h : ℝ) (hh : 0 < h) : UpperHalfSpace3 := ⟨0, h, hh⟩

theorem default_eq : (default : UpperHalfSpace3) = axisPoint 1 one_pos := rfl

theorem inversionMatrix_smul_default :
    inversionMatrix • (default : UpperHalfSpace3) = default := by
  ext1 <;> simp [inversionMatrix_smul_base, inversionMatrix_smul_height, default]

/-- Special linear matrices act transitively. -/
theorem exists_smul_eq_default : ∃ g : SL(2, ℂ), g • p = default := by
  have ht := p.height_pos
  have hs : (√p.height : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  refine ⟨dilationMatrix (Units.mk0 _ hs)⁻¹ * translationMatrix (-p.base), ?_⟩
  ext1
  · simp [mul_smul, dilationMatrix_smul_base, default]
  · simp [mul_smul, dilationMatrix_smul_height, default, Complex.normSq_ofReal,
      Real.mul_self_sqrt ht.le, ht.ne']

theorem toHermitian_default : (default : UpperHalfSpace3).toHermitian = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toHermitian, default]

/-- A unitary matrix of determinant one fixes the point `(0, 1)`. -/
theorem smul_default_of_mul_conjTranspose {g : SL(2, ℂ)}
    (h : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1) :
    g • (default : UpperHalfSpace3) = default :=
  toHermitian_injective <| by rw [toHermitian_smul, toHermitian_default, Matrix.mul_one, h]

/-- A matrix fixes `(0, 1)` exactly when it is unitary. -/
theorem smul_default_iff (g : SL(2, ℂ)) : g • (default : UpperHalfSpace3) = default ↔
    (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
  ⟨fun h => by
    have h' := toHermitian_smul default g
    rwa [h, toHermitian_default, Matrix.mul_one, eq_comm] at h', smul_default_of_mul_conjTranspose⟩

/-- Rotations about `(0, 1)` bring every point to the vertical axis. -/
theorem exists_smul_default_and_base_eq_zero :
    ∃ g : SL(2, ℂ), g • (default : UpperHalfSpace3) = default ∧ (g • p).base = 0 := by
  by_cases hz : p.base = 0
  · exact ⟨1, by simp, by simpa using hz⟩
  set A : ℝ := Complex.normSq p.base + p.height ^ 2 - 1 with hA
  set R : ℝ := √(A ^ 2 + 4 * Complex.normSq p.base) with hR
  have hn : 0 < Complex.normSq p.base := Complex.normSq_pos.2 hz
  have hR2 : R ^ 2 = A ^ 2 + 4 * Complex.normSq p.base := Real.sq_sqrt (by positivity)
  set w : ℂ := (((R - A) / 2 : ℝ) : ℂ) with hw
  have hw2 : (w ^ 2 + (A : ℂ) * w - p.base * conj p.base) = 0 := by
    rw [hw, Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
    linarith
  set m : ℝ := √(Complex.normSq p.base + Complex.normSq w) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by have := Complex.normSq_nonneg w; linarith)
  have hm2 : (m : ℂ) * m = p.base * conj p.base + w * conj w := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (add_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)), Complex.ofReal_add,
      Complex.mul_conj, Complex.mul_conj]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  let g : SL(2, ℂ) := ⟨!![conj p.base / m, conj w / m; -w / m, p.base / m], by
    rw [Matrix.det_fin_two_of]
    field_simp
    linear_combination -hm2⟩
  refine ⟨g, smul_default_of_mul_conjTranspose ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> field_simp <;>
      (try ring_nf) <;> linear_combination -hm2
  · have hwc : conj w = w := Complex.conj_ofReal _
    have hN : (((p.heightFactor g : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (p.heightFactor_pos g).ne'
    simp only [smul_def, poincareExtension, div_eq_zero_iff, hN, or_false]
    simp [g]
    field_simp
    have hA' : (A : ℂ) = p.base * conj p.base + (p.height : ℂ) ^ 2 - 1 := by
      rw [hA, Complex.mul_conj]; push_cast; ring
    rw [hA'] at hw2
    rw [hwc]
    linear_combination (-conj p.base) * hw2

theorem sq_dist_mul_eq_of_dist_eq {p' q' : UpperHalfSpace3} (h : dist p q = dist p' q') :
    dist p.toEuclidean q.toEuclidean ^ 2 * (p'.height * q'.height) =
      dist p'.toEuclidean q'.toEuclidean ^ 2 * (p.height * q.height) := by
  rw [sq_dist_toEuclidean_eq p q, sq_dist_toEuclidean_eq p' q', h]
  ring

/-- A point is determined by its distances to `(0, 1)`, `(0, 2)`, `(1, 1)` and `(i, 1)`. -/
theorem eq_of_dist_eq {p q : UpperHalfSpace3} (h₁ : dist p default = dist q default)
    (h₂ : dist p (axisPoint 2 two_pos) = dist q (axisPoint 2 two_pos))
    (h₃ : dist p ⟨1, 1, one_pos⟩ = dist q ⟨1, 1, one_pos⟩)
    (h₄ : dist p ⟨Complex.I, 1, one_pos⟩ = dist q ⟨Complex.I, 1, one_pos⟩) : p = q := by
  have e₁ := sq_dist_mul_eq_of_dist_eq _ _ h₁
  have e₂ := sq_dist_mul_eq_of_dist_eq _ _ h₂
  have e₃ := sq_dist_mul_eq_of_dist_eq _ _ h₃
  have e₄ := sq_dist_mul_eq_of_dist_eq _ _ h₄
  simp [sq_dist_toEuclidean, default, axisPoint] at e₁ e₂ e₃ e₄
  have ht : p.height = q.height := by linarith
  rw [ht] at e₁ e₃ e₄
  have hq := q.height_pos.ne'
  have hre : p.base.re = q.base.re := mul_right_cancel₀ hq (by linarith)
  have him : p.base.im = q.base.im := mul_right_cancel₀ hq (by linarith)
  ext1
  · exact Complex.ext hre him
  · exact ht

/-- Complex conjugation of the horizontal coordinate, an orientation-reversing isometry. -/
def conjugation : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 where
  toFun p := ⟨conj p.base, p.height, p.height_pos⟩
  invFun p := ⟨conj p.base, p.height, p.height_pos⟩
  left_inv p := by simp
  right_inv p := by simp
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    refine cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [cosh_dist, cosh_dist, sq_dist_toEuclidean, sq_dist_toEuclidean]
    simp
    ring

/-- The isometry given by a special linear matrix. -/
def toIsometryEquiv : SL(2, ℂ) →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) where
  toFun g := IsometryEquiv.constSMul g
  map_one' := by ext1 p; exact one_smul SL(2, ℂ) p
  map_mul' g h := by ext1 p; exact mul_smul g h p

theorem toIsometryEquiv_apply (g : SL(2, ℂ)) : toIsometryEquiv g p = g • p := rfl

/-- Every distance-preserving map is a Poincaré extension, up to a conjugation. -/
theorem exists_eq_smul_or_eq_smul_conjugation {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : Isometry f) :
    ∃ g : SL(2, ℂ), (∀ p, f p = g • p) ∨ ∀ p, f p = g • conjugation p := by
  have hd : ∀ (h : SL(2, ℂ)) x y, dist (h • f x) (h • f y) = dist x y := fun h x y => by
    rw [dist_smul, hf.dist_eq]
  obtain ⟨g₁, hg₁⟩ := exists_smul_eq_default (f default)
  obtain ⟨g₂, hg₂, hA⟩ := exists_smul_default_and_base_eq_zero (g₁ • f (axisPoint 2 two_pos))
  -- a matrix fixing `(0, 1)` that moves the image of `(0, 2)` to `(0, 2)`
  obtain ⟨g₃, hg₃, hg₃'⟩ : ∃ g : SL(2, ℂ), g • f default = default ∧
      g • f (axisPoint 2 two_pos) = axisPoint 2 two_pos := by
    set y := g₂ • g₁ • f (axisPoint 2 two_pos) with hy
    have h := sq_dist_mul_eq_of_dist_eq _ _ (hd (g₂ * g₁) (axisPoint 2 two_pos) default)
    simp only [mul_smul, hg₁, hg₂, ← hy] at h
    simp [sq_dist_toEuclidean, default, axisPoint, hA] at h
    have h' : (y.height - 2) * (y.height * 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · refine ⟨g₂ * g₁, by simp [mul_smul, hg₁, hg₂], ?_⟩
      rw [mul_smul, ← hy]
      exact UpperHalfSpace3.ext hA (sub_eq_zero.1 h')
    · have hy' : y.height = 1 / 2 := by linarith
      refine ⟨inversionMatrix * g₂ * g₁, by
        simp [mul_smul, hg₁, hg₂, inversionMatrix_smul_default], ?_⟩
      rw [mul_smul, mul_smul, ← hy]
      ext1
      · simp [inversionMatrix_smul_base, hA, axisPoint]
      · simp [inversionMatrix_smul_height, hA, hy', axisPoint]; norm_num
  set y := g₃ • f ⟨1, 1, one_pos⟩ with hy
  have e₁ := sq_dist_mul_eq_of_dist_eq _ _ (hd g₃ ⟨1, 1, one_pos⟩ default)
  have e₂ := sq_dist_mul_eq_of_dist_eq _ _ (hd g₃ ⟨1, 1, one_pos⟩ (axisPoint 2 two_pos))
  rw [hg₃, ← hy] at e₁
  rw [hg₃', ← hy] at e₂
  simp [sq_dist_toEuclidean, default, axisPoint] at e₁ e₂
  have ht : y.height = 1 := by linarith
  rw [ht] at e₁
  have hn : Complex.normSq y.base = 1 := by rw [Complex.normSq_apply]; linarith
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) (conj y.base) two_pos
  have han : Complex.normSq a = 1 := by
    have h := congrArg Complex.normSq ha
    rw [map_pow, Complex.normSq_conj, hn] at h
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg a) two_ne_zero).1 h
  set b : ℂˣ := Units.mk0 a (Complex.normSq_pos.1 (han ▸ one_pos)) with hb
  have hfix : ∀ (h : ℝ) (hh : 0 < h), dilationMatrix b • axisPoint h hh = axisPoint h hh :=
    fun h hh => by
      ext1 <;> simp [dilationMatrix_smul_base, dilationMatrix_smul_height, axisPoint, hb, han]
  -- `k` fixes `(0, 1)`, `(0, 2)` and `(1, 1)` after `f`
  set k : SL(2, ℂ) := dilationMatrix b * g₃ with hk
  have k₁ : k • f default = default := by rw [hk, mul_smul, hg₃, default_eq, hfix]
  have k₂ : k • f (axisPoint 2 two_pos) = axisPoint 2 two_pos := by rw [hk, mul_smul, hg₃', hfix]
  have k₃ : k • f ⟨1, 1, one_pos⟩ = ⟨1, 1, one_pos⟩ := by
    rw [hk, mul_smul, ← hy]
    ext1
    · simp [dilationMatrix_smul_base, hb, ha, Complex.normSq_eq_conj_mul_self ▸
        (congrArg ((↑) : ℝ → ℂ) hn)]
    · simp [dilationMatrix_smul_height, hb, han, ht]
  have f₁ : ∀ p, dist (k • f p) default = dist p default := fun p => by
    nth_rw 1 [← k₁]; exact hd k p default
  have f₂ : ∀ p, dist (k • f p) (axisPoint 2 two_pos) = dist p (axisPoint 2 two_pos) :=
    fun p => by nth_rw 1 [← k₂]; exact hd k p _
  have f₃ : ∀ p, dist (k • f p) ⟨1, 1, one_pos⟩ = dist p ⟨1, 1, one_pos⟩ :=
    fun p => by nth_rw 1 [← k₃]; exact hd k p _
  set c := k • f ⟨Complex.I, 1, one_pos⟩ with hc
  have c₁ := sq_dist_mul_eq_of_dist_eq _ _ (f₁ ⟨Complex.I, 1, one_pos⟩)
  have c₂ := sq_dist_mul_eq_of_dist_eq _ _ (f₂ ⟨Complex.I, 1, one_pos⟩)
  have c₃ := sq_dist_mul_eq_of_dist_eq _ _ (f₃ ⟨Complex.I, 1, one_pos⟩)
  rw [← hc] at c₁ c₂ c₃
  simp [sq_dist_toEuclidean, default, axisPoint] at c₁ c₂ c₃
  have ct : c.height = 1 := by linarith
  rw [ct] at c₁ c₃
  have cre : c.base.re = 0 := by linarith
  have cim : (c.base.im - 1) * (c.base.im + 1) = 0 := by
    rw [cre] at c₁
    linarith
  refine ⟨k⁻¹, ?_⟩
  rcases mul_eq_zero.1 cim with him | him
  · left
    intro p
    have hC : k • f ⟨Complex.I, 1, one_pos⟩ = ⟨Complex.I, 1, one_pos⟩ := by
      ext1
      · exact Complex.ext (by simp [← hc, cre]) (by simp [← hc]; linarith)
      · exact ct
    rw [eq_inv_smul_iff]
    exact eq_of_dist_eq (f₁ p) (f₂ p) (f₃ p) (by nth_rw 1 [← hC]; exact hd k p _)
  · right
    intro p
    have fix₁ : conjugation (default : UpperHalfSpace3) = default := by
      ext1 <;> simp [conjugation, default]
    have fix₂ : conjugation (axisPoint 2 two_pos) = axisPoint 2 two_pos := by
      ext1 <;> simp [conjugation, axisPoint]
    have fix₃ : conjugation ⟨1, 1, one_pos⟩ = (⟨1, 1, one_pos⟩ : UpperHalfSpace3) := by
      ext1 <;> simp [conjugation]
    have hC : k • f ⟨Complex.I, 1, one_pos⟩ = conjugation ⟨Complex.I, 1, one_pos⟩ := by
      ext1
      · exact Complex.ext (by simp [← hc, cre, conjugation]) (by simp [← hc, conjugation]; linarith)
      · exact ct
    have hcc : ∀ x : UpperHalfSpace3, conjugation (conjugation x) = x := fun x => by
      ext1 <;> simp [conjugation]
    have key : conjugation (k • f p) = p := by
      refine eq_of_dist_eq ?_ ?_ ?_ ?_
      · nth_rw 1 [← fix₁]; rw [conjugation.isometry.dist_eq, f₁]
      · nth_rw 1 [← fix₂]; rw [conjugation.isometry.dist_eq, f₂]
      · nth_rw 1 [← fix₃]; rw [conjugation.isometry.dist_eq, f₃]
      · nth_rw 1 [← hcc ⟨Complex.I, 1, one_pos⟩]
        rw [conjugation.isometry.dist_eq, ← hC, hd]
    rw [eq_inv_smul_iff]
    nth_rw 2 [← key]
    exact (hcc _).symm

end Canon.UpperHalfSpace3
