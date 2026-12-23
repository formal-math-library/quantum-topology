import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignedCone
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Point
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Signed volumes of straight simplices

The coordinates of Hermitian forms make hyperbolic space the rays inside the cone of positive
semidefinite forms. Four forms of that cone span a straight simplex, whose signed volume is
invariant under the isometries and satisfies the relation among the faces of five forms.

## Main results

* `Canon.UpperHalfSpace3.measure_isOffSpan_eq_zero`
* `Canon.UpperHalfSpace3.integrable_coneSign`
* `Canon.UpperHalfSpace3.straightVolume_congr`, `Canon.UpperHalfSpace3.sum_straightVolume_succAbove`
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

/-- The coordinates `a, c, Re b, Im b` of the form `!![a, b; conj b, c]`. -/
def formCoords (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0).re, (M 1 1).re, (M 0 1).re, (M 0 1).im]

/-- The Hermitian form with given coordinates. -/
def coordForm (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x 0 : ℂ), ⟨x 2, x 3⟩; ⟨x 2, -x 3⟩, (x 1 : ℂ)]

/-- The coordinates invert the form. -/
theorem formCoords_coordForm (x : Fin 4 → ℝ) : formCoords (coordForm x) = x := by
  funext k
  fin_cases k <;> simp [formCoords, coordForm]

/-- The forms with given coordinates are Hermitian. -/
theorem isHermitian_coordForm (x : Fin 4 → ℝ) : (coordForm x).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [coordForm, Complex.ext_iff]

/-- A Hermitian form is that of its coordinates. -/
theorem coordForm_formCoords {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    coordForm (formCoords M) = M := by
  have h0 := Complex.conj_eq_iff_im.1 (hM.apply 0 0)
  have h1 := Complex.conj_eq_iff_im.1 (hM.apply 1 1)
  have h2 := hM.apply 1 0
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [coordForm, formCoords, Complex.ext_iff, h0, h1, ← h2]

/-- The coordinates of congruence by a matrix. -/
def congrLinear (g : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun x := formCoords (g * coordForm x * gᴴ)
  map_add' x y := by
    have h : coordForm (x + y) = coordForm x + coordForm y := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [coordForm, Complex.ext_iff]
      ring
    rw [h, Matrix.mul_add, Matrix.add_mul]
    funext k
    fin_cases k <;> simp [formCoords]
  map_smul' c x := by
    have h : coordForm (c • x) = c • coordForm x := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [coordForm, Complex.ext_iff]
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
    funext k
    fin_cases k <;> simp [formCoords]

/-- The matrix of the coordinates of congruence. -/
def congrMatrix (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (congrLinear g)

/-- The matrix of congruence acts on the coordinates. -/
theorem congrMatrix_mulVec (g : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    congrMatrix g *ᵥ x = formCoords (g * coordForm x * gᴴ) := by
  rw [congrMatrix, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- Congruence is multiplicative. -/
theorem congrMatrix_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    congrMatrix (g * h) = congrMatrix g * congrMatrix h := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [← Matrix.mulVec_mulVec, congrMatrix_mulVec, congrMatrix_mulVec, congrMatrix_mulVec,
    coordForm_formCoords (Matrix.isHermitian_mul_mul_conjTranspose _ (isHermitian_coordForm _)),
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Congruence by `1` and by `-1` is trivial. -/
theorem congrMatrix_neg (g : Matrix (Fin 2) (Fin 2) ℂ) : congrMatrix (-g) = congrMatrix g := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [congrMatrix_mulVec, congrMatrix_mulVec]
  simp

theorem congrMatrix_one : congrMatrix 1 = 1 := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [congrMatrix_mulVec]
  simp [formCoords_coordForm]
  ext j
  simp [Matrix.one_apply, Pi.single_apply]

/-- Congruence by a matrix of determinant one keeps the orientation. -/
theorem det_congrMatrix_pos (g : SL(2, ℂ)) : 0 < (congrMatrix g).det := by
  have hne : (congrMatrix g).det ≠ 0 := fun h => by
    have := congrArg Matrix.det (congrMatrix_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
      ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      congrMatrix_one, Matrix.det_one, Matrix.det_mul, h, zero_mul] at this
    exact one_ne_zero this
  obtain ⟨h, hh⟩ : ∃ h : Matrix (Fin 2) (Fin 2) ℂ,
      congrMatrix (h * h) = congrMatrix g := by
    obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin 2) (Fin 2) ℂ, G = g := ⟨_, rfl⟩
    rw [← hG]
    have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
      rw [← Matrix.det_fin_two, hG]; exact g.det_coe
    have key : ∀ G : Matrix (Fin 2) (Fin 2) ℂ, G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 →
        G 0 0 + G 1 1 + 2 ≠ 0 → ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h * h = G := fun G hdet ht => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (G 0 0 + G 1 1 + 2)
      have hr0 : r ≠ 0 := fun h => ht (by rw [hr, h, zero_mul])
      refine ⟨r⁻¹ • (G + 1), ?_⟩
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> grind
    rcases eq_or_ne (G 0 0 + G 1 1 + 2) 0 with ht | ht
    · obtain ⟨h, hh⟩ := key (-G) (by simpa using hdet)
        (by simp only [Matrix.neg_apply]; intro h; apply (by norm_num : (4 : ℂ) ≠ 0);
            linear_combination ht + h)
      exact ⟨h, by rw [hh, congrMatrix_neg]⟩
    · obtain ⟨h, hh⟩ := key G hdet ht
      exact ⟨h, by rw [hh]⟩
  rw [← hh, congrMatrix_mul, Matrix.det_mul] at hne ⊢
  exact mul_self_pos.2 fun h => hne (by rw [h, zero_mul])

/-- The coordinates of the form of a point. -/
def lorentzPoint (p : UpperHalfSpace3) : Fin 4 → ℝ := formCoords p.toHermitian

/-- The coordinates of the form of a point, written out. -/
theorem lorentzPoint_eq (p : UpperHalfSpace3) : lorentzPoint p =
    p.height⁻¹ • ![Complex.normSq p.base + p.height ^ 2, 1, p.base.re, p.base.im] := by
  funext k
  fin_cases k <;>
    simp [lorentzPoint, formCoords, toHermitian, ← Complex.ofReal_inv, Complex.normSq_apply,
      pow_two]

/-- Congruence acts on points as the isometry. -/
theorem lorentzPoint_smul (g : SL(2, ℂ)) (p : UpperHalfSpace3) :
    lorentzPoint (g • p) = congrMatrix g *ᵥ lorentzPoint p := by
  have hp : p.toHermitian.IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [toHermitian, mul_comm]
  rw [congrMatrix_mulVec, lorentzPoint, lorentzPoint, toHermitian_smul, coordForm_formCoords hp]

/-- The coordinates of a point are continuous in it. -/
theorem continuous_lorentzPoint : Continuous lorentzPoint := by
  rw [show lorentzPoint = fun p : UpperHalfSpace3 =>
    p.height⁻¹ • ![Complex.normSq p.base + p.height ^ 2, 1, p.base.re, p.base.im] from
    funext lorentzPoint_eq]
  refine continuous_pi fun k => ?_
  have hi := continuous_height.inv₀ fun p => p.height_pos.ne'
  fin_cases k <;> simp <;>
    first
    | exact hi
    | exact hi.mul ((Complex.continuous_normSq.comp continuous_base).add (continuous_height.pow 2))
    | exact hi.mul (Complex.continuous_re.comp continuous_base)
    | exact hi.mul (Complex.continuous_im.comp continuous_base)

/-- The trace, positive on the cone. -/
def formTrace : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) +
    LinearMap.proj 1

/-- The coordinates of a non-zero positive semidefinite form. -/
def IsConeForm (x : Fin 4 → ℝ) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ x 0 * x 1 ∧ 0 < formTrace x

/-- The coordinates of a point are in the cone, off its boundary. -/
theorem lorentzPoint_mem (p : UpperHalfSpace3) :
    IsConeForm (lorentzPoint p) ∧
      lorentzPoint p 0 * lorentzPoint p 1 - lorentzPoint p 2 ^ 2 - lorentzPoint p 3 ^ 2 = 1 := by
  have hp := p.height_pos
  have hn := Complex.normSq_nonneg p.base
  have hdet : lorentzPoint p 0 * lorentzPoint p 1 - lorentzPoint p 2 ^ 2 -
      lorentzPoint p 3 ^ 2 = 1 := by
    simp [lorentzPoint_eq, Complex.normSq_apply]
    field_simp
    ring
  refine ⟨⟨?_, ?_, by linarith, ?_⟩, hdet⟩ <;> simp [lorentzPoint_eq, formTrace] <;> positivity

/-- Positive multiples stay in the cone. -/
theorem IsConeForm.smul {x : Fin 4 → ℝ} (hx : IsConeForm x) {c : ℝ} (hc : 0 < c) :
    IsConeForm (c • x) := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  refine ⟨mul_nonneg hc.le h0, mul_nonneg hc.le h1, ?_, by rw [map_smul]; exact mul_pos hc h3⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c)]

/-- The cross term of two forms of the closed cone is not negative. -/
theorem cross_nonneg {x y : Fin 4 → ℝ} (hx : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ x 0 * x 1)
    (hy : 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 ^ 2 + y 3 ^ 2 ≤ y 0 * y 1) :
    2 * (x 2 * y 2 + x 3 * y 3) ≤ x 0 * y 1 + x 1 * y 0 := by
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  nlinarith [mul_le_mul hx2 hy2 (by positivity) (mul_nonneg hx0 hx1),
    sq_nonneg (x 2 * y 3 - x 3 * y 2), sq_nonneg (x 0 * y 1 - x 1 * y 0),
    mul_nonneg hx0 hy1, mul_nonneg hx1 hy0]

/-- Combinations with non-negative weights stay in the closed cone. -/
theorem IsConeForm.sum {ι : Type*} {w : ι → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l))
    {t : ι → ℝ} (ht : ∀ l, 0 ≤ t l) (s : Finset ι) :
    0 ≤ (∑ l ∈ s, t l • w l) 0 ∧ 0 ≤ (∑ l ∈ s, t l • w l) 1 ∧
      (∑ l ∈ s, t l • w l) 2 ^ 2 + (∑ l ∈ s, t l • w l) 3 ^ 2 ≤
        (∑ l ∈ s, t l • w l) 0 * (∑ l ∈ s, t l • w l) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    obtain ⟨h0, h1, h2, -⟩ := hw l
    have hterm : 0 ≤ (t l • w l) 0 ∧ 0 ≤ (t l • w l) 1 ∧
        (t l • w l) 2 ^ 2 + (t l • w l) 3 ^ 2 ≤ (t l • w l) 0 * (t l • w l) 1 := by
      refine ⟨mul_nonneg (ht l) h0, mul_nonneg (ht l) h1, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (t l))]
    rw [Finset.sum_insert hl]
    have hc := cross_nonneg hterm ih
    refine ⟨add_nonneg hterm.1 ih.1, add_nonneg hterm.2.1 ih.2.1, ?_⟩
    simp only [Pi.add_apply]
    nlinarith [hterm.2.2, ih.2.2]

/-- A non-zero linear function of the coordinates vanishes on a null set of points. -/
theorem measure_linear_eq_zero {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    hyperbolicMeasure {p | a ⬝ᵥ lorentzPoint p = 0} = 0 := by
  have hset : {p : UpperHalfSpace3 | a ⬝ᵥ lorentzPoint p = 0} = toEuclidean ⁻¹'
      {v | a 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + a 1 + a 2 * v 0 + a 3 * v 1 = 0} := by
    ext p
    have hp := p.height_pos.ne'
    simp [dotProduct, Fin.sum_univ_four, lorentzPoint_eq, toEuclidean, Complex.normSq_apply]
    field_simp
    ring_nf
  rw [hset]
  set Q := {v : EuclideanSpace ℝ (Fin 3) |
    a 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + a 1 + a 2 * v 0 + a 3 * v 1 = 0} with hQdef
  have hQ : MeasurableSet Q := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  suffices hv : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Q = 0 by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [measurableEmbedding_toEuclidean.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hv
  rcases eq_or_ne (a 0) 0 with h0 | h0
  · by_cases hlin : a 2 = 0 ∧ a 3 = 0
    · have h1 : a 1 ≠ 0 := fun h1 => ha (funext fun k => by fin_cases k <;> simp [*])
      rw [show Q = ∅ from ?_, measure_empty]
      ext v
      simp [hQdef, h0, hlin, h1]
    · set L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
        a 2 • (EuclideanSpace.proj (0 : Fin 3)).toLinearMap +
          a 3 • (EuclideanSpace.proj (1 : Fin 3)).toLinearMap with hL
      rcases Q.eq_empty_or_nonempty with hE | ⟨v₀, hv₀⟩
      · rw [hE, measure_empty]
      have hsub : Q ⊆ (AffineSubspace.mk' v₀ (LinearMap.ker L) : Set _) := by
        intro v hv
        simp [hQdef, h0] at hv hv₀
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub]
        simp [hL]
        linarith
      refine measure_mono_null hsub (Measure.addHaar_affineSubspace _ _ fun htop => ?_)
      have hk : LinearMap.ker L = ⊤ := by
        rw [← AffineSubspace.direction_mk' v₀ (LinearMap.ker L), htop,
          AffineSubspace.direction_top]
      rw [LinearMap.ker_eq_top] at hk
      refine hlin ⟨?_, ?_⟩
      · simpa [hL] using LinearMap.congr_fun hk (EuclideanSpace.single 0 1)
      · simpa [hL] using LinearMap.congr_fun hk (EuclideanSpace.single 1 1)
  · set c : EuclideanSpace ℝ (Fin 3) := !₂[-a 2 / (2 * a 0), -a 3 / (2 * a 0), 0] with hc
    set R := ((a 2 / (2 * a 0)) ^ 2 + (a 3 / (2 * a 0)) ^ 2 - a 1 / a 0) with hR
    have hsub : Q ⊆ Metric.sphere c (√R) := fun v hv => by
      have e : dist v c ^ 2 = R := by
        simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, hc, Real.dist_eq, sq_abs, hR]
        simp [hQdef] at hv
        field_simp
        linear_combination (4 * a 0) * hv
      rw [Metric.mem_sphere, ← e, Real.sqrt_sq dist_nonneg]
    exact measure_mono_null hsub (Measure.addHaar_sphere _ _ _)

/-- The points in the span of three independent forms are negligible. -/
theorem measure_isOffSpan_eq_zero (w : Fin 3 → Fin 4 → ℝ) :
    hyperbolicMeasure {p | ¬IsOffSpan w (lorentzPoint p)} = 0 := by
  by_cases h : ∃ e, (Matrix.of (Fin.cons e w : Fin 4 → Fin 4 → ℝ)).det ≠ 0
  · obtain ⟨e, he⟩ := h
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => (Matrix.of (Fin.cons x w : Fin 4 → Fin 4 → ℝ)).det
        map_add' := fun x y => by
          have hu : ∀ z, (Matrix.of (Fin.cons z w : Fin 4 → Fin 4 → ℝ)) =
              (Matrix.of (Fin.cons 0 w : Fin 4 → Fin 4 → ℝ)).updateRow 0 z := fun z => by
            ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> simp
          rw [hu (x + y), Matrix.det_updateRow_add, ← hu, ← hu]
        map_smul' := fun c x => by
          have hu : ∀ z, (Matrix.of (Fin.cons z w : Fin 4 → Fin 4 → ℝ)) =
              (Matrix.of (Fin.cons 0 w : Fin 4 → Fin 4 → ℝ)).updateRow 0 z := fun z => by
            ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> simp
          rw [hu (c • x), Matrix.det_updateRow_smul, ← hu]
          rfl }
    have hφ : ∀ x, φ x = (fun k => φ (Pi.single k 1)) ⬝ᵥ x := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [dotProduct, mul_comm]
    refine measure_mono_null (fun p hp => ?_)
      (measure_linear_eq_zero (a := fun k => φ (Pi.single k 1))
        fun h => he (show φ e = 0 by rw [hφ, h]; simp))
    simp only [IsOffSpan, not_forall, not_not, mem_ofPred_eq] at hp ⊢
    rw [← hφ]
    obtain ⟨e', -, h2⟩ := hp
    exact h2
  · push Not at h
    refine measure_mono_null (fun p hp => ?_) (measure_empty (μ := hyperbolicMeasure))
    exact absurd (fun e he => absurd (h e) he) hp

/-- Almost every point is off the spans of the faces of four forms. -/
theorem ae_isOffSpan (w : Fin 4 → Fin 4 → ℝ) :
    ∀ᵐ p ∂hyperbolicMeasure, ∀ i : Fin 4, IsOffSpan (w ∘ i.succAbove) (lorentzPoint p) :=
  ae_all_iff.2 fun _ => ae_iff.2 (measure_isOffSpan_eq_zero _)

/-- The points with weights at least a quarter of the sum on one of four forms of the cone. -/
def weightRegion (w : Fin 4 → Fin 4 → ℝ) (k : Fin 4) : Set UpperHalfSpace3 :=
  {p | ∃ (a : ℝ) (t : Fin 4 → ℝ), 0 < a ∧ (∀ l, 0 ≤ t l) ∧ ∑ l, t l = 1 ∧ 1 / 4 ≤ t k ∧
    lorentzPoint p = a • ∑ l, t l • w l}

/-- A region with much weight on the form of `∞` lies in a cusp box. -/
theorem measure_weightRegion_infinity {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l))
    (hdet : (Matrix.of w).det ≠ 0) {k : Fin 4} {c : ℝ} (hc : 0 < c) (hk : w k = ![c, 0, 0, 0]) :
    hyperbolicMeasure (weightRegion w k) ≠ ⊤ := by
  have h1 : ∀ l, l ≠ k → 0 < w l 1 := by
    intro l hl
    obtain ⟨h0, h1, h2, -⟩ := hw l
    refine h1.lt_of_ne fun h => hdet ?_
    rw [← h, mul_zero] at h2
    have hrow : w l = (w l 0 / c) • w k := by
      funext q
      fin_cases q <;> simp [hk, ← h, hc.ne'] <;> nlinarith [sq_nonneg (w l 2), sq_nonneg (w l 3)]
    have e : Matrix.of w = (Matrix.of w).updateRow l ((w l 0 / c) • w k) := by
      rw [← hrow]
      exact (Matrix.updateRow_eq_self _ l).symm
    rw [e, Matrix.det_updateRow_smul,
      Matrix.det_zero_of_row_eq hl (by simp [hl.symm]; rfl), mul_zero]
  set R := ∑ l, (|w l 2| + |w l 3|) / w l 1 with hR
  set W := ∑ l, w l 1 with hW
  have hW0 : 0 < W := by
    obtain ⟨l, hl⟩ := exists_ne k
    exact Finset.sum_pos' (fun l _ => (hw l).2.1) ⟨l, Finset.mem_univ _, h1 l hl⟩
  set h₀ := √(c / (4 * W)) with hh₀
  have hh₀0 : 0 < h₀ := Real.sqrt_pos.2 (by positivity)
  refine ne_top_of_le_ne_top (b := hyperbolicMeasure (cuspBox (-R) R (-R) R h₀)) ?_
    (measure_mono ?_)
  · rw [hyperbolicMeasure_cuspBox hh₀0]
    finiteness
  rintro p ⟨a, t, ha, ht, hsum, htk, hp⟩
  have hh := p.height_pos
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ l, t l • w l := ⟨_, rfl⟩
  rw [← hx] at hp
  have hc1 : a * x 1 = p.height⁻¹ := by
    have := congrFun hp 1
    simpa [lorentzPoint_eq] using this.symm
  have hx1 : 0 < x 1 := pos_of_mul_pos_right (hc1 ▸ inv_pos.2 hh) ha.le
  have hbound : ∀ l (q : Fin 4), q = 2 ∨ q = 3 → |w l q| ≤ R * w l 1 := by
    intro l q hq
    rcases eq_or_ne l k with rfl | hl
    · rcases hq with rfl | rfl <;> simp [hk]
    have hterm : (|w l 2| + |w l 3|) / w l 1 ≤ R := Finset.single_le_sum
      (f := fun l => (|w l 2| + |w l 3|) / w l 1)
      (fun m _ => div_nonneg (by positivity) (hw m).2.1) (Finset.mem_univ l)
    rw [div_le_iff₀ (h1 l hl)] at hterm
    rcases hq with rfl | rfl <;> linarith [abs_nonneg (w l 2), abs_nonneg (w l 3)]
  have hxq : ∀ q : Fin 4, q = 2 ∨ q = 3 → |x q| ≤ R * x 1 := fun q hq => by
    simp only [hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_of_nonneg (ht l)]
    nlinarith [hbound l q hq, ht l]
  have hbase : ∀ q : Fin 4, q = 2 ∨ q = 3 → p.height * lorentzPoint p q = x q / x 1 :=
      fun q hq => by
    have : p.height = (a * x 1)⁻¹ := by rw [hc1, inv_inv]
    rw [this, hp]
    simp
    field_simp
  have hre : p.base.re = x 2 / x 1 := by
    rw [← hbase 2 (Or.inl rfl)]; simp [lorentzPoint_eq, hh.ne']
  have him : p.base.im = x 3 / x 1 := by
    rw [← hbase 3 (Or.inr rfl)]; simp [lorentzPoint_eq, hh.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.mem_Icc, ← abs_le, hre, abs_div, abs_of_pos hx1, div_le_iff₀ hx1]
    exact hxq 2 (Or.inl rfl)
  · rw [Set.mem_Icc, ← abs_le, him, abs_div, abs_of_pos hx1, div_le_iff₀ hx1]
    exact hxq 3 (Or.inr rfl)
  · have hq : a ^ 2 * (x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2) = 1 := by
      have := (lorentzPoint_mem p).2
      rw [hp] at this
      simp at this
      linarith
    obtain ⟨y, hy⟩ : ∃ y, y = ∑ l ∈ Finset.univ.erase k, t l • w l := ⟨_, rfl⟩
    have hy' := IsConeForm.sum hw ht (Finset.univ.erase k)
    rw [← hy] at hy'
    have hxy : x = t k • w k + y := by
      rw [hx, hy, Finset.add_sum_erase Finset.univ (fun l => t l • w l) (Finset.mem_univ k)]
    have hlow : t k * c * x 1 ≤ x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2 := by
      simp [hxy, hk, Matrix.vecHead, Matrix.vecTail]
      nlinarith [hy'.2.2]
    have hxW : x 1 ≤ W := by
      simp only [hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hW]
      refine Finset.sum_le_sum fun l _ => mul_le_of_le_one_left (hw l).2.1 ?_
      rw [← hsum]
      exact Finset.single_le_sum (fun m _ => ht m) (Finset.mem_univ l)
    rw [hh₀, ← Real.sqrt_sq hh.le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by positivity)]
    have e : p.height * (a * x 1) = 1 := by rw [hc1, mul_inv_cancel₀ hh.ne']
    have h5 : a ^ 2 * (t k * c * x 1) ≤ 1 := hq ▸ mul_le_mul_of_nonneg_left hlow (sq_nonneg a)
    have h6 : t k * c ≤ p.height ^ 2 * x 1 := by
      calc t k * c = (p.height * (a * x 1)) ^ 2 * (t k * c) := by rw [e]; ring
        _ = p.height ^ 2 * x 1 * (a ^ 2 * (t k * c * x 1)) := by ring
        _ ≤ p.height ^ 2 * x 1 * 1 := by gcongr
        _ = p.height ^ 2 * x 1 := mul_one _
    nlinarith [mul_le_mul_of_nonneg_left hxW (sq_nonneg p.height),
      mul_le_mul_of_nonneg_right htk hc.le]

/-- Congruence keeps the cone. -/
theorem IsConeForm.congr {x : Fin 4 → ℝ} (hx : IsConeForm x) (g : SL(2, ℂ)) :
    IsConeForm (congrMatrix g *ᵥ x) := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin 2) (Fin 2) ℂ, G = g := ⟨_, rfl⟩
  rw [← hG, congrMatrix_mulVec]
  obtain ⟨N, hN⟩ : ∃ N, N = G * coordForm x * Gᴴ := ⟨_, rfl⟩
  rw [← hN]
  have hH : N.IsHermitian :=
      hN ▸ Matrix.isHermitian_mul_mul_conjTranspose G (isHermitian_coordForm x)
  have hdiag : ∀ i, 0 ≤ (N i i).re := fun i => by
    set u := G i 0
    set v := G i 1
    have hcr := cross_nonneg ⟨h0, h1, h2⟩ (y := ![Complex.normSq v, Complex.normSq u,
      -(u * conj v).re, (u * conj v).im]) ⟨by simpa using Complex.normSq_nonneg v,
      by simpa using Complex.normSq_nonneg u, le_of_eq (by
        simp [Complex.normSq_apply]; ring)⟩
    have e : (N i i).re = x 0 * Complex.normSq u + x 1 * Complex.normSq v +
        2 * (x 2 * (u * conj v).re - x 3 * (u * conj v).im) := by
      simp [hN, Matrix.mul_apply, Fin.sum_univ_two, coordForm, u, v, Complex.normSq_apply]
      ring
    simp at hcr
    rw [e]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linarith
  have hdet : formCoords N 2 ^ 2 + formCoords N 3 ^ 2 ≤ formCoords N 0 * formCoords N 1 := by
    have e : N.det = (coordForm x).det := by
      rw [hN, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
        Matrix.SpecialLinearGroup.det_coe]
      simp
    rw [← coordForm_formCoords hH] at e
    have := congrArg Complex.re e
    simp [coordForm, Matrix.det_fin_two] at this
    linarith
  refine ⟨hdiag 0, hdiag 1, hdet, ?_⟩
  refine lt_of_le_of_ne (add_nonneg (hdiag 0) (hdiag 1)) fun h => h3.ne' ?_
  have e0 : formCoords N 0 = 0 := by
    have : formCoords N 0 + formCoords N 1 = 0 := h.symm
    linarith [show 0 ≤ formCoords N 0 from hdiag 0, show 0 ≤ formCoords N 1 from hdiag 1]
  have e1 : formCoords N 1 = 0 := by
    have : formCoords N 0 + formCoords N 1 = 0 := h.symm
    linarith [show 0 ≤ formCoords N 0 from hdiag 0, show 0 ≤ formCoords N 1 from hdiag 1]
  rw [e0, e1, mul_zero] at hdet
  have hz : congrMatrix G *ᵥ x = 0 := by
    rw [congrMatrix_mulVec, ← hN]
    funext q
    fin_cases q <;> simp [e0, e1] <;>
      nlinarith [sq_nonneg (formCoords N 2), sq_nonneg (formCoords N 3)]
  rw [Matrix.eq_zero_of_mulVec_eq_zero (hG ▸ (det_congrMatrix_pos g).ne') hz, map_zero]

/-- A region with much weight on one form has finite measure. -/
theorem measure_weightRegion {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l))
    (hdet : (Matrix.of w).det ≠ 0) (k : Fin 4) : hyperbolicMeasure (weightRegion w k) ≠ ⊤ := by
  rcases (le_of_sub_nonneg (sub_nonneg.2 (hw k).2.2.1)).lt_or_eq with hlt | heq
  · have hK : IsCompact {t ∈ stdSimplex ℝ (Fin 4) | 1 / 4 ≤ t k} :=
      (isCompact_stdSimplex ℝ (Fin 4)).inter_right (isClosed_le continuous_const
        (continuous_apply k))
    let F : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun t => coordForm (∑ l, t l • w l)
    have hpos : MapsTo F {t ∈ stdSimplex ℝ (Fin 4) | 1 / 4 ≤ t k}
        {M | 0 < (M 1 1).re ∧ 0 < M.det.re} := by
      rintro t ⟨⟨ht, -⟩, htk⟩
      obtain ⟨y, hy⟩ : ∃ y, y = ∑ l ∈ Finset.univ.erase k, t l • w l := ⟨_, rfl⟩
      have hy' := IsConeForm.sum hw ht (Finset.univ.erase k)
      rw [← hy] at hy'
      have hx : ∑ l, t l • w l = t k • w k + y := by
        rw [hy, Finset.add_sum_erase Finset.univ (fun l => t l • w l) (Finset.mem_univ k)]
      obtain ⟨h0, h1, h2, -⟩ := hw k
      have hk1 : 0 < w k 1 := by nlinarith [sq_nonneg (w k 2), sq_nonneg (w k 3)]
      have hc := cross_nonneg ⟨h0, h1, h2⟩ hy'
      have ht0 : 0 < t k := by linarith
      have hxq : ∀ q, ∑ l, t l * w l q = t k * w k q + y q := fun q => by
        simpa using congrFun hx q
      constructor
      · simp [F, coordForm, hxq]
        nlinarith [hy'.2.1, mul_pos ht0 hk1]
      · simp [F, coordForm, hxq, Matrix.det_fin_two]
        nlinarith [hy'.2.2, mul_pos (mul_pos ht0 ht0) (sub_pos.2 hlt),
          mul_le_mul_of_nonneg_left hc ht0.le]
    have hF : Continuous F := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      fin_cases a <;> fin_cases b <;> simp [F, coordForm, Complex.mk_eq_add_mul_I] <;> fun_prop
    refine ne_top_of_le_ne_top (hyperbolicMeasure_ne_top_of_isCompact
      (hK.image_of_continuousOn (Canon.IdealTetrahedron.continuousOn_formPoint.comp
        hF.continuousOn hpos))) (measure_mono ?_)
    rintro p ⟨a, t, ha, ht, hsum, htk, hp⟩
    refine ⟨t, ⟨⟨ht, hsum⟩, htk⟩, Canon.IdealTetrahedron.formPoint_eq_of_eq_smul (inv_pos.2 ha) ?_⟩
    have hH : p.toHermitian.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toHermitian, mul_comm]
    rw [← coordForm_formCoords hH, show formCoords p.toHermitian = lorentzPoint p from rfl, hp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, coordForm, Complex.ext_iff, ha.ne']
  · obtain ⟨g, c, hc, hg⟩ : ∃ (g : SL(2, ℂ)) (c : ℝ), 0 < c ∧
        congrMatrix g *ᵥ w k = ![c, 0, 0, 0] := by
      obtain ⟨h0, h1, h2, h3⟩ := hw k
      rcases eq_or_ne (w k 1) 0 with e1 | e1
      · refine ⟨1, w k 0, by simpa [formTrace, e1] using h3, ?_⟩
        rw [e1, mul_zero] at h2
        rw [Matrix.SpecialLinearGroup.coe_one, congrMatrix_one, Matrix.one_mulVec]
        funext q
        fin_cases q <;> simp [e1] <;> nlinarith [sq_nonneg (w k 2), sq_nonneg (w k 3)]
      · set z : ℂ := ⟨w k 2 / w k 1, w k 3 / w k 1⟩ with hz
        refine ⟨⟨!![0, -1; 1, -z], by simp [Matrix.det_fin_two]⟩, w k 1,
          lt_of_le_of_ne h1 (Ne.symm e1), ?_⟩
        rw [congrMatrix_mulVec]
        funext q
        fin_cases q <;>
          simp [formCoords, coordForm, hz, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.conjTranspose_apply] <;>
          field_simp <;> linarith
    have hsub : weightRegion w k ⊆ toIsometryEquiv g ⁻¹'
        weightRegion (fun l => congrMatrix g *ᵥ w l) k := by
      rintro p ⟨a, t, ha, ht, hsum, htk, hp⟩
      refine ⟨a, t, ha, ht, hsum, htk, ?_⟩
      rw [show toIsometryEquiv g p = g • p from rfl, lorentzPoint_smul, hp, Matrix.mulVec_smul,
        Matrix.mulVec_sum]
      simp [Matrix.mulVec_smul]
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [(measurePreserving_smul g).measure_preimage_emb
      (toIsometryEquiv g).toHomeomorph.measurableEmbedding]
    refine measure_weightRegion_infinity (fun l => (hw l).congr g) ?_ hc hg
    rw [show (Matrix.of fun l => congrMatrix g *ᵥ w l) = Matrix.of w * (congrMatrix g)ᵀ by
      ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm], Matrix.det_mul,
      Matrix.det_transpose]
    exact mul_ne_zero hdet (det_congrMatrix_pos g).ne'

/-- Where four forms of the cone count has finite measure. -/
theorem measure_coneSign_ne_zero {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l)) :
    hyperbolicMeasure {p | coneSign w (lorentzPoint p) ≠ 0} ≠ ⊤ := by
  by_cases hdet : (Matrix.of w).det = 0
  · simp [coneSign_eq_zero_of_det_eq_zero hdet]
  refine ne_top_of_le_ne_top (b := hyperbolicMeasure (⋃ k, weightRegion w k))
    (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ => measure_weightRegion hw hdet k)
      (measure_iUnion_fintype_le _ _)) (measure_mono fun p hp => ?_)
  obtain ⟨c, hc⟩ := exists_coords hdet (lorentzPoint p)
  have hpos : ∀ l, 0 < c l := by
    have h : coneSign w (∑ l, c l • w l) ≠ 0 := hc.symm ▸ hp
    rw [coneSign_sum hdet] at h
    exact (ite_ne_right_iff.1 h).1
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have hS : 0 < ∑ l, c l := Finset.sum_pos (fun l _ => hpos l) Finset.univ_nonempty
  refine mem_iUnion.2 ⟨k, ∑ l, c l, fun l => c l / ∑ m, c m, hS,
    fun l => div_nonneg (hpos l).le hS.le, by rw [← Finset.sum_div, div_self hS.ne'], ?_, ?_⟩
  · rw [le_div_iff₀ hS]
    have : ∑ l, c l ≤ ∑ _l : Fin 4, c k := Finset.sum_le_sum fun l hl => hk l hl
    simp at this
    linarith
  · simp [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hS.ne', hc]

/-- The count of four forms is measurable. -/
theorem measurable_coneSign (w : Fin 4 → Fin 4 → ℝ) :
    Measurable fun p : UpperHalfSpace3 => (coneSign w (lorentzPoint p) : ℝ) := by
  classical
  have hset : MeasurableSet {p : UpperHalfSpace3 |
      ∀ k, 0 < (Matrix.of w).det * coneMinor w (lorentzPoint p) k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => (isOpen_lt continuous_const (continuous_const.mul
      ((continuous_const.matrix_updateRow k continuous_lorentzPoint).matrix_det))).measurableSet
  have e : (fun p : UpperHalfSpace3 => (coneSign w (lorentzPoint p) : ℝ)) =
      fun p => if ∀ k, 0 < (Matrix.of w).det * coneMinor w (lorentzPoint p) k then
        ((SignType.sign (Matrix.of w).det : ℤ) : ℝ) else 0 := by
    funext p
    unfold coneSign
    split_ifs <;> simp
  rw [e]
  exact Measurable.ite hset measurable_const measurable_const

/-- The count of four forms of the cone is integrable. -/
theorem integrable_coneSign {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l)) :
    Integrable (fun p => (coneSign w (lorentzPoint p) : ℝ)) hyperbolicMeasure := by
  set S := {p | coneSign w (lorentzPoint p) ≠ 0} with hS
  have hm : MeasurableSet S := by
    have h := ((measurable_coneSign w) (measurableSet_singleton (0 : ℝ))).compl
    convert h using 1
    ext p
    simp [hS]
  refine ((integrableOn_const (C := (1 : ℝ)) (measure_coneSign_ne_zero hw)).integrable_indicator
    hm).mono' (measurable_coneSign w).aestronglyMeasurable (.of_forall fun p => ?_)
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast abs_coneSign_le w (lorentzPoint p)
  · rw [indicator_of_notMem hp]
    simp [hS] at hp
    simp [hp]

/-- The signed volume of the straight simplex of four forms of the cone. -/
def straightVolume (w : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∫ p, (coneSign w (lorentzPoint p) : ℝ) ∂hyperbolicMeasure

/-- Only the rays of the forms matter. -/
theorem straightVolume_smul {w : Fin 4 → Fin 4 → ℝ} {c : Fin 4 → ℝ} (hc : ∀ k, 0 < c k) :
    straightVolume (fun k => c k • w k) = straightVolume w := by
  simp only [straightVolume]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h := coneSign_smul (v := w) hc one_pos (lorentzPoint p)
  rw [one_smul] at h
  simp only [h]

/-- The signed volume is invariant under the isometries of `SL(2, ℂ)`. -/
theorem straightVolume_congr (g : SL(2, ℂ)) (w : Fin 4 → Fin 4 → ℝ) :
    straightVolume (fun k => congrMatrix g *ᵥ w k) = straightVolume w := by
  rw [straightVolume, straightVolume, ← (measurePreserving_smul g).integral_comp
    (toIsometryEquiv g).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun p => ?_)
  show ((coneSign _ (lorentzPoint (g • p)) : ℤ) : ℝ) = _
  rw [lorentzPoint_smul, coneSign_map (det_congrMatrix_pos g)]

/-- Among the faces of five forms of the cone the signed volumes cancel. -/
theorem sum_straightVolume_succAbove {w : Fin 5 → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l)) :
    ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * straightVolume (w ∘ i.succAbove) = 0 := by
  simp only [straightVolume, ← integral_const_mul]
  rw [← integral_finsetSum _ fun (i : Fin 5) _ =>
    (integrable_coneSign (w := w ∘ i.succAbove) fun l => hw _).const_mul _]
  refine integral_eq_zero_of_ae ((ae_all_iff.2 fun i : Fin 5 =>
    ae_isOffSpan (w ∘ i.succAbove)).mono fun p hp => ?_)
  have h := sum_coneSign_succAbove w formTrace (fun l => (hw l).2.2.2)
    fun i => isOffFaces_of_isOffSpan (hp i)
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  simpa using h'

end Canon.UpperHalfSpace3

end
