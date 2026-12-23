import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Point
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.RegularIdealTetrahedron

/-!
# The cell of positive weights on an isosceles ideal tetrahedron

The points with positive weights on `∞` and three finite ideal points that form an isosceles
triangle with apex angle `2θ` fill an ideal tetrahedron of hyperbolic measure `2 Λ(θ)`.

## Main results

* `Canon.IdealTetrahedron.hyperbolicMeasure_cell`
-/

noncomputable section

open Matrix Real
open scoped MatrixGroups ComplexConjugate

namespace Canon.IdealTetrahedron

open UpperHalfSpace3

/-- Null vectors of the ideal points `∞, p 0, p 1, p 2`. -/
def finiteVertices (p : Fin 3 → ℂ) : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![p 0, 1], ![p 1, 1], ![p 2, 1]]

/-- The points with positive weights on four null vectors: the open ideal tetrahedron. -/
def cell (v : Fin 4 → Fin 2 → ℂ) : Set UpperHalfSpace3 :=
  (fun w => formPoint (nullSum v w)) '' {w | ∀ k, 0 < w k}

/-- Positive weights on `∞` and three finite points give a positive definite form. -/
theorem nullSum_finiteVertices_pos (p : Fin 3 → ℂ) {w : Fin 4 → ℝ} (hw : ∀ k, 0 < w k) :
    0 < (nullSum (finiteVertices p) w 1 1).re ∧ 0 < (nullSum (finiteVertices p) w).det.re :=
  nullSum_pos (fun k => (hw k).le) (hw 0) (hw 1) (by simp [finiteVertices])

/-- The vertices `-1`, `exp (-2θ i)`, `exp (2θ i)` of the isosceles triangle in standard
position. -/
def standardTriangle (θ : ℝ) : Fin 3 → ℂ :=
  ![-1, ⟨cos (2 * θ), -sin (2 * θ)⟩, ⟨cos (2 * θ), sin (2 * θ)⟩]

/-- In standard position the cell is the isosceles ideal tetrahedron. -/
theorem cell_standardTriangle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    cell (finiteVertices (standardTriangle θ)) = isoscelesIdealTetrahedron θ := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hs : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have he : 0 < cos (2 * θ) + 1 := by rw [cos_two_mul]; nlinarith
  have htan : tan θ * (cos (2 * θ) + 1) = sin (2 * θ) := by
    rw [tan_eq_sin_div_cos, cos_two_mul, sin_two_mul]
    field_simp
    ring
  have hcs : cos (2 * θ) ^ 2 + sin (2 * θ) ^ 2 = 1 := cos_sq_add_sin_sq _
  set e := cos (2 * θ) with he'
  set s := sin (2 * θ) with hs'
  ext P
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := nullSum_finiteVertices_pos (standardTriangle θ) hw
    set C := w 1 + w 2 + w 3 with hC
    have hCpos : 0 < C := by linarith [hw 1, hw 2, hw 3]
    have e11 : (nullSum (finiteVertices (standardTriangle θ)) w 1 1).re = C := by
      simp [nullSum_apply, finiteVertices, Fin.sum_univ_four, hC]
    have edet : (nullSum (finiteVertices (standardTriangle θ)) w).det.re =
        (w 0 + C) * C - ((-w 1 + (w 2 + w 3) * e) ^ 2 + ((w 3 - w 2) * s) ^ 2) := by
      rw [det_fin_two]
      simp [nullSum_apply, finiteVertices, standardTriangle, Fin.sum_univ_four, hC, ← he', ← hs']
      linear_combination (w 2 * w 1 + w 3 * w 1 + w 2 ^ 2 + 2 * (w 2 * w 3) + w 3 ^ 2) * hcs
    have hbase : (formPoint (nullSum (finiteVertices (standardTriangle θ)) w)).base.re =
        (-w 1 + (w 2 + w 3) * e) / C ∧
        (formPoint (nullSum (finiteVertices (standardTriangle θ)) w)).base.im =
        (w 3 - w 2) * s / C := by
      rw [formPoint_base h1 h2, e11]
      simp only [Complex.div_ofReal_re, Complex.div_ofReal_im]
      simp [nullSum_apply, finiteVertices, standardTriangle, Fin.sum_univ_four, ← he', ← hs']
      constructor <;> ring
    have hheight : (formPoint (nullSum (finiteVertices (standardTriangle θ)) w)).height ^ 2 =
        ((w 0 + C) * C - ((-w 1 + (w 2 + w 3) * e) ^ 2 + ((w 3 - w 2) * s) ^ 2)) / C ^ 2 := by
      rw [formPoint_height h1 h2, div_pow, sq_sqrt h2.le, e11, edet]
    show _ ∧ _ ∧ _
    rw [hbase.1, hbase.2, hheight]
    have hb : ((-w 1 + (w 2 + w 3) * e) / C + 1) * tan θ = (w 2 + w 3) * s / C := by
      rw [← htan, div_add_one hCpos.ne', div_mul_eq_mul_div, hC]
      congr 1
      ring
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hCpos, hC]; nlinarith [hw 2, hw 3]
    · rw [div_lt_iff₀ hCpos, hC]; nlinarith [hw 1]
    · rw [hb, ← neg_div, div_lt_div_iff_of_pos_right hCpos]; nlinarith [hw 3]
    · rw [hb, div_lt_div_iff_of_pos_right hCpos]; nlinarith [hw 2]
    · rw [div_pow, div_pow, ← add_div, ← add_div, lt_div_iff₀ (pow_pos hCpos 2)]
      nlinarith [mul_pos (hw 0) hCpos]
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hsphere⟩
    set x := P.base.re
    set y := P.base.im
    rw [← he'] at hx2
    have hb : (x + 1) * tan θ = (x + 1) / (e + 1) * s := by
      rw [← htan]
      field_simp
    rw [hb] at hy1 hy2
    set L := (x + 1) / (e + 1) with hL
    set w : Fin 4 → ℝ :=
      ![x ^ 2 + y ^ 2 + P.height ^ 2 - 1, 1 - L, (L - y / s) / 2, (L + y / s) / 2] with hw
    have hLe : L < 1 := by rw [hL, div_lt_one he]; linarith
    have hy1' : -L < y / s := by rw [lt_div_iff₀ hs]; linarith
    have hy2' : y / s < L := by rw [div_lt_iff₀ hs]; linarith
    have hwpos : ∀ k, 0 < w k := fun k => by fin_cases k <;> simp [hw] <;> linarith
    refine ⟨w, hwpos, formPoint_eq_of_eq_smul P.height_pos ?_⟩
    have ht : (P.height : ℂ) ≠ 0 := by exact_mod_cast P.height_pos.ne'
    have hP : P.height • P.toHermitian = !![((x ^ 2 + y ^ 2 + P.height ^ 2 : ℝ) : ℂ), P.base;
        conj P.base, 1] := by
      rw [show P.height • P.toHermitian = (P.height : ℂ) • P.toHermitian from by ext a b; simp,
        toHermitian, smul_smul, mul_inv_cancel₀ ht, one_smul, Complex.mul_conj,
        Complex.normSq_apply]
      congr 4
      push_cast
      ring
    have hLx : L * e + L = x + 1 := by rw [hL]; field_simp
    have hys : y / s * s = y := div_mul_cancel₀ _ hs.ne'
    rw [hP]
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [nullSum_apply, finiteVertices, standardTriangle, Fin.sum_univ_four, hw, ← he', ← hs',
        ← pow_two]
    all_goals first
      | linarith
      | linear_combination hLx
      | linear_combination L * hcs

/-- An isosceles triangle with apex angle `2θ` at `p 0` has an open ideal tetrahedron over it of
hyperbolic measure `2 Λ(θ)`. -/
theorem hyperbolicMeasure_cell {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {p : Fin 3 → ℂ}
    (hne : p 1 ≠ p 0) (hp : p 2 - p 0 = Complex.exp (2 * θ * Complex.I) * (p 1 - p 0)) :
    hyperbolicMeasure (cell (finiteVertices p)) = ENNReal.ofReal (2 * lobachevsky θ) := by
  set q := standardTriangle θ with hq
  have hq2 : q 2 = Complex.exp (2 * θ * Complex.I) := by
    rw [show (2 : ℂ) * θ * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]; simp [hq, standardTriangle]
    · rw [Complex.exp_ofReal_mul_I_im]; simp [hq, standardTriangle]
  have hq12 : q 2 * q 1 = 1 := by
    apply Complex.ext <;> simp [hq, standardTriangle] <;>
      linarith [cos_sq_add_sin_sq (2 * θ), pow_two (cos (2 * θ)), pow_two (sin (2 * θ))]
  have hq0 : q 0 = -1 := by simp [hq, standardTriangle]
  have hne1 : q 1 + 1 ≠ 0 := fun h => by
    have hs : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have := congrArg Complex.im h
    simp [hq, standardTriangle] at this
    linarith
  set α := (p 1 - p 0) / (q 1 + 1) with hα
  have hα0 : α ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) hne1
  have hα1 : α * (q 1 + 1) = p 1 - p 0 := div_mul_cancel₀ _ hne1
  set β := p 0 + α
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq α two_pos
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hα0 hr.symm
  set g : SL(2, ℂ) := ⟨!![r, β / r; 0, 1 / r], by simp [det_fin_two, hr0]⟩
  have haff : ∀ j, p j = α * q j + β := by
    intro j
    fin_cases j
    · show p 0 = _; simp [hq0, β]
    · show p 1 = _; simp [β]; linear_combination -hα1
    · show p 2 = _
      simp [β]
      rw [hq2] at hq12 ⊢
      linear_combination hp - Complex.exp (2 * θ * Complex.I) * hα1 + α * hq12
  set c : Fin 4 → ℂ := ![1 / r, r, r, r] with hc
  have hvert : finiteVertices p =
      fun k => c k • ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ finiteVertices q k) := by
    funext k a
    fin_cases k <;> fin_cases a <;>
      simp [finiteVertices, hc, g, hr0, haff] <;>
      field_simp <;> rw [hr] <;> ring
  have hcpos : ∀ k, 0 < Complex.normSq (c k) := fun k => Complex.normSq_pos.2 (by
    fin_cases k <;> simp [hc, hr0])
  have hpt : ∀ w : Fin 4 → ℝ, (∀ k, 0 < w k) → formPoint (nullSum (finiteVertices p) w) =
      g • formPoint (nullSum (finiteVertices q) fun k => Complex.normSq (c k) * w k) := by
    intro w hw
    obtain ⟨h1, h2⟩ := nullSum_finiteVertices_pos q (w := fun k => Complex.normSq (c k) * w k)
      fun k => mul_pos (hcpos k) (hw k)
    rw [hvert, nullSum_smul_vectors, nullSum_mulVec,
      formPoint_congr g (isHermitian_nullSum _ _) h1 h2]
  have hset : cell (finiteVertices p) =
      (fun x => g⁻¹ • x) ⁻¹' isoscelesIdealTetrahedron θ := by
    rw [← cell_standardTriangle hθ]
    ext P
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, fun k => mul_pos (hcpos k) (hw k), ?_⟩
      show _ = g⁻¹ • formPoint (nullSum (finiteVertices p) w)
      rw [hpt w hw, inv_smul_smul]
    · rintro ⟨u, hu, hP⟩
      refine ⟨fun k => u k / Complex.normSq (c k), fun k => div_pos (hu k) (hcpos k), ?_⟩
      show formPoint _ = P
      rw [hpt _ fun k => div_pos (hu k) (hcpos k)]
      simp only [mul_div_cancel₀ _ (hcpos _).ne']
      rw [← smul_inv_smul g P]
      exact congrArg _ hP
  have hmeas : MeasurableSet (isoscelesIdealTetrahedron θ) := by
    have hr : Measurable fun P : UpperHalfSpace3 => P.base.re :=
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean).measurable
    have hi : Measurable fun P : UpperHalfSpace3 => P.base.im :=
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean).measurable
    have hh : Measurable fun P : UpperHalfSpace3 => P.height := continuous_height.measurable
    exact (hr measurableSet_Ioo).inter ((MeasurableSet.inter
      (measurableSet_lt (by fun_prop) hi) (measurableSet_lt hi (by fun_prop))).inter
      (measurableSet_lt measurable_const (((hr.pow_const 2).add (hi.pow_const 2)).add
      (hh.pow_const 2))))
  rw [hset]
  exact ((measurePreserving_smul g⁻¹).measure_preimage hmeas.nullMeasurableSet).trans
    (hyperbolicMeasure_isoscelesIdealTetrahedron hθ)

end Canon.IdealTetrahedron

end
