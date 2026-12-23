/-
Fields on the half space for the Nahm pole condition along the axis.
-/
import Canon.Lemmas.StatementNotions.NahmPole.ChargeOneKnot
import Canon.Lemmas.StatementNotions.NahmPole.KnotCircles

/-!
# Fields on the half space near a straight knot

Charts of the half space away from the axis, the fields of the model of charge one, the same with
the tangential components of the one-form permuted cyclically, and the coframe in which the first
of these is a Nahm pole up to bounded terms away from the axis.

## Main results

* `KapustinWitten.KnotModelOne.norm_sub_pole_le`: the comparison with the pole off the axis.
-/

open Set Filter Module
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff Manifold Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.KnotModelOne

open HalfSpace KnotCircles

/-! ### Open pieces of the standard chart -/

/-- The standard chart over an open set. -/
def chartOn (U : Set Half) (hU : IsOpen U) : OpenPartialHomeomorph Half (EuclideanHalfSpace 4) :=
  chart.restrOpen U hU

variable {U : Set Half} {hU : IsOpen U}

theorem source_chartOn : (chartOn U hU).source = U := by simp [chartOn, chart]

theorem chartOn_mem_maximalAtlas :
    chartOn U hU ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half := by
  have h := restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 4)) chart_mem_maximalAtlas hU
  refine (?_ : chartOn U hU = chart.restr U) ▸ h
  simp only [chartOn, OpenPartialHomeomorph.restr, hU.interior_eq]

theorem mem_domain_chartOn {z : Coord} (hz : z ∈ domain (chartOn U hU)) :
    0 ≤ z 3 ∧ pt z ∈ U := by
  have hs := param_mem_source hz
  rw [source_chartOn] at hs
  exact ⟨nonneg_of_mem_domain hz, hs⟩

/-- Its coordinate vectors are those of the standard chart. -/
theorem frame_chartOn {z : Coord} (hz : z ∈ domain (chartOn U hU)) (μ : Fin 4) :
    frame (chartOn U hU) z μ = reorder (Pi.single μ 1) := by
  have h0 := (mem_domain_chartOn hz).1
  have hd : fderivWithin ℝ (coords chart ∘ param (chartOn U hU))
      (domain (chartOn U hU) ∩ param (chartOn U hU) ⁻¹' chart.source) z =
      ContinuousLinearMap.id ℝ Coord := by
    have he : EqOn (coords chart ∘ param (chartOn U hU)) id
        (domain (chartOn U hU) ∩ param (chartOn U hU) ⁻¹' chart.source) := fun w hw =>
      co_pt (mem_domain_chartOn hw.1).1
    rw [fderivWithin_congr he (co_pt h0)]
    exact fderivWithin_id (uniqueDiffOn_overlap chartOn_mem_maximalAtlas chart z ⟨hz, trivial⟩)
  refine (frame_eq_sum chartOn_mem_maximalAtlas chart_mem_maximalAtlas hz trivial μ).trans ?_
  rw [hd, Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]
  simp only [ContinuousLinearMap.id_apply, Pi.single_eq_same, one_smul]
  rw [show coords chart (param (chartOn U hU) z) = z from co_pt h0]
  exact frame_chart h0 μ

theorem gram_chartOn {z : Coord} (hz : z ∈ domain (chartOn U hU)) :
    gram metric (chartOn U hU) z = 1 := by
  rw [← gram_chart (mem_domain_chartOn hz).1]
  ext μ ν
  simp only [gram, frame_chartOn hz, frame_chart (mem_domain_chartOn hz).1]
  rfl

theorem isOrientedChart_chartOn : IsOrientedChart HalfSpace.orientation (chartOn U hU) := by
  refine ⟨chartOn_mem_maximalAtlas, fun z hz => ⟨HalfSpace.basis, fun μ => ?_, rfl⟩⟩
  rw [frame_chartOn hz]
  exact basis_apply μ

theorem isProductChart_chartOn : IsProductChart metric (chartOn U hU) := by
  refine ⟨chartOn_mem_maximalAtlas, fun z hz => ?_, fun z hz z' hz' _ => ?_⟩
  · rw [gram_chartOn hz]
    exact ⟨Matrix.one_apply_eq 3, fun a => Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne⟩
  · rw [gram_chartOn hz, gram_chartOn hz']

/-- The components of a one-form in such a chart are those in the standard one. -/
theorem component_chartOn {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (η : (x : interiorOpens Half) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) {z : Coord}
    (hz : z ∈ domain (chartOn U hU)) (μ : Fin 4) :
    component (chartOn U hU) η z μ = component chart η z μ := by
  simp only [component, frame_chartOn hz, frame_chart (mem_domain_chartOn hz).1]
  rfl

/-- The points at distance more than `√δ` from the plane `x¹ = x² = 0`. -/
def offAxis (δ : ℝ) : Set Half := {q | δ < co q 1 ^ 2 + co q 2 ^ 2}

theorem isOpen_offAxis (δ : ℝ) : IsOpen (offAxis δ) :=
  isOpen_lt continuous_const ((((continuous_apply 1).comp continuous_co).pow 2).add
    (((continuous_apply 2).comp continuous_co).pow 2))

/-- A boundary point has height zero. -/
theorem co_three_of_mem_boundary {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half) : co x 3 = 0 := by
  refine le_antisymm (le_of_not_gt fun hlt =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4) (M := Half)).notMem_of_mem_left
      ?_ hx) (co_three_nonneg x)
  have := (param_mem_interior_iff chart_mem_maximalAtlas
    (coords_mem_domain (mem_source_chart x))).2 hlt
  rwa [param_coords (mem_source_chart x)] at this

/-- A boundary point off the axis lies in such a set. -/
theorem exists_mem_offAxis {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half) (hK : x ∉ axis) :
    ∃ δ : ℝ, 0 < δ ∧ x ∈ offAxis δ := by
  have h3 : co x 3 = 0 := co_three_of_mem_boundary hx
  have hne : co x 1 ^ 2 + co x 2 ^ 2 ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    exact hK ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2, h3⟩
  have hpos : 0 < co x 1 ^ 2 + co x 2 ^ 2 := lt_of_le_of_ne (by positivity) hne.symm
  exact ⟨(co x 1 ^ 2 + co x 2 ^ 2) / 2, by linarith,
    by simp only [offAxis, mem_ofPred_eq]; linarith⟩

/-- The coframe turned by the angle of `(x¹, x²)`. -/
def angleFrame (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
    0, x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2), -(x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2));
    0, x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2), x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)]

/-- Off the axis it is smooth. -/
theorem contDiffOn_angleFrame (δ : ℝ) (hδ : 0 < δ) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => angleFrame x a b)
      (Fin.init '' domain (chartOn (offAxis δ) (isOpen_offAxis δ))) := by
  set S := Fin.init '' domain (chartOn (offAxis δ) (isOpen_offAxis δ))
  have hpos : ∀ x ∈ S, δ < x 1 ^ 2 + x 2 ^ 2 := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨h0, h⟩ := mem_domain_chartOn hz
    rw [offAxis, mem_ofPred_eq, co_pt h0] at h
    simpa [Fin.init] using h
  have hp : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun x : Fin 3 → ℝ => x k) S := fun k =>
    (contDiff_apply ℝ ℝ k).contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun x : Fin 3 → ℝ => Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) S :=
    (((hp 1).pow 2).add ((hp 2).pow 2)).sqrt fun x hx => ne_of_gt (hδ.trans (hpos x hx))
  have hr0 : ∀ x ∈ S, Real.sqrt (x 1 ^ 2 + x 2 ^ 2) ≠ 0 := fun x hx =>
    (Real.sqrt_pos.2 (hδ.trans (hpos x hx))).ne'
  fin_cases a <;> fin_cases b <;> simp [angleFrame]
  exacts [contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    (hp 1).div hr hr0, ((hp 2).div hr hr0).neg, contDiffOn_const, (hp 2).div hr hr0,
    (hp 1).div hr hr0]

/-- It is a rotation. -/
theorem angleFrame_orthogonal {x : Fin 3 → ℝ} (h : 0 < x 1 ^ 2 + x 2 ^ 2) :
    (angleFrame x).det = 1 ∧ (angleFrame x)ᵀ * angleFrame x = 1 := by
  set q := Real.sqrt (x 1 ^ 2 + x 2 ^ 2) with hq
  have hq0 : q ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have e : (x 1 / q) * (x 1 / q) + (x 2 / q) * (x 2 / q) = 1 := by
    field_simp
    rw [hq, Real.sq_sqrt h.le]
  refine ⟨?_, ?_⟩
  · simp [angleFrame, Matrix.det_fin_three, ← hq]
    linear_combination e
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [angleFrame, Matrix.mul_apply, Fin.sum_univ_three, ← hq] <;>
      first | linear_combination e | ring

/-- In the standard chart the coframe `1` is orthonormal. -/
theorem one_orthonormal {z : Coord} (hz : z ∈ domain chart) :
    0 < (1 : Matrix (Fin 3) (Fin 3) ℝ).det ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 =
      (gram metric chart z).submatrix Fin.castSucc Fin.castSucc := by
  refine ⟨by simp, ?_⟩
  ext a b
  simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]

/-- The union of one component. -/
theorem iUnion_axis : ⋃ j, (![axis] : Fin 1 → Set Half) j = axis := by
  ext q; simp

/-- The angle frame at a point of the domain over `offAxis δ` is orthonormal. -/
theorem angleFrame_orthonormal {δ : ℝ} (hδ : 0 < δ) {z : Coord}
    (hz : z ∈ domain (chartOn (offAxis δ) (isOpen_offAxis δ))) :
    0 < (angleFrame (Fin.init z)).det ∧ (angleFrame (Fin.init z))ᵀ * angleFrame (Fin.init z) =
      (gram metric (chartOn (offAxis δ) (isOpen_offAxis δ)) z).submatrix Fin.castSucc
        Fin.castSucc := by
  obtain ⟨h0', h⟩ := mem_domain_chartOn hz
  rw [offAxis, mem_ofPred_eq, co_pt h0'] at h
  obtain ⟨hd, ho⟩ := angleFrame_orthogonal (x := Fin.init z) (hδ.trans h)
  refine ⟨by rw [hd]; exact one_pos, ho.trans ?_⟩
  ext a b
  simp [gram_chartOn hz, Matrix.one_apply]

/-! ### The fields -/

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- The components `(Φ₁, Φ₂, Φ₀, Φ₃)` of the model. -/
def turnedHiggs (t : Fin 3 → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![higgs t z 1, higgs t z 2, higgs t z 0, higgs t z 3]

omit [DecidableEq n] in
theorem contDiffOn_turnedHiggs : ContDiffOn ℝ ∞ (turnedHiggs t) {z | 0 < z 3} := by
  have h := contDiffOn_pi.1 (contDiffOn_model (t := t)).2
  exact contDiffOn_pi.2 fun μ => by fin_cases μ <;> simp [turnedHiggs] <;> apply h

theorem turnedHiggs_mem (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (z : Coord)
    (μ : Fin 4) : turnedHiggs t z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  fin_cases μ <;> simp [turnedHiggs] <;> exact (model_mem ht z _).2

variable (hL : (Submodule.span ℝ (Gauge.lieAlgebra G) : Set _) ⊆ Gauge.lieAlgebra G)
  (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))

/-- The fields of the model of charge one on the half space. -/
def modelFields : Fields (bundle G) :=
  halfFields (connection t) (higgs t) contDiffOn_model.1 contDiffOn_model.2 hL
    (fun z μ => (model_mem ht z μ).1) fun z μ => (model_mem ht z μ).2

/-- The fields with the same connection and the tangential components of the one-form permuted. -/
def turnedFields : Fields (bundle G) :=
  halfFields (connection t) (turnedHiggs t) contDiffOn_model.1 contDiffOn_turnedHiggs hL
    (fun z μ => (model_mem ht z μ).1) (turnedHiggs_mem ht)

/-- **Off the axis the model is a Nahm pole up to bounded terms**, in the turned coframe. -/
theorem norm_sub_pole_le {δ : ℝ} (hδ : 0 < δ) {z : Coord} (hz : 0 < z 3)
    (hr : δ < z 1 ^ 2 + z 2 ^ 2) (μ : Fin 4) :
    ‖connection t z μ‖ ≤ (‖t 0‖ + ‖t 1‖ + ‖t 2‖) / Real.sqrt δ ∧
      ‖higgs t z μ - (Fin.snoc (fun b => ∑ a, angleFrame (Fin.init z) a b • ((z 3)⁻¹ • t a)) 0 :
        Fin 4 → Matrix n n ℂ) μ‖ ≤ (‖t 0‖ + ‖t 1‖ + ‖t 2‖) / Real.sqrt δ := by
  set r := Real.sqrt (z 1 ^ 2 + z 2 ^ 2) with hrdef
  set R := Real.sqrt (sqDist z) with hRdef
  have hd : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hr0 : Real.sqrt δ ≤ r := Real.sqrt_le_sqrt hr.le
  have hrp : 0 < r := hd.trans_le hr0
  have hrR : r ≤ R := Real.sqrt_le_sqrt (by unfold sqDist; nlinarith)
  have hyR : z 3 ≤ R :=
    (Real.sqrt_sq hz.le).ge.trans (Real.sqrt_le_sqrt (by unfold sqDist; nlinarith))
  have hRp : 0 < R := hrp.trans_le hrR
  have hR2 : sqDist z = R ^ 2 := (Real.sq_sqrt (sqDist_pos hz).le).symm
  have hRr : R ≤ r + z 3 := Real.sqrt_le_iff.2 ⟨by linarith, by
    have : r ^ 2 = z 1 ^ 2 + z 2 ^ 2 := Real.sq_sqrt (by positivity)
    unfold sqDist; nlinarith⟩
  have hx1 : |z 1| ≤ r := Real.abs_le_sqrt (by nlinarith)
  have hx2 : |z 2| ≤ r := Real.abs_le_sqrt (by nlinarith)
  have hinv : 1 / R ≤ 1 / Real.sqrt δ := one_div_le_one_div_of_le hd (hr0.trans hrR)
  have s1 : ∀ x, |x| ≤ r → |x / sqDist z| ≤ 1 / Real.sqrt δ := fun x hx => by
    refine le_trans ?_ hinv
    rw [abs_div, abs_of_pos (sqDist_pos hz), hR2, div_le_div_iff₀ (by positivity) hRp]
    nlinarith [hx.trans hrR]
  have s2 : ∀ x, |x| ≤ r →
      |x / heightDist z - (z 3)⁻¹ * (x / r)| ≤ 1 / Real.sqrt δ := fun x hx => by
    refine le_trans ?_ hinv
    have e : x / heightDist z - (z 3)⁻¹ * (x / r) = -(x / r * ((R - r) / (z 3 * R))) := by
      rw [show heightDist z = z 3 * R from rfl]
      field_simp
      ring
    rw [e, abs_neg, abs_mul, abs_div, abs_of_pos hrp, abs_of_nonneg
      (div_nonneg (by linarith) (by positivity) : 0 ≤ (R - r) / (z 3 * R))]
    calc |x| / r * ((R - r) / (z 3 * R)) ≤ 1 * (z 3 / (z 3 * R)) :=
          mul_le_mul ((div_le_one hrp).2 hx) (by gcongr; linarith)
            (div_nonneg (by linarith) (by positivity)) zero_le_one
      _ = 1 / R := by field_simp
  have sy : |z 3 / sqDist z| ≤ 1 / Real.sqrt δ := by
    refine le_trans ?_ hinv
    rw [abs_div, abs_of_pos (sqDist_pos hz), abs_of_pos hz, hR2,
      div_le_div_iff₀ (by positivity) hRp]
    nlinarith
  have hb : ∀ (c : ℝ) (a : Fin 3), |c| ≤ 1 / Real.sqrt δ → ‖c • t a‖ ≤ ‖t a‖ / Real.sqrt δ :=
    fun c a hc => by
      rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have n0 := norm_nonneg (t 0)
  have n1 := norm_nonneg (t 1)
  have n2 := norm_nonneg (t 2)
  have m0 : ‖t 0‖ / Real.sqrt δ ≤ (‖t 0‖ + ‖t 1‖ + ‖t 2‖) / Real.sqrt δ := by
    gcongr; linarith
  have hzero : 0 ≤ (‖t 0‖ + ‖t 1‖ + ‖t 2‖) / Real.sqrt δ := by positivity
  have i1 : (Fin.init z : Fin 3 → ℝ) 1 = z 1 := rfl
  have i2 : (Fin.init z : Fin 3 → ℝ) 2 = z 2 := rfl
  have m12 : ∀ c c' : ℝ, |c| ≤ 1 / Real.sqrt δ → |c'| ≤ 1 / Real.sqrt δ →
      ‖c • t 1 + c' • t 2‖ ≤ (‖t 0‖ + ‖t 1‖ + ‖t 2‖) / Real.sqrt δ := fun c c' h h' => by
    refine (norm_add_le _ _).trans ((add_le_add (hb c 1 h) (hb c' 2 h')).trans ?_)
    rw [← add_div]; gcongr; linarith
  fin_cases μ
  · refine ⟨by simpa [connection] using hzero, le_trans (le_of_eq (congrArg _ ?_))
      ((hb (z 3 / sqDist z) 0 sy).trans m0)⟩
    simp [higgs, Fin.snoc, Fin.sum_univ_three, angleFrame, add_smul]
  · refine ⟨(le_of_eq (by simp [connection])).trans ((hb _ 0 (s1 _ hx2)).trans m0),
      le_trans (le_of_eq (congrArg _ ?_)) (m12 _ _ (s2 _ hx1) (s2 _ hx2))⟩
    simp [higgs, Fin.snoc, Fin.castLT, Fin.castPred, Fin.sum_univ_three, angleFrame, i1, i2,
      ← hrdef]
    module
  · refine ⟨(le_of_eq (by simp [connection])).trans
        ((hb _ 0 (s1 _ (abs_neg (z 1) ▸ hx1))).trans m0),
      le_trans (le_of_eq (congrArg _ ?_)) (m12 (-(z 2 / heightDist z - (z 3)⁻¹ * (z 2 / r))) _
        ((abs_neg _).trans_le (s2 _ hx2)) (s2 _ hx1))⟩
    simp [higgs, Fin.snoc, Fin.castLT, Fin.castPred, Fin.sum_univ_three, angleFrame, i1, i2,
      ← hrdef]
    module
  · exact ⟨by simpa [connection] using hzero, by simpa [higgs, Fin.snoc] using hzero⟩

variable {hL ht} in
/-- The components of the model fields. -/
theorem components_modelFields {z : Coord} (hz : 0 < z 3) (i : (bundle G).ι) :
    (modelFields hL ht).connectionIn chart i z = connection t z ∧
      (modelFields hL ht).higgsIn chart i z = higgs t z :=
  components_halfFields hz i

end KapustinWitten.KnotModelOne

end
