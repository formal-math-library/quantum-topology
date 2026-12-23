/-
The chart of the cup move of a needle.
-/
import Canon.Lemmas.Skein.Wall.NeedleBox
import Canon.Lemmas.Skein.Wall.CupBox

/-!
# The chart of the cup move of a needle

The needle of size `μ` at the point `(xa, y₀, h y₀)` of a wall chart pushes a finger of the
vertical ribbon along the curve `z = h y` of the plane `x = xa` through the wall.  In the chart
`(x₀, x₁, z) ↦ (-xa x₀, h⁻¹ (h y₀ + μ ε x₁ / 2), h y₀ + μ z)` of the box of the needle the ribbon
is the standard strand beside the wall and its image under the needle is the standard finger
through the wall, so a set which meets the box in the ribbon and its image under the needle are
related as the two tangles of a cup move.

## Main results

* `Skein.KRel.IsWallChart.image_boxChart_ribbon`: the image under the chart of the box of the
  vertical ribbon of half-width `1 / 4` and slope `ε` over the curve `x₀ = X x₁`.
* `Skein.KRel.IsWallChart.exists_cupChart_needle`: the chart, the change of heights and the sign
  of the cup move of a needle, with its five clauses on sets.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- In the chart of the box of a cup move, the vertical ribbon of half-width `1 / 4` and slope
`ε` over the curve `x₀ = X x₁` of the standard box is the vertical ribbon of half-width `μ / 4`
along the curve `z = h y` over the curve `x = -xa X (2 ε (h y - zc) / μ)` of the wall chart. -/
theorem IsWallChart.image_boxChart_ribbon (hψ : IsWallChart o W e ψ) {xa zc μ : ℝ} (hμ : 0 < μ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {h hinv : ℝ → ℝ} (h1 : ∀ z, h (hinv z) = z)
    (h2 : ∀ y, hinv (h y) = y) {X : ℝ → ℝ} (hX : ∀ x, |X x| ≤ 3) :
    Prod.map (e.symm ∘ fun x : EuclideanSpace ℝ (Fin 2) =>
        !₂[-xa * x 0, hinv (zc + μ * ε * x 1 / 2)]) (fun z => zc + μ * z) ''
        ({p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 0 = X (p.1 1) ∧
          |p.2 - ε * p.1 1 / 2| ≤ 1 / 4} ∩ wallBall) =
      ψ '' {q | q 0 = -xa * X (2 * ε * (h (q 1) - zc) / μ) ∧ |h (q 1) - zc| ≤ 3 * μ / 2 ∧
        |q 2 - h (q 1)| ≤ μ / 4} := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  ext P
  constructor
  · rintro ⟨⟨x, z⟩, ⟨⟨hx0, hxz⟩, hx, hz⟩, rfl⟩
    rw [hψ.prodMap_symm_comp]
    have e1 : 2 * ε * (zc + μ * ε * x 1 / 2 - zc) / μ = x 1 := by
      have : 2 * ε * (zc + μ * ε * x 1 / 2 - zc) / μ = ε * ε * x 1 := by
        field_simp
        ring
      rw [this, hεε, one_mul]
    refine mem_image_of_mem ψ ⟨?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, e1]
      exact congrArg (fun t => -xa * t) hx0
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h1]
      rw [add_sub_cancel_left, abs_div, abs_mul, abs_mul, abs_of_pos hμ, hεabs, mul_one, abs_two]
      have := hx 1
      nlinarith
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
        Matrix.cons_val_zero, h1]
      have e3 : zc + μ * z - (zc + μ * ε * x 1 / 2) = μ * (z - ε * x 1 / 2) := by ring
      rw [e3, abs_mul, abs_of_pos hμ]
      nlinarith
  · rintro ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩
    set x₁ : ℝ := 2 * ε * (h (q 1) - zc) / μ with hx₁
    have e1 : zc + μ * ε * x₁ / 2 = h (q 1) := by
      have : μ * ε * x₁ / 2 = ε * ε * (h (q 1) - zc) := by
        rw [hx₁]
        field_simp
      rw [this, hεε]
      ring
    have e2 : zc + μ * ((q 2 - zc) / μ) = q 2 := by
      have : μ * ((q 2 - zc) / μ) = q 2 - zc := by field_simp
      rw [this]
      ring
    have hx₁abs : |x₁| ≤ 3 := by
      rw [hx₁, abs_div, abs_of_pos hμ, div_le_iff₀ hμ, abs_mul, abs_mul, abs_two, hεabs]
      linarith
    have hzc : |q 2 - zc| ≤ 3 * μ := by
      have h5 : |q 2 - zc| ≤ |q 2 - h (q 1)| + |h (q 1) - zc| := by
        have := abs_add_le (q 2 - h (q 1)) (h (q 1) - zc)
        rwa [sub_add_sub_cancel] at this
      linarith
    refine ⟨(!₂[X x₁, x₁], (q 2 - zc) / μ), ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
    · show |(q 2 - zc) / μ - ε * x₁ / 2| ≤ 1 / 4
      have e4 : (q 2 - zc) / μ - ε * x₁ / 2 = (q 2 - h (q 1)) / μ := by
        have : ε * x₁ / 2 = ε * ε * (h (q 1) - zc) / μ := by
          rw [hx₁]
          field_simp
        rw [this, hεε]
        field_simp
        ring
      rw [e4, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
      linarith
    · intro k
      fin_cases k
      · exact hX x₁
      · exact hx₁abs
    · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
      exact hzc
    · rw [hψ.prodMap_symm_comp]
      congr 1
      ext i
      fin_cases i
      · simpa using hq0.symm
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [e1, h2]
      · simpa using e2

/-- **The chart of the cup move of a needle.**  Let `Ξ` be the needle of size `μ` at the point
`(xa, y₀, h y₀)` of a wall chart, and `B` a set which meets the image of the box of the needle
exactly in the vertical ribbon of half-width `μ / 4` along the curve `z = h y` of the plane
`x = xa`, and has no point over the component of the wall through the chart with height in
`[h y₀ - μ, h y₀ + μ]`.  Then `B` and `Ξ '' B` satisfy the five clauses on sets of a cup move
through the wall (`Skein.StatedTangle.IsWallCupMove`): in the chart of the box, `B` is the
standard strand beside the wall and `Ξ '' B` the standard finger through the wall. -/
theorem IsWallChart.exists_cupChart_needle (hψ : IsWallChart o W e ψ) {xa : ℝ} (hxa : xa ≠ 0)
    {h χ : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ∀ y, deriv h y ≠ 0) (hhsurj : Surjective h)
    (hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {y₀ μ : ℝ} (hμ : 0 < μ)
    (hχ1 : ∀ y, |h y - h y₀| < μ / 2 → χ y = 1) {Ξ : S × ℝ → S × ℝ}
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - h y₀) / μ) χ
      fun z => heightCut ((z - h y₀) / μ)) q))
    (hΞ' : ∀ x, x ∉ range ψ → Ξ x = x) {B : Set (S × ℝ)}
    (hB : B ∩ ψ '' needleBox xa h (h y₀) μ =
      ψ '' {q | q 0 = xa ∧ |h (q 1) - h y₀| ≤ 3 * μ / 2 ∧ |q 2 - h (q 1)| ≤ μ / 4})
    (hgap : ∀ p ∈ B, p.1 ∈ connectedComponentIn W (e.symm 0) →
      p.2 ∉ Icc (h y₀ - μ) (h y₀ + μ)) :
    ∃ (ψ₂ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ) (ε : ℝ),
      IsOrientedWallDisc o W ψ₂ ∧ IsHeightChange f ∧ (ε = 1 ∨ ε = -1) ∧
      B ∩ Prod.map ψ₂ f '' wallBall = Prod.map ψ₂ f '' (wallStrand ε ∩ wallBall) ∧
      Ξ '' B ∩ Prod.map ψ₂ f '' wallBall = Prod.map ψ₂ f '' (wallFinger ε ∩ wallBall) ∧
      B \ Prod.map ψ₂ f '' wallBall = Ξ '' B \ Prod.map ψ₂ f '' wallBall ∧
      ∀ p ∈ B, p.1 ∈ connectedComponentIn W (ψ₂ 0) → p.2 ∉ f '' Icc (-1) 1 := by
  obtain ⟨hinv, εh, hεh, hinvs, h1, h2, -, hdinv⟩ := exists_contDiff_inverse hh hh' hhsurj
  -- the sign of the chart
  obtain ⟨ε, hε, hεpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < -xa * εh * ε := by
    rcases hεh with rfl | rfl
    · rcases lt_or_gt_of_ne hxa with hx | hx
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    · rcases lt_or_gt_of_ne hxa with hx | hx
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- the chart of the box
  have hGs : ContDiff ℝ ∞ fun x₁ : ℝ => hinv (h y₀ + μ * ε * x₁ / 2) :=
    hinvs.comp (by fun_prop)
  have hG' : ∀ x, 0 < -xa * deriv (fun x₁ : ℝ => hinv (h y₀ + μ * ε * x₁ / 2)) x := by
    intro x
    have hin : HasDerivAt (fun x₁ : ℝ => h y₀ + μ * ε * x₁ / 2) (μ * ε / 2) x := by
      have h3 := (((hasDerivAt_id x).const_mul (μ * ε)).div_const 2).const_add (h y₀)
      simpa using h3
    have hout : HasDerivAt hinv (deriv hinv (h y₀ + μ * ε * x / 2)) (h y₀ + μ * ε * x / 2) :=
      (hinvs.differentiable (by simp) _).hasDerivAt
    have hcomp : HasDerivAt (fun x₁ : ℝ => hinv (h y₀ + μ * ε * x₁ / 2))
        (deriv hinv (h y₀ + μ * ε * x / 2) * (μ * ε / 2)) x := hout.comp x hin
    rw [hcomp.deriv]
    have h3 := hdinv (h y₀ + μ * ε * x / 2)
    have h4 := mul_pos (mul_pos hεpos h3) hμ
    rcases hεh with rfl | rfl <;> nlinarith
  have hbox := hψ.image_wallBall_boxChart (xa := xa) (zc := h y₀) hxa hμ hε h1 h2
  have hXs : ∀ x : ℝ, |(-1 : ℝ)| ≤ 3 := fun _ => by norm_num
  have hXf : ∀ x : ℝ, |2 * Real.smoothTransition (1 - x * x) - 1| ≤ 3 := fun x => by
    have h3 := Real.smoothTransition.nonneg (1 - x * x)
    have h4 := Real.smoothTransition.le_one (1 - x * x)
    rw [abs_le]
    constructor <;> linarith
  have hstrand := hψ.image_boxChart_ribbon (xa := xa) (zc := h y₀) hμ hε h1 h2
    (X := fun _ => -1) hXs
  have hfinger := hψ.image_boxChart_ribbon (xa := xa) (zc := h y₀) hμ hε h1 h2
    (X := fun x => 2 * Real.smoothTransition (1 - x * x) - 1) hXf
  -- the needle on the ribbon
  have hrib : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = xa → |q 2 - h (q 1)| ≤ μ / 4 →
      Ξ (ψ q) = ψ !₂[(1 - 2 * hill (2 * (h (q 1) - h y₀) / μ)) * xa, q 1, q 2] := by
    intro q hq0 hq2
    have h3 := needle_ribbon (ψ := ψ) (Ξ := Ξ) (y := q 1) (z := q 2) hxa hμ hΞ (hχ1 (q 1))
      (by linarith)
    rw [← hq0, ← eq_vec3 q] at h3
    rw [h3, hq0]
  have hmem := fun x : S × ℝ => needle_mem_iff (x := x) hxa hμ hχ01 hΞ hΞ'
  refine ⟨e.symm ∘ fun x : EuclideanSpace ℝ (Fin 2) =>
      !₂[-xa * x 0, hinv (h y₀ + μ * ε * x 1 / 2)], fun z => h y₀ + μ * z, ε,
    hψ.isOrientedWallDisc_box hGs hG', ⟨by fun_prop, fun z => ?_⟩, hε, ?_, ?_, ?_, ?_⟩
  · have h3 : HasDerivAt (fun z : ℝ => h y₀ + μ * z) (μ * 1) z :=
      ((hasDerivAt_id z).const_mul μ).const_add (h y₀)
    rw [h3.deriv, mul_one]
    exact hμ
  · -- the strand
    rw [hbox, hB]
    refine Eq.trans ?_ hstrand.symm
    congr 1
    ext q
    simp only [mem_ofPred_eq, mul_neg, mul_one, neg_neg]
  · -- the finger
    rw [hbox]
    refine Eq.trans ?_ hfinger.symm
    ext P
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hP⟩
      have hb' : b ∈ B ∩ ψ '' needleBox xa h (h y₀) μ := ⟨hb, (hmem b).1 hP⟩
      rw [hB] at hb'
      obtain ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩ := hb'
      rw [hrib q hq0 hq2]
      refine mem_image_of_mem ψ ⟨?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h5 : 2 * ε * (h (q 1) - h y₀) / μ * (2 * ε * (h (q 1) - h y₀) / μ) =
            2 * (h (q 1) - h y₀) / μ * (2 * (h (q 1) - h y₀) / μ) := by
          have : 2 * ε * (h (q 1) - h y₀) / μ * (2 * ε * (h (q 1) - h y₀) / μ) =
              ε * ε * (2 * (h (q 1) - h y₀) / μ * (2 * (h (q 1) - h y₀) / μ)) := by ring
          rw [this, hεε, one_mul]
        rw [h5, hill]
        ring
      · simpa using hq1
      · simpa using hq2
    · rintro ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩
      have hq' : ψ !₂[xa, q 1, q 2] ∈ B ∩ ψ '' needleBox xa h (h y₀) μ := by
        rw [hB]
        exact mem_image_of_mem ψ ⟨by simp, by simpa using hq1, by simpa using hq2⟩
      have h6 : Ξ (ψ !₂[xa, q 1, q 2]) = ψ q := by
        rw [hrib _ (by simp) (by simpa using hq2)]
        congr 1
        have h5 : 2 * ε * (h (q 1) - h y₀) / μ * (2 * ε * (h (q 1) - h y₀) / μ) =
            2 * (h (q 1) - h y₀) / μ * (2 * (h (q 1) - h y₀) / μ) := by
          have : 2 * ε * (h (q 1) - h y₀) / μ * (2 * ε * (h (q 1) - h y₀) / μ) =
              ε * ε * (2 * (h (q 1) - h y₀) / μ * (2 * (h (q 1) - h y₀) / μ)) := by ring
          rw [this, hεε, one_mul]
        have h7 : (1 - 2 * hill (2 * (h (q 1) - h y₀) / μ)) * xa = q 0 := by
          rw [hq0, h5, hill]
          ring
        ext i
        fin_cases i
        · simpa using h7
        · simp
        · simp
      rw [← h6]
      exact ⟨mem_image_of_mem Ξ hq'.1, (hmem _).2 hq'.2⟩
  · -- outside the box
    rw [hbox]
    ext P
    constructor
    · rintro ⟨hP, hPb⟩
      exact ⟨⟨P, hP, needle_of_notMem hxa hμ hΞ hΞ' hPb⟩, hPb⟩
    · rintro ⟨⟨b, hb, rfl⟩, hPb⟩
      have hb' : b ∉ ψ '' needleBox xa h (h y₀) μ := fun hb' => hPb ((hmem b).2 hb')
      rw [needle_of_notMem hxa hμ hΞ hΞ' hb'] at hPb ⊢
      exact ⟨hb, hPb⟩
  · -- the gap of the heights
    rintro p hp hpc ⟨z, hz, hpz⟩
    have h8 : (e.symm ∘ fun x : EuclideanSpace ℝ (Fin 2) =>
        !₂[-xa * x 0, hinv (h y₀ + μ * ε * x 1 / 2)]) 0 =
        e.symm !₂[-xa * (0 : EuclideanSpace ℝ (Fin 2)) 0,
          hinv (h y₀ + μ * ε * (0 : EuclideanSpace ℝ (Fin 2)) 1 / 2)] := rfl
    rw [h8, hψ.connectedComponentIn_symm_eq (by simp)] at hpc
    refine hgap p hp hpc ⟨?_, ?_⟩
    · rw [← hpz]
      nlinarith [hz.1]
    · rw [← hpz]
      nlinarith [hz.2]

end Skein.KRel
