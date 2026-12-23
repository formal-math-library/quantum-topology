/-
Affine charts of the triangles of a square.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.Shift
import Canon.Lemmas.Topology.LocalDegree
import Canon.Triangulation.PositiveOrdering

/-!
# Charts of the triangles of a square

The square is cut by either diagonal in two triangles, the second of which is the opposite of the
first.  A map of the plane fixed outside the square, read from a triangle of one cut to a triangle
of the other, has positive determinant far away and carries an inner point to an inner one for
one of the two triangles of the other cut.

## Main results

* `exists_chart_motion`: the map read in the charts.
-/

open Set Filter Function TriangulationB
open scoped Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The linear part of the chart of the triangle `adc`. -/
def cornerMap : E2 →L[ℝ] E2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 1; -1, 1]

/-- The linear part of the coordinates of the triangle `abc`. -/
def upperMap : E2 →L[ℝ] E2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 / 2 : ℝ), -1 / 2; 0, 1]

/-- The place of the point with coordinates `t` in the triangle `adc`. -/
def cornerChart (t : E2) : E2 :=
  WithLp.toLp 2 ![-1, 0] + cornerMap t

/-- The coordinates in the triangle `abc` of a place. -/
def upperChart (z : E2) : E2 :=
  WithLp.toLp 2 ![1 / 2, 0] + upperMap z

theorem cornerChart_apply (t : E2) :
    cornerChart t 0 = t 0 + t 1 - 1 ∧ cornerChart t 1 = t 1 - t 0 := by
  constructor <;> simp [cornerChart, cornerMap, Matrix.mulVec, dotProduct]
  all_goals ring

theorem upperChart_apply (z : E2) :
    upperChart z 0 = (z 0 - z 1 + 1) / 2 ∧ upperChart z 1 = z 1 := by
  constructor <;> simp [upperChart, upperMap, Matrix.mulVec, dotProduct]
  all_goals ring

theorem det_cornerMap : LinearMap.det cornerMap.toLinearMap = 2 := by
  refine (Matrix.det_toEuclideanCLM _).trans ?_
  norm_num [Matrix.det_fin_two]

theorem det_upperMap : LinearMap.det upperMap.toLinearMap = 1 / 2 := by
  refine (Matrix.det_toEuclideanCLM _).trans ?_
  norm_num [Matrix.det_fin_two]

/-- An inner place of the square is in the open triangle `abc` if it is above the diagonal. -/
theorem upperChart_mem {z : E2} (hz : squareNorm z < 1) (h : 0 < z 1) :
    upperChart z ∈ openSimplex 2 := by
  obtain ⟨h0, h1⟩ := upperChart_apply z
  unfold squareNorm at hz
  have := neg_abs_le (z 0)
  have := le_abs_self (z 0)
  have := le_abs_self (z 1)
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, h0]; linarith
    · simpa [h1] using h
  · rw [Fin.sum_univ_two, h0, h1]
    linarith

/-- The chart of `adc` sends the open simplex inside the square. -/
theorem squareNorm_cornerChart {t : E2} (ht : t ∈ openSimplex 2) :
    squareNorm (cornerChart t) < 1 := by
  obtain ⟨h0, h1⟩ := cornerChart_apply t
  have hs := ht.2
  rw [Fin.sum_univ_two] at hs
  have := ht.1 0
  have := ht.1 1
  unfold squareNorm
  rw [h0, h1, abs_of_neg (by linarith)]
  rcases abs_cases (t 1 - t 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- **A map of the square in the charts.**  Let `m` be injective, fixed outside the square and
move some place of every open set off the horizontal line.  From the triangle `adc`, or its
opposite, to one of `abc` and its opposite it reads as an injective map with a positive
determinant somewhere, which carries some inner point to an inner one. -/
theorem exists_chart_motion {m : E2 → E2} (hc : Continuous m) (hi : Injective m)
    (hout : ∀ z, 1 < squareNorm z → m z = z)
    (hin : ∀ z, squareNorm z < 1 → squareNorm (m z) < 1)
    (hoff : ∀ O : Set E2, IsOpen O → O.Nonempty → ∃ z ∈ O, m z 1 ≠ 0)
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ M : E2 → E2, (∀ t, M t = upperChart (ε • m (δ • cornerChart t))) ∧
      Continuous M ∧ Injective M ∧
      (∃ (z : E2) (B : E2 →L[ℝ] E2), HasFDerivAt M B z ∧ 0 < LinearMap.det B.toLinearMap) ∧
      ∃ q ∈ openSimplex 2, M q ∈ openSimplex 2 := by
  have hnorm : ∀ z : E2, squareNorm (δ • z) = squareNorm z := fun z => by
    rcases hδ with rfl | rfl <;> simp [squareNorm]
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  have hcc : Continuous cornerChart := continuous_const.add cornerMap.continuous
  have hcu : Continuous upperChart := continuous_const.add upperMap.continuous
  have hbij : ∀ {L : E2 →L[ℝ] E2}, LinearMap.det L.toLinearMap ≠ 0 → Injective L := fun h =>
    (LinearMap.equivOfDetNeZero _ h).injective
  have hci : Injective cornerChart := (add_right_injective _).comp
    (hbij (by rw [det_cornerMap]; norm_num))
  have hui : Injective upperChart := (add_right_injective _).comp
    (hbij (by rw [det_upperMap]; norm_num))
  -- a place off the line
  obtain ⟨q, hq, hq1⟩ : ∃ q ∈ openSimplex 2, m (δ • cornerChart q) 1 ≠ 0 := by
    have hcont : Continuous fun t => δ • cornerChart t := hcc.const_smul δ
    have hopen : IsOpen ((fun t => δ • cornerChart t) '' (openSimplex 2 : Set E2)) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (openSimplex 2).isOpen hcont.continuousOn
        ((smul_right_injective E2 hδ0).comp hci).injOn
    obtain ⟨_, ⟨q, hq, rfl⟩, hq1⟩ := hoff _ hopen ⟨_, mem_image_of_mem _
      (show (WithLp.toLp 2 fun _ : Fin 2 => (1 / 4 : ℝ)) ∈ openSimplex 2 from
        ⟨fun i => by norm_num, by norm_num [Fin.sum_univ_two]⟩)⟩
    exact ⟨q, hq, hq1⟩
  have hqn : squareNorm (m (δ • cornerChart q)) < 1 :=
    hin _ (by rw [hnorm]; exact squareNorm_cornerChart hq)
  obtain ⟨ε, hε, hεq⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * m (δ • cornerChart q) 1 :=
    hq1.lt_or_gt.elim (fun h => ⟨-1, Or.inr rfl, by linarith⟩) fun h => ⟨1, Or.inl rfl, by linarith⟩
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε, hε, fun t => upperChart (ε • m (δ • cornerChart t)), fun _ => rfl,
    hcu.comp ((hc.comp (hcc.const_smul δ)).const_smul ε),
    hui.comp ((smul_right_injective E2 hε0).comp
      (hi.comp ((smul_right_injective E2 hδ0).comp hci))), ?_, q, hq, upperChart_mem ?_ ?_⟩
  · refine ⟨WithLp.toLp 2 ![5, 5], upperMap.comp (ε • δ • cornerMap), ?_, ?_⟩
    · have hfar : ∀ᶠ t in 𝓝 (WithLp.toLp 2 ![(5 : ℝ), 5] : E2),
          1 < squareNorm (δ • cornerChart t) := by
        simp only [hnorm]
        refine (isOpen_lt continuous_const ?_).mem_nhds ?_
        · unfold squareNorm
          fun_prop (disch := exact hcc)
        · obtain ⟨h0, h1⟩ := cornerChart_apply (WithLp.toLp 2 ![5, 5])
          simp [squareNorm, h0, h1]
          norm_num
      have hlin : HasFDerivAt (fun t => upperChart (ε • δ • cornerChart t))
          (upperMap.comp (ε • δ • cornerMap)) (WithLp.toLp 2 ![5, 5]) :=
        have hu : ∀ z, HasFDerivAt upperChart upperMap z := fun z =>
          upperMap.hasFDerivAt.const_add _
        have hk : ∀ z, HasFDerivAt cornerChart cornerMap z := fun z =>
          cornerMap.hasFDerivAt.const_add _
        (hu _).comp _ (((hk _).const_smul δ).const_smul ε)
      refine hlin.congr_of_eventuallyEq (hfar.mono fun t ht => ?_)
      show upperChart (ε • m _) = _
      rw [hout _ ht]
    · rw [show (upperMap.comp (ε • δ • cornerMap)).toLinearMap =
        upperMap.toLinearMap ∘ₗ ((ε * δ) • cornerMap.toLinearMap) from
          LinearMap.ext fun v => by simp [mul_smul], LinearMap.det_comp, LinearMap.det_smul,
        det_upperMap, det_cornerMap]
      have : 0 < (ε * δ) ^ Module.finrank ℝ E2 := by
        rw [finrank_euclideanSpace_fin]
        positivity
      linarith
  · rcases hε with rfl | rfl <;> simpa [squareNorm] using hqn
  · simpa using hεq

end ShortProofs.TuraevViroExtended
