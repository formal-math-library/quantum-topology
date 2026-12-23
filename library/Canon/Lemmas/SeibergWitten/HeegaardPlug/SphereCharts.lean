/-
Coordinates of the three-sphere along its lines.
-/
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Skeleton

/-!
# Coordinates of the three-sphere

The lines of the three-sphere about that of a point are coordinates, and so are those about that of
the antipodal point.

## Main results

* `SeibergWitten.HeegaardPlug.exists_sphereChart`: coordinates from formulas.
* `SeibergWitten.HeegaardPlug.exists_boxChart`: the lines about that of a point.
-/

open Complex Filter Function Manifold Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A map with a left inverse gives coordinates of the three-sphere. -/
theorem exists_sphereChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = 3)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 4) → F} {g : F → EuclideanSpace ℝ (Fin 4)}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ U, DifferentiableAt ℝ g (f x))
    (hgf : ∀ x ∈ U, g (f x) = x) :
    ∃ P : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F,
      IsSmoothChart (𝓡 3) 𝓘(ℝ, F) P ∧ P.source = U ∧ ∀ x, P x = f x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))).2
    zero_le_one |>.to_subtype
  obtain ⟨P, hP, hPs, hPf⟩ := exists_isSmoothChart (I := 𝓡 3) (I' := 𝓘(ℝ, F))
    (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f x) hU
    (fun x h y h' hxy => Subtype.ext (by
      rw [← hgf x h, ← hgf y h']
      exact congrArg g hxy)) fun x h => by
      have hf' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : x ∈ U) : ContMDiffAt (𝓡 3)
          𝓘(ℝ, F) ∞ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f x) x :=
        (hf x h).contMDiffAt.comp x contMDiff_coe_sphere.contMDiffAt
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (eventually_of_mem (hU.mem_nhds h) fun y => hf') ?_
      have h1 : (g ∘ fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f x) =ᶠ[𝓝 x]
          Subtype.val := eventually_of_mem (hU.mem_nhds h) hgf
      have h2 : Injective (mfderiv (𝓡 3) 𝓘(ℝ, F)
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f x) x) := by
        refine .of_comp (f := mfderiv 𝓘(ℝ, F) (𝓡 4) g (f x)) ?_
        rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp x (hg x h).mdifferentiableAt
          ((hf' h).mdifferentiableAt (by simp)), h1.mfderiv_eq]
        exact injective_mvfderiv_subtypeVal_sphere x
      exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (show
        EuclideanSpace ℝ (Fin 3) →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) _ x).toLinearMap)
          (by rw [hF, finrank_euclideanSpace_fin])).1 h2⟩
  exact ⟨P, hP, hPs, congrFun hPf⟩

/-- The coordinates of a point of the three-sphere with respect to the lines about that of a
point. -/
private def boxCoordinates (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℝ :=
  ((√(1 - x 0 ^ 2) + x 3)⁻¹ • equivRealProdCLM.symm (x 1, x 2), sphereTime x)

/-- The time of a line. -/
theorem sphereTime_boxPoint (q : ℂ × ℝ) : sphereTime (boxPoint q) = q.2 := by
  change 3 / 2 - 5 / 2 * ((3 - 2 * q.2) / 5) = q.2
  ring

/-- The time of a line about the antipodal one. -/
theorem sphereTime_tubePoint (q : ℂ × ℝ) : sphereTime (tubePoint q) = q.2 :=
  sphereTime_boxPoint q

private theorem exists_boxPoint_eq {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 4) : ∃ r > 0,
    boxPoint q = !₂[(3 - 2 * q.2) / 5, r * (2 * q.1.re), r * (2 * q.1.im), r * (1 - ‖q.1‖ ^ 2)] ∧
      (r * (1 + ‖q.1‖ ^ 2)) ^ 2 = 1 - ((3 - 2 * q.2) / 5) ^ 2 := by
  have h : 0 < (q.2 + 1) * (4 - q.2) := mul_pos (by linarith [hq.1]) (by linarith [hq.2])
  refine ⟨_, by positivity, rfl, ?_⟩
  rw [div_mul_cancel₀ _ (by positivity), mul_pow, Real.sq_sqrt h.le]
  ring

private theorem norm_boxPoint {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 4) : ‖boxPoint q‖ = 1 := by
  obtain ⟨r, hr, h, h1⟩ := exists_boxPoint_eq hq
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, h, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  have h2 : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  linear_combination h1 - 4 * r ^ 2 * h2

private theorem boxCoordinates_boxPoint {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 4) :
    0 < √(1 - boxPoint q 0 ^ 2) + boxPoint q 3 ∧ boxCoordinates (boxPoint q) = q := by
  obtain ⟨r, hr, h, h1⟩ := exists_boxPoint_eq hq
  have h2 : √(1 - boxPoint q 0 ^ 2) + boxPoint q 3 = 2 * r := by
    rw [h]
    change √(1 - ((3 - 2 * q.2) / 5) ^ 2) + r * (1 - ‖q.1‖ ^ 2) = _
    rw [← h1, Real.sqrt_sq (by positivity)]
    ring
  refine ⟨h2 ▸ by positivity, Prod.ext ?_ (sphereTime_boxPoint q)⟩
  rw [boxCoordinates, h2, h]
  refine Complex.ext ?_ ?_ <;> simp <;> field_simp

private theorem sqrt_sphereTime (x : EuclideanSpace ℝ (Fin 4)) :
    √((sphereTime x + 1) * (4 - sphereTime x)) = 5 / 2 * √(1 - x 0 ^ 2) := by
  rw [sphereTime, show (3 / 2 - 5 / 2 * x 0 + 1) * (4 - (3 / 2 - 5 / 2 * x 0)) =
    (5 / 2) ^ 2 * (1 - x 0 ^ 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private theorem boxPoint_boxCoordinates {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (h : 0 < √(1 - x 0 ^ 2) + x 3) :
    0 < 1 - x 0 ^ 2 ∧ boxPoint (boxCoordinates x) = x := by
  have h1 := EuclideanSpace.real_norm_sq_eq x
  rw [hx, Fin.sum_univ_four] at h1
  have h2 : 0 < 1 - x 0 ^ 2 := by
    by_contra h2
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 h2), zero_add] at h
    nlinarith
  have h3 := Real.sq_sqrt h2.le
  have h4 := Real.sqrt_pos.2 h2
  have h6 : (boxCoordinates x).1.re = (√(1 - x 0 ^ 2) + x 3)⁻¹ * x 1 := Complex.smul_re _ _
  have h7 : (boxCoordinates x).1.im = (√(1 - x 0 ^ 2) + x 3)⁻¹ * x 2 := Complex.smul_im _ _
  have h8 : ‖(boxCoordinates x).1‖ ^ 2 =
      (√(1 - x 0 ^ 2) - x 3) / (√(1 - x 0 ^ 2) + x 3) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h6, h7]
    field_simp
    linear_combination -h1 - h3
  have h9 : 2 / 5 * √((sphereTime x + 1) * (4 - sphereTime x)) /
      (1 + ‖(boxCoordinates x).1‖ ^ 2) = (√(1 - x 0 ^ 2) + x 3) / 2 := by
    rw [sqrt_sphereTime, h8, show 1 + (√(1 - x 0 ^ 2) - x 3) / (√(1 - x 0 ^ 2) + x 3) =
      2 * √(1 - x 0 ^ 2) / (√(1 - x 0 ^ 2) + x 3) by field_simp; ring]
    field_simp
  refine ⟨h2, ?_⟩
  ext i
  fin_cases i
  · change (3 - 2 * sphereTime x) / 5 = x 0
    rw [sphereTime]
    ring
  · refine (congrArg (· * (2 * (boxCoordinates x).1.re)) h9).trans ?_
    simp only [h6]
    field_simp
    rfl
  · refine (congrArg (· * (2 * (boxCoordinates x).1.im)) h9).trans ?_
    simp only [h7]
    field_simp
    rfl
  · refine (congrArg (· * (1 - ‖(boxCoordinates x).1‖ ^ 2)) h9).trans ?_
    simp only [h8]
    field_simp
    change _ = _ * x 3
    ring

private theorem contDiffAt_boxCoordinates {x : EuclideanSpace ℝ (Fin 4)} (h0 : 1 - x 0 ^ 2 ≠ 0)
    (h : √(1 - x 0 ^ 2) + x 3 ≠ 0) : ContDiffAt ℝ ∞ boxCoordinates x := by
  unfold boxCoordinates sphereTime
  fun_prop (disch := assumption)

private theorem differentiableAt_boxPoint {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 4) :
    DifferentiableAt ℝ boxPoint q := by
  have h : (q.2 + 1) * (4 - q.2) ≠ 0 :=
    (mul_pos (by linarith [hq.1]) (by linarith [hq.2])).ne'
  have h1 : 1 + ‖q.1‖ ^ 2 ≠ 0 := by positivity
  have h2 : DifferentiableAt ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2) q := differentiableAt_fst.norm_sq ℝ
  have h3 : DifferentiableAt ℝ (fun q : ℂ × ℝ => q.1.re) q := reCLM.differentiableAt.comp q
    differentiableAt_fst
  have h4 : DifferentiableAt ℝ (fun q : ℂ × ℝ => q.1.im) q := imCLM.differentiableAt.comp q
    differentiableAt_fst
  have h5 : DifferentiableAt ℝ
      (fun q : ℂ × ℝ => 2 / 5 * √((q.2 + 1) * (4 - q.2)) / (1 + ‖q.1‖ ^ 2)) q := by
    fun_prop (disch := assumption)
  have h6 : DifferentiableAt ℝ (fun q : ℂ × ℝ => (3 - 2 * q.2) / 5) q := by fun_prop
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h6, h5.mul (h3.const_mul 2), h5.mul (h4.const_mul 2), h5.mul (h2.const_sub 1)]

/-- The lines of the three-sphere about that of a point are coordinates. -/
theorem exists_boxChart : ∃ β : OpenPartialHomeomorph (ℂ × ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β ∧ β.source = univ ×ˢ Ioo (-1) 4 ∧
      ∀ q ∈ β.source, (β q : EuclideanSpace ℝ (Fin 4)) = boxPoint q := by
  have hU : IsOpen {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 < √(1 - (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2) + (x : EuclideanSpace ℝ (Fin 4)) 3} :=
    isOpen_lt continuous_const (by fun_prop)
  have hx (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    norm_eq_of_mem_sphere x
  have ht {x : EuclideanSpace ℝ (Fin 4)} (h : 0 < 1 - x 0 ^ 2) :
      (boxCoordinates x).2 ∈ Ioo (-1 : ℝ) 4 := by
    have h1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (sub_pos.1 h))
    change 3 / 2 - 5 / 2 * x 0 ∈ _
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨P, hP, hPs, hPf⟩ := exists_sphereChart (by simp [Complex.finrank_real_complex]) hU
    (fun x h => contDiffAt_boxCoordinates (boxPoint_boxCoordinates (hx x) h).1.ne' (ne_of_gt h))
    (fun x h => differentiableAt_boxPoint (ht (boxPoint_boxCoordinates (hx x) h).1))
    fun x h => (boxPoint_boxCoordinates (hx x) h).2
  have h1 {q} (hq : q ∈ P.target) : boxCoordinates (P.symm q) = q ∧
      0 < 1 - (P.symm q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 ∧
        boxPoint (boxCoordinates (P.symm q)) = P.symm q :=
    ⟨(hPf _).symm.trans (P.right_inv hq),
      boxPoint_boxCoordinates (hx _) (hPs.subset (P.map_target hq))⟩
  refine ⟨P.symm, ⟨hP.contMDiffOn_symm, hP.contMDiffOn⟩,
    subset_antisymm (fun q hq => ⟨mem_univ _, (h1 hq).1 ▸ ht (h1 hq).2.1⟩) fun q hq => ?_,
    fun q hq => (h1 hq).2.2.symm.trans (congrArg boxPoint (h1 hq).1)⟩
  obtain ⟨h2, h3⟩ := boxCoordinates_boxPoint hq.2
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨boxPoint q, mem_sphere_zero_iff_norm.2 (norm_boxPoint hq.2)⟩
  exact ((hPf x).trans h3) ▸ P.map_source (hPs.superset h2)

/-- The lines about that of a point are those about that of the antipodal one. -/
theorem boxPoint_inv {w : ℂ} (hw : w ≠ 0) (t : ℝ) : boxPoint (w⁻¹, t) = tubePoint (w, t) := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h (z : ℝ) : 2 / 5 * √((t + 1) * (4 - t)) / (1 + ‖w⁻¹‖ ^ 2) * z =
      2 / 5 * √((t + 1) * (4 - t)) / (1 + ‖w‖ ^ 2) * (‖w‖ ^ 2 * z) := by
    rw [norm_inv]
    field_simp
    ring
  ext i
  fin_cases i
  · rfl
  · refine (h _).trans (congrArg _ ?_)
    simp only [Complex.inv_re, Complex.normSq_eq_norm_sq]
    field_simp
  · refine (h _).trans ((congrArg _ ?_).trans (mul_neg _ _))
    simp only [Complex.inv_im, Complex.normSq_eq_norm_sq]
    field_simp
  · refine (h _).trans (congrArg _ ?_)
    simp only [norm_inv]
    field_simp

/-- The lines about those of two antipodal points cover the sphere without its poles. -/
theorem exists_boxPoint_or_tubePoint {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (ht : sphereTime x ∈ Ioo (-1) 4) {r : ℝ} (hr : 0 < r) :
    (∃ z ∈ closedBall (0 : ℂ) r, boxPoint (z, sphereTime x) = x) ∨
      ∃ w ∈ ball (0 : ℂ) r⁻¹, tubePoint (w, sphereTime x) = x := by
  rcases lt_or_ge 0 (√(1 - x 0 ^ 2) + x 3) with h | h
  · have h1 := (boxPoint_boxCoordinates hx h).2
    rcases le_or_gt ‖(boxCoordinates x).1‖ r with h2 | h2
    · exact .inl ⟨_, mem_closedBall_zero_iff.2 h2, h1⟩
    · have h3 : (boxCoordinates x).1 ≠ 0 := norm_pos_iff.1 (hr.trans h2)
      refine .inr ⟨(boxCoordinates x).1⁻¹, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_inv]
        exact inv_strictAnti₀ hr h2
      · rw [← boxPoint_inv (inv_ne_zero h3), inv_inv]
        exact h1
  · have h1 := EuclideanSpace.real_norm_sq_eq x
    rw [hx, Fin.sum_univ_four] at h1
    have h2 : 0 < 1 - x 0 ^ 2 := by
      rw [sphereTime] at ht
      nlinarith [ht.1, ht.2]
    have h3 := Real.sq_sqrt h2.le
    have h4 := Real.sqrt_nonneg (1 - x 0 ^ 2)
    have h5 : x 1 ^ 2 + x 2 ^ 2 ≤ 0 := by nlinarith
    have h6 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h7 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h8 : x 3 = -√(1 - x 0 ^ 2) := by nlinarith
    refine .inr ⟨0, mem_ball_self (inv_pos.2 hr), ?_⟩
    ext i
    fin_cases i
    · change (3 - 2 * sphereTime x) / 5 = x 0
      rw [sphereTime]
      ring
    · simp [tubePoint, h6]
    · simp [tubePoint, h7]
    · simp [tubePoint, sqrt_sphereTime, h8]
      ring

/-- The lines near that of a point do not meet those near that of the antipodal one. -/
theorem boxPoint_ne_tubePoint {p q : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) (hq : ‖q.1‖ < 1)
    (hq2 : q.2 ∈ Ioo (-1 : ℝ) 4) : boxPoint p ≠ tubePoint q := by
  intro h
  have h0 : 0 < (q.2 + 1) * (4 - q.2) := mul_pos (by linarith [hq2.1]) (by linarith [hq2.2])
  have h1 : 0 ≤ 2 / 5 * √((p.2 + 1) * (4 - p.2)) / (1 + ‖p.1‖ ^ 2) * (1 - ‖p.1‖ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hp))
  have h2 : 2 / 5 * √((q.2 + 1) * (4 - q.2)) / (1 + ‖q.1‖ ^ 2) * (‖q.1‖ ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (sub_neg.2 (pow_lt_one₀ (norm_nonneg _) hq two_ne_zero))
  exact (h1.trans_eq (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h)).not_gt h2

/-- A change of signs of the coordinates of the three-sphere. -/
private theorem exists_signChart (e : Fin 4 → ℝ ≃ₗᵢ[ℝ] ℝ) :
    ∃ R : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSmoothChart (𝓡 3) (𝓡 3) R ∧ R.source = univ ∧ R.target = univ ∧
        ∀ x i, (R x : EuclideanSpace ℝ (Fin 4)) i = e i ((x : EuclideanSpace ℝ (Fin 4)) i) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  let R := sphereDiffeomorph (n := 3) (LinearIsometryEquiv.piLpCongrRight 2 e)
  exact ⟨R.toHomeomorph.toOpenPartialHomeomorph, ⟨(R.contMDiff.of_le le_top).contMDiffOn,
    (R.symm.contMDiff.of_le le_top).contMDiffOn⟩, rfl, rfl, fun x i => rfl⟩

/-- The lines of the three-sphere about that of the antipodal point are coordinates. -/
theorem exists_tubeChart : ∃ T : OpenPartialHomeomorph (ℂ × ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) T ∧ T.source = univ ×ˢ Ioo (-1) 4 ∧
      ∀ q ∈ T.source, (T q : EuclideanSpace ℝ (Fin 4)) = tubePoint q := by
  obtain ⟨β, hβ, hβs, hβb⟩ := exists_boxChart
  obtain ⟨R, hR, hRs, -, hRe⟩ := exists_signChart ![.refl ℝ ℝ, .refl ℝ ℝ, .neg ℝ, .neg ℝ]
  refine ⟨β.trans R, ⟨hR.contMDiffOn.comp' hβ.contMDiffOn,
    hβ.contMDiffOn_symm.comp' hR.contMDiffOn_symm⟩, by simp [hRs, hβs], fun q hq => ?_⟩
  ext i
  refine (hRe (β q) i).trans ?_
  rw [hβb q hq.1]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change -(_ * (1 - ‖q.1‖ ^ 2)) = _ * (‖q.1‖ ^ 2 - 1)
    rw [← mul_neg, neg_sub]

/-- The three-sphere has a reflection that reverses the time. -/
theorem exists_reflection : ∃ R : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsSmoothChart (𝓡 3) (𝓡 3) R ∧ R.source = univ ∧ R.target = univ ∧ ∀ x,
      sphereTime (R x) = 3 - sphereTime x ∧
      (∀ q, x = boxPoint q → (R x : EuclideanSpace ℝ (Fin 4)) = boxPoint (q.1, 3 - q.2)) ∧
      ∀ q, x = tubePoint q → (R x : EuclideanSpace ℝ (Fin 4)) = tubePoint (q.1, 3 - q.2) := by
  obtain ⟨R, hR, hRs, hRt, hRe⟩ := exists_signChart ![.neg ℝ, .refl ℝ ℝ, .refl ℝ ℝ, .refl ℝ ℝ]
  refine ⟨R, hR, hRs, hRt, fun x => ⟨?_, fun q hq => ?_, fun q hq => ?_⟩⟩
  · rw [sphereTime, hRe]
    change 3 / 2 - 5 / 2 * -(x : EuclideanSpace ℝ (Fin 4)) 0 = _
    rw [sphereTime]
    ring
  all_goals
    have h : (3 - q.2 + 1) * (4 - (3 - q.2)) = (q.2 + 1) * (4 - q.2) := by ring
    ext i
    rw [hRe, hq]
    simp only [boxPoint, tubePoint, h]
    fin_cases i
    · change -((3 - 2 * q.2) / 5) = (3 - 2 * (3 - q.2)) / 5
      ring
    all_goals rfl

end SeibergWitten.HeegaardPlug
