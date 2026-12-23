/-
The part of a three-manifold before the saddles.
-/
import Canon.Lemmas.Manifold.DiscTheoremSphere
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereCharts

/-!
# The part before the saddles

Before the saddles a three-manifold with a Heegaard surface is the three-sphere, with its time and
with its lines about one of them.

## Main result

* `SeibergWitten.HeegaardPlug.LowerSide.exists_sphereCap`
-/

open Complex Filter Function Manifold Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Two discs in the two-sphere, given with their inverses, correspond under a diffeomorphism of the
space which keeps the norm and is radial outside the ball. -/
private theorem exists_diffeomorph_directions {W : Set ℂ} (hW : IsOpen W) (h2 : closedBall 0 2 ⊆ W)
    {m m' : ℂ → EuclideanSpace ℝ (Fin 3)} {l l' : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hm : ∀ w ∈ W, ContDiffAt ℝ ∞ m w ∧ ‖m w‖ = 1 ∧ DifferentiableAt ℝ l (m w) ∧ l (m w) = w)
    (hm' : ∀ w ∈ W, ContDiffAt ℝ ∞ m' w ∧ ‖m' w‖ = 1 ∧ DifferentiableAt ℝ l' (m' w) ∧
      l' (m' w) = w) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3), (∀ x, ‖H x‖ = ‖x‖) ∧
      ∀ w ∈ closedBall (0 : ℂ) 2, ∀ r : ℝ, 1 ≤ r → H (r • m w) = r • m' w := by
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_thickening_subset_open hW h2
  rw [thickening_closedBall hδ zero_le_two] at hδW
  obtain ⟨φ, hφ, hφi, -, hφb, hφ2⟩ := exists_isLocalDiffeomorph_smul (n := 2) two_pos
    (lt_add_of_pos_left 2 hδ)
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hκ : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e ∘ φ) := fun v =>
    (hφ v).comp _ _ (e.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
  have hκW (v) : e (φ v) ∈ W := hδW <| by
    rw [mem_ball_zero_iff, e.norm_map]
    exact mem_ball_zero_iff.1 (hφb v)
  have key {m : ℂ → EuclideanSpace ℝ (Fin 3)} {l : EuclideanSpace ℝ (Fin 3) → ℂ}
      (hm : ∀ w ∈ W, ContDiffAt ℝ ∞ m w ∧ ‖m w‖ = 1 ∧ DifferentiableAt ℝ l (m w) ∧ l (m w) = w) :
      ∃ i : EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i ∧ Injective i ∧ ∀ v, (i v : _) = m (e (φ v)) := by
    have hf : ContDiff ℝ ∞ (m ∘ e ∘ φ) := contDiff_iff_contDiffAt.2 fun v =>
      (hm _ (hκW v)).1.comp v (contMDiffAt_iff_contDiffAt.1 (hκ v).contMDiffAt)
    have hl : l ∘ m ∘ e ∘ φ = e ∘ φ := funext fun v => (hm _ (hκW v)).2.2.2
    refine ⟨codRestrict (m ∘ e ∘ φ) (sphere 0 1) fun v =>
      mem_sphere_zero_iff_norm.2 (hm _ (hκW v)).2.1,
      isLocalDiffeomorph_codRestrict_sphere hf _ fun v => ?_,
      .of_comp (f := l ∘ Subtype.val) (hl.symm ▸ e.injective.comp hφi : Injective _), fun v => rfl⟩
    refine .of_comp (f := fderiv ℝ l ((m ∘ e ∘ φ) v)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp v (hm _ (hκW v)).2.2.1
      (hf.differentiable (by simp) v), hl, ← mfderiv_eq_fderiv]
    exact ((hκ v).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨i, hi, hii, him⟩ := key hm
  obtain ⟨i', hi', hii', him'⟩ := key hm'
  obtain ⟨g, H, hg, hHn, hH⟩ := exists_diffeomorph_sphere_eqOn_ball hi hii hi' hii'
  refine ⟨H, hHn, fun w hw r hr => ?_⟩
  let v := (2 : ℝ)⁻¹ • e.symm w
  have hv : v ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, e.symm.norm_map]
    norm_num
    linarith [mem_closedBall_zero_iff.1 hw]
  have hvw : e (φ v) = w := by
    rw [hφ2 v hv, smul_inv_smul₀ two_ne_zero, e.apply_symm_apply]
  rw [← hvw, ← him, hH _ r hr, hg v hv, him']

/-- The coordinates of a point of the three-sphere in which the lines are rays. -/
private def capCoordinates (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  √(5 / (2 * (1 + x 0))) • !₂[x 1, x 2, x 3]

/-- The point of the three-sphere with given coordinates. -/
private def capPoint (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let r := 2 / 5 * √(5 - ‖y‖ ^ 2)
  !₂[1 - 2 / 5 * ‖y‖ ^ 2, r * y 0, r * y 1, r * y 2]

private theorem norm_capPoint {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ^ 2 ≤ 5) :
    ‖capPoint y‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, capPoint,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  have h := Real.sq_sqrt (sub_nonneg.2 hy)
  have h1 := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at h1
  linear_combination 4 / 25 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * h - 4 / 25 * (5 - ‖y‖ ^ 2) * h1

private theorem norm_capCoordinates {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (h0 : -1 < x 0) : ‖capCoordinates x‖ ^ 2 = sphereTime x + 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, Fin.sum_univ_four] at h
  have h1 : 0 < 1 + x 0 := by linarith
  rw [capCoordinates, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sphereTime]
  simp only [Matrix.cons_val]
  field_simp
  linear_combination -5 * h

private theorem capPoint_capCoordinates {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (h0 : -1 < x 0) : capPoint (capCoordinates x) = x := by
  have h1 : 0 < 1 + x 0 := by linarith
  have h2 := norm_capCoordinates hx h0
  have h3 : 2 / 5 * √(5 - ‖capCoordinates x‖ ^ 2) * √(5 / (2 * (1 + x 0))) = 1 := by
    rw [h2, mul_assoc, ← Real.sqrt_mul (by rw [sphereTime]; linarith), show
      (5 - (sphereTime x + 1)) * (5 / (2 * (1 + x 0))) = (5 / 2) ^ 2 by
        rw [sphereTime]
        field_simp
        ring, Real.sqrt_sq (by norm_num)]
    norm_num
  ext i
  fin_cases i
  · change 1 - 2 / 5 * ‖capCoordinates x‖ ^ 2 = x 0
    rw [h2, sphereTime]
    ring
  · exact (mul_assoc _ _ _).symm.trans ((congrArg (· * x 1) h3).trans (one_mul _))
  · exact (mul_assoc _ _ _).symm.trans ((congrArg (· * x 2) h3).trans (one_mul _))
  · exact (mul_assoc _ _ _).symm.trans ((congrArg (· * x 3) h3).trans (one_mul _))

private theorem capCoordinates_capPoint {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ^ 2 < 5) :
    capCoordinates (capPoint y) = y := by
  have h1 : √(5 / (2 * (1 + capPoint y 0))) * (2 / 5 * √(5 - ‖y‖ ^ 2)) = 1 := by
    have h2 : 0 < 5 - ‖y‖ ^ 2 := sub_pos.2 hy
    have h3 : 5 / (2 * (1 + capPoint y 0)) = (5 / 2) ^ 2 / (5 - ‖y‖ ^ 2) := by
      change 5 / (2 * (1 + (1 - 2 / 5 * ‖y‖ ^ 2))) = _
      rw [show 2 * (1 + (1 - 2 / 5 * ‖y‖ ^ 2)) = 4 / 5 * (5 - ‖y‖ ^ 2) by ring]
      field_simp
      norm_num
    rw [h3, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    field_simp
  ext i
  fin_cases i
  · exact (mul_assoc _ _ _).symm.trans ((congrArg (· * y 0) h1).trans (one_mul _))
  · exact (mul_assoc _ _ _).symm.trans ((congrArg (· * y 1) h1).trans (one_mul _))
  · exact (mul_assoc _ _ _).symm.trans ((congrArg (· * y 2) h1).trans (one_mul _))

private theorem contDiffAt_capCoordinates {x : EuclideanSpace ℝ (Fin 4)} (h0 : -1 < x 0) :
    ContDiffAt ℝ ∞ capCoordinates x := by
  have h1 : 0 < 1 + x 0 := by linarith
  have hc (i : Fin 4) : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  refine ((contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_const.add (hc 0)))
    (mul_pos two_pos h1).ne').sqrt (div_pos (by norm_num : (0 : ℝ) < 5)
      (mul_pos two_pos h1)).ne').smul (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [hc 1, hc 2, hc 3]

private theorem differentiableAt_capPoint {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ^ 2 < 5) :
    DifferentiableAt ℝ capPoint y := by
  have h1 : 5 - ‖y‖ ^ 2 ≠ 0 := (sub_pos.2 hy).ne'
  have hn : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) y :=
    differentiableAt_id.norm_sq ℝ
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hn.const_mul _).const_sub _
  all_goals exact (((hn.const_sub 5).sqrt h1).const_mul _).mul (by fun_prop)

private theorem exists_capChart :
    ∃ P : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (EuclideanSpace ℝ (Fin 3)), IsSmoothChart (𝓡 3) (𝓡 3) P ∧
      P.source = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sphereTime x < 1} ∧
      P.target = ball 0 √2 ∧ ∀ x, P x = capCoordinates x := by
  have hx (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    norm_eq_of_mem_sphere x
  have h0 {x : EuclideanSpace ℝ (Fin 4)} (h : sphereTime x < 1) : -1 < x 0 := by
    rw [sphereTime] at h
    linarith
  have h1 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : sphereTime x < 1) :
      ‖capCoordinates x‖ ^ 2 < 2 := by
    rw [norm_capCoordinates (hx x) (h0 h)]
    linarith
  have hU : IsOpen {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sphereTime x < 1} :=
    isOpen_lt (by unfold sphereTime; fun_prop) continuous_const
  obtain ⟨P, hP, hPs, hPf⟩ := exists_sphereChart finrank_euclideanSpace_fin hU
    (fun x h => contDiffAt_capCoordinates (h0 h))
    (fun x h => differentiableAt_capPoint ((h1 x h).trans (by norm_num)))
    fun x h => capPoint_capCoordinates (hx x) (h0 h)
  refine ⟨P, hP, hPs, ?_, hPf⟩
  rw [← P.image_source_eq_target, hPs]
  ext y
  rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg y)]
  constructor
  · rintro ⟨x, h, rfl⟩
    rw [hPf]
    exact h1 x h
  · intro h
    refine ⟨⟨capPoint y, mem_sphere_zero_iff_norm.2 (norm_capPoint (by linarith))⟩, ?_,
      (hPf _).trans (capCoordinates_capPoint (by linarith))⟩
    change 3 / 2 - 5 / 2 * (1 - 2 / 5 * ‖y‖ ^ 2) < 1
    linarith

/-- The direction of a line of the three-sphere. -/
private def tubeDirection (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + ‖w‖ ^ 2)⁻¹ • !₂[2 * w.re, -(2 * w.im), ‖w‖ ^ 2 - 1]

/-- The line of a direction. -/
private def directionPoint (n : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (1 - n 2)⁻¹ • equivRealProdCLM.symm (n 0, -n 1)

private theorem tubeDirection_spec (w : ℂ) : ContDiffAt ℝ ∞ tubeDirection w ∧
    ‖tubeDirection w‖ = 1 ∧ DifferentiableAt ℝ directionPoint (tubeDirection w) ∧
      directionPoint (tubeDirection w) = w := by
  have hw : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h1 : 1 - tubeDirection w 2 = 2 * (1 + ‖w‖ ^ 2)⁻¹ := by
    change 1 - (1 + ‖w‖ ^ 2)⁻¹ * (‖w‖ ^ 2 - 1) = _
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((contDiffAt_const.add (contDiffAt_id.norm_sq ℝ)).inv hw).smul
      (contDiffAt_euclidean.2 fun i => ?_)
    fin_cases i
    · exact contDiffAt_const.mul reCLM.contDiff.contDiffAt
    · exact (contDiffAt_const.mul imCLM.contDiff.contDiffAt).neg
    · exact (contDiffAt_id.norm_sq ℝ).sub contDiffAt_const
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, tubeDirection, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    field_simp
    linear_combination -4 * h2
  · have h3 : 1 - tubeDirection w 2 ≠ 0 := h1.trans_ne (by positivity)
    unfold directionPoint
    fun_prop (disch := assumption)
  · rw [directionPoint, h1]
    refine Complex.ext ?_ ?_
    · rw [Complex.smul_re, smul_eq_mul]
      change _ * ((1 + ‖w‖ ^ 2)⁻¹ * (2 * w.re)) = w.re
      field_simp
    · rw [Complex.smul_im, smul_eq_mul]
      change _ * -((1 + ‖w‖ ^ 2)⁻¹ * -(2 * w.im)) = w.im
      field_simp

private theorem capCoordinates_tubePoint {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 4) :
    capCoordinates (tubePoint q) = √(q.2 + 1) • tubeDirection q.1 := by
  have h4 : 0 < 4 - q.2 := sub_pos.2 hq.2
  have h1 (z : ℝ) : √(5 / (2 * (1 + tubePoint q 0))) * (2 / 5 * √((q.2 + 1) * (4 - q.2)) /
      (1 + ‖q.1‖ ^ 2) * z) = √(q.2 + 1) * ((1 + ‖q.1‖ ^ 2)⁻¹ * z) := by
    have h2 : 5 / (2 * (1 + tubePoint q 0)) = (5 / 2) ^ 2 / (4 - q.2) := by
      change 5 / (2 * (1 + (3 - 2 * q.2) / 5)) = _
      rw [show 2 * (1 + (3 - 2 * q.2) / 5) = 4 / 5 * (4 - q.2) by ring]
      field_simp
      norm_num
    rw [h2, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (by linarith [hq.1])]
    field_simp
  ext i
  fin_cases i
  · exact h1 _
  · exact (mul_neg _ _).trans ((congrArg Neg.neg (h1 _)).trans ((mul_neg _ _).symm.trans
      (congrArg (√(q.2 + 1) * ·) (mul_neg _ _).symm)))
  · exact h1 _

/-- **The part before the saddles is that of the three-sphere.** -/
theorem LowerSide.exists_sphereCap {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {time : M → ℝ}
    {line : OpenPartialHomeomorph (S × ℝ) M} {a : Fin g → Circle → S} (L : LowerSide time line a)
    (hline : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line) {b : Fin g → Circle → S}
    (hs : line.source = pageDomain a b ∅ (-1) 4) {c : OpenPartialHomeomorph S ℂ}
    (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2)) :
    ∃ F : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M,
      IsSmoothChart (𝓡 3) (𝓡 3) F ∧
      F.source = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sphereTime x < 1} ∧
      F.target = {x | time x < 1} ∧ (∀ x ∈ F.source, time (F x) = sphereTime x) ∧
      ∀ q ∈ closedBall (0 : ℂ) 2 ×ˢ Ico (0 : ℝ) 1, ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (x : EuclideanSpace ℝ (Fin 4)) = tubePoint q → F x = line (c.symm q.1, q.2) := by
  -- the directions of the lines near the disc
  let W : Set ℂ := c.target ∩ c.symm ⁻¹' {p | (p, (0 : ℝ)) ∈ line.source}
  have hW : IsOpen W := c.isOpen_inter_preimage_symm
    (line.open_source.preimage (continuous_id.prodMk continuous_const))
  have hWa {w} (hw : w ∈ W) (i) : c.symm w ∉ range (a i) := by
    have h := hw.2
    rw [mem_preimage, mem_ofPred_eq, hs] at h
    exact h.2.2.1 zero_le_one i
  have h2 : closedBall 0 2 ⊆ W := fun w hw => ⟨hct hw, by
    rw [mem_preimage, mem_ofPred_eq, hs]
    exact ⟨notMem_empty _, by norm_num, fun _ i h => (hca i).le_bot ⟨h, w, hw, rfl⟩,
      fun h => absurd h (by norm_num)⟩⟩
  have hray {w} (hw : w ∈ W) : line (c.symm w, 0) ∈ L.cap.target ∧
      ‖L.cap.symm (line (c.symm w, 0))‖ = 1 ∧ ∀ t ∈ Ioo (-1 : ℝ) 1,
        line (c.symm w, t) = L.cap (√(t + 1) • L.cap.symm (line (c.symm w, 0))) := by
    obtain ⟨n, hn, hn'⟩ := L.exists_ray _ (hWa hw)
    have hns : n ∈ L.cap.source := by
      rw [L.cap_source, mem_ball_zero_iff, hn]
      exact Real.one_lt_sqrt_two
    have h : line (c.symm w, 0) = L.cap n := by
      rw [hn' 0 (by norm_num), zero_add, Real.sqrt_one, one_smul]
    rw [h, L.cap.left_inv hns]
    exact ⟨L.cap.map_source hns, hn, hn'⟩
  obtain ⟨H, hHn, hH⟩ := exists_diffeomorph_directions hW h2 (fun w _ => tubeDirection_spec w)
    (m' := fun w => L.cap.symm (line (c.symm w, 0))) (l' := fun y => c (line.symm (L.cap y)).1)
    fun w hw => by
      have hwt := (hray hw).1
      refine ⟨contMDiffAt_iff_contDiffAt.1 ?_, (hray hw).2.1,
        mdifferentiableAt_iff_differentiableAt.1 ?_, ?_⟩
      · exact (L.isSmoothChart_cap.contMDiffOn_symm.contMDiffAt
          (L.cap.open_target.mem_nhds hwt)).comp w ((hline.contMDiffOn.contMDiffAt
            (line.open_source.mem_nhds hw.2)).comp w ((hc.contMDiffOn_symm.contMDiffAt
              (c.open_target.mem_nhds hw.1)).prodMk contMDiffAt_const))
      · have h1 := hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (c.map_target hw.1))
        have h2 := hline.contMDiffOn_symm.contMDiffAt (line.open_target.mem_nhds
          (line.map_source hw.2))
        have h3 := L.isSmoothChart_cap.contMDiffOn.contMDiffAt (L.cap.open_source.mem_nhds
          (L.cap.map_target hwt))
        refine (h1.comp_of_eq (contMDiffAt_fst.comp _ (h2.comp_of_eq h3 (L.cap.right_inv hwt)))
          ?_).mdifferentiableAt (by simp)
        rw [comp_apply, comp_apply, L.cap.right_inv hwt, line.left_inv hw.2]
      · rw [L.cap.right_inv hwt, line.left_inv hw.2, c.right_inv hw.1]
  obtain ⟨P, hP, hPs, hPt, hPf⟩ := exists_capChart
  have hPc {x} (hx : x ∈ P.source) : H (P x) ∈ L.cap.source := by
    rw [L.cap_source, mem_ball_zero_iff, hHn]
    exact mem_ball_zero_iff.1 (hPt ▸ P.map_source hx)
  have := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))).2
    zero_le_one |>.to_subtype
  obtain ⟨F, hF, hFs, hFf⟩ := exists_isSmoothChart (I := 𝓡 3) (I' := 𝓡 3)
    (f := fun x => L.cap (H (P x))) P.open_source
    (fun x hx y hy h => P.injOn hx hy (H.injective (L.cap.injOn (hPc hx) (hPc hy) h)))
    fun x hx => ((hP.isLocalDiffeomorphAt hx).comp _ _ (H.isLocalDiffeomorph _)).comp _ _
      (L.isSmoothChart_cap.isLocalDiffeomorphAt (hPc hx))
  refine ⟨F, hF, hFs.trans hPs, ?_, fun x hx => ?_, fun q hq x hx => ?_⟩
  · rw [← F.image_source_eq_target, hFs, hFf, ← L.cap_target]
    refine subset_antisymm (image_subset_iff.2 fun x hx => L.cap.map_source (hPc hx)) fun y hy => ?_
    have hz : H.symm (L.cap.symm y) ∈ P.target := by
      rw [hPt, mem_ball_zero_iff, ← hHn, H.apply_symm_apply]
      exact mem_ball_zero_iff.1 (L.cap_source ▸ L.cap.map_target hy)
    refine ⟨P.symm (H.symm (L.cap.symm y)), P.map_target hz, ?_⟩
    simp only [P.right_inv hz, H.apply_symm_apply, L.cap.right_inv hy]
  · rw [hFs] at hx
    have h0 : 3 / 2 - 5 / 2 * (x : EuclideanSpace ℝ (Fin 4)) 0 < 1 := by
      rw [hPs] at hx
      exact hx
    rw [hFf, L.time_cap _ (hPc hx), hHn, hPf, norm_capCoordinates (norm_eq_of_mem_sphere x)
      (by linarith), add_sub_cancel_right]
  · have hq2 := hq.2
    have h1 : 1 ≤ √(q.2 + 1) := Real.one_le_sqrt.2 (by linarith [hq2.1])
    rw [hFf]
    change L.cap (H (P x)) = _
    rw [hPf, hx, capCoordinates_tubePoint ⟨by linarith [hq2.1], by linarith [hq2.2]⟩]
    refine (congrArg L.cap (hH q.1 hq.1 _ h1)).trans ?_
    exact ((hray (h2 hq.1)).2.2 q.2 ⟨by linarith [hq2.1], hq2.2⟩).symm

end SeibergWitten.HeegaardPlug
