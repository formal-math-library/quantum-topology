/-
The star cylinders as stratifications of space.
-/
import Canon.Lemmas.TQFT.Defect.WallChartSides
import Canon.Lemmas.TQFT.Defect.BookSpace
import Canon.Lemmas.TQFT.Defect.Book

/-!
# Star cylinders

* `starCylinder_label_fst`, `starCylinder_orient_axis`, `starCylinder_orient_page`,
  `starCylinder_orient_bulk`: dimensions and orientations of the strata of `D²_{p,ε} × J`.
* `isSourceTarget_page`: the source and the target of a page are the labels on its two sides.
-/

open Set Filter Topology SignedModel OrientedStratified OrientedStratified.Stratification
  StratifiedModel
open scoped ContDiff Manifold

noncomputable section

universe u

namespace OrientedStratification

section Strata

variable {p : ℕ} {ε : Fin (p + 2) → ℤˣ} {J : Set ℝ} {y : Fin 3 → ℝ}

private theorem init_eq_zero_iff : Fin.init y = 0 ↔ y 0 = 0 ∧ y 1 = 0 := by
  refine ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => ?_⟩
  ext i
  fin_cases i
  exacts [h.1, h.2]

private theorem init_eq_smul_iff {r : ℝ} {α : Fin p} : Fin.init y =
    r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)] ↔
      y 0 = r * Real.cos (pageAngle α) ∧ y 1 = r * Real.sin (pageAngle α) := by
  refine ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => ?_⟩
  ext i
  fin_cases i
  exacts [h.1, h.2]

theorem not_axis_of_onPage {α : Fin p} (h : OnPage α y) : ¬(y 0 = 0 ∧ y 1 = 0) :=
  BookSpace.disjoint_axis_page α (y := WithLp.toLp 2 y) h

theorem onPage_starRayPoint (α : Fin p) : OnPage α (starRayPoint p α) :=
  ⟨1 / 2, by norm_num, by simp [starRayPoint, pageAngle]; ring,
    by simp [starRayPoint, pageAngle]; ring⟩

open scoped Classical in
/-- The dimensions of the strata of `D²_{p,ε} × J`. -/
theorem starCylinder_label_fst : ((starCylinder p ε J).strat.label y).1 =
    if y 0 = 0 ∧ y 1 = 0 then 1 else if ∃ α : Fin p, OnPage α y then 2 else 3 := by
  show ((starDisc p ε).strat.label (Fin.init y)).1 + 1 = _
  simp only [starDisc, init_eq_zero_iff, mem_ofPred_eq, init_eq_smul_iff]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | exact absurd h2 h3 | exact absurd h3 h2

theorem starCylinder_orient_axis (h : y 0 = 0 ∧ y 1 = 0) : (starCylinder p ε J).strat.orient y =
    sign (ε ⟨p, by omega⟩) • ExteriorAlgebra.ι ℝ (Pi.single 2 1) := by
  show ExteriorAlgebra.map (snocZero 2) ((starDisc p ε).strat.orient (Fin.init y)) *
    ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  simp only [starDisc, if_pos (init_eq_zero_iff.2 h)]
  rw [AlgHom.commutes, ← Algebra.smul_def]
  rfl

theorem starCylinder_orient_page {α : Fin p} (h : OnPage α y) :
    (starCylinder p ε J).strat.orient y = sign (ε α.castSucc.castSucc) •
      (ExteriorAlgebra.ι ℝ ![y 0, y 1, 0] * ExteriorAlgebra.ι ℝ (Pi.single 2 1)) := by
  have h0 : ¬ Fin.init y = 0 := fun h0 => not_axis_of_onPage h (init_eq_zero_iff.1 h0)
  have hex : ∃ β : Fin p, Fin.init y ∈ {y : Fin 2 → ℝ | ∃ r : ℝ, 0 < r ∧
      y = r • ![Real.cos (2 * Real.pi * β / p), Real.sin (2 * Real.pi * β / p)]} := by
    obtain ⟨r, hr, h1⟩ := h
    exact ⟨α, r, hr, init_eq_smul_iff.2 h1⟩
  have hch : hex.choose = α := by
    obtain ⟨r, hr, h1⟩ := hex.choose_spec
    exact BookSpace.page_injective (y := WithLp.toLp 2 y) ⟨r, hr, init_eq_smul_iff.1 h1⟩ h
  have hv : snocZero 2 (Fin.init y) = ![y 0, y 1, 0] := by
    ext i
    fin_cases i <;> simp [snocZero, Fin.init]
  show ExteriorAlgebra.map (snocZero 2) ((starDisc p ε).strat.orient (Fin.init y)) *
    ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  simp only [starDisc, if_neg h0]
  rw [dif_pos hex, hch, map_smul, ExteriorAlgebra.map_apply_ι, hv, smul_mul_assoc]
  rfl

theorem starCylinder_orient_bulk (h0 : ¬(y 0 = 0 ∧ y 1 = 0)) (h : ∀ α : Fin p, ¬ OnPage α y) :
    (starCylinder p ε J).strat.orient y = sign (ε (Fin.last (p + 1))) •
      ExteriorAlgebra.ιMulti ℝ 3 (Pi.basisFun ℝ (Fin 3)) := by
  have hex : ¬ ∃ β : Fin p, Fin.init y ∈ {y : Fin 2 → ℝ | ∃ r : ℝ, 0 < r ∧
      y = r • ![Real.cos (2 * Real.pi * β / p), Real.sin (2 * Real.pi * β / p)]} :=
    fun ⟨β, r, hr, h1⟩ => h β ⟨r, hr, init_eq_smul_iff.1 h1⟩
  have hv : ∀ i : Fin 2, snocZero 2 (Pi.single i 1) = Pi.single i.castSucc 1 := fun i => by
    ext k
    fin_cases i <;> fin_cases k <;> simp [snocZero]
  show ExteriorAlgebra.map (snocZero 2) ((starDisc p ε).strat.orient (Fin.init y)) *
    ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  simp only [starDisc, if_neg (init_eq_zero_iff.not.2 h0)]
  rw [dif_neg hex, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, hv,
    hv, smul_mul_assoc]
  simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, mul_assoc, sign]

end Strata

open OrientedStratified.Stratification.Book (toWall rot)

variable {L : ℕ → Type u}

/-- Space contracted to a box around `y` whose first axis is normal to the plane at the angle `θ`,
with the factors `m`. -/
private def boxMap (θ : ℝ) (m y v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  y + (toWall θ).symm fun i => m i * Real.arctan (v i)

private theorem toWall_boxMap (θ : ℝ) (m y v : Fin 3 → ℝ) (i : Fin 3) :
    toWall θ (boxMap θ m y v) i = toWall θ y i + m i * Real.arctan (v i) := by
  rw [boxMap, map_add, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply]

private theorem contDiff_boxMap (θ : ℝ) (m y : Fin 3 → ℝ) : ContDiff ℝ ∞ (boxMap θ m y) := by
  refine contDiff_const.add ((toWall θ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_))
  exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ i))

private theorem hasFDerivAt_boxMap (θ : ℝ) (m y v : Fin 3 → ℝ) : HasFDerivAt (boxMap θ m y)
    (((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).comp (ContinuousLinearMap.pi fun i =>
      (m i * (1 / (1 + v i ^ 2))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) v := by
  refine ((toWall θ).symm.hasFDerivAt.comp v (hasFDerivAt_pi.2 fun i => ?_)).const_add y
  have h := ((Real.hasDerivAt_arctan (v i)).const_mul (m i)).comp_hasFDerivAt v
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  exact h

private theorem isEmbedding_boxMap (θ : ℝ) {m : Fin 3 → ℝ} (hm : ∀ i, m i ≠ 0) (y : Fin 3 → ℝ) :
    IsEmbedding (boxMap θ m y) := by
  have h1 : IsEmbedding Real.arctan :=
    Real.arctan_strictMono.isEmbedding_of_ordConnected (Real.range_arctan ▸ ordConnected_Ioo)
  have h2 : IsEmbedding fun (v : Fin 3 → ℝ) i => m i * Real.arctan (v i) :=
    (IsEmbedding.piMap fun i => (Homeomorph.mulLeft₀ (m i) (hm i)).isEmbedding.comp h1)
  exact (Homeomorph.addLeft y).isEmbedding.comp ((toWall θ).symm.toHomeomorph.isEmbedding.comp h2)

/-- At a point of a page of a star cylinder the source and the target are the labels on its two
sides: for `τ = 1` the one on the clockwise side is the source. -/
theorem isSourceTarget_page {p : ℕ} {ε : Fin (p + 2) → ℤˣ} {J : Set ℝ}
    {lab : (Fin 3 → ℝ) → Σ j, L j} {α : Fin p} {y : Fin 3 → ℝ} (hy : OnPage α y) {a : L 2}
    {b c : L 3} {τ : ℤˣ}
    (hτ : τ = -(ε α.castSucc.castSucc * ε (Fin.last (p + 1))))
    (hlab : ∀ᶠ z in 𝓝 y, ((rot (pageAngle α) z).im = 0 → OnPage α z ∧ lab z = ⟨2, a⟩) ∧
      (sign τ * (rot (pageAngle α) z).im < 0 → lab z = ⟨3, b⟩) ∧
      (0 < sign τ * (rot (pageAngle α) z).im → lab z = ⟨3, c⟩))
    (hdim : ∀ z, (lab z).1 = ((starCylinder p ε J).strat.label z).1) :
    IsSourceTarget (n := 2) 𝓘(ℝ, Fin 3 → ℝ)
      (⟨lab, (starCylinder p ε J).strat.orient⟩ : OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ))
      y a b c := by
  classical
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hlab
  set θ := pageAngle α with hθ
  set σ := ε α.castSucc.castSucc with hσ
  set ζ := ε (Fin.last (p + 1)) with hζ
  let C := ‖((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖
  have hC : 0 ≤ C := norm_nonneg _
  let r := δ / (2 * (C + 1))
  have hr : 0 < r := by positivity
  let m : Fin 3 → ℝ := ![-(sign τ * r), r, sign σ * r]
  have hm : ∀ i, |m i| = r := fun i => by
    have hs : ∀ u : ℤˣ, |sign u * r| = r := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sign, abs_of_pos hr]
    fin_cases i
    · simpa [m] using hs τ
    · simpa [m] using hr.le
    · simpa [m] using hs σ
  have hm0 : ∀ i, m i ≠ 0 := fun i h => hr.ne' (by rw [← hm i, h, abs_zero])
  have hclose : ∀ v, boxMap θ m y v ∈ Metric.ball y δ := fun v => by
    rw [Metric.mem_ball, dist_eq_norm, boxMap, add_sub_cancel_left]
    have h1 : ‖fun i => m i * Real.arctan (v i)‖ ≤ r * 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_mul, hm i]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      have h2 := Real.pi_lt_four
      exact abs_le.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan (v i)],
        by linarith [Real.arctan_lt_pi_div_two (v i)]⟩
    calc ‖(toWall θ).symm fun i => m i * Real.arctan (v i)‖
        ≤ C * ‖fun i => m i * Real.arctan (v i)‖ :=
          ((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).le_opNorm _
      _ ≤ C * (r * 2) := mul_le_mul_of_nonneg_left h1 hC
      _ = δ * (C / (C + 1)) := by simp only [r]; field_simp
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith)) hδ
      _ = δ := mul_one δ
  have him : ∀ v, (rot θ (boxMap θ m y v)).im = sign τ * r * Real.arctan (v 0) := fun v => by
    have h1 := toWall_boxMap θ m y v 0
    have h2 : (rot θ y).im = 0 := by
      obtain ⟨t, -, h3, h4⟩ := hy
      simp only [rot, h3, h4, ← hθ]
      ring
    rw [Book.toWall_apply_zero, Book.toWall_apply_zero, h2] at h1
    simp only [m, Matrix.cons_val_zero] at h1
    linarith
  have hsq : sign τ * sign τ = 1 := SignedModel.sign_mul_self τ
  have him' : ∀ v, sign τ * (rot θ (boxMap θ m y v)).im = r * Real.arctan (v 0) := fun v => by
    rw [him]
    linear_combination r * Real.arctan (v 0) * hsq
  have hl : ∀ v, lab (boxMap θ m y v) = (wall 2 a b c).strat.label v := fun v => by
    obtain ⟨h1, h2, h3⟩ := hball _ (hclose v)
    rw [him'] at h2 h3
    rcases lt_trichotomy (v 0) 0 with h | h | h
    · rw [wall_label_neg h]
      exact h2 (mul_neg_of_pos_of_neg hr (Real.arctan_zero ▸ Real.arctan_strictMono h))
    · rw [wall_label_zero h]
      exact (h1 (by rw [him, h, Real.arctan_zero, mul_zero])).2
    · rw [wall_label_pos h]
      exact h3 (mul_pos hr (Real.arctan_zero ▸ Real.arctan_strictMono h))
  have h0 : boxMap θ m y 0 = y := by
    rw [boxMap]
    simp only [Pi.zero_apply, Real.arctan_zero, mul_zero]
    rw [show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl, map_zero, add_zero]
  let A : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := fun v =>
    ((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).comp (ContinuousLinearMap.pi fun i =>
      (m i * (1 / (1 + v i ^ 2))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
  have hA : ∀ v, HasFDerivAt (boxMap θ m y) (A v) v := hasFDerivAt_boxMap θ m y
  have hAapply : ∀ v w, A v w = (toWall θ).symm fun i => m i * (1 / (1 + v i ^ 2)) * w i :=
    fun v w => rfl
  have hAinj : ∀ v, Function.Injective (A v) := fun v w w' h => by
    rw [hAapply, hAapply] at h
    ext i
    have h1 := congrFun ((toWall θ).symm.injective h) i
    exact mul_left_cancel₀ (mul_ne_zero (hm0 i) (by positivity)) h1
  refine ⟨?_, _, rfl, boxMap θ m y, mapsTo_univ _ _, (isEmbedding_boxMap θ hm0 y).injective.injOn,
    (isEmbedding_boxMap θ hm0 y).comp IsEmbedding.subtypeVal, ?_, fun v _ => ⟨hl v, boxMap θ m y,
      EventuallyEq.rfl, (contDiff_boxMap θ m y).contMDiff.contMDiffAt.contMDiffWithinAt, ?_, ?_⟩⟩
  · have := hl 0
    rwa [h0, wall_label_zero rfl] at this
  · rw [nhdsWithin_univ, show (wall 2 a b c).carrier = univ from rfl]
    have h1 : Function.Injective (A 0) := hAinj 0
    let A' : (Fin 3 → ℝ) ≃L[ℝ] Fin 3 → ℝ :=
      (LinearEquiv.ofInjectiveEndo (A 0).toLinearMap h1).toContinuousLinearEquiv
    have h2 : HasStrictFDerivAt (boxMap θ m y) (A' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) 0 :=
      (contDiff_boxMap θ m y).contDiffAt.hasStrictFDerivAt' (hA 0) (by simp)
    have h3 := h2.map_nhds_eq_of_equiv
    rw [h0] at h3
    rw [← h3]
    exact image_mem_map univ_mem
  · rw [show (wall 2 a b c).carrier = univ from rfl, mfderivWithin_univ, mfderiv_eq_fderiv,
      (hA v).fderiv]
    exact hAinj v
  · rw [show (wall 2 a b c).carrier = univ from rfl, mfderivWithin_univ, mfderiv_eq_fderiv,
      (hA v).fderiv]
    have hd : ∀ i, 0 < r * (1 / (1 + v i ^ 2)) := fun i => by positivity
    have hdimv : (lab (boxMap θ m y v)).1 = if v 0 = 0 then 2 else 3 := by
      rw [hl, wall_label_fst]
    rw [hdim, starCylinder_label_fst] at hdimv
    by_cases hv : v 0 = 0
    · obtain ⟨hpage, -⟩ := (hball _ (hclose v)).1 (by rw [him, hv, Real.arctan_zero, mul_zero])
      obtain ⟨t, ht, h3, h4⟩ := id hpage
      have hor := starCylinder_orient_page (ε := ε) (J := J) hpage
      have e1 : A v (Pi.single 1 1) = (r * (1 / (1 + v 1 ^ 2))) • ![Real.cos θ, Real.sin θ, 0] := by
        rw [hAapply]
        ext i
        fin_cases i <;> simp [toWall, m]
      have e2 : A v (Pi.single 2 1) = (sign σ * (r * (1 / (1 + v 2 ^ 2)))) • Pi.single 2 1 := by
        rw [hAapply]
        ext i
        fin_cases i <;> simp [toWall, m]
        ring
      have e3 : (![boxMap θ m y v 0, boxMap θ m y v 1, 0] : Fin 3 → ℝ) =
          t • ![Real.cos θ, Real.sin θ, 0] := by
        ext i
        fin_cases i
        exacts [h3, h4, (mul_zero t).symm]
      refine ⟨t / (r * (1 / (1 + v 1 ^ 2)) * (r * (1 / (1 + v 2 ^ 2)))),
        div_pos ht (mul_pos (hd 1) (hd 2)), hor.trans ?_⟩
      have hw : (wall 2 a b c).strat.orient v =
          ExteriorAlgebra.ι ℝ (Pi.single 1 1) * ExteriorAlgebra.ι ℝ (Pi.single 2 1) := by
        simp [wall, hv, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
      rw [hw, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      change _ = _ • (ExteriorAlgebra.ι ℝ (A v (Pi.single 1 1)) *
        ExteriorAlgebra.ι ℝ (A v (Pi.single 2 1)))
      rw [e1, e2, e3, map_smul, map_smul, map_smul, smul_mul_smul_comm, smul_mul_assoc, smul_smul,
        smul_smul]
      congr 1
      have h5 := (hd 1).ne'
      have h6 := (hd 2).ne'
      field_simp
      rfl
    · have hbulk : ¬(boxMap θ m y v 0 = 0 ∧ boxMap θ m y v 1 = 0) ∧
          ∀ β : Fin p, ¬ OnPage β (boxMap θ m y v) := by
        rw [if_neg hv] at hdimv
        split_ifs at hdimv with h1 h2
        · omega
        · omega
        · exact ⟨h1, not_exists.1 h2⟩
      have hor := starCylinder_orient_bulk (ε := ε) (J := J) hbulk.1 hbulk.2
      have hdet : (A v).det = sign ζ * ((r * (1 / (1 + v 0 ^ 2))) * (r * (1 / (1 + v 1 ^ 2))) *
          (r * (1 / (1 + v 2 ^ 2)))) := by
        have h1 : ((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = 1 := by
          have h2 := LinearMap.det_comp (toWall θ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap
            ((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap
          rw [show (toWall θ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap ∘ₗ
            ((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap = LinearMap.id from
            LinearMap.ext fun v => (toWall θ).apply_symm_apply v, LinearMap.det_id,
            show LinearMap.det (toWall θ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap = 1 from
              Book.det_toWall θ, one_mul] at h2
          exact h2.symm
        have h4 : (A v).det = ((toWall θ).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det *
            (ContinuousLinearMap.pi fun i => (m i * (1 / (1 + v i ^ 2))) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).det :=
          LinearMap.det_comp _ _
        have h5 : sign τ = -(sign σ * sign ζ) := by
          rw [hτ, ← SignedModel.sign_mul]
          simp [sign]
        rw [h4, h1, one_mul, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
          Matrix.det_fin_three]
        simp [LinearMap.toMatrix'_apply, m, h5]
        linear_combination (r * (1 + v 0 ^ 2)⁻¹ * (r * (1 + v 1 ^ 2)⁻¹) * (r * (1 + v 2 ^ 2)⁻¹)) *
          sign ζ * SignedModel.sign_mul_self σ
      refine ⟨((r * (1 / (1 + v 0 ^ 2))) * (r * (1 / (1 + v 1 ^ 2))) * (r * (1 / (1 + v 2 ^ 2))))⁻¹,
        inv_pos.2 (mul_pos (mul_pos (hd 0) (hd 1)) (hd 2)), hor.trans ?_⟩
      have hw : (wall 2 a b c).strat.orient v =
          ExteriorAlgebra.ιMulti ℝ 3 (Pi.basisFun ℝ (Fin 3)) := by
        simp only [wall, if_neg hv]
        exact congrArg _ (funext fun i => (Pi.basisFun_apply ℝ _ i).symm)
      rw [hw]
      change _ = _ • ExteriorAlgebra.map (A v).toLinearMap _
      rw [ExteriorAlgebra.map_ιMulti_eq_det_smul, smul_smul]
      congr 1
      change _ = _ * (A v).det
      rw [hdet]
      have h4 := (hd 0).ne'
      have h5 := (hd 1).ne'
      have h6 := (hd 2).ne'
      field_simp
      rfl

end OrientedStratification
