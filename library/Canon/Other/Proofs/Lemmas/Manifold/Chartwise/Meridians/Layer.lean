import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Shell

/-!
# The fundamental group of a layer of a tube

A layer of a tube over an interval of progress is a punctured disc times the interval: the angle
about the axis is a homotopy equivalence with the circle. So every loop in it is, after a change
of base point, a power of a meridian.

## Main results

* `Canon.GraphThickening.exists_zpow_meridianLoop`
-/

noncomputable section

open Set Metric Topology
open scoped Real unitInterval

namespace Canon

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X} {i : Fin T.edgeCount}
  {J : Set ℝ}

/-- A layer over an interval is homotopy equivalent to the circle, by a map that turns once along
each meridian. -/
theorem exists_circleMap_layer (hJ : Convex ℝ J) (hJ0 : J ⊆ Ioo 0 1) {t : ℝ} (ht : t ∈ J) :
    ∃ (f : C(T.layer i J, Circle)) (s : C(Circle, T.layer i J)),
      (f.comp s).Homotopic (ContinuousMap.id _) ∧ (s.comp f).Homotopic (ContinuousMap.id _) ∧
      ∀ r : I, f (T.meridianLoop i (hJ0 ht) (meridian_mem_layer ht) r) =
        Circle.exp (2 * π * r) := by
  set D := T.layer i J
  let z : D → EuclideanSpace ℝ (Fin 2) := fun x => ((T.tube i).symm x.1).1
  let u : D → ℝ := fun x => ((T.tube i).symm x.1).2
  have hmem : ∀ x : D, (x.1 ∈ (T.tube i).target) ∧ z x ≠ 0 ∧ ‖z x‖ < 1 ∧ u x ∈ J := fun x => by
    obtain ⟨p, ⟨⟨hp, hp0⟩, hpJ⟩, hpx⟩ := x.2
    have hs : p ∈ (T.tube i).source := mem_tube_source_iff.2 ⟨mem_ball_zero_iff.1 hp, hJ0 hpJ⟩
    have he : (T.tube i).symm x.1 = p := by rw [← hpx, (T.tube i).left_inv hs]
    refine ⟨hpx ▸ (T.tube i).map_source hs, ?_, ?_, ?_⟩ <;> simp only [z, u, he]
    exacts [hp0, mem_ball_zero_iff.1 hp, hpJ]
  have hcoord : Continuous fun x : D => (T.tube i).symm x.1 :=
    (T.tube i).continuousOn_symm.comp_continuous continuous_subtype_val fun x => (hmem x).1
  have hzc : Continuous z := hcoord.fst
  have hn : ∀ x, ‖z x‖ ≠ 0 := fun x => norm_ne_zero_iff.2 (hmem x).2.1
  let f : C(D, Circle) :=
    ⟨fun x => ⟨⟨z x 0 / ‖z x‖, z x 1 / ‖z x‖⟩, mem_sphere_zero_iff_norm.2 <| by
      have h := EuclideanSpace.norm_sq_eq (z x)
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      field_simp [hn x]
      linear_combination -h⟩, by
      refine Continuous.subtype_mk ?_ _
      refine Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk ?_ ?_ : Continuous fun x => (z x 0 / ‖z x‖, z x 1 / ‖z x‖)) <;>
        exact (by fun_prop : Continuous fun x => z x _).div (hzc.norm) hn⟩
  have hpt : ∀ c : Circle, ‖(!₂[(c : ℂ).re / 2, (c : ℂ).im / 2] : EuclideanSpace ℝ (Fin 2))‖ =
      1 / 2 := fun c => by
    have hc := Circle.normSq_coe c
    rw [Complex.normSq_apply] at hc
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    linear_combination (1 / 4) * hc
  have hs1 : ∀ c : Circle, ((!₂[(c : ℂ).re / 2, (c : ℂ).im / 2], t) :
      EuclideanSpace ℝ (Fin 2) × ℝ) ∈ (ball 0 1 \ {0}) ×ˢ J := fun c =>
    ⟨⟨mem_ball_zero_iff.2 (by rw [hpt]; norm_num), fun h => by
      have := congrArg norm (mem_singleton_iff.1 h)
      rw [hpt, norm_zero] at this
      norm_num at this⟩, ht⟩
  have hsub : ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) ×ˢ J) ⊆ (T.tube i).source :=
    fun p hp => mem_tube_source_iff.2 ⟨mem_ball_zero_iff.1 hp.1.1, hJ0 hp.2⟩
  let s : C(Circle, D) :=
    ⟨fun c => ⟨T.tube i (!₂[(c : ℂ).re / 2, (c : ℂ).im / 2], t), mem_image_of_mem _ (hs1 c)⟩, by
      refine Continuous.subtype_mk ?_ _
      refine (T.tube i).continuousOn.comp_continuous ?_ fun c => hsub (hs1 c)
      fun_prop⟩
  refine ⟨f, s, ?_, ?_, fun r => ?_⟩
  · convert ContinuousMap.Homotopic.refl (ContinuousMap.id Circle) using 2
    refine ContinuousMap.ext fun c => Circle.ext ?_
    have he : z (s c) = !₂[(c : ℂ).re / 2, (c : ℂ).im / 2] :=
      congrArg Prod.fst ((T.tube i).left_inv (hsub (hs1 c)))
    refine Complex.ext ?_ ?_
    · change z (s c) 0 / ‖z (s c)‖ = _
      rw [he, hpt]
      simp
    · change z (s c) 1 / ‖z (s c)‖ = _
      rw [he, hpt]
      simp
  · -- slide radially and along the progress
    have hH : ∀ q : I × D,
        (((1 - (q.1 : ℝ)) * (1 / (2 * ‖z q.2‖)) + q.1) • z q.2,
          (1 - (q.1 : ℝ)) * t + q.1 * u q.2) ∈
            (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) ×ˢ J := fun q => by
      obtain ⟨-, h0, h1, hu⟩ := hmem q.2
      have hpos : 0 < ‖z q.2‖ := norm_pos_iff.2 h0
      have hl0 := q.1.2.1
      have hl1 := q.1.2.2
      have hnorm : ‖((1 - (q.1 : ℝ)) * (1 / (2 * ‖z q.2‖)) + q.1) • z q.2‖ =
          (1 - (q.1 : ℝ)) / 2 + q.1 * ‖z q.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp
      refine ⟨⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩,
        hJ ht hu (by linarith) hl0 (by ring)⟩
      · rw [hnorm]; nlinarith
      · have := congrArg norm (mem_singleton_iff.1 h)
        rw [hnorm, norm_zero] at this
        nlinarith
    refine ⟨⟨⟨fun q => ⟨T.tube i _, mem_image_of_mem _ (hH q)⟩, ?_⟩, fun x => Subtype.ext ?_,
      fun x => Subtype.ext ?_⟩⟩
    · refine Continuous.subtype_mk ?_ _
      refine (T.tube i).continuousOn.comp_continuous ?_ fun q => hsub (hH q)
      have hu : Continuous u := hcoord.snd
      fun_prop (disch := intro q; simpa using hn q.2)
    · change T.tube i _ = T.tube i _
      congr 2
      · ext k
        fin_cases k
        · change ((1 - ((0 : I) : ℝ)) * (1 / (2 * ‖z x‖)) + (0 : I)) * z x 0 = z x 0 / ‖z x‖ / 2
          rw [Icc.coe_zero]
          field_simp
          ring
        · change ((1 - ((0 : I) : ℝ)) * (1 / (2 * ‖z x‖)) + (0 : I)) * z x 1 = z x 1 / ‖z x‖ / 2
          rw [Icc.coe_zero]
          field_simp
          ring
      · simp
    · change T.tube i _ = x.1
      conv_rhs => rw [← (T.tube i).right_inv (hmem x).1]
      simp [z, u]
  · refine Circle.ext ?_
    have hp := norm_meridianPoint (r : ℝ)
    have he : z (T.meridianLoop i (hJ0 ht) (meridian_mem_layer ht) r) =
        !₂[Real.cos (2 * π * r) / 2, Real.sin (2 * π * r) / 2] :=
      congrArg Prod.fst ((T.tube i).left_inv
        (mem_tube_source_iff.2 ⟨by rw [hp]; norm_num, hJ0 ht⟩))
    refine Complex.ext ?_ ?_
    · change z _ 0 / ‖z _‖ = _
      rw [he, hp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      simp
    · change z _ 1 / ‖z _‖ = _
      rw [he, hp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      simp

/-- Every loop in a layer over an interval is a power of a meridian, moved along any path. -/
theorem exists_zpow_meridianLoop (hJ : Convex ℝ J) (hJ0 : J ⊆ Ioo 0 1) {t : ℝ} (ht : t ∈ J)
    {x : T.layer i J} (g : FundamentalGroup (T.layer i J) x)
    (w : Path (⟨_, meridian_mem_layer ht 0⟩ : T.layer i J) x) :
    ∃ k : ℤ, g = FundamentalGroup.fundamentalGroupMulEquivOfPath w
      (FundamentalGroup.fromPath
        (.mk (T.meridianLoop i (hJ0 ht) (meridian_mem_layer ht))) ^ k) := by
  obtain ⟨f, s, hfs, hsf, hf⟩ := exists_circleMap_layer (T := T) (i := i) hJ hJ0 ht
  set e := FundamentalGroup.fundamentalGroupMulEquivOfPath w
  set φ := circleDegreeHom f (⟨_, meridian_mem_layer ht 0⟩ : T.layer i J)
  have h1 : φ (FundamentalGroup.fromPath
      (.mk (T.meridianLoop i (hJ0 ht) (meridian_mem_layer ht)))) =
      Multiplicative.ofAdd 1 :=
    circleDegreeHom_of_lift f ⟨fun r => 2 * π * r, by fun_prop⟩ (fun r => (hf r).symm) (by simp)
  refine ⟨(φ (e.symm g)).toAdd, ?_⟩
  rw [← e.symm_apply_eq]
  refine (bijective_circleDegreeHom hfs hsf _).injective ?_
  rw [map_zpow, h1, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- A layer over an interval is path connected. -/
theorem isPathConnected_layer (hJ : Convex ℝ J) (hJ0 : J ⊆ Ioo 0 1) (hne : J.Nonempty) :
    IsPathConnected (T.layer i J) := by
  refine (IsPathConnected.prod ?_ (hJ.isPathConnected hne)).image' ?_
  · convert ((isPathConnected_range (f := fun c : Circle =>
        (!₂[(c : ℂ).re, (c : ℂ).im] : EuclideanSpace ℝ (Fin 2))) (by fun_prop)).prod
      ((convex_Ioo (0 : ℝ) 1).isPathConnected (nonempty_Ioo.2 one_pos))).image
      (continuous_snd.smul continuous_fst) using 1
    refine Set.ext fun p => ⟨fun ⟨hp, hp0⟩ => ?_, ?_⟩
    · have h0 : 0 < ‖p‖ := norm_pos_iff.2 hp0
      refine ⟨(‖p‖⁻¹ • p, ‖p‖), ⟨⟨⟨⟨p 0 / ‖p‖, p 1 / ‖p‖⟩, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩,
        h0, mem_ball_zero_iff.1 hp⟩, by simp [smul_smul, h0.ne']⟩
      · have h := EuclideanSpace.norm_sq_eq p
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        field_simp
        linear_combination -h
      · ext k
        fin_cases k <;> simp [div_eq_inv_mul]
    · rintro ⟨⟨_, r⟩, ⟨⟨c, rfl⟩, hr0, hr1⟩, rfl⟩
      have hn : ‖(!₂[(c : ℂ).re, (c : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        have hc := Circle.normSq_coe c
        rw [Complex.normSq_apply] at hc
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]
        linear_combination hc
      have h1 : ‖r • (!₂[(c : ℂ).re, (c : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ = r := by
        rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      change r • (!₂[(c : ℂ).re, (c : ℂ).im] : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1 \ {0}
      refine ⟨mem_ball_zero_iff.2 (h1.trans_lt hr1), fun h => ?_⟩
      have := congrArg norm (mem_singleton_iff.1 h)
      rw [h1, norm_zero] at this
      exact hr0.ne' this
  · exact (T.tube i).continuousOn.mono fun p hp =>
      mem_tube_source_iff.2 ⟨mem_ball_zero_iff.1 hp.1.1, hJ0 hp.2⟩

end GraphThickening

end Canon
