import Canon.Lemmas.Port.Manifold.PlaneCurves.AmbientExtension
import Canon.Lemmas.Port.Manifold.PlaneCurves.SampledLoop
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The smooth Schoenflies theorem in the plane

Every smooth embedded closed curve in the plane is isotopic to the round circle run in one of its
two directions, so some motion of the plane with compact support carries the circle to it,
parameter by parameter.
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Real Topology ContDiff Manifold ComplexConjugate

namespace Port.PlaneCurves

open PlanePolygon

/-- A linear equivalence of the plane carries loops to loops. -/
lemma IsLoop.map {c : ℝ → ℂ} (h : IsLoop c) (e : ℂ ≃L[ℝ] ℂ) : IsLoop (e ∘ c) where
  contDiff := e.contDiff.comp h.contDiff
  periodic t := congrArg e (h.periodic t)
  inj s t he := h.inj s t (e.injective he)
  deriv_ne t := by
    rw [(e.hasFDerivAt.comp_hasDerivAt t
      ((h.contDiff.differentiable (by simp) t).hasDerivAt)).deriv]
    exact fun h0 => h.deriv_ne t (e.injective (h0.trans (map_zero e).symm))

/-- A linear equivalence of the plane keeps isotopy of loops. -/
lemma LoopIsotopic.map {c c' : ℝ → ℂ} (h : LoopIsotopic c c') (e : ℂ ≃L[ℝ] ℂ) :
    LoopIsotopic (e ∘ c) (e ∘ c') := by
  obtain ⟨Φ, hΦ, hl, rfl, rfl⟩ := h
  exact ⟨fun s => e ∘ Φ s, e.contDiff.comp hΦ, fun s => (hl s).map e, rfl, rfl⟩

/-- Conjugation exchanges the two standard triangles. -/
lemma conj_standardTriangle (b : Bool) :
    conj ∘ standardTriangle b = standardTriangle (!b) := by
  funext i
  simp only [standardTriangle, triPolygon, comp_apply]
  cases b <;> split_ifs <;> simp_all

/-- Complex conjugation exchanges the two standard loops up to isotopy. -/
lemma conj_standardLoop (b : Bool) :
    LoopIsotopic (Complex.conjCLE ∘ standardLoop b) (standardLoop (!b)) := by
  obtain ⟨hκ, hi⟩ := (standard_scale_exists b).choose_spec
  obtain ⟨hκ', hi'⟩ := (standard_scale_exists (!b)).choose_spec
  have hm := lt_min hκ hκ'
  have h1 := (hi _ ⟨hκ, le_rfl⟩ _ ⟨hm, min_le_left _ _⟩).map Complex.conjCLE
  have h2 := hi' _ ⟨hm, min_le_right _ _⟩ _ ⟨hκ', le_rfl⟩
  have e : ∀ κ, Complex.conjCLE ∘ roundedLoop (standardTriangle b) standardKnots κ =
      roundedLoop (standardTriangle (!b)) standardKnots κ := fun κ => funext fun t => by
    simp [← conj_standardTriangle b, roundedLoop, knotCorner, PlanePolygon.slope,
      Complex.real_smul]
  exact h1.trans (e _ ▸ h2)

/-- The round circle is a loop. -/
lemma isLoop_circle : IsLoop fun t => circleMap 0 1 (2 * π * t) where
  contDiff := by
    have : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * I) :=
      (contDiff_exp.comp ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const))
    simpa [circleMap] using this
  periodic t := by
    show circleMap 0 1 (2 * π * (t + 1)) = _
    rw [mul_add, mul_one, (periodic_circleMap 0 1)]
  inj s t h := by
    obtain ⟨n, hn⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).1 h.symm
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  deriv_ne t := by
    have hd : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * I) (((2 * π : ℝ) : ℂ) * I) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const I
    have h := hd.cexp
    rw [show (fun t : ℝ => circleMap 0 1 (2 * π * t)) =
      fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * I) from funext fun t => by simp [circleMap],
      h.deriv]
    simp [Real.pi_ne_zero, I_ne_zero]

/-- Every loop is isotopic to the circle in one of its two directions. -/
theorem IsLoop.exists_isotopic_circle {c : ℝ → ℂ} (h : IsLoop c) :
    LoopIsotopic (fun t => circleMap 0 1 (2 * π * t)) c ∨
      LoopIsotopic (fun t => circleMap 0 1 (-(2 * π * t))) c := by
  obtain ⟨b₀, hb₀⟩ := isLoop_circle.exists_isotopic_standard
  obtain ⟨b, hb⟩ := h.exists_isotopic_standard
  rcases eq_or_ne b b₀ with rfl | hne
  · exact Or.inl (hb₀.trans hb.symm)
  · right
    have h1 := (hb₀.map Complex.conjCLE).trans (conj_standardLoop b₀)
    rw [show (!b₀) = b by cases b <;> cases b₀ <;> simp_all] at h1
    convert h1.trans hb.symm using 1
    funext t
    simp [circleMap, ← Complex.exp_conj, map_ofNat]

/-- An isotopy of loops is carried along by a motion of the plane with compact support. -/
theorem LoopIsotopic.exists_motion {c c' : ℝ → ℂ} (h : LoopIsotopic c c') :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ, (∃ K, IsCompact K ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      ∀ t, T.toFun 1 (c t) = c' t := by
  obtain ⟨Φ, hΦ, hl, rfl, rfl⟩ := h
  let c : Fin 1 → ℝ → ℝ → ℂ := fun _ u t => Φ (Real.smoothTransition u) t
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hΦ.continuous.continuousOn
  have hsys : ∀ u, IsCurveSystem (fun _ : Fin 1 => (1 : ℝ)) fun i => c i u := fun u =>
    { contDiff := fun _ => (hl _).contDiff
      periodic := fun _ => (hl _).periodic
      deriv_ne := fun _ => (hl _).deriv_ne
      inj := fun i j s t e => ⟨Subsingleton.elim i j, by
        simpa using (hl (Real.smoothTransition u)).inj s t e⟩
      proper := fun _ _ _ => ⟨Icc 0 1, isCompact_Icc, fun s _ => ⟨-⌊s⌋, by
        rw [mul_one, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩⟩ }
  have hbd : ∀ u t, Φ (Real.smoothTransition u) t ∈ closedBall 0 R := fun u t => by
    rw [mem_closedBall_zero_iff, ← (hl (Real.smoothTransition u)).periodic.sub_int_mul_eq ⌊t⌋,
      mul_one]
    exact hR (_, _) ⟨⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩
  obtain ⟨T, hT, hT1⟩ := IsCurveSystem.exists_motion (c := c)
    (fun _ => hΦ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    hsys (K₀ := closedBall 0 R) (K := closedBall 0 (R + 1)) isClosed_closedBall
    (isCompact_closedBall _ _)
    ((closedBall_subset_ball (lt_add_one R)).trans ball_subset_interior_closedBall)
    (fun i u v t hne => absurd (hbd u t) hne) 0 1
  exact ⟨T, ⟨_, isCompact_closedBall _ _, hT⟩,
    fun t => by simpa [c, Real.smoothTransition.zero, Real.smoothTransition.one] using hT1 0 t⟩

/-- **Smooth Schoenflies theorem.** A loop is the image of the round circle, run in one of its two
directions, under a motion of the plane with compact support. -/
theorem IsLoop.exists_motion_circle {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ, (∃ K, IsCompact K ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      ((∀ t, T.toFun 1 (circleMap 0 1 (2 * π * t)) = c t) ∨
        ∀ t, T.toFun 1 (circleMap 0 1 (-(2 * π * t))) = c t) := by
  rcases h.exists_isotopic_circle with h1 | h1 <;> obtain ⟨T, hK, hT⟩ := h1.exists_motion
  exacts [⟨T, hK, Or.inl hT⟩, ⟨T, hK, Or.inr hT⟩]

/-- A motion that carries the circle to a loop carries the unit sphere onto its range. -/
theorem IsLoop.exists_motion_image_sphere {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ, (∃ K, IsCompact K ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      T.toFun 1 '' sphere 0 1 = range c := by
  obtain ⟨T, hK, hT⟩ := h.exists_motion_circle
  refine ⟨T, hK, ?_⟩
  have hs : sphere (0 : ℂ) 1 = range (circleMap 0 1) := by rw [range_circleMap, abs_one]
  rcases hT with hT | hT
  · have e : range (fun t => circleMap 0 1 (2 * π * t)) = sphere (0 : ℂ) 1 := by
      rw [hs]
      exact (Function.Surjective.range_comp
        (fun x => ⟨x / (2 * π), by field_simp⟩) (circleMap 0 1))
    rw [← e, ← range_comp]
    exact congrArg range (funext hT)
  · have e : range (fun t => circleMap 0 1 (-(2 * π * t))) = sphere (0 : ℂ) 1 := by
      rw [hs]
      exact (Function.Surjective.range_comp
        (fun x => ⟨-x / (2 * π), by field_simp⟩) (circleMap 0 1))
    rw [← e, ← range_comp]
    exact congrArg range (funext hT)

end Port.PlaneCurves

end
