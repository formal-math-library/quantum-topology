/-
Tests for propagators of framed three-manifolds with a point at infinity.
-/
import Canon.Manifold.Propagator
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm
import Canon.Models.FurtherNotions.PropagatorTwoSpaces
import Canon.Manifold.SolidAngle.Sanity
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Canon.Lemmas.Manifold.PropagatorModels.ExactForm
import Canon.Lemmas.Manifold.PropagatorModels.StandardFrame

/-!
# Tests for `Canon.Manifold.Propagator`

* Gauss's form of `ℝ³`, the pull-back of the solid angle by `y - x`, seen in the inverted
  coordinates in which the point at infinity is the origin, is a propagator for the frame of
  translations, and that frame is standard at infinity;
* on the three-sphere, compact, with two charts, the pull-back of the solid angle by `y - x` is a
  propagator, so the faces at the point at infinity and the chart there are met;
* no other multiple of it is a propagator, so neither the zero form nor the opposite sign; the
  zero form has none of the boundary values, and the directions at infinity have their values;
* a frame standard at infinity is that of translations near infinity, so neither the constant
  frame of the inverted coordinates nor a frame stretched near infinity is;
* Gauss's form with a term vanishing on the boundary is no propagator when the term is not closed,
  does not change sign under the exchange or is not smooth where both points tend to infinity, one
  of them faster or both to each other, and Gauss's form is none for a frame that is tilted away
  from infinity or stretched near it;
* a parametrisation is smooth, takes no value twice on the unit ball and reverses orientation, as
  three maps show that fail one law each, and beyond the open unit ball it may be anything, for a
  propagator too; a standard frame is smooth away from infinity too, and within radius one at most;
* finitely many derivatives are not enough: the parametrisations and the standard frames of
  three-space are given by smooth maps, and a closed term may be added to a propagator if it is
  smooth up to the boundary and vanishes there, not if it has only some of the derivatives;
* on two copies of three-space a standard frame is positive also on the copy without a point at
  infinity, and a propagator is smooth at the pairs with one point in each copy, and not zero at all
  of them; between points of the second copy it measures the direction in the frame.
-/

noncomputable section

namespace Manifold.PropagatorSanity

open Set Module EuclideanGeometry
open scoped Manifold ContDiff RealInnerProductSpace

/-- Example: the frame of translations is standard at infinity. -/
theorem isStandardAtInfinity_translations :
    IsStandardAtInfinity invertedOrientation (id : E → E) 1 translations :=
  translations_isStandardAtInfinity

/-- Example: Gauss's form of three-space is a propagator for the frame of translations, the point
at infinity being the origin of the inverted coordinates. -/
theorem isPropagator_gaussForm :
    IsPropagator invertedOrientation (id : E → E) 1 translations gaussForm :=
  gaussForm_isPropagator

/-- Value: the direction at infinity at `a = 2 e₀`, `δ = e₁`, and at `a = δ = e₀`, for `t = 0`;
the direction where the first point is faster at `t = 1`, `α = 2 e₀`, `b = e₁`. -/
theorem direction_values :
    infinityDirection 0 ((2 : ℝ) • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
        (4 : ℝ) • EuclideanSpace.single 1 1 ∧
      infinityDirection 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
        -(EuclideanSpace.single 0 1 : E) ∧
      fasterInfinityDirection 1 ((2 : ℝ) • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
        (4 : ℝ) • EuclideanSpace.single 1 1 - (2 : ℝ) • EuclideanSpace.single 0 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [infinityDirection, fasterInfinityDirection, norm_smul, inner_smul_left,
      EuclideanSpace.inner_single_left] <;> norm_num

/-- Non-example: no other multiple of Gauss's form is a propagator, so neither is the zero form,
nor the form with the other sign. -/
theorem not_isPropagator_smul {c : ℝ} (hc : c ≠ 1) :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 translations
      (fun p => c • gaussForm p) := by
  rintro ⟨-, -, -, -, hx, -, -⟩
  obtain ⟨F, hF, hFη, hFb⟩ := (hx (EuclideanSpace.single 1 1)).2
  obtain ⟨F₁, hF₁, hF₁η, hF₁b⟩ := hasFirstInfinityValue_gaussForm (EuclideanSpace.single 1 1)
  let α : E := EuclideanSpace.single 0 1
  let z : E := EuclideanSpace.single 1 1
  set dom : Set (ℝ × E × E) := {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < 1 ∧
    q.2.2 ∈ (extChartAt (𝓡 3) z).target ∧ (extChartAt (𝓡 3) z).symm q.2.2 ≠ id 0 ∧
    (extChartAt (𝓡 3) z).symm q.2.2 ≠ id (q.1 • q.2.1)} with hdom
  have hmem : ∀ s : ℝ, 0 ≤ s → s < 1 → (s, α, z) ∈ dom := by
    intro s hs hs1
    refine ⟨hs, by simp [α], by simp [α, norm_smul, abs_of_nonneg hs, hs1],
      by simp [chartAt_self_eq], by simp [chartAt_self_eq, z], ?_⟩
    intro h
    simpa [chartAt_self_eq, α, z] using congrArg (fun x : E => x 1) h
  let a : ℝ × E × E := (0, EuclideanSpace.single 1 1, 0)
  let b : ℝ × E × E := (0, EuclideanSpace.single 2 1, 0)
  have hsub : ContinuousWithinAt (fun s : ℝ => (s, α, z)) (Ioo 0 1) 0 :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have hmaps : MapsTo (fun s : ℝ => (s, α, z)) (Ioo 0 1) dom :=
    fun s hs => hmem s hs.1.le hs.2
  have hcont : ∀ F' : ℝ × E × E → (ℝ × E × E) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F' dom →
      Filter.Tendsto (fun s : ℝ => F' (s, α, z) ![a, b]) (nhdsWithin 0 (Ioo 0 1))
        (nhds (F' (0, α, z) ![a, b])) := fun F' hF' =>
    ((ContinuousAlternatingMap.apply ℝ (ℝ × E × E) ℝ ![a, b]).continuous.tendsto _).comp
      (ContinuousWithinAt.comp (g := F') (f := fun s : ℝ => (s, α, z)) (x := (0 : ℝ))
        (hF'.continuousOn.continuousWithinAt (hmem 0 le_rfl one_pos)) hsub hmaps)
  have hne : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := left_nhdsWithin_Ioo_neBot one_pos
  have hlim : F (0, α, z) ![a, b] = c * F₁ (0, α, z) ![a, b] := by
    refine tendsto_nhds_unique (hcont F hF) (Filter.Tendsto.congr' ?_
      ((hcont F₁ hF₁).const_mul c))
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hFη _ (hmem s hs.1.le hs.2) (fun _ => hs.1),
      hF₁η _ (hmem s hs.1.le hs.2) (fun _ => hs.1)]
    rfl
  rw [hFb 0 _ (hmem 0 le_rfl one_pos) rfl a b rfl rfl,
    hF₁b 0 _ (hmem 0 le_rfl one_pos) rfl a b rfl rfl] at hlim
  have hG : fderiv ℝ (fun q : ℝ × E × E => -q.2.1) (0, α, z) =
      -((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) :=
    (-((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))).fderiv
  rw [hG] at hlim
  have hv : solidAngleForm (-α) ![-a.2.1, -b.2.1] = -(4 * Real.pi)⁻¹ := by
    rw [SolidAngleSanity.apply_neg, SolidAngleSanity.apply_standard]
  replace hlim : solidAngleForm (-α) ![-a.2.1, -b.2.1] =
      c * solidAngleForm (-α) ![-a.2.1, -b.2.1] := hlim
  rw [hv] at hlim
  have : (4 * Real.pi)⁻¹ ≠ 0 := by positivity
  exact hc (mul_right_cancel₀ (neg_ne_zero.2 this) (hlim.symm.trans (one_mul _).symm))

/-- Property: a frame standard at infinity is the frame of translations near infinity. -/
theorem eq_translations {r : ℝ} {τ : (p : E) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (h : IsStandardAtInfinity invertedOrientation (id : E → E) r τ) {w : E} (hw : w ≠ 0)
    (hr : ‖w‖ < r) (v : E) : τ w v = translations w v := by
  have h' := h.2.2.2.2.2 w hw hr v
  rw [mfderiv_id] at h'
  exact h'.trans (fderiv_invert_invert hw v)

/-- Non-example: the constant frame of the inverted coordinates is not standard at infinity. -/
theorem not_isStandardAtInfinity_constant :
    ¬ IsStandardAtInfinity invertedOrientation (id : E → E) 1
      (fun p => (LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p)) := by
  intro h
  have h' := eq_translations h (w := (2 : ℝ)⁻¹ • EuclideanSpace.single 0 1) (by simp)
    (by simp [norm_smul]; norm_num) (EuclideanSpace.single 1 1)
  have h'' := congrArg (fun x : E => x 1) (h'.trans (translations_apply (by simp) _))
  change (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = _ at h''
  simp [norm_smul, inner_smul_left, EuclideanSpace.inner_single_left] at h''
  norm_num at h''

/-- Non-example: the opposite of the constant frame of the inverted coordinates, which is positive,
is standard within no radius, not even zero. -/
theorem not_isStandardAtInfinity_neg (r : ℝ) :
    ¬ IsStandardAtInfinity invertedOrientation (id : E → E) r
      (fun p => (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p)) := by
  intro h
  have hr : 0 < r := h.2.1
  have h' := eq_translations h (w := (r / 2) • EuclideanSpace.single 0 1) (by simp [hr.ne'])
    (by simp [norm_smul, abs_of_pos hr, hr]) (EuclideanSpace.single 1 1)
  have h'' := congrArg (fun x : E => x 1) (h'.trans (translations_apply (by simp [hr.ne']) _))
  change -(EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = _ at h''
  simp [norm_smul, inner_smul_left, EuclideanSpace.inner_single_left] at h''
  nlinarith [sq_nonneg (|r| / 2)]

/-- Example: the frame of translations is standard within every radius up to one. -/
theorem isStandardAtInfinity_half :
    IsStandardAtInfinity invertedOrientation (id : E → E) (1 / 2) translations := by
  obtain ⟨he, -, -, hf, ho, hs⟩ := isStandardAtInfinity_translations
  exact ⟨he, by norm_num, by norm_num, hf, ho, fun w hw hr => hs w hw (hr.trans (by norm_num))⟩

/-- Example: the frame of translations is standard within the positive radii up to one and within no
others, the parametrisation counting on the unit ball only. -/
theorem isStandardAtInfinity_translations_iff {r : ℝ} :
    IsStandardAtInfinity invertedOrientation (id : E → E) r translations ↔ 0 < r ∧ r ≤ 1 := by
  refine ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨h0, h1⟩ => ?_⟩
  obtain ⟨he, -, -, hf, ho, hs⟩ := isStandardAtInfinity_translations
  exact ⟨he, h0, h1, hf, ho, fun w hw hr => hs w hw (hr.trans_le h1)⟩

/-- A smooth function which is one outside the unit ball and two near the origin. -/
def stretch (p : E) : ℝ :=
  1 + (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)) p

theorem stretch_pos (p : E) : 0 < stretch p :=
  add_pos_of_pos_of_nonneg one_pos (ContDiffBump.nonneg _)

/-- A frame which is that of translations away from the point at infinity only. -/
def stretched (p : E) : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (LinearEquiv.smulOfNeZero ℝ E (stretch p) (stretch_pos p).ne').trans (translations p)

/-- Non-example: the frame that is stretched near the point at infinity is not standard there. -/
theorem not_isStandardAtInfinity_stretched :
    ¬ IsStandardAtInfinity invertedOrientation (id : E → E) 1 stretched := by
  intro h
  let w : E := (2 : ℝ)⁻¹ • EuclideanSpace.single 0 1
  have hw : w ≠ 0 := by simp [w]
  have h' := eq_translations h (w := w) hw (by simp [w, norm_smul]; norm_num)
    (EuclideanSpace.single 1 1)
  have h2 : stretch w = 2 := by
    simp only [stretch]
    rw [ContDiffBump.one_of_mem_closedBall]
    · norm_num
    · simp [w, norm_smul]
  have h3 : stretch w • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = EuclideanSpace.single 1 1 :=
    (translations w).injective h'
  rw [h2] at h3
  simpa using congrArg (fun x : E => x 1) h3

/-- Non-example: Gauss's form has the same values for the frame that is stretched near infinity, but
is no propagator for it. -/
theorem not_isPropagator_stretched :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 stretched gaussForm :=
  fun h => not_isStandardAtInfinity_stretched h.1

/-- If a form vanishes along a path into a face, then its boundary value at the end of the path is
zero. -/
theorem solidAngleForm_eq_zero {N P : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold (𝓡 3) ∞ N] [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {η : (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {Q : P → N × N}
    {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E} (h : HasBoundaryValue η Q dom depth G)
    {c : ℝ → P} (hc : Continuous c) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ s, 0 ≤ s → s < δ → c s ∈ dom)
    (hpos : ∀ s, 0 < s → ∀ i, 0 < depth i (c s)) (hη : ∀ s, 0 < s → s < δ → η (Q (c s)) = 0)
    (i : Fin k) (hi : depth i (c 0) = 0) (a b : P) (ha : depth i a = 0) (hb : depth i b = 0) :
    solidAngleForm (G (c 0)) ![fderiv ℝ G (c 0) a, fderiv ℝ G (c 0) b] = 0 := by
  obtain ⟨F, hF, hFη, hFb⟩ := h
  have := left_nhdsWithin_Ioo_neBot hδ
  rw [← hFb i _ (hd 0 le_rfl hδ) hi a b ha hb]
  refine tendsto_nhds_unique (((ContinuousAlternatingMap.apply ℝ P ℝ ![a, b]).continuous.tendsto
    _).comp (ContinuousWithinAt.comp (hF.continuousOn.continuousWithinAt (hd 0 le_rfl hδ))
      hc.continuousWithinAt fun s (hs : s ∈ Ioo 0 δ) => hd s hs.1.le hs.2))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, Function.comp_apply, hFη _ (hd s hs.1.le hs.2) (hpos s hs.1),
    hη s hs.1 hs.2]
  rfl

/-- Non-example: the zero form does not have the solid angle as boundary value. -/
theorem not_hasBoundaryValue_zero :
    ¬ HasBoundaryValue (fun _ : E × E => (0 : (E × E) [⋀^Fin 2]→L[ℝ] ℝ))
      (fun q : ℝ × E => (q.2, q.2)) {q | 0 ≤ q.1 ∧ q.2 ≠ 0}
      (fun _ : Fin 1 => ContinuousLinearMap.fst ℝ ℝ E) (fun q => q.2) := by
  intro h
  have h0 := solidAngleForm_eq_zero h (c := fun s => (s, EuclideanSpace.single 0 1))
    (by fun_prop) one_pos (fun s hs _ => ⟨hs, by simp⟩) (fun s hs _ => hs) (fun _ _ _ => rfl) 0 rfl
    (0, EuclideanSpace.single 1 1) (0, EuclideanSpace.single 2 1) rfl rfl
  rw [show fderiv ℝ (fun q : ℝ × E => q.2) _ = ContinuousLinearMap.snd ℝ ℝ E from
      (ContinuousLinearMap.snd ℝ ℝ E).fderiv] at h0
  exact inv_ne_zero (by positivity) (SolidAngleSanity.apply_standard.symm.trans h0)

/-- The direction from a first point at infinity gives a solid angle. -/
theorem solidAngleForm_neg_ne_zero (z : E) :
    solidAngleForm (-EuclideanSpace.single 0 1)
      ![fderiv ℝ (fun q : ℝ × E × E => -q.2.1) (0, EuclideanSpace.single 0 1, z)
          (0, EuclideanSpace.single 1 1, 0),
        fderiv ℝ (fun q : ℝ × E × E => -q.2.1) (0, EuclideanSpace.single 0 1, z)
          (0, EuclideanSpace.single 2 1, 0)] ≠ 0 := by
  rw [show fderiv ℝ (fun q : ℝ × E × E => -q.2.1) _ =
        -((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) from
      (-((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))).fderiv]
  show solidAngleForm (-EuclideanSpace.single 0 1)
    ![-EuclideanSpace.single 1 1, -EuclideanSpace.single 2 1] ≠ 0
  rw [SolidAngleSanity.apply_neg, SolidAngleSanity.apply_standard]
  exact neg_ne_zero.2 (inv_ne_zero (by positivity))

/-- Non-example: the zero form has no boundary value where the first point tends to infinity. -/
theorem not_hasFirstInfinityValue_zero :
    ¬ HasFirstInfinityValue (fun _ : E × E => (0 : (E × E) [⋀^Fin 2]→L[ℝ] ℝ)) (id : E → E) 1
      (EuclideanSpace.single 1 1) := by
  intro h
  refine solidAngleForm_neg_ne_zero (EuclideanSpace.single 1 1) (solidAngleForm_eq_zero h
    (c := fun s => (s, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)) (by fun_prop) one_pos
    (fun s hs hs1 => ?_) (fun s hs _ => hs) (fun _ _ _ => rfl) 0 rfl _ _ rfl rfl)
  refine ⟨hs, by simp, by simp [norm_smul, abs_of_nonneg hs, hs1], by simp [chartAt_self_eq],
    by simp [chartAt_self_eq], fun h => ?_⟩
  simpa [chartAt_self_eq] using congrArg (fun x : E => x 1) h

/-- Non-example: the zero form has no boundary value where the first point is faster. -/
theorem not_hasFasterInfinityValue_zero :
    ¬ HasFasterInfinityValue (fun _ : E × E => (0 : (E × E) [⋀^Fin 2]→L[ℝ] ℝ)) (id : E → E) 1 := by
  intro h
  let α : E := EuclideanSpace.single 0 1
  let b₀ : E := EuclideanSpace.single 0 1
  have hmem : ∀ s : ℝ, 0 ≤ s → s < 1 → (s, s, α, b₀) ∈ {q : ℝ × ℝ × E × E | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧
      q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
      ‖(q.1 * q.2.1) • q.2.2.1‖ < 1 ∧ ‖q.1 • q.2.2.2‖ < 1} := by
    intro s hs hs1
    refine ⟨hs, hs, by simp [α], by simp [b₀], ?_, ?_,
      by simp [b₀, norm_smul, abs_of_nonneg hs, hs1]⟩
    · intro h
      have h' : s • α 0 = b₀ 0 := congrArg (fun x : E => x 0) h
      simp [α, b₀] at h'
      linarith
    · simp [α, norm_smul, abs_of_nonneg hs]
      nlinarith
  let a : ℝ × ℝ × E × E := (0, 0, EuclideanSpace.single 1 1, 0)
  let b : ℝ × ℝ × E × E := (0, 0, EuclideanSpace.single 2 1, 0)
  have h0 := solidAngleForm_eq_zero h (c := fun s => (s, s, α, b₀)) (by fun_prop) one_pos hmem
    (fun s hs i => by fin_cases i <;> exact hs) (fun _ _ _ => rfl) 0 rfl a b rfl rfl
  have hd : ∀ v : ℝ × ℝ × E × E, v.2.1 = 0 → v.2.2.2 = 0 →
      fderiv ℝ (fun q : ℝ × ℝ × E × E => fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2)
        (0, 0, α, b₀) v = -v.2.2.1 := by
    intro v hv hv'
    let G : ℝ × ℝ × E × E → E := fun q => fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2
    have hG : DifferentiableAt ℝ G (0, 0, α, b₀) := by
      simp only [G, fasterInfinityDirection]
      exact ((((differentiableAt_fst.comp _ differentiableAt_snd).mul
        (DifferentiableAt.norm_sq ℝ (by fun_prop)))).smul
          (differentiableAt_snd.comp _ (differentiableAt_snd.comp _ differentiableAt_snd))).sub
        ((DifferentiableAt.norm_sq ℝ (by fun_prop)).smul
          (differentiableAt_fst.comp _ (differentiableAt_snd.comp _ differentiableAt_snd)))
    have h₁ : HasDerivAt (fun t : ℝ => ((0, 0, α, b₀) : ℝ × ℝ × E × E) + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (0, 0, α, b₀)
    have h₂ := (show HasFDerivAt G (fderiv ℝ G (0, 0, α, b₀))
      (((0, 0, α, b₀) : ℝ × ℝ × E × E) + (0 : ℝ) • v) by simpa using hG.hasFDerivAt).comp_hasDerivAt
        (0 : ℝ) h₁
    have h₃ : (G ∘ fun t : ℝ => ((0, 0, α, b₀) : ℝ × ℝ × E × E) + t • v) =
        fun t : ℝ => -α + t • -v.2.2.1 := by
      funext t
      simp [G, fasterInfinityDirection, hv, hv', b₀]
      abel
    rw [h₃] at h₂
    exact h₂.unique (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v.2.2.1)).const_add (-α))
  rw [hd a rfl rfl, hd b rfl rfl] at h0
  replace h0 : solidAngleForm (fasterInfinityDirection 0 α b₀) ![-EuclideanSpace.single 1 1,
      -EuclideanSpace.single 2 1] = 0 := h0
  rw [show fasterInfinityDirection 0 α b₀ = -α by simp [fasterInfinityDirection, b₀]] at h0
  rw [SolidAngleSanity.apply_neg, SolidAngleSanity.apply_standard, neg_eq_zero] at h0
  exact inv_ne_zero (by positivity) h0

/-- Non-example: the zero form has no boundary value where both points tend to infinity. -/
theorem not_hasInfinityValue_zero :
    ¬ HasInfinityValue (fun _ : E × E => (0 : (E × E) [⋀^Fin 2]→L[ℝ] ℝ)) (id : E → E) 1 := by
  intro h
  let a₀ : E := EuclideanSpace.single 0 1
  have hmem : ∀ s : ℝ, 0 ≤ s → s < 1 / 2 → (s, s, a₀, a₀) ∈ {q : ℝ × ℝ × E × E | 0 ≤ q.1 ∧
      0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
      ‖q.1 • q.2.2.1‖ < 1 ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < 1} := by
    intro s hs hs1
    have h : a₀ + s • a₀ = (1 + s) • a₀ := by rw [add_smul, one_smul]
    have h0 : 0 < 1 + s := by linarith
    refine ⟨hs, hs, by simp [a₀], by simp [a₀], ?_, ?_, ?_⟩
    · simp [h, a₀, h0.ne']
    · simp [a₀, norm_smul, abs_of_nonneg hs]
      linarith
    · simp [h, a₀, norm_smul, abs_of_nonneg hs, abs_of_nonneg h0.le]
      nlinarith
  let a : ℝ × ℝ × E × E := (0, 0, 0, EuclideanSpace.single 1 1)
  let b : ℝ × ℝ × E × E := (0, 0, 0, EuclideanSpace.single 2 1)
  have h0 := solidAngleForm_eq_zero h (c := fun s => (s, s, a₀, a₀)) (by fun_prop) (by norm_num)
    hmem (fun s hs i => by fin_cases i <;> exact hs) (fun _ _ _ => rfl) 0 rfl a b rfl rfl
  have hd : ∀ v : E, v 0 = 0 →
      fderiv ℝ (fun q : ℝ × ℝ × E × E => infinityDirection q.2.1 q.2.2.1 q.2.2.2)
        (0, 0, a₀, a₀) (0, 0, 0, v) = v := by
    intro v hv
    have h₁ : HasDerivAt (fun t : ℝ => ((0, 0, a₀, a₀) : ℝ × ℝ × E × E) + t • (0, 0, 0, v))
        (0, 0, 0, v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0, 0, 0, v)) : ℝ × ℝ × E × E)).const_add
        (0, 0, a₀, a₀)
    have h₂ := (show HasFDerivAt
        (fun q : ℝ × ℝ × E × E => infinityDirection q.2.1 q.2.2.1 q.2.2.2) _
        (((0, 0, a₀, a₀) : ℝ × ℝ × E × E) + (0 : ℝ) • (0, 0, 0, v)) by
      have hdiff : Differentiable ℝ
          (fun q : ℝ × ℝ × E × E => infinityDirection q.2.1 q.2.2.1 q.2.2.2) :=
        (contDiff_infinityDirection.comp contDiff_snd).differentiable (by simp)
      simpa using (hdiff (0, 0, a₀, a₀)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h₁
    have h₃ : ((fun q : ℝ × ℝ × E × E => infinityDirection q.2.1 q.2.2.1 q.2.2.2) ∘
        fun t : ℝ => ((0, 0, a₀, a₀) : ℝ × ℝ × E × E) + t • (0, 0, 0, v)) =
        fun t : ℝ => -a₀ + t • v := by
      funext t
      simp [infinityDirection, a₀, hv, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_single_left]
      module
    rw [h₃] at h₂
    exact h₂.unique (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (-a₀))
  rw [hd _ (by simp), hd _ (by simp)] at h0
  replace h0 : solidAngleForm (infinityDirection 0 a₀ a₀)
      ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = 0 := h0
  rw [direction_values.2.1, ← neg_neg (EuclideanSpace.single 1 (1 : ℝ)),
    ← neg_neg (EuclideanSpace.single 2 (1 : ℝ)), SolidAngleSanity.apply_neg, neg_eq_zero] at h0
  simp [SolidAngleSanity.apply_eq_det, Matrix.det_fin_three] at h0

/-! ### Forms and a frame which fail one law -/

/-- The product of the squared distances of a pair from the places where a configuration
degenerates: either point at infinity, or the two points equal. -/
def faceProduct (p : E × E) : ℝ := ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 * ‖p.1 - p.2‖ ^ 2

theorem contDiff_faceProduct : ContDiff ℝ ∞ faceProduct :=
  ((contDiff_fst.norm_sq ℝ).mul (contDiff_snd.norm_sq ℝ)).mul
    ((contDiff_fst.sub contDiff_snd).norm_sq ℝ)

theorem faceProduct_eq_zero {p : E × E} (h : p.1 = 0 ∨ p.1 = p.2) : faceProduct p = 0 := by
  rcases h with h | h <;> simp [faceProduct, h]

theorem fderiv_faceProduct_eq_zero {p : E × E} (h : p.1 = 0 ∨ p.1 = p.2) :
    fderiv ℝ faceProduct p = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun z => by
    rw [faceProduct_eq_zero h]
    unfold faceProduct
    positivity)

theorem fderiv_faceProduct_apply (p w : E × E) :
    fderiv ℝ faceProduct p w = 2 * ⟪p.1, w.1⟫ * ‖p.2‖ ^ 2 * ‖p.1 - p.2‖ ^ 2 +
      ‖p.1‖ ^ 2 * (2 * ⟪p.2, w.2⟫) * ‖p.1 - p.2‖ ^ 2 +
      ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 * (2 * ⟪p.1 - p.2, w.1 - w.2⟫) := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := p))
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := p))
  rw [show fderiv ℝ faceProduct p = _ from
    ((h₁.norm_sq.mul h₂.norm_sq).mul (h₁.sub h₂).norm_sq).fderiv]
  simp [inner_sub_left, inner_sub_right]
  ring

/-- The first coordinate of the first point, as a linear form on pairs. -/
def fstCoord : E × E →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ E E)

/-- The first coordinate of the second point, as a linear form on pairs. -/
def sndCoord : E × E →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ E E)

/-- The exterior product of two linear forms on pairs. -/
def wedge (ℓ m : E × E →L[ℝ] ℝ) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (ℓ.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ (E × E) ℝ (0 : Fin 1) m))

theorem wedge_apply (ℓ m : E × E →L[ℝ] ℝ) (u v : E × E) :
    wedge ℓ m ![u, v] = ℓ u * m v - ℓ v * m u := by
  simp [wedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth]
  ring

/-- Gauss's form with a form on pairs added to it. -/
def perturbed (β : E × E → (E × E) [⋀^Fin 2]→L[ℝ] ℝ) (p : E × E) :
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from pullSolid gap p + β p

theorem formInChartB_perturbed (β : E × E → (E × E) [⋀^Fin 2]→L[ℝ] ℝ) (p₀ : E × E) :
    formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (perturbed β) = fun z => pullSolid gap z + β z := by
  funext z
  unfold formInChartB
  rw [show (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z = z by simp [chartAt_self_eq]]
  ext v
  simp [perturbed, chartAt_self_eq, fderivWithin_id]
  rfl

theorem smooth_perturbed {β : E × E → (E × E) [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β)
    (p₀ : E × E) :
    ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (perturbed β))
    ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' {p | p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) := by
  rw [formInChartB_perturbed, ← formInChartB_gaussForm p₀]
  exact (smooth_gaussForm p₀).add hβ.contDiffOn

/-- A smooth term which vanishes on a face does not change the boundary value there. -/
theorem hasBoundaryValue_perturbed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → E × E} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E}
    {β : E × E → (E × E) [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β)
    (h : HasBoundaryValue gaussForm Q dom depth G) (hQ : ContDiff ℝ ∞ Q)
    (hface : ∀ i, ∀ q ∈ dom, depth i q = 0 → β (Q q) = 0) :
    HasBoundaryValue (perturbed β) Q dom depth G := by
  obtain ⟨F, hF, hin, hb⟩ := h
  let pulled : P → P [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (β (Q q)).compContinuousLinearMap (fderiv ℝ Q q)
  have hpulled : ContDiff ℝ ∞ pulled :=
    contDiff_alternating_compContinuousLinearMap.comp
      ((hβ.comp hQ).prodMk (hQ.fderiv_right le_rfl))
  refine ⟨F + pulled, hF.add hpulled.contDiffOn, fun q hq hpos => ?_,
    fun i q hq h0 a b ha hb' => ?_⟩
  · simp only [Pi.add_apply, hin q hq hpos, pulled, mfderiv_pair (hQ.differentiable (by simp) q)]
    ext v
    rfl
  · rw [← hb i q hq h0 a b ha hb']
    show F q ![a, b] + (β (Q q)).compContinuousLinearMap (fderiv ℝ Q q) ![a, b] = _
    rw [hface i q hq h0]
    simp

theorem boundary_perturbed {β : E × E → (E × E) [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β)
    (h0 : ∀ p : E × E, p.1 = 0 ∨ p.1 = p.2 → β p = 0) :
    (∀ x₀ : E, HasDiagonalValue (perturbed β) (id : E → E) translations x₀ ∧
      HasFirstInfinityValue (perturbed β) (id : E → E) 1 x₀) ∧
      HasInfinityValue (perturbed β) (id : E → E) 1 ∧
      HasFasterInfinityValue (perturbed β) (id : E → E) 1 := by
  refine ⟨fun x₀ => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine hasBoundaryValue_perturbed hβ (hasDiagonalValue_gaussForm x₀) ?_
      fun _ q _ (hq : q.2.1 = 0) => h0 _ (Or.inr (by simp [polarMap, hq]))
    simp only [extChartAt_symm_flat]
    unfold polarMap
    fun_prop
  · refine hasBoundaryValue_perturbed hβ (hasFirstInfinityValue_gaussForm x₀) ?_
      fun _ q _ (hq : q.1 = 0) => h0 _ (Or.inl (by simp [hq]))
    simp only [extChartAt_symm_flat, id]
    fun_prop
  · refine hasBoundaryValue_perturbed hβ hasInfinityValue_gaussForm (by simp only [id]; fun_prop)
      fun i q _ hq => ?_
    fin_cases i
    · exact h0 _ (Or.inl (by simp [show q.1 = 0 from hq]))
    · exact h0 _ (Or.inr (by simp [show q.2.1 = 0 from hq]))
  · refine hasBoundaryValue_perturbed hβ hasFasterInfinityValue_gaussForm
      (by simp only [id]; fun_prop) fun i q _ hq => h0 _ (Or.inl ?_)
    fin_cases i
    · simp [show q.1 = 0 from hq]
    · simp [show q.2.1 = 0 from hq]

/-- A term that changes sign under the exchange of the points and is not closed. -/
def unclosedTerm (p : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ := faceProduct p • wedge fstCoord sndCoord

theorem contDiff_unclosedTerm : ContDiff ℝ ∞ unclosedTerm :=
  contDiff_faceProduct.smul contDiff_const

theorem unclosedTerm_eq_zero {p : E × E} (h : p.1 = 0 ∨ p.1 = p.2) : unclosedTerm p = 0 := by
  rw [unclosedTerm, faceProduct_eq_zero h, zero_smul]

/-- Non-example: Gauss's form plus a term that changes sign under the exchange of the points and
vanishes on the boundary, but is not closed, is no propagator. -/
theorem not_isPropagator_unclosed :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 translations (perturbed unclosedTerm) := by
  rintro ⟨-, -, hc, -⟩
  let q : E × E := (EuclideanSpace.single 1 1, EuclideanSpace.single 2 1)
  have h₁ : q.1 ≠ 0 := by simp [q]
  have h₂ : q.2 ≠ 0 := by simp [q]
  have h₁₂ : q.1 ≠ q.2 := fun h => by simpa [q] using congrArg (fun x : E => x 1) h
  have hr : Set.range ((𝓡 3).prod (𝓡 3)) = univ := by simp [modelWithCornersSelf_coe]
  have he : extChartAt ((𝓡 3).prod (𝓡 3)) q q = q := by simp [chartAt_self_eq]
  have hgauss := closed_gaussForm h₁₂ h₁ h₂
  have hall := hc q h₁₂ h₁ h₂
  unfold extDeriv at hgauss hall
  rw [formInChartB_gaussForm, hr, he, extDerivWithin_univ] at hgauss
  rw [formInChartB_perturbed, hr, he, extDerivWithin_univ] at hall
  rw [show _root_.extDeriv (fun z => pullSolid gap z + unclosedTerm z) q =
    _root_.extDeriv (pullSolid gap) q + _root_.extDeriv unclosedTerm q from
      extDeriv_fun_add ((contDiffAt_pullSolid (contDiffAt_gap h₁ h₂)
        (gap_ne_zero h₁₂)).differentiableAt (by simp))
          (contDiff_unclosedTerm.differentiable (by simp) q)] at hall
  replace hgauss : _root_.extDeriv (pullSolid gap) q = 0 := hgauss
  replace hall : _root_.extDeriv (pullSolid gap) q + _root_.extDeriv unclosedTerm q = 0 := hall
  rw [hgauss, zero_add] at hall
  have hd : fderiv ℝ unclosedTerm q =
      (fderiv ℝ faceProduct q).smulRight (wedge fstCoord sndCoord) :=
    ((contDiff_faceProduct.differentiable (by simp) q).hasFDerivAt.smul_const
      (wedge fstCoord sndCoord)).fderiv
  let u₀ : E × E := (EuclideanSpace.single 1 1, 0)
  let u₁ : E × E := (EuclideanSpace.single 0 1, 0)
  let u₂ : E × E := (0, EuclideanSpace.single 0 1)
  have e₀ : (0 : Fin 3).removeNth ![u₀, u₁, u₂] = ![u₁, u₂] := by funext i; fin_cases i <;> rfl
  have e₁ : (1 : Fin 3).removeNth ![u₀, u₁, u₂] = ![u₀, u₂] := by funext i; fin_cases i <;> rfl
  have e₂ : (2 : Fin 3).removeNth ![u₀, u₁, u₂] = ![u₀, u₁] := by funext i; fin_cases i <;> rfl
  have h := DFunLike.congr_fun hall ![u₀, u₁, u₂]
  unfold _root_.extDeriv at h
  rw [hd, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
  erw [Fin.sum_univ_three] at h
  simp [e₀, e₁, e₂, wedge_apply, fderiv_faceProduct_apply, fstCoord, sndCoord, q, u₀, u₁, u₂,
    inner_sub_left, EuclideanSpace.inner_single_left, norm_sub_sq_real] at h
  norm_num at h

/-- An exact term that does not change sign under the exchange of the points. -/
def unsymmetricTerm (p : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  wedge (fderiv ℝ faceProduct p) fstCoord

theorem unsymmetricTerm_eq_extDeriv : unsymmetricTerm = _root_.extDeriv fun z =>
    faceProduct z • ContinuousAlternatingMap.ofSubsingleton ℝ (E × E) ℝ (0 : Fin 1) fstCoord := by
  funext p
  unfold unsymmetricTerm wedge _root_.extDeriv
  exact congrArg _ (((contDiff_faceProduct.differentiable (by simp) p).hasFDerivAt.smul_const
    (ContinuousAlternatingMap.ofSubsingleton ℝ (E × E) ℝ (0 : Fin 1) fstCoord)).fderiv).symm

theorem contDiff_unsymmetricTerm : ContDiff ℝ ∞ unsymmetricTerm :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E × E) ℝ).contDiff.comp
    ((contDiff_faceProduct.fderiv_right le_rfl).smulRight contDiff_const)

theorem unsymmetricTerm_eq_zero {p : E × E} (h : p.1 = 0 ∨ p.1 = p.2) : unsymmetricTerm p = 0 := by
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i : 1; fin_cases i <;> rfl⟩
  simp [unsymmetricTerm, wedge_apply, fderiv_faceProduct_eq_zero h]

/-- Non-example: Gauss's form plus an exact term vanishing on the boundary, which does not change
sign under the exchange of the points, is no propagator. -/
theorem not_isPropagator_unsymmetric :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 translations
      (perturbed unsymmetricTerm) := by
  rintro ⟨-, -, -, ha, -⟩
  set x : E := EuclideanSpace.single 1 1
  set y : E := EuclideanSpace.single 2 1
  have hx : x ≠ 0 := by simp [x]
  have hy : y ≠ 0 := by simp [y]
  have hxy : x ≠ y := fun h => by simpa [x, y] using congrArg (fun z : E => z 1) h
  set u : E := EuclideanSpace.single 1 1
  set w : E := EuclideanSpace.single 0 1
  have h := ha x y hxy hx hy u 0 w 0
  replace h : gaussForm (y, x) ![(0, u), (0, w)] + unsymmetricTerm (y, x) ![(0, u), (0, w)] =
      -(gaussForm (x, y) ![(u, 0), (w, 0)] + unsymmetricTerm (x, y) ![(u, 0), (w, 0)]) := h
  rw [antisymm_gaussForm hx hy] at h
  simp [unsymmetricTerm, wedge_apply, fderiv_faceProduct_apply, fstCoord, x, y, u, w,
    inner_sub_left, EuclideanSpace.inner_single_left, norm_sub_sq_real] at h
  norm_num at h

/-- A function of two points, smooth unless both are at infinity: at the pair `(s t α, s b)` its
derivative in `t` at `t = 0` grows like the inverse square of `s`. -/
def cornerFunction (p : E × E) : ℝ :=
  ⟪p.1, p.2⟫ * ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) /
    (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 3))

/-- An exact term that changes sign under the exchange of the points and is smooth unless both are
at infinity. -/
def cornerTerm (p : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  wedge (fderiv ℝ cornerFunction p) (fstCoord - sndCoord)

theorem contDiffAt_cornerFunction {p : E × E} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ cornerFunction p := by
  have h₁ : ContDiffAt ℝ ∞ (fun p : E × E => ‖p.1‖ ^ 2) p := contDiffAt_fst.norm_sq ℝ
  have h₂ : ContDiffAt ℝ ∞ (fun p : E × E => ‖p.2‖ ^ 2) p := contDiffAt_snd.norm_sq ℝ
  exact (contDiffAt_fst.inner ℝ contDiffAt_snd).mul
    ((h₁.add h₂).div ((h₁.mul h₂).add ((h₁.add h₂).pow 3)) (by positivity))

theorem fderiv_cornerFunction {y : E} (hy : y ≠ 0) (w : E × E) :
    fderiv ℝ cornerFunction (0, y) w = ⟪w.1, y⟫ / ‖y‖ ^ 4 := by
  have h₁ : ContDiffAt ℝ ∞ (fun p : E × E => ‖p.1‖ ^ 2) (0, y) := contDiffAt_fst.norm_sq ℝ
  have h₂ : ContDiffAt ℝ ∞ (fun p : E × E => ‖p.2‖ ^ 2) (0, y) := contDiffAt_snd.norm_sq ℝ
  have hg := ((h₁.add h₂).div ((h₁.mul h₂).add ((h₁.add h₂).pow 3))
    (by simp [hy])).differentiableAt (by simp)
  have hN := (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := (0, y))).inner ℝ
    (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := (0, y)))
  rw [show fderiv ℝ cornerFunction (0, y) = _ from (hN.mul hg.hasFDerivAt).fderiv]
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  simp
  field_simp

/-- Two forms that are continuous up to a corner do not differ there by an unbounded amount: their
difference along `c s t` is not `g s t` for `s, t > 0` when `g s 0` is inverse to `s`. -/
theorem not_unbounded {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F F₁ : P → P [⋀^Fin 2]→L[ℝ] ℝ} {dom : Set P} (hF : ContinuousOn F dom)
    (hF₁ : ContinuousOn F₁ dom) {c : ℝ → ℝ → P} (hc : Continuous fun q : ℝ × ℝ => c q.1 q.2)
    {ε : ℝ} (hε : 0 < ε) (hd : ∀ s t, 0 ≤ s → s < ε → 0 ≤ t → t < ε → c s t ∈ dom) {u v : P}
    {g : ℝ → ℝ → ℝ} (hval : ∀ s t, 0 < s → s < ε → 0 < t → t < ε →
      F (c s t) ![u, v] - F₁ (c s t) ![u, v] = g s t)
    (hg : ∀ s, 0 < s → ContinuousAt (g s) 0) {k : ℝ} (hk : k ≠ 0)
    (h0 : ∀ s, 0 < s → s * g s 0 = k) : False := by
  have hne : (nhdsWithin (0 : ℝ) (Ioo 0 ε)).NeBot := left_nhdsWithin_Ioo_neBot hε
  have hlim : ∀ b : ℝ → P, Continuous b → b 0 ∈ dom → MapsTo b (Ioo 0 ε) dom →
      Filter.Tendsto (fun r => F (b r) ![u, v] - F₁ (b r) ![u, v]) (nhdsWithin 0 (Ioo 0 ε))
        (nhds (F (b 0) ![u, v] - F₁ (b 0) ![u, v])) := fun b hb h₀ h =>
    ((ContinuousAlternatingMap.apply ℝ P ℝ ![u, v]).continuous.tendsto _).comp
      (((hF.continuousWithinAt h₀).comp hb.continuousWithinAt h).sub
        ((hF₁.continuousWithinAt h₀).comp hb.continuousWithinAt h))
  have hzero : ∀ s : ℝ, 0 < s → s < ε → F (c s 0) ![u, v] - F₁ (c s 0) ![u, v] = g s 0 := by
    intro s hs hs1
    refine tendsto_nhds_unique (hlim (c s) (hc.comp (by fun_prop : Continuous fun t => (s, t)))
      (hd s 0 hs.le hs1 le_rfl hε) fun t ht => hd s t hs.le hs1 ht.1.le ht.2)
      (((hg s hs).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using (hval s t hs hs1 ht.1 ht.2).symm
  have h := ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul
    (hlim (fun s => c s 0) (hc.comp (by fun_prop : Continuous fun s => (s, (0 : ℝ))))
      (hd 0 0 le_rfl hε le_rfl hε) fun s hs => hd s 0 hs.1.le hs.2 le_rfl hε)
  refine hk (tendsto_nhds_unique ((tendsto_const_nhds (x := k)).congr' ?_)
    (h.trans (by rw [id, zero_mul])))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hzero s hs.1 hs.2, id, h0 s hs.1]

/-- Non-example: Gauss's form plus an exact term that changes sign under the exchange of the points
and vanishes on the boundary, but is not smooth where both points tend to infinity and the first
one faster, is no propagator. -/
theorem not_isPropagator_corner :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 translations (perturbed cornerTerm) := by
  rintro ⟨-, -, -, -, -, -, F, hF, hin, -⟩
  obtain ⟨F₁, hF₁, hin₁, -⟩ := hasFasterInfinityValue_gaussForm
  let a : E := EuclideanSpace.single 1 1
  let u : ℝ × ℝ × E × E := (0, 1, 0, 0)
  let v : ℝ × ℝ × E × E := (0, 0, 0, EuclideanSpace.single 0 1)
  have ha : a ≠ 0 := by simp [a]
  have hmem : ∀ s t : ℝ, 0 ≤ s → s < 1 → 0 ≤ t → t < 1 → (s, t, a, a) ∈
      {q : ℝ × ℝ × E × E | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧
        q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧ ‖(q.1 * q.2.1) • q.2.2.1‖ < 1 ∧ ‖q.1 • q.2.2.2‖ < 1} := by
    intro s t hs hs1 ht ht1
    refine ⟨hs, ht, ha, ha, fun h => ?_, ?_, ?_⟩
    · simpa [a, ht1.ne] using congrArg (fun x : E => x 1) h
    · simp [a, norm_smul, abs_of_nonneg hs, abs_of_nonneg ht]
      nlinarith
    · simp [a, norm_smul, abs_of_nonneg hs, hs1]
  refine not_unbounded hF.continuousOn hF₁.continuousOn (c := fun s t => (s, t, a, a)) (u := u)
    (v := v) (by fun_prop) one_pos hmem (g := fun s t =>
      -(s * fderiv ℝ cornerFunction ((s * t) • a, s • a) (s • a, 0))) (fun s t hs hs1 ht ht1 => ?_)
    (fun s hs => ?_) (k := -1) (by simp) fun s hs => ?_
  · have hpos : ∀ i, 0 < twoDepths (E × E) i (s, t, a, a) := by
      intro i
      fin_cases i
      exacts [hs, ht]
    let Q : ℝ × ℝ × E × E → E × E := fun q => ((q.1 * q.2.1) • q.2.2.1, q.1 • q.2.2.2)
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × E × E) (p := (s, t, a, a))
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × E × E) (p := (s, t, a, a))
    have hQ : HasFDerivAt Q _ (s, t, a, a) :=
      ((h₁.mul h₂.fst).smul h₂.snd.fst).prodMk (h₁.smul h₂.snd.snd)
    have hsum : F (s, t, a, a) = F₁ (s, t, a, a) +
        (cornerTerm (Q (s, t, a, a))).compContinuousLinearMap (fderiv ℝ Q (s, t, a, a)) := by
      rw [hin _ (hmem s t hs.le hs1 ht.le ht1) hpos, hin₁ _ (hmem s t hs.le hs1 ht.le ht1) hpos]
      simp only [id, Q, mfderiv_pair hQ.differentiableAt]
      rfl
    have e : ∀ L : ℝ × ℝ × E × E →L[ℝ] E × E, ⇑L ∘ ![u, v] = ![L u, L v] := fun L => by
      ext i : 1; fin_cases i <;> rfl
    rw [hsum, ContinuousAlternatingMap.add_apply, add_sub_cancel_left,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, e, cornerTerm, wedge_apply, hQ.fderiv]
    simp [fstCoord, sndCoord, a, u, v, Q, mul_comm]
  · have hc : ContinuousAt (fderiv ℝ cornerFunction) ((s * 0) • a, s • a) :=
      ((contDiffAt_cornerFunction (p := ((s * 0) • a, s • a))
        (smul_ne_zero hs.ne' ha)).fderiv_right (m := 0) (by simp)).continuousAt
    have hg : ContinuousAt (fun t : ℝ => ((s * t) • a, s • a)) 0 := by fun_prop
    exact (((hc.comp_of_eq hg rfl).clm_apply continuousAt_const).const_mul s).neg
  · rw [mul_zero, zero_smul, fderiv_cornerFunction (smul_ne_zero hs.ne' ha)]
    simp [a, norm_smul, abs_of_pos hs]
    field_simp

/-- A function of two points, smooth unless both are at infinity: where they are equal it grows like
the inverse square of their coordinates. -/
def collisionFunction (p : E × E) : ℝ :=
  ⟪p.1, p.2⟫ / (‖p.1 - p.2‖ ^ 2 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2)

/-- An exact term that changes sign under the exchange of the points and is smooth unless both are
at infinity. -/
def collisionTerm (p : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  wedge (fderiv ℝ collisionFunction p) (fstCoord - sndCoord)

theorem contDiffAt_collisionFunction {p : E × E} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ collisionFunction p :=
  (contDiffAt_fst.inner ℝ contDiffAt_snd).div (((contDiffAt_fst.sub contDiffAt_snd).norm_sq ℝ).add
    (((contDiffAt_fst.norm_sq ℝ).add (contDiffAt_snd.norm_sq ℝ)).pow 2)) (by positivity)

theorem fderiv_collisionFunction {x : E} (hx : x ≠ 0) :
    fderiv ℝ collisionFunction (x, x) (x, x) = -(2 * ‖x‖ ^ 2)⁻¹ := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hd : HasDerivAt (fun r : ℝ => collisionFunction ((x, x) + (r : ℝ) • (x, x)))
      (fderiv ℝ collisionFunction (x, x) (x, x)) 0 := by
    have h₁ : HasDerivAt (fun r : ℝ => (x, x) + r • (x, x)) (x, x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x, x)).const_add (x, x)
    have h₂ :=
      ((contDiffAt_collisionFunction (p := (x, x)) hx).differentiableAt (by simp)).hasFDerivAt
    exact (show HasFDerivAt collisionFunction _ ((x, x) + (0 : ℝ) • (x, x)) by
      simpa using h₂).comp_hasDerivAt (0 : ℝ) h₁
  have hn : HasDerivAt (fun r : ℝ => ((1 + r) ^ 2)⁻¹ * (4 * ‖x‖ ^ 2)⁻¹) (-(2 * ‖x‖ ^ 2)⁻¹) 0 := by
    have h₁ := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).inv (by simp)).mul_const
      (4 * ‖x‖ ^ 2)⁻¹
    refine h₁.congr_deriv ?_
    simp
    field_simp
    norm_num
  refine hd.unique (hn.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with r hr
  have hr' : 1 + r ≠ 0 := by linarith
  have e : ((x, x) + r • (x, x) : E × E) = ((1 + r) • x, (1 + r) • x) := by
    ext <;> simp <;> ring
  rw [e]
  simp [collisionFunction, norm_smul, mul_pow]
  field_simp
  norm_num

/-- Non-example: Gauss's form plus an exact term that changes sign under the exchange of the points
and vanishes on the boundary, but is not smooth where both points tend to infinity and to each
other, is no propagator. -/
theorem not_isPropagator_collision :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 translations (perturbed collisionTerm) := by
  rintro ⟨-, -, -, -, -, ⟨F, hF, hin, -⟩, -⟩
  obtain ⟨F₁, hF₁, hin₁, -⟩ := hasInfinityValue_gaussForm
  let a : E := EuclideanSpace.single 0 1
  let u : ℝ × ℝ × E × E := (0, 1, 0, 0)
  let v : ℝ × ℝ × E × E := (0, 0, a, 0)
  have ha : a ≠ 0 := by simp [a]
  have h1 (t : ℝ) : a + t • a = (1 + t) • a := by rw [add_smul, one_smul]
  have hmem : ∀ s t : ℝ, 0 ≤ s → s < 1 / 2 → 0 ≤ t → t < 1 / 2 → (s, t, a, a) ∈
      {q : ℝ × ℝ × E × E | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧
        q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧ ‖q.1 • q.2.2.1‖ < 1 ∧
        ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < 1} := by
    intro s t hs hs1 ht ht1
    have h0 : 0 < 1 + t := by linarith
    refine ⟨hs, ht, ha, ha, ?_, ?_, ?_⟩
    · simp [h1, ha, h0.ne']
    · simp [a, norm_smul, abs_of_nonneg hs]
      linarith
    · simp [h1, a, norm_smul, abs_of_nonneg hs, abs_of_nonneg h0.le]
      nlinarith
  refine not_unbounded hF.continuousOn hF₁.continuousOn (c := fun s t => (s, t, a, a)) (u := u)
    (v := v) (by fun_prop) one_half_pos hmem (g := fun s t =>
      s * fderiv ℝ collisionFunction (s • a, s • (a + t • a)) (s • a, s • a))
    (fun s t hs hs1 ht ht1 => ?_) (fun s hs => ?_) (k := -(1 / 2)) (by norm_num) fun s hs => ?_
  · have hpos : ∀ i, 0 < twoDepths (E × E) i (s, t, a, a) := by
      intro i
      fin_cases i
      exacts [hs, ht]
    let Q : ℝ × ℝ × E × E → E × E := fun q => (q.1 • q.2.2.1, q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × E × E) (p := (s, t, a, a))
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × E × E) (p := (s, t, a, a))
    have hQ : HasFDerivAt Q _ (s, t, a, a) :=
      (h₁.smul h₂.snd.fst).prodMk (h₁.smul (h₂.snd.fst.add (h₂.fst.smul h₂.snd.snd)))
    have hsum : F (s, t, a, a) = F₁ (s, t, a, a) +
        (collisionTerm (Q (s, t, a, a))).compContinuousLinearMap (fderiv ℝ Q (s, t, a, a)) := by
      rw [hin _ (hmem s t hs.le hs1 ht.le ht1) hpos, hin₁ _ (hmem s t hs.le hs1 ht.le ht1) hpos]
      simp only [id, Q, mfderiv_pair hQ.differentiableAt]
      rfl
    have e : ∀ L : ℝ × ℝ × E × E →L[ℝ] E × E, ⇑L ∘ ![u, v] = ![L u, L v] := fun L => by
      ext i : 1; fin_cases i <;> rfl
    rw [hsum, ContinuousAlternatingMap.add_apply, add_sub_cancel_left,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, e, collisionTerm, wedge_apply,
      hQ.fderiv]
    simp [fstCoord, sndCoord, a, u, v, Q, mul_comm]
  · have hc : ContinuousAt (fderiv ℝ collisionFunction) (s • a, s • (a + (0 : ℝ) • a)) :=
      ((contDiffAt_collisionFunction (p := (s • a, s • (a + (0 : ℝ) • a)))
        (by simp [hs.ne', ha])).fderiv_right (m := 0) (by simp)).continuousAt
    have hg : ContinuousAt (fun t : ℝ => (s • a, s • (a + t • a))) 0 := by fun_prop
    exact ((hc.comp_of_eq hg rfl).clm_apply continuousAt_const).const_mul s
  · rw [zero_smul, add_zero, fderiv_collisionFunction (smul_ne_zero hs.ne' ha)]
    simp [a, norm_smul, abs_of_pos hs]
    field_simp

/-- A function of two points, smooth unless both are at infinity: where the points are equal it is a
quarter of the inverse of their squared distance from infinity. -/
def meetingFunction (p : E × E) : ℝ :=
  ⟪p.1, p.2⟫ / (‖p.1 - p.2‖ ^ 2 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2)

/-- An exact term that changes sign under the exchange of the points and is smooth unless both are
at infinity. -/
def meetingTerm (p : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  wedge (fderiv ℝ meetingFunction p) (fstCoord - sndCoord)

theorem contDiffAt_meetingFunction {p : E × E} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ meetingFunction p :=
  (contDiffAt_fst.inner ℝ contDiffAt_snd).div (((contDiffAt_fst.sub contDiffAt_snd).norm_sq ℝ).add
    (((contDiffAt_fst.norm_sq ℝ).add (contDiffAt_snd.norm_sq ℝ)).pow 2)) (by positivity)

theorem fderiv_meetingFunction {x : E} (hx : x ≠ 0) :
    fderiv ℝ meetingFunction (x, x) (x, x) = -(2 * ‖x‖ ^ 2)⁻¹ := by
  have h : HasDerivAt (fun r : ℝ => (x, x) + r • (x, x)) (x, x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x, x)).const_add (x, x)
  have h₁ := (show HasFDerivAt meetingFunction (fderiv ℝ meetingFunction (x, x))
    ((x, x) + (0 : ℝ) • (x, x)) by
      simpa using ((contDiffAt_meetingFunction (p := (x, x)) hx).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h
  have h₀ : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h₂ : (meetingFunction ∘ fun r : ℝ => (x, x) + r • (x, x)) =ᶠ[nhds 0]
      fun r => (4 * ‖x‖ ^ 2 * (1 + r) ^ 2)⁻¹ := by
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne
      (show (1 : ℝ) + id 0 ≠ 0 by simp)] with r hr
    replace hr : 1 + r ≠ 0 := hr
    have e : x + r • x = (1 + r) • x := by rw [add_smul, one_smul]
    simp only [Function.comp_apply, meetingFunction, Prod.smul_mk, Prod.mk_add_mk, e, sub_self,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, RCLike.conj_to_real, norm_zero]
    field_simp
    ring
  have h₃ : HasDerivAt (fun r : ℝ => (4 * ‖x‖ ^ 2 * (1 + r) ^ 2)⁻¹) (-(2 * ‖x‖ ^ 2)⁻¹) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_mul (4 * ‖x‖ ^ 2)).inv
      (by simp [h₀])
    refine h.congr_deriv ?_
    simp
    field_simp
    norm_num
  exact h₁.unique (h₃.congr_of_eventuallyEq h₂)

/-- Non-example: Gauss's form plus an exact term that changes sign under the exchange of the points
and vanishes on the boundary, but is not smooth where both points tend to infinity and to each
other, is no propagator. -/
theorem not_isPropagator_meeting :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 translations (perturbed meetingTerm) := by
  rintro ⟨-, -, -, -, -, ⟨F, hF, hin, -⟩, -⟩
  obtain ⟨F₁, hF₁, hin₁, -⟩ := hasInfinityValue_gaussForm
  let a : E := EuclideanSpace.single 0 1
  let u : ℝ × ℝ × E × E := (0, 0, a, 0)
  let v : ℝ × ℝ × E × E := (0, 1, 0, 0)
  set dom : Set (ℝ × ℝ × E × E) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧
    q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧ ‖q.1 • q.2.2.1‖ < 1 ∧
      ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < 1} with hdom
  have ha : a ≠ 0 := by simp [a]
  have hmem : ∀ s t : ℝ, 0 ≤ s → s < 1 / 2 → 0 ≤ t → t < 1 → (s, t, a, a) ∈ dom := by
    intro s t hs hs1 ht ht1
    have e : a + t • a = (1 + t) • a := by rw [add_smul, one_smul]
    have h0 : 0 < 1 + t := by linarith
    refine ⟨hs, ht, ha, ha, ?_, ?_, ?_⟩
    · simp [e, ha, h0.ne']
    · simp [a, norm_smul, abs_of_nonneg hs]
      linarith
    · simp [e, a, norm_smul, abs_of_nonneg hs, abs_of_nonneg h0.le]
      nlinarith
  -- the value of the added term, for `s, t > 0`
  have hval : ∀ s t : ℝ, 0 < s → s < 1 / 2 → 0 < t → t < 1 →
      F (s, t, a, a) ![u, v] - F₁ (s, t, a, a) ![u, v] =
        -(s * fderiv ℝ meetingFunction (s • a, s • (a + t • a)) (s • a, s • a)) := by
    intro s t hs hs1 ht ht1
    have hpos : ∀ i, 0 < twoDepths (E × E) i (s, t, a, a) := by
      intro i
      fin_cases i
      exacts [hs, ht]
    let Q : ℝ × ℝ × E × E → E × E := fun q =>
      (q.1 • q.2.2.1, q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × E × E) (p := (s, t, a, a))
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × E × E) (p := (s, t, a, a))
    have hQ : HasFDerivAt Q _ (s, t, a, a) :=
      (h₁.smul h₂.snd.fst).prodMk (h₁.smul (h₂.snd.fst.add (h₂.fst.smul h₂.snd.snd)))
    have hsum : F (s, t, a, a) = F₁ (s, t, a, a) +
        (meetingTerm (Q (s, t, a, a))).compContinuousLinearMap (fderiv ℝ Q (s, t, a, a)) := by
      rw [hin _ (hmem s t hs.le hs1 ht.le ht1) hpos, hin₁ _ (hmem s t hs.le hs1 ht.le ht1) hpos]
      simp only [id, Q, mfderiv_pair hQ.differentiableAt]
      rfl
    have e : ∀ L : ℝ × ℝ × E × E →L[ℝ] E × E, ⇑L ∘ ![u, v] = ![L u, L v] := fun L => by
      ext i : 1; fin_cases i <;> rfl
    rw [hsum, ContinuousAlternatingMap.add_apply, add_sub_cancel_left,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, e, meetingTerm, wedge_apply,
      hQ.fderiv]
    simp [fstCoord, sndCoord, a, u, v, Q, mul_comm]
  have hne : (nhdsWithin (0 : ℝ) (Ioo 0 (1 / 2))).NeBot := left_nhdsWithin_Ioo_neBot (by norm_num)
  have hlim : ∀ g : ℝ → ℝ × ℝ × E × E, Continuous g → g 0 ∈ dom → MapsTo g (Ioo 0 (1 / 2)) dom →
      Filter.Tendsto (fun r => F (g r) ![u, v] - F₁ (g r) ![u, v]) (nhdsWithin 0 (Ioo 0 (1 / 2)))
        (nhds (F (g 0) ![u, v] - F₁ (g 0) ![u, v])) := fun g hg h₀ h =>
    ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × E × E) ℝ ![u, v]).continuous.tendsto _).comp
      (((hF.continuousOn.continuousWithinAt h₀).comp hg.continuousWithinAt h).sub
        ((hF₁.continuousOn.continuousWithinAt h₀).comp hg.continuousWithinAt h))
  have hzero : ∀ s : ℝ, 0 < s → s < 1 / 2 →
      F (s, 0, a, a) ![u, v] - F₁ (s, 0, a, a) ![u, v] = (2 * s)⁻¹ := by
    intro s hs hs1
    have hsa : s • a ≠ 0 := smul_ne_zero hs.ne' ha
    have hd : Filter.Tendsto (fun t : ℝ =>
        -(s * fderiv ℝ meetingFunction (s • a, s • (a + t • a)) (s • a, s • a)))
        (nhdsWithin 0 (Ioo 0 (1 / 2)))
        (nhds (-(s * fderiv ℝ meetingFunction (s • a, s • (a + (0 : ℝ) • a)) (s • a, s • a)))) := by
      have hc : ContinuousAt (fderiv ℝ meetingFunction) (s • a, s • (a + (0 : ℝ) • a)) :=
        ((contDiffAt_meetingFunction (by simpa using hsa)).fderiv_right (m := 0)
          (by simp)).continuousAt
      have hg : ContinuousAt (fun t : ℝ => (s • a, s • (a + t • a))) 0 := by fun_prop
      exact (((hc.comp_of_eq hg rfl).clm_apply
        continuousAt_const).const_mul s).neg.tendsto.mono_left nhdsWithin_le_nhds
    refine (tendsto_nhds_unique (hlim (fun t => (s, t, a, a)) (by fun_prop)
      (hmem s 0 hs.le hs1 le_rfl one_pos) fun t ht => hmem s t hs.le hs1 ht.1.le
        (ht.2.trans (by norm_num))) (hd.congr' ?_)).trans ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        (hval s t hs hs1 ht.1 (ht.2.trans (by norm_num))).symm
    · rw [zero_smul, add_zero, fderiv_meetingFunction hsa]
      simp [a, norm_smul, abs_of_pos hs]
      field_simp
  have h := hlim (fun s => (s, 0, a, a)) (by fun_prop)
    (hmem 0 0 le_rfl (by norm_num) le_rfl one_pos) fun s hs => hmem s 0 hs.1.le hs.2 le_rfl one_pos
  have h' := ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul h
  have h'' := tendsto_nhds_unique h' ((tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hzero s hs.1 hs.2]
    have := hs.1.ne'
    simp only [id]
    field_simp))
  simp at h''

/-- A smooth function which is zero on the unit ball and one where the squared norm is at least
two. -/
def farStep (p : E) : ℝ := Real.smoothTransition (‖p‖ ^ 2 - 1)

theorem contDiff_farStep : ContDiff ℝ ∞ farStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

/-- The unipotent map which adds `c` times the second coordinate to the first. -/
def tilt (c : ℝ) : E ≃ₗ[ℝ] E where
  toFun v := v + (c * v 1) • EuclideanSpace.single 0 1
  map_add' v w := by simp only [PiLp.add_apply]; module
  map_smul' a v := by simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; module
  invFun v := v - (c * v 1) • EuclideanSpace.single 0 1
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The frame of translations tilted away from the point at infinity. -/
def tilted (p : E) : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p := (tilt (farStep p)).trans (translations p)

/-- The frame of translations tilted by a smooth function which vanishes within a radius is standard
within that radius. -/
theorem isStandardAtInfinity_tilt {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ} (h0 : 0 < r)
    (h1 : r ≤ 1) (hfr : ∀ w, ‖w‖ < r → f w = 0) :
    IsStandardAtInfinity invertedOrientation (id : E → E) r
      (fun p => (tilt (f p)).trans (translations p)) := by
  obtain ⟨he, -, -, -, ho, hs⟩ := isStandardAtInfinity_translations
  refine ⟨he, h0, h1, ?_, fun p hp => ?_, fun w hw hlt v => ?_⟩
  · have hbasis : ∀ p : E,
        (fun i => (tilt (f p)).trans (translations p) (EuclideanSpace.single i 1)) =
          ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
            ((tilt (f p)).trans (translations p))) := fun p => by
      funext i
      rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i p hp => ?_⟩
    · show LinearIndependent ℝ
        fun i => (tilt (f p)).trans (translations p) (EuclideanSpace.single i 1)
      rw [hbasis]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).linearIndependent
    · show ⊤ ≤ Submodule.span ℝ
        (Set.range fun i => (tilt (f p)).trans (translations p) (EuclideanSpace.single i 1))
      rw [hbasis]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).span_eq.ge
    · have hv : ContDiff ℝ ∞ fun q : E => tilt (f q) (EuclideanSpace.single i 1) :=
        contDiff_const.add ((hf.mul contDiff_const).smul contDiff_const)
      have hflat : ContDiffAt ℝ ∞ (fun q : E => ‖q‖ ^ 2 • tilt (f q) (EuclideanSpace.single i 1) -
          (2 * ⟪q, tilt (f q) (EuclideanSpace.single i 1)⟫) • q) p :=
        ((contDiff_norm_sq ℝ).contDiffAt.smul hv.contDiffAt).sub
          ((contDiffAt_const.mul (contDiffAt_id.inner ℝ hv.contDiffAt)).smul contDiffAt_id)
      refine (contMDiffAt_vectorSpace_iff_contDiffAt.2
        (hflat.congr_of_eventuallyEq ?_)).contMDiffWithinAt
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq using translations_apply hq _
  · have hdet : LinearMap.det (tilt (f p) : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, tilt]
    have hpos : _root_.Orientation.map (Fin (finrank ℝ E)) (tilt (f p))
        ((Orientation.euclidean 3).toFun 0) = (Orientation.euclidean 3).toFun 0 :=
      (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 (hdet ▸ one_pos)
    refine Eq.trans ?_ ((congrArg (_root_.Orientation.map _ (translations p)) hpos).trans (ho p hp))
    show _root_.Orientation.map _ ((tilt (f p)).trans (translations p)) _ = _
    generalize (Orientation.euclidean 3).toFun 0 = o₀
    induction o₀ using Module.Ray.ind with | _ v hv => rfl
  · refine Eq.trans (congrArg (translations w) ?_) (hs w hw (hlt.trans_le h1) v)
    show v + (f w * v 1) • EuclideanSpace.single 0 1 = v
    simp [hfr w hlt]

/-- Example: the tilted frame is standard at infinity. -/
theorem isStandardAtInfinity_tilted :
    IsStandardAtInfinity invertedOrientation (id : E → E) 1 tilted :=
  isStandardAtInfinity_tilt contDiff_farStep one_pos le_rfl fun w hw =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])

/-- The frame of translations tilted from radius one half on. -/
def tiltedFromHalf (p : E) : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (tilt (Real.smoothTransition (4 * ‖p‖ ^ 2 - 1))).trans (translations p)

/-- Example: the frame tilted from radius one half on is standard within the positive radii up to
one half and within no others, though the parametrisation reaches further. -/
theorem isStandardAtInfinity_tiltedFromHalf_iff {r : ℝ} :
    IsStandardAtInfinity invertedOrientation (id : E → E) r tiltedFromHalf ↔ 0 < r ∧ r ≤ 1 / 2 := by
  refine ⟨fun h => ⟨h.2.1, le_of_not_gt fun hr => ?_⟩, fun ⟨h0, h1⟩ => isStandardAtInfinity_tilt
    (f := fun p => Real.smoothTransition (4 * ‖p‖ ^ 2 - 1)) (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)) h0 (h1.trans (by norm_num))
    fun w hw => Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])⟩
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hs0 : 0 < s := one_half_pos.trans hs
  let w : E := s • EuclideanSpace.single 0 1
  have hn : ‖w‖ = s := by simp [w, norm_smul, abs_of_pos hs0]
  have h' := eq_translations h (w := w) (by simp [w, hs0.ne']) (hn.trans_lt hsr)
    (EuclideanSpace.single 1 1)
  have h₀ : tilt (Real.smoothTransition (4 * ‖w‖ ^ 2 - 1)) (EuclideanSpace.single 1 1) =
    EuclideanSpace.single 1 1 := (translations w).injective h'
  have h₁ : Real.smoothTransition (4 * ‖w‖ ^ 2 - 1) = 0 := by
    simpa [tilt] using congrArg (fun x : E => x 0) h₀
  exact (Real.smoothTransition.pos_of_pos (by rw [hn]; nlinarith)).ne' h₁

/-- Non-example: on the diagonal Gauss's form has the solid angle of the frame of translations,
not that of the tilted frame, for which it is therefore no propagator. -/
theorem not_isPropagator_tilted :
    ¬ IsPropagator invertedOrientation (id : E → E) 1 tilted gaussForm := by
  rintro ⟨-, -, -, -, hx, -, -⟩
  obtain ⟨F, hF, hin, hb⟩ := (hx 0).1
  obtain ⟨F₁, hF₁, hin₁, hb₁⟩ := hasDiagonalValue_gaussForm 0
  let z : E := (2 : ℝ) • EuclideanSpace.single 2 1
  let T : E → E := fun v => translations z v
  have hz : z ≠ 0 := by simp [z]
  let q : E × ℝ × E := (z, 0, T (EuclideanSpace.single 1 1))
  let dom : Set (E × ℝ × E) := polarDomain (0 : E) ∩
    {q | (extChartAt (𝓡 3) (0 : E)).symm (polarMap q).1 ≠ id 0 ∧
      (extChartAt (𝓡 3) (0 : E)).symm (polarMap q).2 ≠ id 0}
  have hu : T (EuclideanSpace.single 1 1) = (4 : ℝ) • EuclideanSpace.single 1 1 := by
    show (translations z (EuclideanSpace.single 1 1) : E) = _
    rw [translations_apply hz]
    simp [z, norm_smul, inner_smul_left, EuclideanSpace.inner_single_left]
    norm_num
    rfl
  have hmem : ∀ t : ℝ, 0 ≤ t → (z, t, T (EuclideanSpace.single 1 1)) ∈ dom := fun t ht => by
    refine ⟨⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq], ht, by simp [hu]⟩,
      by simpa [chartAt_self_eq, polarMap] using hz, ?_⟩
    simp [chartAt_self_eq, polarMap, hu, z]
    intro h
    simpa using congrArg (fun x : E => x 2) h
  let a : E × ℝ × E := (0, 0, T (EuclideanSpace.single 2 1))
  let b : E × ℝ × E := (0, 0, T (EuclideanSpace.single 0 1))
  have hagree : F q ![a, b] = F₁ q ![a, b] := by
    have hlim : ∀ F' : E × ℝ × E → (E × ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F' dom →
        Filter.Tendsto (fun t : ℝ => F' (z, t, T (EuclideanSpace.single 1 1)) ![a, b])
          (nhdsWithin 0 (Ioi 0)) (nhds (F' q ![a, b])) := fun F' hF' =>
      ((ContinuousAlternatingMap.apply ℝ (E × ℝ × E) ℝ ![a, b]).continuous.tendsto _).comp
        (ContinuousWithinAt.comp (g := F') (x := (0 : ℝ))
          (hF'.continuousOn.continuousWithinAt (hmem 0 le_rfl))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousWithinAt
          fun t ht => hmem t (le_of_lt ht))
    refine tendsto_nhds_unique (hlim F hF) ((hlim F₁ hF₁).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hin _ (hmem t (le_of_lt ht)) (fun _ => ht), hin₁ _ (hmem t (le_of_lt ht)) (fun _ => ht)]
  rw [hb 0 q (hmem 0 le_rfl) rfl a b rfl rfl, hb₁ 0 q (hmem 0 le_rfl) rfl a b rfl rfl] at hagree
  let G : E × ℝ × E → E := fun p => fderiv ℝ invert p.1 p.2.2
  let S : E →L[ℝ] E := (tilt 1).symm.toLinearMap.toContinuousLinearMap
  have hG : (fun p : E × ℝ × E => framedDirection 0 translations (p.1, p.2.2)) =ᶠ[nhds q] G := by
    filter_upwards [continuousAt_fst.eventually_ne (show q.1 ≠ 0 from hz)] with p hp
    simp only [framedDirection, extChartAt_symm_flat]
    rw [tangentCoordChange_modelSpace_eq_id]
    exact translations_symm_apply hp _
  have hSG : (fun p : E × ℝ × E => framedDirection 0 tilted (p.1, p.2.2)) =ᶠ[nhds q]
      fun p => S (G p) := by
    have hopen : IsOpen {p : E × ℝ × E | 2 < ‖p.1‖ ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds (show 2 < ‖z‖ ^ 2 by simp [z, norm_smul]; norm_num),
      continuousAt_fst.eventually_ne (show q.1 ≠ 0 from hz)] with p hfar hp
    simp only [framedDirection, extChartAt_symm_flat]
    rw [tangentCoordChange_modelSpace_eq_id]
    have h1 : farStep p.1 = 1 := Real.smoothTransition.one_of_one_le
      (by linarith [show 2 < ‖p.1‖ ^ 2 from hfar])
    show (tilt (farStep p.1)).symm ((translations p.1).symm p.2.2) = _
    rw [h1, translations_symm_apply hp]
    rfl
  have hdG : DifferentiableAt ℝ G q :=
    ((((contDiffAt_invert hz).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).comp q
      differentiableAt_fst).clm_apply (differentiableAt_snd.comp q differentiableAt_snd)
  have hfibre : ∀ v : E, fderiv ℝ G q (0, 0, v) = fderiv ℝ invert z v := by
    intro v
    have hline : HasDerivAt (fun t : ℝ => q + t • ((0, 0, v) : E × ℝ × E)) (0, 0, v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, v) : E × ℝ × E)).const_add q
    have hcomp := (show HasFDerivAt G (fderiv ℝ G q) (q + (0 : ℝ) • ((0, 0, v) : E × ℝ × E)) by
      simpa using hdG.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    have hlin : (G ∘ fun t : ℝ => q + t • ((0, 0, v) : E × ℝ × E)) =
        fun t : ℝ => fderiv ℝ invert z q.2.2 + t • fderiv ℝ invert z v := by
      funext t
      simp [G, q]
    rw [hlin] at hcomp
    exact hcomp.unique
      (by simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ invert z v)).const_add
        (fderiv ℝ invert z q.2.2)))
  have hT : ∀ v : E, fderiv ℝ invert z (T v) = v := fun v =>
    (translations_symm_apply hz _).symm.trans ((translations z).symm_apply_apply v)
  rw [hG.fderiv_eq, hG.self_of_nhds, hSG.fderiv_eq, hSG.self_of_nhds,
    show fderiv ℝ (fun p => S (G p)) q = _ from (S.hasFDerivAt.comp q hdG.hasFDerivAt).fderiv]
    at hagree
  simp only [ContinuousLinearMap.comp_apply, a, b, hfibre, hT] at hagree
  rw [show G q = EuclideanSpace.single 1 1 from hT _] at hagree
  have hnorm : ‖S (EuclideanSpace.single 1 1)‖ ^ 2 = 2 := by
    simp [S, tilt, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  rw [SolidAngleSanity.apply_eq_det, SolidAngleSanity.apply_eq_det] at hagree
  simp [S, tilt, Matrix.det_fin_three] at hagree
  have hcube : ‖S (EuclideanSpace.single 1 1)‖ ^ 3 = 1 := by simpa [S, tilt] using hagree
  have := (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 hcube
  rw [this] at hnorm
  norm_num at hnorm

/-! ### Parametrisations and frames which fail one law -/

/-- The function `|t| t` is differentiable, with derivative `2 |t|`. -/
theorem hasDerivAt_abs_mul_self (t : ℝ) : HasDerivAt (fun s : ℝ => |s| * s) (2 * |t|) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Filter.Tendsto (fun s : ℝ => |s|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |0|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    simp only [zero_add, abs_zero, zero_mul, sub_zero, smul_eq_mul]
    field_simp
  · refine ((hasDerivAt_abs ht).mul (hasDerivAt_id t)).congr_deriv ?_
    rw [id, sign_mul_self]
    ring

/-- A homeomorphism of three-space that has a continuous derivative and no second one. -/
def bent (w : E) : E := w + (|w 0| * w 0) • EuclideanSpace.single 0 1

/-- Non-example: a map which is only once continuously differentiable is no parametrisation. -/
theorem not_isEndParametrisation_bent : ¬ IsEndParametrisation invertedOrientation bent := by
  rintro ⟨h, -, -⟩
  have h₁ : ContDiffAt ℝ ∞ bent 0 := (h ⟨0, by simp⟩).contMDiffAt.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun t : ℝ => bent (t • EuclideanSpace.single 0 1) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp 0
      (ContDiffAt.comp (f := fun t : ℝ => t • (EuclideanSpace.single 0 1 : E)) 0
        (by simpa using h₁) (by fun_prop))
  have h₃ : deriv (fun t : ℝ => bent (t • EuclideanSpace.single 0 1) 0) = fun t => 1 + 2 * |t| := by
    funext t
    have : (fun t : ℝ => bent (t • EuclideanSpace.single 0 1) 0) = fun t => t + |t| * t := by
      funext t
      simp [bent]
    rw [this]
    exact ((hasDerivAt_id t).add (hasDerivAt_abs_mul_self t)).deriv
  have h₄ : DifferentiableAt ℝ (fun t : ℝ => 1 + 2 * |t|) 0 := by
    rw [← h₃]
    exact (h₂.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)
  refine not_differentiableAt_abs_zero ?_
  have := (h₄.sub_const 1).const_mul (1 / 2)
  simpa using this

/-- The complex exponential, with period `2π`, on the first two coordinates: a local diffeomorphism
that winds the unit ball around an axis. -/
def wrapped (w : E) : E :=
  !₂[Real.exp (2 * Real.pi * w 0) * Real.cos (2 * Real.pi * w 1),
    Real.exp (2 * Real.pi * w 0) * Real.sin (2 * Real.pi * w 1), w 2]

/-- Non-example: a local diffeomorphism that takes a value twice on the unit ball is no
parametrisation. -/
theorem not_isEndParametrisation_wrapped : ¬ IsEndParametrisation invertedOrientation wrapped := by
  rintro ⟨-, hinj, -⟩
  let w : E := (2 : ℝ)⁻¹ • EuclideanSpace.single 1 1
  have hw : w ∈ Metric.ball (0 : E) 1 := by
    simp [w, norm_smul]
    norm_num
  have h : -w = w := hinj (by simpa using hw) hw (by
    ext i
    fin_cases i <;> simp [wrapped, w, mul_right_comm _ Real.pi])
  have h' := congrArg (fun x : E => x 1) h
  norm_num [w] at h'

/-- Non-example: the identity preserves the usual orientation of three-space, so it parametrises no
neighbourhood of infinity with that orientation. -/
theorem not_isEndParametrisation_id :
    ¬ IsEndParametrisation (Orientation.euclidean 3) (id : E → E) := by
  rintro ⟨-, -, h⟩
  obtain ⟨A, hA, h'⟩ := h 0 (by simp)
  obtain ⟨A', hA', h''⟩ := isEndParametrisation_id.2.2 0 (by simp)
  obtain rfl : A = A' := by
    ext v : 1
    rw [hA, hA']
  exact Module.Ray.ne_neg_self _ (h'.symm.trans h'')

open Classical in
/-- The identity on the open unit ball, constant beyond. -/
def clipped (w : E) : E := if ‖w‖ < 1 then w else 0

/-- Example: a parametrisation counts on the open unit ball only, so it may be constant beyond. -/
theorem isEndParametrisation_clipped : IsEndParametrisation invertedOrientation clipped := by
  have hc : ∀ w : E, ‖w‖ < 1 → clipped w = w := fun w hw => if_pos hw
  have he : ∀ w : E, ‖w‖ < 1 → id =ᶠ[nhds w] clipped := fun w hw => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
    exact (hc v hv).symm
  refine ⟨fun w => isLocalDiffeomorphAt_congr_of_eventuallyEq (isEndParametrisation_id.1 w)
    (he w.1 (mem_ball_zero_iff.1 w.2)), fun v hv w hw h => ?_, fun w hw => ?_⟩
  · rwa [hc v (mem_ball_zero_iff.1 hv), hc w (mem_ball_zero_iff.1 hw)] at h
  · obtain ⟨A, hA, h'⟩ := isEndParametrisation_id.2.2 w hw
    exact ⟨A, fun v => (hA v).trans
      (congrArg (fun L : E →L[ℝ] E => L v) (he w (mem_ball_zero_iff.1 hw)).mfderiv_eq), h'⟩

section Congr

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The boundary conditions look at a polar map near the points with positive depths only. -/
theorem hasBoundaryValue_congr {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q Q' : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E}
    (hQ : ∀ q ∈ dom, (∀ i, 0 < depth i q) → Q' =ᶠ[nhds q] Q)
    (h : HasBoundaryValue η Q dom depth G) : HasBoundaryValue η Q' dom depth G := by
  obtain ⟨F, hF, hη, hb⟩ := h
  refine ⟨F, hF, fun q hq hpos => (hη q hq hpos).trans ?_, hb⟩
  have he := hQ q hq hpos
  have h₁ : (η (Q q) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ) = η (Q' q) := by rw [he.self_of_nhds]
  exact congrArg₂ (fun (w : (E × E) [⋀^Fin 2]→L[ℝ] ℝ) (L : P →L[ℝ] E × E) =>
    w.compContinuousLinearMap L) h₁ he.mfderiv_eq.symm

/-- A boundary condition on a domain holds on every smaller one. -/
theorem hasBoundaryValue_mono {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → M × M} {dom dom' : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E} (hd : dom' ⊆ dom)
    (h : HasBoundaryValue η Q dom depth G) : HasBoundaryValue η Q dom' depth G := by
  obtain ⟨F, hF, hη, hb⟩ := h
  exact ⟨F, hF.mono hd, fun q hq => hη q (hd hq), fun i q hq => hb i q (hd hq)⟩

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e e' : E → M} {r : ℝ}
  {τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- Property: a propagator within a radius is one within every smaller radius. -/
theorem isPropagator_of_le {r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) (h : IsPropagator o e r τ η) :
    IsPropagator o e r' τ η := by
  obtain ⟨⟨he, -, hr1, hτ, hτo, hτe⟩, hη, hd, ha, hx, hi, hf⟩ := h
  refine ⟨⟨he, h0, hr.trans hr1, hτ, hτo, fun w hw hwr => hτe w hw (hwr.trans_le hr)⟩, hη, hd, ha,
    fun x₀ => ⟨(hx x₀).1, hasBoundaryValue_mono ?_ (hx x₀).2⟩, hasBoundaryValue_mono ?_ hi,
    hasBoundaryValue_mono ?_ hf⟩
  · exact fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.1.trans_le hr, hq.2.2.2⟩
  all_goals exact fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
    hq.2.2.2.2.2.1.trans_le hr, hq.2.2.2.2.2.2.trans_le hr⟩

/-- A propagator looks at the parametrisation on the open unit ball only. -/
theorem isPropagator_congr (he : EqOn e' e (Metric.ball 0 1)) (h : IsPropagator o e r τ η) :
    IsPropagator o e' r τ η := by
  have hn : ∀ w : E, ‖w‖ < 1 → e' =ᶠ[nhds w] e := fun w hw =>
    he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
  have h0 : e' 0 = e 0 := he (by simp)
  obtain ⟨⟨⟨hl, hi, ho⟩, hr, hr1, hτ, hτo, hτe⟩, hη, hd, ha, hx, hii, hf⟩ := h
  have hb : ∀ {w : E}, ‖w‖ < r → e' =ᶠ[nhds w] e := fun hw => hn _ (hw.trans_le hr1)
  refine ⟨⟨⟨fun w => isLocalDiffeomorphAt_congr_of_eventuallyEq (hl w)
      (hn w.1 (mem_ball_zero_iff.1 w.2)).symm, hi.congr he.symm, fun w hw =>
      (ho w hw).congr_of_eventuallyEq (hn w (mem_ball_zero_iff.1 hw)).symm⟩, hr, hr1, by rwa [h0],
      by rwa [h0], fun w hw hwr v => ?_⟩, by rwa [h0], by rwa [h0], by rwa [h0], fun x₀ =>
      ⟨?_, ?_⟩, ?_, ?_⟩
  · have h₁ : (τ (e' w) v : E) = τ (e w) v := by rw [(hb hwr).self_of_nhds]
    exact h₁.trans ((hτe w hw hwr v).trans
      (congrArg (fun L : E →L[ℝ] E => L _) (hb hwr).mfderiv_eq.symm))
  · rw [HasDiagonalValue, h0]
    exact (hx x₀).1
  · have h₁ := (hx x₀).2
    rw [HasFirstInfinityValue] at h₁ ⊢
    have hdom : {q : ℝ × E × E | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧
        q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e' 0 ∧
        (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e' (q.1 • q.2.1)} =
        {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧
        q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
        (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)} := by
      ext q
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hq => ?_
      rw [h0, (hb hq).self_of_nhds]
    rw [hdom]
    refine hasBoundaryValue_congr (fun q hq _ => ?_) h₁
    exact ((hb hq.2.2.1).comp_tendsto (Continuous.tendsto (f := fun q : ℝ × E × E => q.1 • q.2.1)
      (by fun_prop) q)).prodMk .rfl
  · refine hasBoundaryValue_congr (fun q hq _ => ?_) hii
    exact ((hb hq.2.2.2.2.2.1).comp_tendsto (Continuous.tendsto
      (f := fun q : ℝ × ℝ × E × E => q.1 • q.2.2.1) (by fun_prop) q)).prodMk
      ((hb hq.2.2.2.2.2.2).comp_tendsto (Continuous.tendsto
        (f := fun q : ℝ × ℝ × E × E => q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)) (by fun_prop) q))
  · refine hasBoundaryValue_congr (fun q hq _ => ?_) hf
    exact ((hb hq.2.2.2.2.2.1).comp_tendsto (Continuous.tendsto
      (f := fun q : ℝ × ℝ × E × E => (q.1 * q.2.1) • q.2.2.1) (by fun_prop) q)).prodMk
      ((hb hq.2.2.2.2.2.2).comp_tendsto (Continuous.tendsto
        (f := fun q : ℝ × ℝ × E × E => q.1 • q.2.2.2) (by fun_prop) q))

end Congr

/-- Example: Gauss's form is a propagator for the parametrisation that is constant beyond the open
unit ball as well. -/
theorem isPropagator_clipped :
    IsPropagator invertedOrientation clipped 1 translations gaussForm :=
  isPropagator_congr (fun _ hw => if_pos (mem_ball_zero_iff.1 hw)) isPropagator_gaussForm

open Classical in
/-- The identity near the origin, constant from radius one half on. -/
def truncated (w : E) : E := if ‖w‖ < 1 / 2 then w else 0

/-- Non-example: a map that is the identity near infinity but constant further out is no
parametrisation of the unit ball, so no frame is standard for it. -/
theorem not_isStandardAtInfinity_truncated :
    ¬ IsStandardAtInfinity invertedOrientation truncated (1 / 2) translations := by
  rintro ⟨⟨-, hinj, -⟩, -⟩
  let w : E := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hw : ‖w‖ = 1 / 2 := by simp [w, norm_smul]
  have h : w = 0 := hinj (by simp [hw]; norm_num) (by simp) (by simp [truncated, hw])
  simp [h] at hw

open Classical in
/-- The frame of translations, tilted from radius two on without a transition. -/
def jumping (p : E) : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (tilt (if ‖p‖ < 2 then 0 else 1)).trans (translations p)

/-- Non-example: the frame that jumps away from infinity is not smooth, so not standard. -/
theorem not_isStandardAtInfinity_jumping :
    ¬ IsStandardAtInfinity invertedOrientation (id : E → E) 1 jumping := by
  rintro ⟨-, -, -, hf, -⟩
  let e₂ : E := EuclideanSpace.single 2 1
  let g : E → E := fun q => jumping q (EuclideanSpace.single 1 1)
  have hp : (2 : ℝ) • e₂ ≠ 0 := by simp [e₂]
  have h₁ : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞ (fun q : E => (Bundle.TotalSpace.mk' E q
      (g q) : TangentBundle (𝓡 3) E)) ((2 : ℝ) • e₂) :=
    (hf.contMDiffOn 1).contMDiffAt (isOpen_compl_singleton.mem_nhds hp)
  have h₂ : ContinuousAt (fun s : ℝ => g (s • e₂) 0) 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun s : ℝ => s • e₂)
        (contMDiffAt_vectorSpace_iff_contDiffAt.1 h₁).continuousAt (by fun_prop))
  have hg : ∀ s : ℝ, 0 < s → g (s • e₂) 0 = if s < 2 then 0 else s ^ 2 := fun s hs => by
    rw [show g (s • e₂) = _ from translations_apply (by simp [e₂, hs.ne']) _]
    have hn : ‖s • e₂‖ = s := by simp [e₂, norm_smul, abs_of_pos hs]
    rw [hn]
    split_ifs <;> simp [tilt, e₂]
  have hne : (nhdsWithin (2 : ℝ) (Ioo 1 2)).NeBot := right_nhdsWithin_Ioo_neBot (by norm_num)
  have h₃ : g ((2 : ℝ) • e₂) 0 = 0 := by
    refine tendsto_nhds_unique (h₂.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 1 2)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hg s (one_pos.trans hs.1), if_pos hs.2]
  rw [hg 2 two_pos] at h₃
  norm_num at h₃

/-! ### Derivatives of every order -/

/-- Property: the parametrisations of a neighbourhood of infinity in three-space are the maps that
are smooth and injective on the open unit ball, with positive Jacobian determinant there. -/
theorem isEndParametrisation_threeSpace_iff {e : E → E} :
    IsEndParametrisation invertedOrientation e ↔
      ContDiffOn ℝ ∞ e (Metric.ball 0 1) ∧ InjOn e (Metric.ball 0 1) ∧
        ∀ w ∈ Metric.ball (0 : E) 1, 0 < (fderiv ℝ e w).det :=
  isEndParametrisation_iff

/-- Property: the frames of three-space standard at infinity within radius `r` are the frame of
translations multiplied by a family `g` of matrices of positive determinant, smooth away from
infinity and the identity within radius `r`. -/
theorem isStandardAtInfinity_threeSpace_iff {r : ℝ} {g : E → E ≃ₗ[ℝ] E} :
    IsStandardAtInfinity invertedOrientation (id : E → E) r
        (fun p => (g p).trans (translations p)) ↔
      0 < r ∧ r ≤ 1 ∧ (∀ v, ContDiffOn ℝ ∞ (fun p => g p v) {0}ᶜ) ∧
        (∀ p, p ≠ 0 → 0 < LinearMap.det (g p : E →ₗ[ℝ] E)) ∧
        ∀ p, p ≠ 0 → ‖p‖ < r → g p = LinearEquiv.refl ℝ E :=
  isStandardAtInfinity_iff

/-- Example: let `ρ` be the product of the norms of two points and of their difference, in inverted
coordinates, `f` a smooth function of two points with `f (y, x) = f (x, y)` and `k ≥ 1`.  Then
Gauss's form plus `d(f ρ ^ k) ∧ d(x₀ - y₀)` is a propagator too. -/
theorem isPropagator_add_exact {f : E × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x y : E, f (y, x) = f (x, y)) {k : ℕ} (hk : 1 ≤ k) :
    IsPropagator invertedOrientation (id : E → E) 1 translations
      (corrected fun p => f p * (‖p.1‖ * ‖p.2‖ * ‖p.1 - p.2‖) ^ k) :=
  isPropagator_corrected hf (Nat.one_le_iff_ne_zero.1 hk) fun p => hs p.1 p.2

/-- Value: Gauss's form plus `d(ρ ^ b) ∧ d(x₀ - y₀)` is a propagator for the natural numbers `b` and
for no other real exponents, with which it has only finitely many derivatives at the boundary. -/
theorem isPropagator_add_exact_rpow_iff (b : ℝ) :
    IsPropagator invertedOrientation (id : E → E) 1 translations
      (corrected fun p => (‖p.1‖ * ‖p.2‖ * ‖p.1 - p.2‖) ^ b) ↔ b ∈ range ((↑) : ℕ → ℝ) :=
  (isPropagator_corrected_rpow_iff b).trans (exists_congr fun _ => eq_comm)

/-! ### Two copies of three-space -/

/-- Example: a frame on two copies of three-space which is constant on the one without a point at
infinity is standard exactly when it is positive there. -/
theorem isStandardAtInfinity_twoSpaces_iff (g : E ≃ₗ[ℝ] E) :
    IsStandardAtInfinity TwoSpaces.orientation (Sum.inl : E → E ⊕ E) 1 (TwoSpaces.frame g) ↔
      0 < LinearMap.det (g : E →ₗ[ℝ] E) :=
  TwoSpaces.isStandardAtInfinity_frame_iff g

/-- Example: on two copies of three-space the pull-back of the solid angle by the direction is a
propagator, and multiplied by `c` at one pair of points, one in each copy, it is none unless
`c = 1`. -/
theorem isPropagator_twoSpaces_iff (c : ℝ) :
    IsPropagator TwoSpaces.orientation (Sum.inl : E → E ⊕ E) 1
      (TwoSpaces.frame (LinearEquiv.refl ℝ E)) (TwoSpaces.form c) ↔ c = 1 :=
  TwoSpaces.isPropagator_form_iff c

/-- Example: the direction is measured in the frame.  For a positive constant frame on the second
copy the propagator takes the solid angle of the coordinates of the direction in it. -/
theorem isPropagator_twoSpaces_framedForm {g : E ≃ₗ[ℝ] E} (hg : 0 < LinearMap.det (g : E →ₗ[ℝ] E)) :
    IsPropagator TwoSpaces.orientation (Sum.inl : E → E ⊕ E) 1 (TwoSpaces.frame g)
      (TwoSpaces.framedForm g) :=
  TwoSpaces.isPropagator_framedForm hg

/-- Non-example: the pull-back of the solid angle by the direction, made zero at pairs with one
point in each copy.  It has the wrong value where the first point tends to infinity and the second
lies in the other copy. -/
theorem not_isPropagator_twoSpaces_apart :
    ¬ IsPropagator TwoSpaces.orientation (Sum.inl : E → E ⊕ E) 1
      (TwoSpaces.frame (LinearEquiv.refl ℝ E))
      (fun p => if p.1.isRight = p.2.isRight then TwoSpaces.form 1 p else 0) := by
  intro h
  refine solidAngleForm_neg_ne_zero 0 (solidAngleForm_eq_zero (h.2.2.2.2.1 (Sum.inr 0)).2
    (c := fun s => (s, EuclideanSpace.single 0 1, 0)) (by fun_prop) one_pos (fun s hs hs1 => ?_)
    (fun s hs _ => hs) (fun s _ _ => ?_) 0 rfl _ _ rfl rfl)
  · have e := TwoSpaces.extChartAt_side_symm true 0 0
    exact ⟨hs, by simp, by simp [norm_smul, abs_of_nonneg hs, hs1],
      (TwoSpaces.extChartAt_side_target true 0).symm ▸ mem_univ _,
      fun h => Sum.inr_ne_inl (e.symm.trans h), fun h => Sum.inr_ne_inl (e.symm.trans h)⟩
  · exact if_neg fun h => Bool.false_ne_true
      (h.trans (congrArg Sum.isRight (TwoSpaces.extChartAt_side_symm true 0 0)))

/-- The propagator of the two copies plus `t ^ b dx₀ ∧ dy₀` at the pairs with one point in each
copy, where `t` is the excess over one of the first coordinate of the point in the first copy. -/
def roughForm (b : ℝ) (p : (E ⊕ E) × (E ⊕ E)) :
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  let t : ℝ := match p with
    | (Sum.inl x, Sum.inr _) => max (x 0 - 1) 0 ^ b
    | (Sum.inr _, Sum.inl y) => max (y 0 - 1) 0 ^ b
    | _ => 0
  (show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from TwoSpaces.form 1 p) + t • wedge fstCoord sndCoord

/-- Non-example: the added term is closed, changes sign under the exchange and vanishes near the
boundary, but if the exponent is no natural number it is not smooth, however many derivatives it
has. -/
theorem not_isPropagator_twoSpaces_roughForm {b : ℝ} (hb : b ∉ range ((↑) : ℕ → ℝ)) :
    ¬ IsPropagator TwoSpaces.orientation (Sum.inl : E → E ⊕ E) 1
      (TwoSpaces.frame (LinearEquiv.refl ℝ E)) (roughForm b) := by
  intro h
  let e₀ : E := EuclideanSpace.single 0 1
  have h₁ := h.2.1 (TwoSpaces.side false e₀, TwoSpaces.side true 0)
  have h₂ := (TwoSpaces.smooth_form_iff 1).2 rfl (TwoSpaces.side false e₀, TwoSpaces.side true 0)
  rw [TwoSpaces.formInChartB_side] at h₁ h₂
  have hc : MapsTo (fun s : ℝ => ((1 + s) • e₀, (0 : E))) (Ico 0 1)
      ((extChartAt ((𝓡 3).prod (𝓡 3)) (TwoSpaces.side false e₀, TwoSpaces.side true 0)).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) (TwoSpaces.side false e₀, TwoSpaces.side true 0)).symm ⁻¹'
          {p | p.1 ≠ p.2 ∧ p.1 ≠ Sum.inl 0 ∧ p.2 ≠ Sum.inl 0}) := fun s hs => by
    have hs' : (1 + s) • e₀ ≠ 0 := smul_ne_zero (by linarith [hs.1]) (by simp [e₀])
    rw [extChartAt_prod, PartialEquiv.prod_target, TwoSpaces.extChartAt_side_target,
      TwoSpaces.extChartAt_side_target]
    refine ⟨⟨mem_univ _, mem_univ _⟩, ?_⟩
    simp only [mem_preimage, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      TwoSpaces.extChartAt_side_symm]
    exact ⟨Sum.inl_ne_inr, fun h => hs' (Sum.inl_injective h), Sum.inr_ne_inl⟩
  have h₃ := (ContinuousAlternatingMap.apply ℝ (E × E) ℝ ![(e₀, 0), (0, e₀)]).contDiff
    |>.comp_contDiffOn ((h₁.sub h₂).comp (f := fun s : ℝ => ((1 + s) • e₀, (0 : E)))
      (by fun_prop) hc)
  refine hb ((exists_nat_eq_of_contDiffOn_rpow h₃ fun s hs => ?_).imp fun _ => Eq.symm)
  have hv : ∀ η : (E × E) [⋀^Fin 2]→L[ℝ] ℝ,
      (η + max (((1 + s) • e₀) 0 - 1) 0 ^ b • wedge fstCoord sndCoord - η)
        ![(e₀, 0), (0, e₀)] = s ^ b := fun η => by
    rw [add_sub_cancel_left]
    simp [wedge_apply, fstCoord, sndCoord, e₀, hs.1.le]
  exact hv _

/-! ### The three-sphere -/

section Sphere

open PropagatorWitnesses (end₃ inv₃ chartX chartW)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Example: the frame of translations of the three-sphere is standard at infinity. -/
theorem isStandardAtInfinity_sphere :
    IsStandardAtInfinity PropagatorWitnesses.orientation end₃ 1 sphereFrame :=
  sphereFrame_isStandardAtInfinity

/-- Example: on the three-sphere, a closed manifold, Gauss's form is a propagator for the frame of
translations. -/
theorem isPropagator_sphereForm :
    IsPropagator PropagatorWitnesses.orientation end₃ 1 sphereFrame sphereForm :=
  sphereForm_isPropagator

/-- Property: on the spheres about a point of the three-sphere the form has total integral one: on
the velocities of their spherical coordinates it is `sin θ / 4π`, whose integral is one. -/
theorem integral_linking_sphereForm (x : E) :
    (∀ θ φ : ℝ, sphereForm ((↑x : S), (↑(x + SolidAngleSanity.sphericalPoint θ φ) : S))
      ![((0 : E), SolidAngleSanity.sphericalPolar θ φ),
        ((0 : E), SolidAngleSanity.sphericalAzimuth θ φ)] = Real.sin θ / (4 * Real.pi)) ∧
    ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..2 * Real.pi, Real.sin θ / (4 * Real.pi) = 1 := by
  refine ⟨fun θ φ => ?_, SolidAngleSanity.integral_sphere.2⟩
  rw [← SolidAngleSanity.integral_sphere.1 θ φ]
  have hd : ∀ u : E × E, fderiv ℝ displacement u =
      ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E := fun u =>
    (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).fderiv (x := u)
  show solidAngleForm (displacement (x, x + SolidAngleSanity.sphericalPoint θ φ))
      (⇑(fderiv ℝ displacement (x, x + SolidAngleSanity.sphericalPoint θ φ)) ∘
        ![((0 : E), SolidAngleSanity.sphericalPolar θ φ),
          ((0 : E), SolidAngleSanity.sphericalAzimuth θ φ)]) = _
  rw [hd, show displacement (x, x + SolidAngleSanity.sphericalPoint θ φ) = _ from
    add_sub_cancel_left x _]
  congr 1
  ext j : 1
  fin_cases j <;> simp

/-- The model is compact and homeomorphic to the sphere of four-space. -/
theorem compact_threeSphere :
    CompactSpace S ∧ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨inferInstance, ⟨PropagatorWitnesses.homeomorphSphere⟩⟩

end Sphere

end Manifold.PropagatorSanity

end
