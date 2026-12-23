import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Arcs
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Corners
import Canon.Lemmas.Skein.MarkedReidemeister.DiscReplacement
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Windows

/-!
# Windows and disc charts of a surface

A local change of a marked diagram takes place in the closed disc of a disc chart
(`Diagram.MarkedDiagram.IsDiscChart`), or in the image of the closed unit disc under a window, an
embedding of the plane into the surface (`Canon.IsSurfaceWindow`).  Windows are exactly the inverses
of the disc charts onto the whole plane, and every disc chart can be made onto without changing its
disc.

## Main definitions and results

* `Published3.Links.MarkedDiagram.IsWindowChart`: a chart is the inverse of a window.
* `Published3.Links.MarkedDiagram.exists_isWindowChart_of_window`,
  `Published3.Links.MarkedDiagram.exists_window_of_isDiscChart`: windows are the inverses of the
  disc charts onto the plane.
* `Published3.Links.MarkedDiagram.exists_isDiscChart_target_eq_univ`: every disc chart has the disc
  of a disc chart onto the plane.
* `Published3.Links.MarkedDiagram.isAboveIn_iff`: the marks say in both ways which branch is above.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open SharedLemmasB.PlaneDiagram (coordPair coordPair_mem_roundDisc_iff
  coordPair_mem_openRoundDisc_iff)
open Diagram (planeDet)
open Diagram.MarkedDiagram (IsDiscChart disc)

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {φ : ℝ × ℝ → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The chart `e` of a surface is onto the plane and its inverse is the window `φ`. -/
structure IsWindowChart (φ : ℝ × ℝ → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop where
  target_eq : e.target = univ
  symm_apply : ∀ v, e.symm v = φ (coordPair v)

namespace IsWindowChart

omit [ChartedSpace H F]

/-- The domain of the chart is the image of the window. -/
lemma source_eq (h : IsWindowChart φ e) : e.source = range φ := by
  rw [← e.symm_image_target_eq_source, h.target_eq, image_univ,
    show (e.symm : EuclideanSpace ℝ (Fin 2) → F) = φ ∘ coordPair from funext h.symm_apply,
    coordPair.surjective.range_comp]

/-- The chart undoes the window. -/
lemma coordPair_apply (h : IsWindowChart φ e) (z : ℝ × ℝ) : coordPair (e (φ z)) = z := by
  have h1 := e.right_inv (h.target_eq ▸ mem_univ (coordPair.symm z))
  rw [h.symm_apply, coordPair.apply_symm_apply] at h1
  rw [h1, coordPair.apply_symm_apply]

/-- The window is injective. -/
lemma injective (h : IsWindowChart φ e) : Injective φ := fun z w hzw => by
  rw [← h.coordPair_apply z, hzw, h.coordPair_apply]

/-- The coordinates of the window are those of the chart. -/
lemma invFun_eq (h : IsWindowChart φ e) {y : F} (hy : y ∈ e.source) :
    invFun φ y = coordPair (e y) := by
  obtain ⟨z, rfl⟩ := h.source_eq ▸ hy
  rw [leftInverse_invFun h.injective z, h.coordPair_apply]

/-- A set of the plane has the same image under the inverse of the chart and under the window. -/
lemma image_symm (h : IsWindowChart φ e) {S : Set (EuclideanSpace ℝ (Fin 2))} {T : Set (ℝ × ℝ)}
    (hST : ∀ v, coordPair v ∈ T ↔ v ∈ S) : e.symm '' S = φ '' T := by
  rw [show (e.symm : EuclideanSpace ℝ (Fin 2) → F) = φ ∘ coordPair from funext h.symm_apply,
    image_comp, show S = coordPair ⁻¹' T from ext fun v => (hST v).symm,
    image_preimage_eq _ coordPair.surjective]

/-- The closed disc of the chart is the image of the closed unit disc under the window. -/
lemma disc_eq (h : IsWindowChart φ e) : disc e = φ '' Canon.roundDisc 0 1 :=
  h.image_symm fun v => by
    simpa only [map_zero] using coordPair_mem_roundDisc_iff (c := 0) (y := v) zero_le_one

/-- The open disc of the chart is the image of the open unit disc under the window. -/
lemma image_ball_eq (h : IsWindowChart φ e) :
    e.symm '' Metric.ball 0 1 = φ '' Canon.openRoundDisc 0 1 :=
  h.image_symm fun v => by
    simpa only [map_zero] using coordPair_mem_openRoundDisc_iff (c := 0) (y := v) zero_lt_one

end IsWindowChart

/-- Every window of a surface is the inverse of a disc chart onto the plane. -/
theorem exists_isWindowChart_of_window (hE : Module.finrank ℝ E = 2)
    (hφ : Canon.IsSurfaceWindow J φ) : ∃ e, IsDiscChart J e ∧ IsWindowChart φ e := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  let f : OpenPartialHomeomorph (ℝ × ℝ) F := (hφ.isOpenEmbedding hE).toOpenPartialHomeomorph φ
  let e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    f.symm.trans coordPair.symm.toHomeomorph.toOpenPartialHomeomorph
  have hs : e.source = range φ := by simp [e, f]
  have ht : e.target = univ := by simp [e, f]
  have hf : ∀ y ∈ range φ, f.symm y = invFun φ y := by
    rintro _ ⟨z, rfl⟩
    rw [hφ.invFun_apply]
    exact f.left_inv (mem_univ z)
  refine ⟨e, ⟨?_, ?_, ht ▸ subset_univ _⟩, ht, fun v => rfl⟩
  · rw [hs]
    refine (coordPair.symm.contDiff.contMDiff.comp_contMDiffOn
      (hφ.contMDiffOn_invFun hE)).congr fun y hy => ?_
    exact congrArg coordPair.symm (hf y hy)
  · exact (hφ.1.comp coordPair.contDiff.contMDiff).contMDiffOn

/-- The inverse of a disc chart onto the plane is a window. -/
theorem exists_window_of_isDiscChart (hE : Module.finrank ℝ E = 2) (he : IsDiscChart J e)
    (ht : e.target = univ) : ∃ φ, Canon.IsSurfaceWindow J φ ∧ IsWindowChart φ e := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hmem : ∀ z : ℝ × ℝ, e.symm (coordPair.symm z) ∈ e.source := fun z =>
    e.map_target (ht ▸ mem_univ _)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  refine ⟨fun z => e.symm (coordPair.symm z), Canon.isSurfaceWindow_of_leftInverse ?_
    (g := fun y => coordPair (e y)) (fun z => ?_) (fun z => ?_) (fun z => ?_), ht,
    fun v => by rw [coordPair.symm_apply_apply]⟩
  · exact (contMDiffOn_univ.1 (ht ▸ he.2.1)).comp coordPair.symm.contDiff.contMDiff
  · show coordPair (e (e.symm (coordPair.symm z))) = z
    rw [e.right_inv (ht ▸ mem_univ _), coordPair.apply_symm_apply]
  · exact (coordPair.contDiff.contMDiff.contMDiffAt.comp _
      (he.1.contMDiffAt (e.open_source.mem_nhds (hmem z)))).mdifferentiableAt (by simp)
  · refine (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph J _).2
      ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
    simp [hmem]

/-- Every disc chart has the disc of a disc chart onto the plane, with the same branches over the
others. -/
theorem exists_isDiscChart_target_eq_univ (he : IsDiscChart J e) :
    ∃ e', IsDiscChart J e' ∧ e'.target = univ ∧ disc e' = disc e ∧ e'.source ⊆ e.source ∧
      ∀ {n : ℕ} (D : Diagram.MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}, D i s ∈ e'.source →
        D i s = D j t → (D.OverIn e' i s j t ↔ D.OverIn e i s j t) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_cthickening_subset_open e.open_target he.2.2
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  set r := δ + 1
  have hr : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hpos : 0 < √(r ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  let f := Skein.SignedHeight.ballChart e 0 r
  let c : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 _ hpos.ne')
  let e' := f.trans c.toHomeomorph.toOpenPartialHomeomorph
  have hf : Skein.SignedHeight.IsSmoothChart J f :=
    Skein.SignedHeight.IsSmoothChart.ballChart ⟨he.1, he.2.1⟩ 0 hr0
  have hft : f.target = univ := Skein.SignedHeight.ballChart_target hr0
    (Metric.ball_subset_closedBall.trans hsub)
  have hfs : f.source = e.source ∩ e ⁻¹' Metric.ball 0 r :=
    Skein.SignedHeight.ballChart_source e 0 hr0
  have hs : e'.source = f.source := by simp [e']
  have ht : e'.target = univ := by simp [e', hft]
  have he' : ∀ y, e' y = √(r ^ 2 - 1) • f y := fun y => rfl
  refine ⟨e', ⟨?_, ?_, ht ▸ subset_univ _⟩, ht, ?_, fun y hy => (hfs ▸ hs ▸ hy).1, ?_⟩
  · rw [hs]
    exact c.contDiff.contMDiff.comp_contMDiffOn hf.1
  · exact ((contMDiffOn_univ.1 (hft ▸ hf.2)).comp c.symm.contDiff.contMDiff).contMDiffOn
  · ext y
    rw [Skein.SignedHeight.mem_disc_iff he.2.2,
      Skein.SignedHeight.mem_disc_iff (ht ▸ subset_univ _), hs, hfs, he', norm_smul,
      Real.norm_eq_abs, abs_of_pos hpos, ← le_inv_mul_iff₀ hpos, mul_one]
    constructor
    · rintro ⟨⟨hy, hb⟩, hn⟩
      exact ⟨hy, (Skein.SignedHeight.norm_ballChart_zero_le_iff hr (mem_ball_zero_iff.1 hb)).1 hn⟩
    · rintro ⟨hy, hn⟩
      have hlt : ‖e y‖ < r := hn.trans_lt hr
      exact ⟨⟨hy, mem_ball_zero_iff.2 hlt⟩,
        (Skein.SignedHeight.norm_ballChart_zero_le_iff hr hlt).2 hn⟩
  · intro n D i j s t hy hst
    rw [hs] at hy
    have h1 := Skein.SignedHeight.overIn_iff_of_baseSign_eq_one D ⟨he.1, he.2.1⟩ hf hst
      (hfs ▸ hy).1 hy (Skein.SignedHeight.baseSign_ballChart hr0 hy)
    rw [← h1, D.overIn_iff_aheadSign, D.overIn_iff_aheadSign]
    have h2 : ∀ i s, deriv (fun u => e' (D i u)) s = √(r ^ 2 - 1) • deriv (fun u => f (D i u)) s :=
      fun i s => deriv_fun_const_smul_field (√(r ^ 2 - 1)) fun u => f (D i u)
    have h3 : ∀ (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)),
        b * planeDet (a • v) (a • w) = a * a * (b * planeDet v w) := fun a b v w => by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2, h2, h3, mul_pos_iff_of_pos_left (mul_pos hpos hpos)]

variable {n : ℕ}

/-- The velocity of a component of a diagram in the coordinates of a window is `2π` times its
velocity in the chart of the window. -/
lemma windowVelocity_eq (he : IsDiscChart J e) (h : IsWindowChart φ e)
    (D : Diagram.MarkedDiagram J F n) {i : Fin n} {t : ℝ} (hi : D i (angle t) ∈ e.source) :
    Canon.windowVelocity φ (fun u => D i (angle u)) t =
      (2 * Real.pi) • coordPair (deriv (fun u => e (D i u)) (angle t)) := by
  have h1 : (fun u => invFun φ (D i (angle u))) =ᶠ[𝓝 t] fun u => coordPair (e (D i (angle u))) := by
    have hc : Continuous fun u => D i (angle u) :=
      (D.contMDiff i).continuous.comp contMDiff_angle.continuous
    filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hi)] with u hu
    exact h.invFun_eq hu
  refine h1.deriv_eq.trans ?_
  have h2 : HasDerivAt (fun u => coordPair (e (D i u)))
      (coordPair (deriv (fun u => e (D i u)) (angle t))) (angle t) :=
    coordPair.hasFDerivAt.comp_hasDerivAt _
      ((D.contDiffAt_chart he.1 i hi).differentiableAt (by simp)).hasDerivAt
  have h3 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact (h2.scomp t h3).deriv

/-- **Above and below.**  At a crossing in a window the marked pair of corners makes a branch pass
above the other exactly when the marked corner does so in the chart of the window. -/
theorem isAboveIn_iff [IsManifold J ∞ F] [T2Space F] (he : IsDiscChart J e)
    (h : IsWindowChart φ e) (D : Diagram.MarkedDiagram J F n) {p q : Fin n × ℝ}
    (hp : D p.1 (angle p.2) ∈ e.source) (hpq : D p.1 (angle p.2) = D q.1 (angle q.2))
    (hne : ¬ Canon.SameParam p q) :
    (toPair D).IsAboveIn φ p q ↔ D.OverIn e p.1 (angle p.2) q.1 (angle q.2) := by
  have h0 := Diagram.planeDet_ne_zero_of_linearIndependent
    (D.linearIndependent_deriv_chart he.1 he.2.1 hpq (mt sameParam_angle.1 hne) hp)
  rw [D.overIn_iff_aheadSign, D.aheadSign_mul_aheadSign]
  have h1 : Canon.Link.planeCross (Canon.windowVelocity φ ((toPair D).curve p.1) p.2)
      (Canon.windowVelocity φ ((toPair D).curve q.1) q.2) = 2 * Real.pi * (2 * Real.pi) *
        planeDet (deriv (fun u => e (D p.1 u)) (angle p.2))
          (deriv (fun u => e (D q.1 u)) (angle q.2)) :=
    (congrArg₂ Canon.Link.planeCross (windowVelocity_eq he h D hp)
      (windowVelocity_eq he h D (hpq ▸ hp))).trans (Diagram.planeCross_smul_coordPairL _ _ _ _)
  refine (iff_congr ((toPair_isMarked_iff D p q).trans (and_iff_right ⟨hpq, hne⟩))
    (by rw [h1, mul_pos_iff_of_pos_left (by positivity)])).trans ?_
  by_cases hm : D.IsAhead p.1 (angle p.2) ↔ D.IsAhead q.1 (angle q.2)
  · simp [hm]
  · simp only [hm, false_iff, not_lt, if_false, neg_mul, one_mul, Left.neg_pos_iff]
    exact ⟨fun h => lt_of_le_of_ne h h0, le_of_lt⟩

end Published3.Links.MarkedDiagram
