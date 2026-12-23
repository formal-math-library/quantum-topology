/-
Curves nearly within a stable curve converge to it.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelBase
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Recognition
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfDeformation
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Continuity
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Normalisation
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Convergence of curves nearly within a stable curve

Being nearly within a stable curve does not depend on the coordinates at its special points, for
small radii.  So if curves nearly within `C` in one system of coordinates are, for small
parameters, curves of a family that is continuous at `C`, then curves nearly within `C` in any
coordinates converge to it.

## Main results

* `StableMappingClass.Moduli.exists_radius_isNearlyWithin`: the change of coordinates.
* `StableMappingClass.Moduli.tendsto_mk_of_recognition`: convergence.
* `StableMappingClass.Moduli.CoverDiscs.tendsto_mk_of_recognition_curve`: by model curves.
* `StableMappingClass.Moduli.tendsto_mk_of_isNearlyWithin`: convergence for every stable curve.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n}
  {z z' : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}

/-- **Changing coordinates.**  Curves nearly within `C` outside small enough discs of one system
of coordinates are nearly within it, with the same bound, outside given discs of another. -/
theorem exists_radius_isNearlyWithin
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z)
    (hz' : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z') {r' : ℝ}
    (hr' : r' ∈ Ioc (0 : ℝ) 1) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ ε, ∀ D : StableNodalCurve g n, IsNearlyWithin z r ε D →
      IsNearlyWithin z' r' ε D := by
  have := C.compactSpace
  have hcore : IsCompact (core z' r') := by
    have he : core z' r' = ⋂ s, ((z' s).symm '' ball 0 r')ᶜ := by
      ext x
      simp [core]
    refine he ▸ (isClosed_iInter fun s => (((z' s).isOpen_image_symm_of_subset_target isOpen_ball
      ?_)).isClosed_compl).isCompact
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall hr'.2)).trans (hz'.1 s).2.2.2
  have hdisj : Disjoint (core z' r') (range (Sum.elim (toNodalCurve C).branch C.mark)) := by
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨s, rfl⟩ hx
    refine hx s ⟨0, mem_ball_self hr'.1, ?_⟩
    rw [← (hz'.1 s).2.2.1, (z' s).left_inv (hz'.1 s).2.1]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hz.eventually_subset_core hcore hdisj)
  refine ⟨min (δ / 3) 1, ⟨by positivity, min_le_right _ _⟩, fun ε D hD => ?_⟩
  set r := min (δ / 3) 1
  have hr : 0 < r := by positivity
  have h2 : core z' r' ⊆ core z (2 * r) := hball _ (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [min_le_left (δ / 3) 1])
  refine isNearlyWithin_of_isDeformationWithin hz' hr'.1 hr'.2 (hD.isDeformationWithin hr
    (fun p => ⟨(hz.1 (.inl p)).2.1, (hz.1 (.inl p)).2.2.1⟩)
    (fun i => ⟨(hz.1 (.inr i)).2.1, (hz.1 (.inr i)).2.2.1⟩)
    (fun s => (closedBall_subset_closedBall (min_le_right _ _)).trans (hz.1 s).2.2.2)
    (fun s t hst => (hz.2 hst).mono (image_mono (closedBall_subset_closedBall (min_le_right _ _)))
      (image_mono (closedBall_subset_closedBall (min_le_right _ _))))
    fun s => Set.disjoint_left.2 fun x hx hxs => h2 hx s ?_)
  exact image_mono (closedBall_subset_ball (by linarith)) hxs

/-- **Convergence from recognition.**  Let a map `q` of parameters into the moduli space be
continuous at `w₀` with value the class of `C`, and let every curve nearly within `C` in the
coordinates `z'`, up to some bound, be of a class `q w` with `w` in a given neighbourhood of `w₀`.
Then curves nearly within `C` in any coordinates, up to every bound, converge to it. -/
theorem tendsto_mk_of_recognition
    (hz' : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z') {P : Type*}
    [TopologicalSpace P] {q : P → StableNodalCurve.Moduli g n} {w₀ : P} (hq : ContinuousAt q w₀)
    (h₀ : q w₀ = StableNodalCurve.Moduli.mk C)
    (hrec : ∀ U ∈ 𝓝 w₀, ∃ r ∈ Ioc (0 : ℝ) 1, ∃ ε > (0 : ℝ), ∀ D : StableNodalCurve g n,
      IsNearlyWithin z' r ε D → ∃ w ∈ U, q w = StableNodalCurve.Moduli.mk D)
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z)
    {l : Filter (StableNodalCurve g n)}
    (hl : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) :
    Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C)) := by
  intro O hO
  obtain ⟨r', hr', ε, hε, hrec'⟩ := hrec _ (hq.preimage_mem_nhds (h₀.symm ▸ hO))
  obtain ⟨r, hr, hchange⟩ := exists_radius_isNearlyWithin hz hz' hr'
  refine mem_map.2 ((hl r hr ε hε).mono fun D hD => ?_)
  obtain ⟨w, hw, hwD⟩ := hrec' D (hchange ε D hD)
  exact hwD ▸ hw

namespace CoverDiscs

variable (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)

/-- The model curve at zero has the class of the curve. -/
theorem mk_curve_zero (hw : ‖(0 : Param F.crit C.nodes n)‖ < 1 / 8) :
    StableNodalCurve.Moduli.mk (F.curve 0 hN hw) = StableNodalCurve.Moduli.mk C := by
  have := F.riemannSurface_carrier 0 hw
  have h := F.isModelCurve_base
  obtain ⟨e, he⟩ := exists_biholomorph_of_bijective
    (f := ⇑F.baseHomeomorph) h.holomorphic F.baseHomeomorph.isOpenEmbedding
    F.baseHomeomorph.bijective
  have hee : ∀ x, e.toEquiv x = F.baseHomeomorph x := fun x => congrFun he x
  refine mk_eq_mk_iff.2 ⟨e, isNodalIso_of_equiv ((F.keptEquiv 0).trans F.baseNodes.symm)
    (fun k => Or.inl ?_) fun i => ?_⟩
  · have hk : F.baseNodes (((F.keptEquiv 0).trans F.baseNodes.symm) k) = F.keptEquiv 0 k :=
      F.baseNodes.apply_symm_apply _
    exact (h.node_eq _).trans ((congrArg (fun q : F.keptNode 0 =>
      (F.baseHomeomorph (F.specialPoint 0 F.norm_zero_lt (.inr (q.1, false))),
        F.baseHomeomorph (F.specialPoint 0 F.norm_zero_lt (.inr (q.1, true))))) hk).trans
      (Prod.ext (hee _).symm (hee _).symm))
  · exact (h.mark_eq i).trans (hee _).symm

/-- **Convergence from recognition by model curves.**  If, for every neighbourhood of zero, curves
nearly within `C` up to some bound are model curves with parameters there, then curves nearly
within `C` in any coordinates, up to every bound, converge to it. -/
theorem tendsto_mk_of_recognition_curve
    (hrec : ∀ U ∈ 𝓝 (0 : Param F.crit C.nodes n), ∃ r ∈ Ioc (0 : ℝ) 1, ∃ ε > (0 : ℝ),
      ∀ D : StableNodalCurve g n, IsNearlyWithin F.siteCoord r ε D →
        ∃ w ∈ U, ∃ hw, Isomorphic (F.curve w hN hw) D)
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z)
    {l : Filter (StableNodalCurve g n)}
    (hl : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) :
    Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C)) := by
  refine tendsto_mk_of_recognition F.isCoordinateSystem_specialPoint
    (continuousAt_mk_curve hN ⟨0, F.norm_zero_lt⟩) (F.mk_curve_zero hN _)
    (fun U hU => ?_) hz hl
  obtain ⟨U', hU', hsub⟩ := mem_nhds_subtype _ _ U |>.1 hU
  obtain ⟨r, hr, ε, hε, hrec'⟩ := hrec U' hU'
  refine ⟨r, hr, ε, hε, fun D hD => ?_⟩
  obtain ⟨w, hw, hw', hiso⟩ := hrec' D hD
  exact ⟨⟨w, hw'⟩, hsub hw, mk_eq_mk_iff.2 hiso⟩

end CoverDiscs

/-- **Curves nearly within a stable curve converge to it**, in any coordinates at its special
points. -/
theorem tendsto_mk_of_isNearlyWithin (C : StableNodalCurve g n)
    (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ)
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z)
    (l : Filter (StableNodalCurve g n))
    (hl : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) :
    Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C)) := by
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  refine F.tendsto_mk_of_recognition_curve ⟨f, P, r, hF⟩ (fun U hU => ?_) hz hl
  obtain ⟨ρ, hρ, ε, hε, hrec⟩ :=
    hF.exists_recognition hf0 hmany isOpen_univ (fun _ => mem_univ _) hU one_pos
  refine ⟨ρ, Ioo_subset_Ioc_self hρ, ε, hε, fun D hD => ?_⟩
  obtain ⟨h, hh⟩ := hD
  obtain ⟨w, hw, hw', e, he, -⟩ := hrec D h hh
  exact ⟨w, hw, hw', e, he⟩

end StableMappingClass.Moduli
