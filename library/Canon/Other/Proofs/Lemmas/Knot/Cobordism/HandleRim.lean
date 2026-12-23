import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Discs in a cobordism

A disc in a cobordism takes to its rim every point where it meets the first end or where the
surface goes on outside it, and below a regular point of an inner slice the surface goes on.

## Main results

* `LinkCobordism.mem_closure_earlier`.
* `LinkCobordism.norm_eq_one_of_mem_closure`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- At a point of an inner time with a tangent vector that is not horizontal the surface has
points of earlier times nearby. -/
theorem mem_closure_earlier {p w : SpaceTime} (hp : p ∈ T.carrier) (ht : p.2 ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ tangentSpan T.carrier p) (hw2 : w.2 ≠ 0) :
    p ∈ closure {q ∈ T.carrier | q.2 < p.2} := by
  obtain ⟨v₀, v₁, -, heq, hcurve⟩ := T.exists_curves hp
  obtain ⟨v, hv, hv2⟩ : ∃ v ∈ ({v₀, v₁} : Set SpaceTime), v.2 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 (heq ▸ hw)
    simp [h v₀ (Or.inl rfl), h v₁ (Or.inr rfl)] at hw2
  obtain ⟨γ, h0, hγ, hmem⟩ := hcurve ht v hv
  by_contra hcl
  refine hv2 ((show IsLocalMin (fun r ↦ (γ r).2) 0 from ?_).hasDerivAt_eq_zero
    (show HasDerivAt (fun r ↦ (γ r).2) v.2 0 from
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ))
  have hev : ∀ᶠ r in 𝓝 0, γ r ∈ (closure {q ∈ T.carrier | q.2 < p.2})ᶜ :=
    hγ.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds (h0.symm ▸ hcl))
  filter_upwards [hmem, hev] with r hr hr'
  show (γ 0).2 ≤ (γ r).2
  rw [h0]
  exact not_lt.1 fun h ↦ hr' (subset_closure ⟨hr, h⟩)

/-- A point of a disc in the surface that is at the first end, or near which the surface goes on
outside the disc, is on the rim. -/
theorem norm_eq_one_of_mem_closure {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      SpaceTime} (hf : Continuous f) (hinj : Function.Injective f)
    (hmem : ∀ y, f y ∈ T.carrier) {y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (h : (f y).2 = 0 ∨ f y ∈ closure (T.carrier \ range f)) : ‖(y : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  by_contra hne
  have hy : (y : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 :=
    mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) hne)
  obtain ⟨φ, hpφ, -, -, hslab, hchart⟩ := T.exists_chart (f y) (hmem y)
  classical
  let g : EuclideanSpace ℝ (Fin 2) → SpaceTime := fun z ↦
    if hz : z ∈ Metric.closedBall 0 1 then f ⟨z, hz⟩ else f y
  have hgf : ∀ z (hz : z ∈ Metric.closedBall 0 1), g z = f ⟨z, hz⟩ := fun z hz ↦ dif_pos hz
  have hg : ContinuousOn g (Metric.ball 0 1) := by
    refine ContinuousOn.mono ?_ Metric.ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun z ↦ (hgf z.1 z.2).symm
  let P : SpaceTime → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[φ x 0, φ x 1]
  have hP : ContinuousOn P φ.source := by
    have : Continuous fun v : EuclideanSpace ℝ (Fin 4) ↦ (!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)) :=
      by fun_prop
    exact this.comp_continuousOn φ.continuousOn
  let O := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ g ⁻¹' φ.source
  have hO : IsOpen O := hg.isOpen_inter_preimage Metric.isOpen_ball φ.open_source
  have hyO : (y : EuclideanSpace ℝ (Fin 2)) ∈ O := ⟨hy, by
    show g y ∈ φ.source
    rwa [hgf _ y.2]⟩
  -- the coordinates of a point of the surface in the chart determine it
  have key : ∀ x ∈ φ.source, ∀ x' ∈ φ.source, x ∈ T.carrier → x' ∈ T.carrier → P x = P x' →
      x = x' := fun x hx x' hx' hxT hx'T hxx ↦ by
    refine φ.injOn hx hx' ?_
    obtain ⟨-, h2, h3⟩ := (hchart x hx).1 hxT
    obtain ⟨-, h2', h3'⟩ := (hchart x' hx').1 hx'T
    ext j
    fin_cases j
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxx
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxx
    · exact h2.trans h2'.symm
    · exact h3.trans h3'.symm
  have hgT : ∀ z ∈ O, g z ∈ T.carrier := fun z hz ↦ by
    rw [hgf z (Metric.ball_subset_closedBall hz.1)]
    exact hmem _
  have hW : IsOpen ((P ∘ g) '' O) := by
    refine isOpen_image_of_continuousOn_injOn hO
      (hP.comp (hg.mono inter_subset_left) fun z hz ↦ hz.2) fun z hz z' hz' hzz ↦ ?_
    have := key _ hz.2 _ hz'.2 (hgT z hz) (hgT z' hz') hzz
    rw [hgf z (Metric.ball_subset_closedBall hz.1), hgf z' (Metric.ball_subset_closedBall hz'.1)]
      at this
    exact congrArg Subtype.val (hinj this)
  have hyW : P (f y) ∈ (P ∘ g) '' O := ⟨y, hyO, congrArg P (hgf _ y.2)⟩
  rcases h with h0 | hcl
  · have hpos : 0 < φ (f y) 0 := by
      refine lt_of_le_of_ne ((hchart _ hpφ).1 (hmem y)).1 fun h0' ↦ ?_
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hW _ hyW
      obtain ⟨z, hz, hze⟩ := @hsub (P (f y) - (ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith)
      have h1 : φ (g z) 0 = φ (f y) 0 - ε / 2 := by
        simpa [P] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hze
      have h2 := ((hchart _ hz.2).1 (hgT z hz)).1
      rw [← h0'] at h1
      linarith
    have hN : φ.source ∩ (fun x ↦ φ x 0) ⁻¹' Ioi 0 ∈ 𝓝 (f y) :=
      ((((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0).comp_continuousOn
        φ.continuousOn).isOpen_inter_preimage φ.open_source isOpen_Ioi).mem_nhds ⟨hpφ, hpos⟩)
    have htend : Tendsto (fun r : ℝ ↦ ((f y).1, r)) (𝓝 0) (𝓝 (f y)) :=
      Continuous.tendsto' (by fun_prop) 0 _ (Prod.ext rfl h0.symm)
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 (htend.eventually hN)
    obtain ⟨hs, hs0⟩ := @hsub (-(ε / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith)
    have := ((hslab _ hs).2 (le_of_lt hs0)).1
    linarith
  · obtain ⟨x, ⟨hx, hxW⟩, hxT, hxK⟩ := mem_closure_iff_nhds.1 hcl _
      ((hP.isOpen_inter_preimage φ.open_source hW).mem_nhds ⟨hpφ, hyW⟩)
    obtain ⟨z, hz, hze⟩ := hxW
    refine hxK ⟨⟨z, Metric.ball_subset_closedBall hz.1⟩, ?_⟩
    exact (hgf z _).symm.trans (key _ hz.2 _ hx (hgT z hz) hxT hze)

end Canon.LinkCobordism

end
