/-
A smooth radial field on the new solid tori of a surgery.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.ZeroLocus
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SectionTransport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedField

/-!
# The radial field of a surgery

On the result of surgery there is a smooth field which is radial on the new solid tori up to
radius one and vanishes outside a larger radius.  The point added to space lies on none of them.

## Main results

* `SeibergWitten.TorsionSide.northPole_notMem_solid`
* `SeibergWitten.TorsionSide.exists_radial_field`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A point of a new solid torus off its core comes from the tube of space. -/
theorem exists_exterior_eq (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents) {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) : ∃ y ∉ L.image, ψ (toSphereThree y) = σ i p := by
  set u := p.2.arg / (2 * Real.pi)
  have hz : (‖p.2‖ : ℂ) * Canon.unitPoint u = p.2 := by
    rw [Canon.unitPoint, Circle.coe_exp]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I p.2]
    congr 3
    rw [show 2 * Real.pi * u = p.2.arg from mul_div_cancel₀ _ (by positivity)]
  refine ⟨τ i (u, (‖p.2‖ : ℂ) * Canon.unitPoint p.1), fun h => ?_, ?_⟩
  · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
    rw [← g.tubes.core] at e
    have := (g.tubes.eq_imp _ _ _ _ e).2.1
    simp [hp, Canon.unitPoint] at this
  · rw [← g.gluing i p.1 u ‖p.2‖ (norm_pos_iff.2 hp), hz]

/-- The point added to space is on no new solid torus. -/
theorem northPole_notMem_solid (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents)
    (p : ℝ × ℂ) : σ i p ≠ ψ Canon.SphereThree.northPole := fun e => by
  have hN := L.northPole_notMem_sphereImage
  by_cases hp : p.2 = 0
  · exact g.core_notMem i p.1 ⟨_, hN, e.symm.trans (congrArg (σ i) (Prod.ext rfl hp))⟩
  · obtain ⟨y, hy, hye⟩ := exists_exterior_eq g i hp
    refine Canon.toSphereThree_ne_northPole y (g.exterior_injective ?_ hN (hye.trans e))
    rintro ⟨y', hy', e'⟩
    exact hy (Canon.toSphereThree_injective e' ▸ hy')

/-- **The radial field.** -/
theorem exists_radial_field (g : L.IsSurgeryGluing o τ ψ σ) :
    ∃ H : ∀ q : M, TangentSpace (𝓡 3) q,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, H q⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (H (σ i p) : EuclideanSpace ℝ (Fin 3)) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2)) ∧
      ∀ q, (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 15 / 8 → σ i p ≠ q) → H q = 0 := by
  have := g.t2Space
  have hsys := g.isTubeSystem_solid
  let η : ℂ → ℝ := fun z => Cylinder.locusCut (z / 2)
  have hη : ContDiff ℝ ∞ η := Cylinder.contDiff_locusCut.comp (contDiff_id.div_const 2)
  have hη1 : ∀ z : ℂ, ‖z‖ ≤ 1 → η z = 1 := fun z hz => Cylinder.locusCut_of_le (by
    rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_two]
    nlinarith [norm_nonneg z])
  have hη0 : ∀ z : ℂ, 7 / 4 ≤ ‖z‖ → η z = 0 := fun z hz => Cylinder.locusCut_of_ge (by
    rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_two]
    nlinarith)
  obtain ⟨H, -, hH, hH0⟩ := hsys.exists_field_extension (X := Unit)
    (u := fun q => (0 : TangentSpace (𝓡 3) q))
    (Bundle.Trivialization.continuous_zeroSection ℝ)
    (fun _ (q : Unit × ℝ × ℂ) => ((0 : ℝ), η q.2.2 • q.2.2))
    (fun _ => continuous_const.prodMk
      ((hη.continuous.comp (continuous_snd.comp continuous_snd)).smul
        (continuous_snd.comp continuous_snd)))
    (fun _ _ _ _ => rfl) fun i _ p hp => by
      simp only [hη0 p.2 (le_trans (by norm_num) hp), zero_smul]
      exact map_zero _
  have hfar : ∀ q, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 7 / 4 → σ i p ≠ q) → H () q = 0 := by
    intro q hq
    by_cases h : ∃ i p, ‖(p : ℝ × ℂ).2‖ < 2 ∧ σ i p = q
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hH i () p hp.le]
      simp only [hη0 p.2 (not_lt.1 fun hlt => hq i p hlt rfl), zero_smul]
      exact map_zero _
    · exact hH0 () q fun i p hp e => h ⟨i, p, hp, e⟩
  refine ⟨fun q => H () q, fun q => ?_, fun i p hp => ?_, fun q hq => ?_⟩
  · by_cases hq : ∃ i p, ‖(p : ℝ × ℂ).2‖ < 2 ∧ σ i p = q
    · obtain ⟨i, p, hp, rfl⟩ := hq
      refine contMDiffAt_section_of_differential (b := fun r : ℝ × ℂ => ((0 : ℝ), η r.2 • r.2))
        (hsys.isLocalDiffeomorph i p) (contMDiffAt_section_modelSpace_iff.2
          (contDiff_const.prodMk ((hη.comp contDiff_snd).smul contDiff_snd)).contDiffAt) ?_
      filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
        continuous_const).mem_nhds hp] with r hr
      exact (hH i () r (le_of_lt hr)).symm
    · let T : Set M := ⋃ i, σ i '' (Icc 0 1 ×ˢ closedBall 0 (15 / 8))
      have hT : IsClosed T := isClosed_iUnion_of_finite fun i =>
        ((isCompact_Icc.prod (isCompact_closedBall 0 _)).image
          (hsys.isLocalDiffeomorph i).contMDiff.continuous).isClosed
      have hqT : q ∉ T := fun h => by
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
        exact hq ⟨i, p, (mem_closedBall_zero_iff.1 hp.2).trans_lt (by norm_num), rfl⟩
      refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)
        (IB := 𝓡 3) (n := ∞)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hT.isOpen_compl.mem_nhds hqT] with r hr
      have h0 : H () r = 0 := hfar r fun i p hp e => hr <| mem_iUnion.2 ⟨i, (Int.fract p.1, p.2),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          mem_closedBall_zero_iff.2 (by linarith)⟩, by
          have hP : Function.Periodic (fun t => σ i (t, p.2)) 1 :=
            fun t => g.solid_periodic i t p.2
          have h1 := hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
          rw [mul_one] at h1
          exact h1.trans e⟩
      exact Bundle.TotalSpace.ext rfl (heq_of_eq h0)
  · show H () (σ i p) = _
    rw [hH i () p (hp.trans (by norm_num)), hη1 p.2 hp, one_smul]
  · exact hfar q fun i p hp => hq i p (hp.le.trans (by norm_num))

end SeibergWitten.TorsionSide
