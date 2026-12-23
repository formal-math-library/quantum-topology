/-
Smooth representatives which run backwards along the new solid tori of a surgery.
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.FrameReading
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SectionTransport
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes

/-!
# Smooth adapted representatives

Every Euler structure of the result of a surgery with a frame has a smooth field without zeros
which runs backwards along the new solid tori: a continuous one on thicker tori is approximated
in the coordinates of the frame, without change on the tori.

## Main results

* `SeibergWitten.TorsionSide.isRelativeVectorField_nonsingular`: the underlying field.
* `SeibergWitten.TorsionSide.exists_smooth_adapted`: the representative.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential tubeScale)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A continuous field without zeros represents an Euler structure. -/
theorem isRelativeVectorField_nonsingular (v : Canon.NonsingularVectorField 3 M) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v.toFun :=
  ⟨v.continuous_toFun, v.ne_zero, fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim⟩

variable [T2Space M] [CompactSpace M] {L : Canon.Link}
  {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **The representative.** -/
theorem exists_smooth_adapted (g : L.IsSurgeryGluing o τ ψ σ)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : Canon.NonsingularVectorField 3 M) :
    ∃ v : Canon.NonsingularVectorField 3 M,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, v.toFun x⟩ : TangentBundle (𝓡 3) M)) ∧
      SmoothEulerStructure.mk v.toFun (isRelativeVectorField_nonsingular v) =
        SmoothEulerStructure.mk u.toFun (isRelativeVectorField_nonsingular u) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (v (σ i p) : E3) =
        -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := by
  have hsys := g.isTubeSystem_solid
  set c : Fin L.numComponents → ℝ × ℂ := fun i => -Canon.tubeSign (τ i) • ((1 : ℝ), (0 : ℂ))
    with hc
  obtain ⟨v₀, hv₀, hdir⟩ := (hsys.scale two_ne_zero).exists_areHomotopicOn_direction u c
    fun i => smul_ne_zero (neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i)) (by simp)
  -- on the tori of twice the radius the field is constant
  have hv₀d : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 →
      (v₀ (σ i p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (c i) := by
    intro i p hp
    obtain ⟨q, rfl⟩ : ∃ q, tubeScale (2 : ℝ) q = p := ⟨(p.1, (2 : ℝ)⁻¹ • p.2),
      Prod.ext rfl (smul_inv_smul₀ (two_ne_zero' ℝ) p.2)⟩
    rw [Canon.norm_tubeScale_snd zero_le_two] at hp
    refine (hdir i q (by linarith)).trans ?_
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (tubeScale (2 : ℝ) q) :=
      (hsys.isLocalDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)
    rw [show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i ∘ tubeScale (2 : ℝ)) q =
      (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (tubeScale (2 : ℝ) q)).comp (tubeScale (2 : ℝ)) from
      (hd.hasMFDerivAt.comp q (tubeScale (2 : ℝ)).hasFDerivAt.hasMFDerivAt).mfderiv]
    exact congrArg (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (tubeScale (2 : ℝ) q))
      (Prod.ext rfl (by simp [hc]))
  -- coordinates, smooth on the open tori
  let U : Set M := ⋃ i, σ i '' {p : ℝ × ℂ | ‖p.2‖ < 2}
  let S : Set M := ⋃ i, σ i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hS : IsClosed S := (isCompact_iUnion fun i =>
    hsys.isCompact_image i (isCompact_closedBall 0 1)).isClosed
  have hUo : IsOpen U := isOpen_iUnion fun i => (hsys.isLocalDiffeomorph i).isOpenMap _
    (isOpen_lt continuous_snd.norm continuous_const)
  have hSU : S ⊆ U := iUnion_mono fun i => image_mono fun p hp =>
    (mem_closedBall_zero_iff.1 hp.2).trans_lt one_lt_two
  let f : M → Fin 3 → ℝ := fun x => frameCoords he x (v₀.toFun x)
  have hf : Continuous f := ((Manifold.contMDiff_frame_coeff_totalSpace he).continuous.comp
    v₀.continuous_toFun).congr fun x => funext fun j => (frameCoords_apply he x _ j).symm
  have hfU : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f U := by
    intro x hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    refine (contMDiffAt_frameCoords he (contMDiffAt_section_of_differential
      (b := fun _ : ℝ × ℂ => c i) (hsys.isLocalDiffeomorph i p)
      (contMDiffAt_section_modelSpace_iff.2 contDiffAt_const) ?_)).contMDiffWithinAt
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖p.2‖ < (2 : ℝ) from hp)] with q hq
    exact (hv₀d i q (le_of_lt hq)).symm
  have hf0 : ∀ x, f x ≠ 0 := fun x h => v₀.ne_zero x ((frameCoords he x).map_eq_zero_iff.1 h)
  obtain ⟨γ, hγd, hγS, -⟩ := hf.exists_contMDiff_approx_and_eqOn (I := 𝓡 3) (n := ⊤)
    (hf.norm.div_const 2) (fun x => half_pos (norm_pos_iff.2 (hf0 x))) hS
    (hUo.mem_nhdsSet.2 hSU) hfU
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, f x + t • (γ x - f x) ≠ 0 := fun t ht x h0 => by
    have h1 : 0 < ‖f x‖ := norm_pos_iff.2 (hf0 x)
    have h2 : ‖f x‖ ≤ dist (γ x) (f x) := by
      rw [dist_eq_norm]
      calc ‖f x‖ = ‖t • (γ x - f x)‖ :=
            (congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h0)).trans (norm_neg _)
        _ ≤ ‖γ x - f x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    linarith [hγd x]
  have hgs := contMDiff_section_of_frameCoords he γ.contMDiff
  have hg0 : ∀ x, (frameCoords he x).symm (γ x) ≠ 0 := fun x h =>
    hne 1 (right_mem_Icc.2 zero_le_one) x (by
      simpa using (frameCoords he x).symm.map_eq_zero_iff.1 h)
  refine ⟨⟨_, hgs.continuous, hg0⟩, hgs, Eq.symm ?_, fun i p hp => ?_⟩
  · refine Eq.trans (Quotient.sound ?_) (Quotient.sound ?_) (b := SmoothEulerStructure.mk
      v₀.toFun (isRelativeVectorField_nonsingular v₀))
    · obtain ⟨H, hHc, hH0, hH1, hH2⟩ := hv₀
      refine FloerAnalysis.SpinClass.homologous_of_homotopy_off_finite
        (isRelativeVectorField_nonsingular u) (isRelativeVectorField_nonsingular v₀) finite_empty
        (H := fun t x => H (projIcc 0 1 zero_le_one t) ⟨x, mem_univ x⟩) ?_
        (fun t _ x _ => hH0 _ _) fun x _ => ⟨?_, ?_⟩
      · exact (hHc.comp (f := fun q : ℝ × M => (projIcc 0 1 zero_le_one q.1,
          (⟨q.2, mem_univ q.2⟩ : (univ : Set M))))
          ((continuous_projIcc.comp continuous_fst).prodMk
            (continuous_snd.subtype_mk _))).continuousOn
      · simpa using hH1 ⟨x, mem_univ x⟩
      · simpa using hH2 ⟨x, mem_univ x⟩
    · refine FloerAnalysis.SpinClass.homologous_of_homotopy_off_finite
        (isRelativeVectorField_nonsingular v₀)
        (isRelativeVectorField_nonsingular ⟨_, hgs.continuous, hg0⟩) finite_empty
        (H := fun t x => (frameCoords he x).symm (f x + t • (γ x - f x))) ?_
        (fun t ht x _ h => hne t ht x ((frameCoords he x).symm.map_eq_zero_iff.1 h))
        fun x _ => ⟨by simp [f], by simp⟩
      have hv : Continuous fun q : ℝ × M => f q.2 + q.1 • (γ q.2 - f q.2) :=
        (hf.comp continuous_snd).add (continuous_fst.smul
          ((γ.contMDiff.continuous.comp continuous_snd).sub (hf.comp continuous_snd)))
      simp only [frameCoords_symm_apply]
      exact (Bundle.continuous_totalSpace_sum_smul Finset.univ continuous_snd
        (fun j _ => (continuous_apply j).comp hv) fun j _ =>
          ((continuousOn_univ.1 (he.contMDiffOn j).continuousOn).comp continuous_snd)).continuousOn
  · have hpS : σ i p ∈ S :=
      mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩
    show (frameCoords he (σ i p)).symm (γ (σ i p)) = _
    rw [hγS hpS, LinearEquiv.symm_apply_apply]
    exact (hv₀d i p (hp.trans one_le_two)).trans (map_smul _ _ _)

end SeibergWitten.TorsionSide
