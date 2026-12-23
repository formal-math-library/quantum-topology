import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.BandPlane
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight

/-!
# Null-homotopic curves of a side bound smooth discs

A curve of the compact frontier of a side, read on the punctured plane by a band about it, is the
rim of a smooth disc in the side as soon as it is the rim of a singular disc in the closed side.

## Main results

* `IsSideCollar.exists_bandMap`, `IsSideCollar.exists_coreDisc`;
* `IsSideCollar.boundsSmoothDiscIn_of_singularDisc`.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- A disc whose rim is a circle may be reparametrised to agree with any parametrisation of it. -/
theorem exists_disc_eqOn_sphere {X : Type*} [TopologicalSpace X] [T2Space X] {d a : ℂ → X}
    (hd : ContinuousOn d (closedBall 0 1)) (hdi : InjOn d (sphere 0 1))
    (ha : ContinuousOn a (sphere 0 1)) (him : a '' sphere 0 1 ⊆ d '' sphere 0 1) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ D '' closedBall 0 1 ⊆ d '' closedBall 0 1 ∧
      EqOn D a (sphere 0 1) := by
  classical
  have hex : ∀ z : sphere (0 : ℂ) 1, ∃ w : sphere (0 : ℂ) 1, d w = a z := fun z => by
    obtain ⟨w, hw, e⟩ := him (mem_image_of_mem a z.2)
    exact ⟨⟨w, hw⟩, e⟩
  choose θ hθ using hex
  have hemb : IsEmbedding fun w : sphere (0 : ℂ) 1 => d w :=
    ((continuousOn_iff_continuous_domRestrict.1
      (hd.mono sphere_subset_closedBall)).isClosedEmbedding
        fun u v e => Subtype.ext (hdi u.2 v.2 e)).isEmbedding
  have hθc : Continuous θ := hemb.continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 ha).congr fun z => (hθ z).symm)
  set θ' : ℂ → ℂ := fun z => if h : z ∈ sphere (0 : ℂ) 1 then (θ ⟨z, h⟩ : ℂ) else 0
  have hθ'c : ContinuousOn θ' (sphere 0 1) :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp hθc).congr fun z => by simp [θ', domRestrict])
  have hθ'n : ∀ z, ‖θ' z‖ ≤ 1 := fun z => by
    by_cases h : z ∈ sphere (0 : ℂ) 1
    · exact (le_of_eq ((congrArg norm (dif_pos h)).trans (mem_sphere_zero_iff_norm.1 (θ _).2)))
    · exact (congrArg norm (dif_neg h)).trans_le (norm_zero.trans_le zero_le_one)
  set G : ℂ → ℂ := fun z => ‖z‖ • θ' (‖z‖⁻¹ • z)
  have hGn : ∀ z, ‖G z‖ ≤ ‖z‖ := fun z => by
    rw [norm_smul, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (hθ'n _)
  have hG : Continuous G := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show G 0 = 0 by simp [G]]
      exact squeeze_zero_norm hGn (tendsto_norm_zero)
    · have hu : ∀ w : ℂ, w ≠ 0 → ‖w‖⁻¹ • w ∈ sphere (0 : ℂ) 1 := fun w hw =>
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)
      exact continuous_norm.continuousAt.smul ((hθ'c.comp
        (continuousOn_of_forall_continuousAt fun w hw =>
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw)).smul continuousAt_id)
        hu).continuousAt (isOpen_ne.mem_nhds hz))
  have hGm : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 ((hGn z).trans (mem_closedBall_zero_iff.1 hz))
  refine ⟨d ∘ G, hd.comp hG.continuousOn hGm, by
    rw [image_comp]; exact image_mono hGm.image_subset, fun z hz => ?_⟩
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  show d (G z) = a z
  rw [show G z = θ' z by simp [G, h1], show θ' z = (θ ⟨z, hz⟩ : ℂ) from dif_pos hz, hθ]

namespace IsSideCollar

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {C : F × ℝ → X} {U : Set X}

omit [T2Space X] [IsManifold (𝓡 3) ∞ X] [CompactSpace F] in
/-- A cut curve, read on the punctured plane, maps into the level zero of the collar. -/
theorem exists_bandMap (h : IsSideCollar C U) (o : ManifoldOrientation (𝓡 2) F)
    (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ b : ℂ → F, b '' sphere 0 1 = γ.range ∧
      (∀ t : ℝ, b (Complex.exp (2 * Real.pi * Complex.I * t)) = γ t) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => C (b z, 0)) {z | z ≠ 0} ∧
      InjOn (fun z => C (b z, 0)) {z | z ≠ 0} ∧
      ∀ z : ℂ, z ≠ 0 → ∃ P : X → ℂ,
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (C (b z, 0)) ∧ ∀ᶠ v in 𝓝 z, P (C (b v, 0)) = v := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  set b := e ∘ planeBandCoord
  have hb : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ b {z | z ≠ 0} := fun z hz =>
    (he.comp_planeBandCoord hz).1.contMDiffWithinAt
  refine ⟨b, ?_, fun t => ?_, (h.isLocalDiffeomorph.contMDiff.comp_contMDiffOn
    (hb.prodMk contMDiffOn_const)), fun z hz w hw e' =>
      he.injOn_comp_planeBandCoord hz hw (congrArg Prod.fst (h.injective e')), fun z hz => ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(planeBandCoord z).1, ?_⟩
      show γ (planeBandCoord z).1 = e (planeBandCoord z)
      rw [← hcore]
      refine congrArg e (Prod.ext rfl ?_)
      rw [planeBandCoord_snd, mem_sphere_zero_iff_norm.1 hz]
      simp
    · rintro ⟨t, rfl⟩
      refine ⟨planeBandPoint (t, 0), mem_sphere_zero_iff_norm.2 ?_, ?_⟩
      · simp [norm_planeBandPoint]
      · show e _ = γ t
        rw [he.comp_planeBandCoord_planeBandPoint, hcore]
  · rw [show Complex.exp (2 * Real.pi * Complex.I * t) = planeBandPoint (t, 0) by
      simp [planeBandPoint]]
    show e _ = γ t
    rw [he.comp_planeBandCoord_planeBandPoint, hcore]
  · have hbl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ b z :=
      isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint (isOpen_ne.mem_nhds hz) hb
        (he.comp_planeBandCoord hz).2
    have hC := h.isLocalDiffeomorph (b z, 0)
    refine ⟨fun x => hbl.localInverse (hC.localInverse x).1, ?_, ?_⟩
    · refine ContMDiffAt.comp_of_eq hbl.localInverse_contMDiffAt
        (contMDiffAt_fst.comp _ hC.localInverse_contMDiffAt) ?_
      rw [show hC.localInverse (C (b z, 0)) = (b z, 0) from
        hC.localInverse_left_inv hC.localInverse_mem_target]
    · have hcb : ContinuousAt (fun v => (b v, (0 : ℝ))) z :=
        ((hb.contMDiffAt (isOpen_ne.mem_nhds hz)).continuousAt).prodMk continuousAt_const
      filter_upwards [hcb.eventually hC.localInverse_eventuallyEq_left,
        hbl.localInverse_eventuallyEq_left] with v hv hv'
      simp only [comp_apply, id] at hv hv'
      rw [hv, hv']

omit [IsManifold (𝓡 3) ∞ X] [CompactSpace F] in
/-- A cut curve bounding a smooth disc in the side is null-homotopic in the closed side. -/
theorem exists_coreDisc (h : IsSideCollar C U) (o : ManifoldOrientation (𝓡 2) F)
    (γ : SimpleClosedCurve (𝓡 2) F) (hd : BoundsSmoothDiscIn U ((fun p => C (p, 0)) '' γ.range)) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure U) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = C (γ t, 0) := by
  obtain ⟨b, hb, hbt, hbs, -, -⟩ := h.exists_bandMap o γ
  obtain ⟨d, hd, -, hinj, hrim, hin⟩ := hd
  obtain ⟨D, hD, hsub, heq⟩ := exists_disc_eqOn_sphere hd.continuous.continuousOn
    (hinj.mono sphere_subset_closedBall) (a := fun z => C (b z, 0))
    (hbs.continuousOn.mono fun z hz => ne_of_mem_sphere hz one_ne_zero)
    (by rw [hrim, ← hb, image_image])
  refine ⟨D, hD, fun z hz => ?_, fun t => (heq ?_).trans (congrArg (fun p => C (p, 0)) (hbt t))⟩
  swap
  · simp [Complex.norm_exp]
  obtain ⟨w, hw, e⟩ := hsub (mem_image_of_mem D hz)
  rw [← e]
  rw [← ball_union_sphere] at hw
  rcases hw with hw | hw
  · exact subset_closure (hin (mem_image_of_mem d hw))
  · obtain ⟨p, -, hp⟩ := hrim ▸ mem_image_of_mem d hw
    exact hp ▸ frontier_subset_closure (h.frontier_eq ▸ ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)

/-- A curve of the frontier which is the rim of a singular disc in the closed side bounds a
smooth disc in the side. -/
theorem boundsSmoothDiscIn_of_singularDisc (h : IsSideCollar C U) (o : ManifoldOrientation (𝓡 2) F)
    (γ : SimpleClosedCurve (𝓡 2) F) {D : ℂ → X} (hD : ContinuousOn D (closedBall 0 1))
    (hDU : ∀ z ∈ closedBall 0 1, D z ∈ closure U)
    (hrim : ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = C (γ t, 0)) :
    BoundsSmoothDiscIn U ((fun p => C (p, 0)) '' γ.range) := by
  have : Nonempty F := ⟨γ 0⟩
  obtain ⟨k, hk, hneg, hpos, hnear⟩ := h.exists_height
  have hfr : frontier U = range (fun p => C (p, 0)) := by
    rw [h.frontier_eq]
    ext x
    exact ⟨fun ⟨⟨p, t⟩, ⟨_, (ht : t = 0)⟩, e⟩ => ⟨p, by rw [← e, ht]⟩,
      fun ⟨p, e⟩ => ⟨(p, 0), ⟨mem_univ _, rfl⟩, e⟩⟩
  have hzero : {x | -k x = 0} = range fun p => C (p, 0) := by
    rw [← hfr, h.isOpen.frontier_eq]
    ext x
    rw [mem_ofPred_eq, neg_eq_zero, Set.mem_sdiff, ← hneg, ← not_not (a := x ∈ closure U),
      ← mem_compl_iff, ← hpos]
    exact ⟨fun e => ⟨e.le.not_gt, e.ge.not_gt⟩, fun e => le_antisymm (not_lt.1 e.1) (not_lt.1 e.2)⟩
  have hS : IsCompact {x | -k x = 0} := by
    rw [hzero]
    exact isCompact_range (h.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hreg : ∀ x, -k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -k x) x ≠ 0 := fun x hx hd => by
    obtain ⟨p, rfl⟩ : x ∈ range fun p => C (p, 0) := hzero ▸ hx
    have hC : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0) :=
      (h.isLocalDiffeomorph (p, 0)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (p, (0 : ℝ)) (hk.neg.mdifferentiableAt (by simp)) hC
    rw [hd] at hc
    have hev : (fun y => -k y) ∘ C =ᶠ[𝓝 (p, (0 : ℝ))] fun z => -z.2 := by
      filter_upwards [(continuous_snd.tendsto (p, (0 : ℝ))).eventually
        (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
      show -k (C (z.1, z.2)) = -z.2
      rw [hnear z.1 z.2 (abs_le.2 ⟨hz.1.le, hz.2.le⟩)]
    rw [hev.mfderiv_eq] at hc
    have hsnd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) (fun z : F × ℝ => -z.2) (p, 0)
        (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := (hasMFDerivAt_snd _).neg
    rw [hsnd.mfderiv, ContinuousLinearMap.zero_comp] at hc
    have e : -(1 : ℝ) = 0 := DFunLike.congr_fun hc ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
    norm_num at e
  obtain ⟨b, hb, hbt, hbs, hbi, hbl⟩ := h.exists_bandMap o γ
  have hann : {z : ℂ | ‖z‖ ∈ Ioo (1 / 2) 2} ⊆ {z | z ≠ 0} := fun z hz h0 => by
    have := hz.1
    rw [h0, norm_zero] at this
    norm_num at this
  obtain ⟨e, hes, hes', hsrc, hside, hrimeq⟩ :=
    Chartwise.exists_meridianChart_of_isCompact_zeros hk.neg hreg hS (a := fun z => C (b z, 0))
      (r := 1 / 2) (R := 2) (by norm_num) (by norm_num) one_lt_two (hbs.mono hann) (hbi.mono hann)
      (fun z hz => hbl z (hann hz))
      (fun z _ => (Set.ext_iff.1 hzero (C (b z, 0))).2 (mem_range_self _)) hD
      (fun z hz => neg_nonneg.2 <| not_lt.1 fun hp => (hpos _).1 hp (hDU z hz))
      fun z hz => by
        obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
        have := hrim (θ / (2 * Real.pi))
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ) = θ * Complex.I by
          push_cast; field_simp] at this
        rw [this, ← hbt, show 2 * (Real.pi : ℂ) * Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ) =
          θ * Complex.I by push_cast; field_simp]
  -- the round disc of the chart, continued smoothly to the plane
  have hO : IsOpen ((fun z : ℂ => (z, (0 : ℝ))) ⁻¹' e.source) :=
    e.open_source.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨η, hη, hηO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO
    fun z hz => hsrc ⟨hz, rfl⟩
  rw [thickening_closedBall hη zero_le_one] at hηO
  obtain ⟨χ, hχ, hχ1, -, hχs⟩ := exists_contDiff_bump (isCompact_closedBall (0 : ℂ) 1)
    (isOpen_ball (x := (0 : ℂ)) (ε := η + 1)) (closedBall_subset_ball (by linarith))
  set ρ : ℂ → ℂ := fun z => Real.smoothTransition (χ z) • z with hρ
  have hρs : ContDiff ℝ ∞ ρ := (Real.smoothTransition.contDiff.comp hχ).smul contDiff_id
  have hρO : ∀ z, (ρ z, (0 : ℝ)) ∈ e.source := fun z => hηO <| mem_ball_zero_iff.2 <| by
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    by_cases hz : z ∈ tsupport χ
    · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
        (mem_ball_zero_iff.1 (hχs hz))
    · rw [image_eq_zero_of_notMem_tsupport hz, Real.smoothTransition.zero, zero_mul]
      linarith
  have hρid : ∀ z, ‖z‖ ≤ 1 → ρ =ᶠ[𝓝 z] id := fun z hz =>
    (hχ1.filter_mono (nhds_le_nhdsSet (mem_closedBall_zero_iff.2 hz))).mono fun v hv => by
      simp [hρ, hv]
  have hρ1 : ∀ z, ‖z‖ ≤ 1 → ρ z = z := fun z hz => (hρid z hz).self_of_nhds
  refine ⟨fun z => e (ρ z, 0), fun z => ?_, fun z hz => ?_, fun z hz w hw he => ?_, ?_, ?_⟩
  · exact (hes.contMDiffAt (e.open_source.mem_nhds (hρO z))).comp z
      (hρs.prodMk contDiff_const).contMDiff.contMDiffAt
  · have hd : HasFDerivAt (fun v => (ρ v, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℂ).prod 0) z :=
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)).congr_of_eventuallyEq
        ((hρid z hz).mono fun v hv => by simp [hv])
    have hes₁ := (hes.contMDiffAt (e.open_source.mem_nhds (hρO z))).mdifferentiableAt (by simp)
    have hinv : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (ρ z, (0 : ℝ))) := by
      intro u v huv
      have h' := (hes'.contMDiffAt
        (e.open_target.mem_nhds (e.map_source (hρO z)))).mdifferentiableAt
        (by simp)
      have hc := mfderiv_comp (ρ z, (0 : ℝ)) h' hes₁
      have hid : e.symm ∘ e =ᶠ[𝓝 (ρ z, (0 : ℝ))] id :=
        eventually_of_mem (e.open_source.mem_nhds (hρO z)) fun q hq => e.left_inv hq
      rw [hid.mfderiv_eq, mfderiv_id] at hc
      have hu : u = mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e (ρ z, 0))
          (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (ρ z, (0 : ℝ)) u) := DFunLike.congr_fun hc u
      rw [huv] at hu
      exact hu.trans (DFunLike.congr_fun hc v).symm
    show Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (e ∘ fun v => (ρ v, (0 : ℝ))) z)
    rw [mfderiv_comp z ((hes.contMDiffAt (e.open_source.mem_nhds (hρO z))).mdifferentiableAt
      (by simp)) hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    exact hinv.comp fun u v huv => congrArg Prod.fst huv
  · simp only [hρ1 z (mem_closedBall_zero_iff.1 hz), hρ1 w (mem_closedBall_zero_iff.1 hw)] at he
    exact congrArg Prod.fst (e.injOn
      (hsrc (show (z, (0 : ℝ)) ∈ closedBall 0 1 ×ˢ {0} from ⟨hz, rfl⟩))
      (hsrc (show (w, (0 : ℝ)) ∈ closedBall 0 1 ×ˢ {0} from ⟨hw, rfl⟩)) he)
  · rw [image_congr fun z hz => by rw [hρ1 z (mem_sphere_zero_iff_norm.1 hz).le],
      hrimeq, ← hb, image_image]
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_ball_zero_iff.1 hz
    rw [← hneg, ← neg_pos]
    simp only [hρ1 z hz'.le]
    exact (hside _ (hsrc (show (z, (0 : ℝ)) ∈ closedBall 0 1 ×ˢ {0} from
      ⟨mem_closedBall_zero_iff.2 hz'.le, rfl⟩))).1.2 hz'

end IsSideCollar

end Canon

end
