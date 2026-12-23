/-
The degrees of the stable classes.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.HillHessian
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Push.Existence
import Canon.Lemmas.MonopoleFloer.Push.SuitableHill
import Canon.Lemmas.FurtherProofs.PropertyP.Index.JumpingFunction
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.FlowBound

/-!
# The degrees of the stable classes

The degree of a critical class on the blow-up is that of its lifts to data with small hills.  For an
irreducible class this is the spectral flow from the extended Hessian at the pair below.  For a
stable class it is not smaller than that flow: near the lifts the extended Hessian is at most the
one at the reducible pair, up to a term in the direction of an eigenvector with a positive
eigenvalue.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftIn.eventually_degree_le`: lifts of stable
  classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.degree_le_of_isFirstLift`: **the degrees**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed
open SeibergWitten (direction jetValue)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

open SpectralFlow SpectralFlow.CompactResolvent AffineMap

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {K : 𝓗 →L[ℝ] 𝓗} {a : X} {μ : ℝ}

/-- A term in the direction of an eigenvector with a positive eigenvalue makes no kernel. -/
private theorem injective_add_rankOne (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗) (hμ : 0 < μ)
    (ha : perturbed j T K a = μ • j a) (hi : Function.Injective (perturbed j T K)) {m : ℝ}
    (hm : 0 ≤ m) : Function.Injective
      (perturbed j T (K + m • InnerProductSpace.rankOne ℝ (j a) (j a))) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 : perturbed j T K x = -(m * ⟪j a, j x⟫) • j a := by
    rw [← sub_eq_zero, ← hx]
    simp only [perturbed_apply, _root_.add_apply, _root_.smul_apply,
      InnerProductSpace.rankOne_apply]
    module
  have h2 : ⟪perturbed j T K a, j x⟫ = ⟪j a, perturbed j T K x⟫ :=
    (compactResolvent_perturbed hT hK).symm a x
  rw [h1, ha, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h3 : (μ + m * ‖j a‖ ^ 2) * ⟪j a, j x⟫ = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  rw [h4, mul_zero, neg_zero, zero_smul] at h1
  exact hi (h1.trans (map_zero _).symm)

/-- The flow to an operator from one which is at most larger by a small term and by a term in the
direction of an eigenvector with a positive eigenvalue. -/
private theorem exists_boundedFlow_nonneg (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗)
    (hμ : 0 < μ) (ha : perturbed j T K a = μ • j a) {m : ℝ} (hm : 0 ≤ m) :
    ∃ ε > 0, ∀ K' ∈ symmOps 𝓗,
      (∀ v, ⟪K' v, v⟫ ≤ ⟪K v, v⟫ + m * ⟪j a, v⟫ ^ 2 + ε * ‖v‖ ^ 2) →
        0 ≤ boundedFlow j T K' K := by
  obtain ⟨ε, h0, hε⟩ := ((compactResolvent_perturbed hT hK).eventually_forall_injective.and
    self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, fun K' hK' h => ?_⟩
  have hI : ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 := fun _ _ => rfl
  have hL := add_mem_symmOps hK (smul_mem_symmOps hI ε)
  have hP : InnerProductSpace.rankOne ℝ (j a) (j a) ∈ symmOps 𝓗 := fun v w => by
    simp [real_inner_smul_right, real_inner_comm, mul_comm]
  have hM := add_mem_symmOps hL (smul_mem_symmOps hP m)
  have h1 : boundedFlow j T K (K + ε • ContinuousLinearMap.id ℝ 𝓗) = 0 := by
    rw [SeibergWitten.FlowAsymptotics.boundedFlow_add_smul hT hK hε.le, eigenCount,
      spectralSubspace, iSup₂_eq_bot.2 fun μ hμ => (eigenspace_toPMap_eq_bot_iff hT.injective).2
        (h0 μ ⟨hμ.1, hμ.2.le.trans hε.le⟩ hμ.2.ne), finrank_bot, Nat.cast_zero]
  have h2 := boundedFlow_nonneg hT hK' hM fun v => by
    refine (h v).trans_eq ?_
    simp [inner_add_left, real_inner_smul_left]
    ring
  have h3 : perturbed j T (K + ε • ContinuousLinearMap.id ℝ 𝓗) =
      perturbed j T K - (-ε) • j := by
    ext v
    simp [perturbed_apply, add_assoc]
  have h4 : boundedFlow j T (K + ε • ContinuousLinearMap.id ℝ 𝓗 +
      m • InnerProductSpace.rankOne ℝ (j a) (j a)) (K + ε • ContinuousLinearMap.id ℝ 𝓗) = 0 :=
    FurtherProofs.PropertyP.boundedFlow_eq_zero hT hM hL fun t ht => by
      have h5 : lineMap (K + ε • ContinuousLinearMap.id ℝ 𝓗 +
          m • InnerProductSpace.rankOne ℝ (j a) (j a)) (K + ε • ContinuousLinearMap.id ℝ 𝓗) t =
            K + ε • ContinuousLinearMap.id ℝ 𝓗 +
              ((1 - t) * m) • InnerProductSpace.rankOne ℝ (j a) (j a) := by
        rw [lineMap_apply_module]
        module
      rw [h5]
      refine injective_add_rankOne hT hL (add_pos hμ hε) ?_ ?_
        (mul_nonneg (sub_nonneg.2 ht.2) hm)
      · rw [h3, _root_.sub_apply, ha, _root_.smul_apply]
        module
      · rw [h3]
        exact h0 _ ⟨le_rfl, by linarith⟩ (neg_ne_zero.2 hε.ne')
  have h5 := boundedFlow_add hT hK' hM hL
  have h6 := boundedFlow_add hT hK' hL hK
  have h7 := boundedFlow_add hT hK hL hK
  rw [boundedFlow_self hT hK] at h7
  omega

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- The degree is the flow from the extended Hessian at any representative. -/
theorem degree_eq_boundedFlow (hf : HasFlatConnection D.isLocalFrameOn D.field) {a : D.BlownUpClass}
    {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) : D.degree a =
      boundedFlow (jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.zeroPart c.blowDown) 0 := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have h1 : a.IsRepresentedBy _ _ _ (Quot.out a).1 := ⟨(Quot.out a).2, Quot.out_eq a⟩
  have h2 := degree_sub_degree hf h1 hc
  rw [sub_self] at h2
  have h3 := boundedFlow_add (compactResolvent_diracL isCliffordSystem_sliceSymbol
    D.isLocalFrameOn isFrameChange_one) (zeroPart_mem_symmOps (isSmoothField_blowDown h1.1.1.1))
    (zeroPart_mem_symmOps (isSmoothField_blowDown hc.1.1.1)) (K'' := 0) fun v w => by simp
  exact h3.symm.trans ((congrArg (· + _) h2.symm).trans (zero_add _))

/-- **Lifts of stable classes** have large degrees. -/
theorem Push.IsLiftIn.eventually_degree_le (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hk : D.IsHillFor 0 k) {P : D.Push p σ k} {x : ∀ n, (P.datum n).BlownUpClass}
    {a : D.BlownUpClass} (h : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a) (hS : a ∈ stableClasses _ _ _) :
    ∀ᶠ n in atTop, D.degree a ≤ (P.datum n).degree (x n) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  obtain ⟨c, c₀, h₀, hc, hx⟩ := h
  obtain ⟨hr₀, hΛ⟩ : c₀.radius = 0 ∧ 0 < rate D.isLocalFrameOn D.field D.perturbation c₀ := by
    obtain ⟨c', hc', hr', h'⟩ := hS
    obtain ⟨h1, h2⟩ := h₀.rate_eq hu hu0 D.isTame hc'
    exact ⟨h1.symm.trans hr', h2 ▸ h'⟩
  have hx₀ := isSmoothField_blowDown h₀.1.1.1
  let φ₀ : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ _ (contMDiff_extendedSection (w := (0, 0, c₀.spinor))
      ⟨contMDiff_const, contMDiff_const, h₀.1.1.1.2⟩)
  obtain ⟨M, hM0, hM⟩ := P.exists_inner_sliceOperator_le hk (hn := hn) h₀.1.1 hΛ hc
    (hx.mono fun n hn => ⟨(P.isCriticalPoint_iff n _).1 hn.1.1, hn.2⟩) (φ₀ := φ₀) rfl
  have hL (v : FrameFields D.isLocalFrameOn SpinorPair) : v.toLp = toLpIsometry _ _ v := rfl
  have h2 := isZeroPart_zeroPart hx₀ φ₀
  rw [sliceOperator_spinor hu hu0 D.isTame h₀.1 hr₀ rfl hx₀, hL, map_smul, ← hL,
    ← jetValue_smoothJet] at h2
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn isFrameChange_one
  obtain ⟨ε, hε, hflow⟩ := exists_boundedFlow_nonneg hT (zeroPart_mem_symmOps hx₀) hΛ h2 hM0
  filter_upwards [hx, hM ε hε] with n hxn hle
  have hxs := isSmoothField_blowDown hxn.1.1.1.1
  have h3 := zeroPart_mem_symmOps (D := P.datum n) hxs
  have h4 := hflow ((P.datum n).zeroPart (c n).blowDown) h3 (jetValue_smoothJet φ₀ ▸
    inner_le_of_isZeroPart (isZeroPart_zeroPart (D := P.datum n) hxs) (isZeroPart_zeroPart hx₀)
      (hle hxs hx₀))
  rw [degree_eq_boundedFlow hf h₀, degree_eq_boundedFlow (D := P.datum n) hf hxn.1]
  have h5 := boundedFlow_add hT h3 (zeroPart_mem_symmOps hx₀) (K'' := 0) fun v w => by simp
  exact (le_add_of_nonneg_left h4).trans_eq h5

/-- Irreducible classes keep their degrees near small hills. -/
theorem Push.exists_isLiftIn (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hk : D.IsHillFor 0 k) (P : D.Push p σ k) {a : D.BlownUpClass}
    (ha : a ∈ irreducibleClasses _ _ _) :
    ∃ x, P.IsLiftIn (Ioi (1 / 2)) x a ∧ ∀ᶠ n in atTop, (P.datum n).degree (x n) = D.degree a := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨c, hc, hr⟩ := ha
  have hcP (n : ℕ) : IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation c :=
    (P.isCriticalPoint_iff n c).2 (P.isCriticalPoint_hill hk' hc.1 n)
  have hx (n : ℕ) : MonopoleFloer.CriticalClass.IsRepresentedBy _ _ _
      (Quot.mk _ ⟨c, hcP n⟩ : (P.datum n).BlownUpClass) c := ⟨hcP n, rfl⟩
  have h1 : ∀ᶠ n in atTop, 1 < c.radius ^ 2 / P.radius n ^ 2 := by
    filter_upwards [P.isPush.tendsto.eventually_lt_const hr] with n hn
    have := P.isPush.pos n
    rw [one_lt_div (pow_pos this 2)]
    exact pow_lt_pow_left₀ hn this.le two_ne_zero
  refine ⟨fun n => Quot.mk _ ⟨c, hcP n⟩, ⟨fun _ => c, c, hc,
    tendsToPair_const (he := D.isLocalFrameOn) hc.1.1.1, h1.mono fun n hn => ⟨hx n, ?_⟩⟩,
    h1.mono fun n hn => ?_⟩
  · exact lt_trans (by norm_num) hn
  · rw [degree_eq_boundedFlow hf hc, degree_eq_boundedFlow (D := P.datum n) hf (hx n)]
    congr 1
    have hδ := P.isPush.pos n
    have hu := D.contMDiff_field
    have hu0 := D.field_ne_zero
    have hfm := P.family.isTame (P.small n)
    have hq := isTame_add hu hu0 D.isTame hfm
    have hxs := isSmoothField_blowDown hc.1.1.1
    set κ : ℝ → ℝ := fun x => k (x / P.radius n ^ 2) with hκ
    have hκ' : ContDiff ℝ ∞ κ := hk'.contDiff.comp (contDiff_id.div_const _)
    have hp := isTame_radialTerm (he := D.isLocalFrameOn) hu hu0 hκ' fun x hx =>
      hk'.eq_zero _ ((one_le_div (pow_pos hδ 2)).2 hx)
    have h2 : κ =ᶠ[𝓝 (c.radius ^ 2)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds ((one_lt_div (pow_pos hδ 2)).1 hn)] with x hx
      exact hk'.eq_zero _ ((one_le_div (pow_pos hδ 2)).2 (le_of_lt hx))
    have h3 : ∫ y, ‖c.blowDown.2 y‖ ^ 2 ∂frameVolume D.frame = c.radius ^ 2 := by
      rw [← sqrt_integral_blowDown hc.1.1, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have key {q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq' : IsSmoothMap q')
        (h : q' = D.perturbation + P.family.map (P.small n) + radialTerm D.frame κ)
        (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)) :
        sliceOperator hn hq' hxs = sliceOperator hn D.isTame.isSmoothMap hxs := by
      subst h
      rw [sliceOperator_add_eq hq.isSmoothMap hp.isSmoothMap hq' hc.1.1 (fun h hh => ?_) hxs]
      · exact sliceOperator_add_eq D.isTame.isSmoothMap hfm.isSmoothMap hq.isSmoothMap hc.1.1
          (fun h hh => P.fieldDerivative_family (P.isCriticalPoint_hill hk' hc.1 n) hh) hxs
      · rw [fieldDerivative_radialTerm_one D.isLocalFrameOn hκ' hxs hh, radialDerivative, h3,
          h2.eq_of_nhds, h2.deriv_eq]
        simp
    refine eq_of_forall_toLp (he := D.isLocalFrameOn) (zeroPart_mem_symmOps (D := P.datum n) hxs)
      (zeroPart_mem_symmOps hxs) fun v => ?_
    have h4 := ((isZeroPart_zeroPart (D := P.datum n) hxs v).trans (congrArg
      (fun L : Module.End ℝ (FrameFields D.isLocalFrameOn SpinorPair) => (L v).toLp)
        (key (P.isTame n).isSmoothMap (P.hill_add_eq n) _))).trans (isZeroPart_zeroPart hxs v).symm
    rw [perturbed_apply, perturbed_apply, jetValue_smoothJet] at h4
    exact add_left_cancel h4

/-- **The degrees of first lifts** are those of the extended Hessians for irreducible classes, and
they are not smaller for stable ones. -/
theorem degree_le_of_isFirstLift (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {deg : D.BlownUpClass → ℤ} (h : ∀ {p σ k} (P : D.Push p σ k) x a, D.IsHillFor 0 k →
      P.IsFirstLift x a → ∀ᶠ n in atTop, (P.datum n).degree (x n) = deg a) (a : D.BlownUpClass) :
    (a ∈ irreducibleClasses _ _ _ → deg a = D.degree a) ∧
      (a ∈ stableClasses _ _ _ → D.degree a ≤ deg a) := by
  obtain ⟨p⟩ : Nonempty D.Slice := inferInstance
  obtain ⟨σ, hσ⟩ := exists_isGenericSection D.contMDiff_field D.field_ne_zero D.isTame ha p
  refine ⟨fun hO => ?_, fun hS => ?_⟩
  · obtain ⟨k, hk, -⟩ := exists_isHillFor ha ha 0
    obtain ⟨P⟩ := nonempty_push hf ha hσ hk
    obtain ⟨x, hx, h1⟩ := P.exists_isLiftIn hf hk hO
    have h2 := h P x a hk (by
      rwa [Push.IsFirstLift, if_neg ((disjoint_classes D).1.notMem_of_mem_left hO)])
    obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
    exact h2.symm.trans h1
  · obtain ⟨c, hc, hr, hΛ⟩ := id hS
    obtain ⟨k, hk, -⟩ := exists_isHillFor ha ha
      (rate D.isLocalFrameOn D.field D.perturbation c + 1)
    obtain ⟨C, K, hC, hK, hk'⟩ := hk.exists_isHillProfile
    have hk0 : D.IsHillFor 0 k := hk.mono (by linarith)
    obtain ⟨P⟩ := nonempty_push hf ha hσ hk
    obtain ⟨Q, i, j, hQ, hQ', -⟩ := P.exists_isLiftFamily ha hk0
    have h1 := hQ.isFirstLift ((hQ' a).2 ⟨c, hc, fun _ =>
      ⟨by rw [hk'.apply_half]; linarith, by rw [hk'.apply_quarter]; linarith⟩⟩)
    have h2 := h P _ a hk0 h1
    rw [Push.IsFirstLift, if_pos hS] at h1
    obtain ⟨n, h1, h2⟩ := ((h1.eventually_degree_le hf hk0 hS).and h2).exists
    exact h1.trans_eq h2

end FurtherProofs.MonopoleKnot.SliceDatum
