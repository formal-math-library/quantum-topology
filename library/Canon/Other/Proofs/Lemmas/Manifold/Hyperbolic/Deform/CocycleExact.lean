import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CocyclePotential
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SquareIntegrablePrimitive
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakPrimitive
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain

/-!
# Cocycles without class at the cusps are coboundaries

The derivative of a potential of such a cocycle is equivariant and bounded in each cusp, hence
square integrable, and so the derivative of an equivariant square integrable function. The two
functions differ by a constant, whose coboundary is the cocycle.

## Main results

* `Canon.IsCoreCover.exists_eq_sub_adjoint`
-/

noncomputable section

open Set Topology Metric Filter MeasureTheory ContinuousAlternatingMap
open scoped MatrixGroups ContDiff ENNReal

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon

open UpperHalfSpace3 CoreCover EquivariantForm

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

namespace EquivariantForm

/-- An integral over a fundamental domain of an invariant function is at most the integral over a
set that meets every orbit. -/
theorem setLIntegral_le_of_forall_exists_mem [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    {Ω A : Set UpperHalfSpace3} (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    (hA : MeasurableSet A) (hcov : ∀ p, ∃ γ : Γ, γ • p ∈ A) {f : UpperHalfSpace3 → ℝ≥0∞}
    (hf : Measurable f) (hinv : ∀ (γ : Γ) p, f (γ • p) = f p) :
    ∫⁻ p in Ω, f p ∂hyperbolicMeasure ≤ ∫⁻ p in A, f p ∂hyperbolicMeasure := by
  have := countable_of_properlyDiscontinuous Γ
  rw [← lintegral_indicator hA, hΩ.lintegral_eq_tsum'' (A.indicator f)]
  refine le_trans (lintegral_mono fun p => ?_) (lintegral_tsum (f := fun (γ : Γ) p =>
    A.indicator f (γ • p)) fun γ => ((hf.indicator hA).comp
      (γ.1.continuous.measurable)).aemeasurable).le
  obtain ⟨γ, hγ⟩ := hcov p
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum γ)
  rw [indicator_of_mem hγ, hinv]

/-- The derivative of a function with values in the Lie algebra as a form of degree zero. -/
theorem extDeriv_constOfIsEmpty_apply {F : Space → Sl2} {v : Space} (hF : DifferentiableAt ℝ F v)
    (u : Fin 1 → Space) :
    extDeriv (fun w => constOfIsEmpty ℝ Space (Fin 0) (F w)) v u = fderiv ℝ F v (u 0) := by
  have hd : DifferentiableAt ℝ (fun w => constOfIsEmpty ℝ Space (Fin 0) (F w)) v :=
    (constOfIsEmptyLIE ℝ Space Sl2 (Fin 0)).toContinuousLinearEquiv.differentiableAt.comp v hF
  rw [extDeriv_apply hd]
  simp

/-- The exterior derivative of the function of a potential is equivariant. -/
theorem isEquivariant_extDeriv_potential {F : Space → Sl2} (hF : ContDiffOn ℝ ∞ F upperHalf)
    {κ : Γ → Sl2}
    (hFe : ∀ (γ : Γ), ∀ v ∈ upperHalf, F (chartMap γ.1 v) = Sl2.adjoint γ.1 (F v) + κ γ) :
    IsEquivariant Γ (extDeriv fun w => constOfIsEmpty ℝ Space (Fin 0) (F w)) := by
  intro γ v hv u
  have hd : ∀ w ∈ upperHalf, DifferentiableAt ℝ F w := fun w hw =>
    (hF.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hw)
  have hw := mapsTo_chartMap γ.1 hv
  have hc : DifferentiableAt ℝ (chartMap γ.1) v :=
    ((contDiffOn_chartMap γ.1).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv)
  rw [extDeriv_constOfIsEmpty_apply (hd _ hw), extDeriv_constOfIsEmpty_apply (hd _ hv),
    ← ContinuousLinearMap.comp_apply, ← fderiv_comp v (hd _ hw) hc,
    (Filter.eventuallyEq_of_mem (isOpen_upperHalf.mem_nhds hv) fun x hx => hFe γ x hx :
      F ∘ chartMap γ.1 =ᶠ[𝓝 v] fun x => Sl2.adjoint γ.1 (F x) + κ γ).fderiv_eq,
    fderiv_add_const]
  exact congrArg (· (u 0)) ((Sl2.adjoint γ.1).hasFDerivAt.comp v (hd v hv).hasFDerivAt).fderiv

/-- The norm of the derivative of a function that is affine in a horizontal coordinate in the
frame of a cusp. -/
theorem normSq_extDeriv_of_affine {F : Space → Sl2} (hF : ContDiffOn ℝ ∞ F upperHalf)
    (A : SL(2, ℂ)) {w : Space} (hw : w ∈ upperHalf) (b : ℂ) (Y : Sl2)
    (hev : ∀ᶠ x in 𝓝 w, F (chartMap (toIsometryEquiv A) x) =
      x 1 • Sl2.adjoint (toIsometryEquiv A) !₂[0, b, 0] + Y) :
    normSq (extDeriv fun x => constOfIsEmpty ℝ Space (Fin 0) (F x))
      (chartMap (toIsometryEquiv A) w) = ‖b‖ ^ 2 := by
  set γ := toIsometryEquiv A
  set β := extDeriv fun x => constOfIsEmpty ℝ Space (Fin 0) (F x)
  have hAw := mapsTo_chartMap γ hw
  have hn : normSq β (chartMap γ w) = ‖oneField (pullForm γ β) w‖ ^ 2 := by
    rw [normSq_one, oneField_pullForm γ β hw, norm_oneTransport _ hAw]
  have hd : DifferentiableAt ℝ F (chartMap γ w) :=
    (hF.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hAw)
  have hc : DifferentiableAt ℝ (chartMap γ) w :=
    ((contDiffOn_chartMap γ).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw)
  have hev' : F ∘ chartMap γ =ᶠ[𝓝 w] fun x => x 1 • Sl2.adjoint γ !₂[0, b, 0] + Y := hev
  have hval : ∀ u : Fin 1 → Space, pullForm γ β w u = u 0 1 • (!₂[0, b, 0] : Sl2) := fun u => by
    show Sl2.adjoint γ⁻¹ (β (chartMap γ w) fun j => fderiv ℝ (chartMap γ) w (u j)) = _
    rw [extDeriv_constOfIsEmpty_apply hd,
      show fderiv ℝ F (chartMap γ w) (fderiv ℝ (chartMap γ) w (u 0)) =
        fderiv ℝ (F ∘ chartMap γ) w (u 0) by rw [fderiv_comp w hd hc]; rfl,
      hev'.fderiv_eq,
      fderiv_add_const,
      show (fun x : Space => x 1 • Sl2.adjoint γ !₂[0, b, 0]) =
        ⇑((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (Sl2.adjoint γ !₂[0, b, 0]))
        from rfl, ContinuousLinearMap.fderiv]
    rw [ContinuousLinearMap.smulRight_apply, map_smul, ← Sl2.adjoint_mul, inv_mul_cancel,
      Sl2.adjoint_one]
    rfl
  rw [hn, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [oneField, PiLp.toLp_apply, frameForm_apply, hval]
  have hw0 : 0 < w 2 := hw
  simp [toFibre_apply hw, EuclideanSpace.norm_eq, Fin.sum_univ_three, norm_smul,
    abs_of_pos hw0, Real.sqrt_sq (div_nonneg (norm_nonneg b) hw0.le), mul_div_cancel₀ _ hw0.ne']

end EquivariantForm

namespace IsCuspData

variable (hD : IsCuspData Γ g h m l τ)
include hD

/-- A continuous invariant function that is bounded high in each cusp has a finite integral over a
fundamental domain. -/
theorem setLIntegral_lt_top_of_bounded [Finite ι] {Ω : Set UpperHalfSpace3}
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {f : UpperHalfSpace3 → ℝ}
    (hf : Continuous f) (hinv : ∀ (γ : Γ) p, f (γ • p) = f p)
    (hb : ∀ i, ∃ H C : ℝ, ∀ q : UpperHalfSpace3, H < q.height → f (g i • q) ≤ C) :
    ∫⁻ p in Ω, ENNReal.ofReal (f p) ∂hyperbolicMeasure < ⊤ := by
  have := hD.properlyDiscontinuous
  obtain ⟨K, hK, hKcov⟩ := hD.exists_isCompact
  choose H C hC using hb
  set R : ι → ℝ := fun i => 1 + |(τ i).re| + |(τ i).im| with hR
  set B : ι → Set UpperHalfSpace3 := fun i => cuspBox (-R i) (R i) (-R i) (R i) (h i)
  set B' : ι → Set UpperHalfSpace3 := fun i => (fun p => (g i)⁻¹ • p) ⁻¹' B i
  have hBm : ∀ i, MeasurableSet (B' i) := fun i =>
    ((isClosed_cuspBox _ _ _ _ _).preimage (continuous_const_smul _)).measurableSet
  have hcov : ∀ p : UpperHalfSpace3, ∃ γ : Γ, γ • p ∈ K ∪ ⋃ i, B' i := fun p => by
    obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hKcov p
    · exact ⟨γ, .inl hγ⟩
    obtain ⟨a, a', x, ⟨hx, hy⟩, hxe⟩ := hD.exists_lattice_smul_mem i
      (t := ((g i)⁻¹ • γ • p).height) (UpperHalfSpace3.height_pos _) rfl
    refine ⟨m i ^ a * l i ^ a' * γ, .inr (mem_iUnion.2 ⟨i, ?_⟩)⟩
    show (g i)⁻¹ • _ ∈ B i
    rw [mul_smul, ← hxe, inv_smul_smul]
    have h1 : |x.1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have h2 : |x.2| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
    have key : ∀ s : ℝ, |x.2 * s| ≤ |s| := fun s => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h2
    refine ⟨abs_le.1 ?_, abs_le.1 ?_, hi.le⟩ <;> simp [hR]
    · linarith [abs_add_le x.1 (x.2 * (τ i).re), key (τ i).re, abs_nonneg (τ i).im]
    · linarith [key (τ i).im, abs_mul x.2 (τ i).im, abs_nonneg (τ i).re]
  have hBfin : ∀ i, ∫⁻ p in B' i, ENNReal.ofReal (f p) ∂hyperbolicMeasure < ⊤ := by
    intro i
    obtain ⟨M, hM⟩ : ∃ M, ∀ q ∈ B i, f (g i • q) ≤ M := by
      set L : Set Space := WithLp.toLp 2 '' Icc ![-R i, -R i, h i] ![R i, R i, max (H i) (h i)]
      have hLu : L ⊆ upperHalf := by
        rintro _ ⟨y, hy, rfl⟩
        exact lt_of_lt_of_le (hD.height_pos i) (hy.1 2)
      obtain ⟨M, hM⟩ := ((isCompact_Icc.image (PiLp.continuous_toLp 2 _)).bddAbove_image
        (f := fun v => f (g i • euclideanChart.symm v))
        ((hf.comp (continuous_const_smul (g i))).comp_continuousOn
          (euclideanChart.continuousOn_symm.mono fun v hv => by
            simpa [euclideanChart] using exists_toEuclidean_eq (hLu hv))))
      refine ⟨max M (C i), fun q hq => ?_⟩
      rcases le_or_gt q.height (H i) with hle | hlt
      · refine le_max_of_le_left (hM ⟨q.toEuclidean, ⟨![q.base.re, q.base.im, q.height], ?_, ?_⟩,
          by simp [euclideanChart_symm_toEuclidean]⟩)
        · constructor <;> intro j <;> fin_cases j <;>
            simp [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2, hle]
        · rfl
      · exact le_max_of_le_right (hC i q hlt)
    calc ∫⁻ p in B' i, ENNReal.ofReal (f p) ∂hyperbolicMeasure
        = ∫⁻ q in B i, ENNReal.ofReal (f (g i • q)) ∂hyperbolicMeasure := by
          rw [← (measurePreserving_smul (g i)).setLIntegral_comp_preimage_emb
            (toIsometryEquiv (g i)).toHomeomorph.measurableEmbedding
            (fun p => ENNReal.ofReal (f p)) (B' i)]
          congr 2
          ext q
          show q ∈ _ ↔ _
          simp [B', toIsometryEquiv, inv_smul_smul]
      _ ≤ ∫⁻ _ in B i, ENNReal.ofReal M ∂hyperbolicMeasure :=
          setLIntegral_mono' (isClosed_cuspBox _ _ _ _ _).measurableSet fun q hq =>
            ENNReal.ofReal_le_ofReal (hM q hq)
      _ < ⊤ := by
          rw [setLIntegral_const, hyperbolicMeasure_cuspBox (hD.height_pos i)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have := Fintype.ofFinite ι
  refine (setLIntegral_le_of_forall_exists_mem hΩ (hK.isClosed.measurableSet.union
    (MeasurableSet.iUnion hBm)) hcov hf.measurable.ennreal_ofReal
      fun γ p => by rw [hinv]).trans_lt ?_
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · have hKm : hyperbolicMeasure K < ⊤ := by
      have h1 := halfMeasure_lt_top_of_isCompact (hK.image continuous_toEuclidean)
        (image_subset_iff.2 fun p _ => EquivariantForm.toEuclidean_mem_upperHalf p)
      rwa [← measurePreserving_toEuclidean.measure_preimage_emb measurableEmbedding_toEuclidean,
        toEuclidean_injective.preimage_image] at h1
    exact setLIntegral_lt_top_of_le_nnreal hKm.ne
      (hK.exists_bound_of_continuousOn hf.continuousOn |>.imp' (·.toNNReal) fun M hM p hp =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM p hp)))
  · refine (lintegral_iUnion_le _ _).trans_lt ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun i _ => hBfin i

end IsCuspData

/-- **A cocycle without class at the cusps is a coboundary.** -/
theorem IsCoreCover.exists_eq_sub_adjoint [Finite ι] [Finite V] (hC : IsCoreCover Γ g h c r)
    (hD : IsCuspData Γ g h m l τ) (κ : Γ → Sl2)
    (hκ : ∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ))
    (hz : ∀ i, Sl2.frameAdjoint (g i) (κ (m i)) 2 = 0) :
    ∃ C : Sl2, ∀ γ : Γ, κ γ = C - Sl2.adjoint γ.1 C := by
  have := hD.properlyDiscontinuous
  have hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨hD.properlyDiscontinuous, hD.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩
  obtain ⟨Ω, -, hΩ⟩ := hΓ.exists_isFundamentalDomain
  obtain ⟨F, hF, hFe, hFc⟩ := hC.exists_potential hD hκ hz
  set η₀ : Form 0 := fun w => constOfIsEmpty ℝ Space (Fin 0) (F w)
  set α : Form 1 := extDeriv η₀
  have hη₀ : ContDiffOn ℝ ∞ η₀ upperHalf :=
    (constOfIsEmptyLIE ℝ Space Sl2 (Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hF
  have hα : ContDiffOn ℝ ∞ α upperHalf := contDiffOn_extDeriv isOpen_upperHalf hη₀
  have hclosed : ∀ v ∈ upperHalf, extDeriv α v = 0 := fun v hv =>
    extDeriv_extDeriv_apply (hη₀.contDiffAt (isOpen_upperHalf.mem_nhds hv))
      (by simp; exact WithTop.coe_le_coe.2 le_top)
  have hαe : IsEquivariant Γ α := isEquivariant_extDeriv_potential hF hFe
  have hinv := (isEquivariant_iff_isInvariantField_oneField α).1 hαe
  have hcont : Continuous fun p : UpperHalfSpace3 => normSq α p.toEuclidean := by
    simp only [normSq_one]
    exact ((contDiffOn_oneField hα).continuousOn.comp_continuous continuous_toEuclidean
      EquivariantForm.toEuclidean_mem_upperHalf).norm.pow 2
  have hfin : ∫⁻ p in Ω, ENNReal.ofReal (normSq α p.toEuclidean) ∂hyperbolicMeasure < ⊤ := by
    refine hD.setLIntegral_lt_top_of_bounded hΩ hcont (fun γ p => ?_) fun i => ?_
    · rw [normSq_one, normSq_one, show (γ • p).toEuclidean = chartMap γ.1 p.toEuclidean from
        (chartMap_toEuclidean γ.1 p).symm, hinv γ _ (EquivariantForm.toEuclidean_mem_upperHalf p),
        norm_oneTransport γ.1 (EquivariantForm.toEuclidean_mem_upperHalf p)]
    · obtain ⟨H, b, Y, -, hH⟩ := hFc i
      refine ⟨H, ‖b‖ ^ 2, fun q hq => le_of_eq ?_⟩
      rw [show (g i • q).toEuclidean = chartMap (toIsometryEquiv (g i)) q.toEuclidean from
        (chartMap_toEuclidean (toIsometryEquiv (g i)) q).symm]
      exact normSq_extDeriv_of_affine hF (g i) (EquivariantForm.toEuclidean_mem_upperHalf q) b Y
        (Filter.eventually_of_mem ((isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
            (show H < q.toEuclidean 2 from hq)) hH)
  have hαu : ∀ u, ContinuousOn (fun v => α v u) upperHalf := fun u =>
    (ContinuousAlternatingMap.apply ℝ Space Sl2 u).continuous.comp_continuousOn hα.continuousOn
  obtain ⟨η, hη, hηw⟩ := exists_isWeakPrimitive (q := 0) (Nat.zero_le 1) hα hclosed
    ⟨hαe, fun u => (hαu u).aestronglyMeasurable isOpen_upperHalf.measurableSet, Ω, hΩ, hfin⟩
  have hloc : ∀ u, LocallyIntegrableOn (fun v => α v u) upperHalf := fun u =>
    (hαu u).locallyIntegrableOn isOpen_upperHalf.measurableSet
  have hψ := (isWeakPrimitive_extDeriv isOpen_upperHalf (hη₀.of_le (by simp))).sub hηw hloc hloc
  have hψ0 : IsWeakPrimitive upperHalf (0 : Form 1) fun v => η₀ v - η v := by
    convert hψ using 1
    exact funext fun v => (sub_self (α v)).symm
  obtain ⟨C, hC'⟩ := IsWeakPrimitive.exists_ae_eq_const isOpen_upperHalf
    (convex_halfSpace_gt (f := fun v : Space => v 2) ⟨fun _ _ => rfl,
      fun _ _ => rfl⟩ 0).isPreconnected
    hψ0
  have hae : ∀ᵐ p ∂hyperbolicMeasure,
      F p.toEuclidean - η p.toEuclidean ![] = C := by
    refine measurePreserving_toEuclidean.quasiMeasurePreserving.ae
      (p := fun v => F v - η v ![] = C) ?_
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hC'] with v hv
    simpa [η₀] using hv
  refine ⟨C, fun γ => ?_⟩
  have hae' := (measurePreserving_isometryEquiv γ.1).quasiMeasurePreserving.ae hae
  have hne : hyperbolicMeasure ≠ 0 := fun h0 => by
    have h1 := hyperbolicMeasure_cuspBox (a := 0) (b := 1) (c := 0) (d := 1) (h := 1) one_pos
    rw [h0] at h1
    norm_num at h1
  have := ae_neBot.2 hne
  obtain ⟨p, hp, hp'⟩ := (hae.and hae').exists
  have hv := EquivariantForm.toEuclidean_mem_upperHalf p
  rw [← chartMap_toEuclidean, hFe γ _ hv] at hp'
  have he := hη.isEquivariant γ _ hv ![]
  rw [show (fun j => fderiv ℝ (chartMap γ.1) p.toEuclidean (![] j)) = (![] : Fin 0 → Space) from
    Subsingleton.elim _ _] at he
  rw [he, ← hp] at hp'
  rw [← hp, map_sub, ← hp']
  abel

end Canon

end
