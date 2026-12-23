/-
The turning of a supported map of a plane between points it fixes.
-/
import Canon.Lemmas.Analysis.PlaneSecant.Turning
import Canon.Lemmas.Surface.SupportedTurning.FrameReading
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Turning on a plane

Let `X` be a simply connected Riemann surface that is not compact, with a trivialisation `τ` of its
tangent bundle, and `ψ` an injective continuous self-map which off a closed discrete set `P` is
smooth with a positive derivative, read as `M` in `τ`.  Inside each disc of the plane the secants
of `ψ` give a logarithm of the linear part of `M` off `P`; these fit together.  When `ψ` is the
identity on an open set, the logarithm takes one value at the points of the set whose components
there do not have compact closure.

## Main results

* `Surface.exists_log_on_disc`: the logarithm in a disc.
* `Surface.exists_log_on_plane`: the logarithm, with its uniqueness.
-/

open Set Function Topology Metric Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {τ : ∀ x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ} {ψ : X → X}
  {M : X → ℂ →L[ℝ] ℂ} {P U : Set X}

omit [RiemannSurface X] in
/-- An injective reading is surjective. -/
theorem surjective_of_injective_reading (hτ : ∀ x, Injective (τ x)) (x : X) : Surjective (τ x) :=
  let A : ℂ →L[ℝ] ℂ := τ x
  LinearMap.injective_iff_surjective (f := (A : ℂ →ₗ[ℝ] ℂ)).1 (hτ x)

omit [RiemannSurface X] in
/-- Where `ψ` is the identity its derivative reads as the identity. -/
theorem apply_eq_of_fixed (hτ : ∀ x, Injective (τ x))
    (hM : ∀ x ∉ P, ∀ v, M x (τ x v) = τ (ψ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x v))
    (hU : IsOpen U) (hfix : ∀ x ∈ U, ψ x = x) {x : X} (hx : x ∈ U) (hxP : x ∉ P) :
    M x = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := surjective_of_injective_reading hτ x w
  have hev : ψ =ᶠ[𝓝 x] id := eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => hfix y hy
  rw [hM x hxP, hev.mfderiv_eq, mfderiv_id]
  exact congrArg (fun p : TangentBundle 𝓘(ℝ, ℂ) X => τ p.1 p.2)
    (show (⟨ψ x, v⟩ : TangentBundle 𝓘(ℝ, ℂ) X) = ⟨x, v⟩ by rw [hfix x hx])

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- A disc less a set that meets compact sets in finitely many points is connected. -/
theorem isPreconnected_range_sdiff {f : ℂ → X} (hf : IsOpenEmbedding f)
    (hfc : IsCompact (closure (range f))) (hPK : ∀ K, IsCompact K → (P ∩ K).Finite) :
    IsPreconnected (f ⁻¹' P)ᶜ ∧ IsPreconnected (range f \ P) := by
  have hW : IsPreconnected (f ⁻¹' P)ᶜ := by
    refine (Countable.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
      ?_).isPreconnected
    exact (((hPK _ hfc).preimage hf.injective.injOn).subset fun z hz =>
      ⟨hz, subset_closure (mem_range_self z)⟩).countable
  refine ⟨hW, ?_⟩
  rw [show range f \ P = f '' (f ⁻¹' P)ᶜ by
    rw [← preimage_compl, image_preimage_eq_range_inter, sdiff_eq]]
  exact hW.image _ hf.continuous.continuousOn

/-- Off a set that meets compact sets in finitely many points a plane stays connected. -/
theorem isPreconnected_compl_of_finite_inter [SimplyConnectedSpace X] [SecondCountableTopology X]
    [NoncompactSpace X] (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) X => τ v.1 v.2)
    (hτ : ∀ x, Injective (τ x)) (hPK : ∀ K, IsCompact K → (P ∩ K).Finite) :
    IsPreconnected Pᶜ := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨f, e, -, hfo, -, -, hKf, hfc, -⟩ :=
    exists_parametrised_disc hτc hτ ((isCompact_singleton (x := y)).insert x)
  exact ⟨range f \ P, fun q hq => hq.2, ⟨hKf (mem_insert _ _), hx⟩,
    ⟨hKf (Or.inr rfl), hy⟩, (isPreconnected_range_sdiff hfo hfc hPK).2⟩

/-- A component that leaves every compact set reaches the circle of radius `R` in any disc around
its point. -/
theorem exists_mem_sphere_component {f : ℂ → X} (hf : IsOpenEmbedding f) (hU : IsOpen U)
    {z : ℂ} (hz : f z ∈ U) (hC : ¬ IsCompact (closure (connectedComponentIn U (f z))))
    {R : ℝ} (hzR : ‖z‖ < R) : ∃ w ∈ connectedComponentIn (f ⁻¹' U) z, ‖w‖ = R := by
  set D := connectedComponentIn (f ⁻¹' U) z
  have hzD : z ∈ D := mem_connectedComponentIn hz
  by_contra! hne
  have hDR : D ⊆ closedBall 0 R := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    by_contra! h
    obtain ⟨v, hv, hvR⟩ := isPreconnected_connectedComponentIn.intermediate_value hzD hw
      continuous_norm.continuousOn ⟨hzR.le, h.le⟩
    exact hne v hv hvR
  have hK : IsCompact (f '' closure D) :=
    ((isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      (closure_minimal hDR isClosed_closedBall)).image hf.continuous
  refine hC (hK.closure_of_subset ?_)
  -- the image of the component is open and closed in the component of the surface
  have hDo : IsOpen (f '' D) := hf.isOpenMap _ ((hU.preimage hf.continuous).connectedComponentIn)
  have hsub : connectedComponentIn U (f z) ⊆ f '' D := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hDo
      (hK.isClosed.isOpen_compl) ?_ ?_ ⟨f z, mem_connectedComponentIn hz, mem_image_of_mem f hzD⟩
    · exact disjoint_compl_right.mono_left (image_mono subset_closure)
    · intro y hy
      by_cases h : y ∈ f '' closure D
      · obtain ⟨w, hw, rfl⟩ := h
        refine Or.inl (mem_image_of_mem f ?_)
        have hwU : w ∈ f ⁻¹' U := connectedComponentIn_subset U (f z) hy
        have hpre : IsPreconnected (insert w D) :=
          isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
            (insert_subset hw subset_closure)
        exact hpre.subset_connectedComponentIn (mem_insert_of_mem w hzD)
          (insert_subset hwU (connectedComponentIn_subset _ _)) (mem_insert w D)
      · exact Or.inr h
  exact hsub.trans (image_mono subset_closure)

/-- The logarithm in a disc around a compact set: it vanishes at the base point, and at each fixed
point that a path joins to it inside the disc, when both components leave every compact set. -/
theorem exists_log_on_disc [SimplyConnectedSpace X] [SecondCountableTopology X]
    [NoncompactSpace X] (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) X => τ v.1 v.2)
    (hτ : ∀ x, Injective (τ x)) (hψc : Continuous ψ) (hψi : Injective ψ) (hP : IsClosed P)
    (hPK : ∀ K, IsCompact K → (P ∩ K).Finite)
    (hψs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ Pᶜ)
    (hM : ∀ x ∉ P, ∀ v, M x (τ x v) = τ (ψ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x v))
    (hMc : ContinuousOn M Pᶜ) (hMp : ∀ x ∉ P, 0 < (M x).det) (hU : IsOpen U) (hUP : Disjoint U P)
    (hfix : ∀ x ∈ U, ψ x = x) {x₀ : X} (hx₀ : x₀ ∈ U)
    (hC₀ : ¬ IsCompact (closure (connectedComponentIn U x₀))) {K : Set X} (hK : IsCompact K) :
    ∃ (D : Set X) (l : X → ℂ), IsOpen D ∧ insert x₀ K ⊆ D ∧ IsCompact (closure D) ∧
      IsPreconnected (D \ P) ∧ ContinuousOn l (D \ P) ∧
      (∀ x ∈ D \ P, Complex.exp (l x) = Complex.linearPart (M x)) ∧ l x₀ = 0 ∧
      ∀ x ∈ U, ¬ IsCompact (closure (connectedComponentIn U x)) → ∀ p : Path x₀ x,
        range p ⊆ D → ψ '' range p ⊆ D → l x = 0 := by
  obtain ⟨f, e, hf, hfo, he, hef, hKf, hfc, hfp⟩ := exists_parametrised_disc hτc hτ (hK.insert x₀)
  obtain ⟨h, k, hh, hho, hk, hkh, hKh, -, hhp⟩ := exists_parametrised_disc hτc hτ
    (hfc.union (hfc.image hψc))
  have hfh : ∀ z, f z ∈ range h := fun z => hKh (Or.inl (subset_closure (mem_range_self z)))
  have hψh : ∀ z, ψ (f z) ∈ range h :=
    fun z => hKh (Or.inr (mem_image_of_mem ψ (subset_closure (mem_range_self z))))
  have hhk : ∀ q ∈ range h, h (k q) = q := by
    rintro _ ⟨z, rfl⟩
    rw [hkh]
  -- the plane off the singular points
  set W : Set ℂ := (f ⁻¹' P)ᶜ
  have hW : IsOpen W := (hP.preimage hf.continuous).isOpen_compl
  have hWc : IsPreconnected W := (isPreconnected_range_sdiff hfo hfc hPK).1
  -- the two maps of the plane
  set T : ℂ → ℂ := k ∘ f
  set G : ℂ → ℂ := k ∘ ψ ∘ f
  have hψf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (ψ ∘ f) W :=
    hψs.comp hf.contMDiffOn fun z hz => hz
  have hT : ContDiff ℝ 1 T := contMDiff_iff_contDiff.1 (hk.comp_contMDiff hf hfh)
  have hGc : Continuous G := hk.continuousOn.comp_continuous (hψc.comp hf.continuous) hψh
  have hGW : ContDiffOn ℝ 1 G W :=
    contMDiffOn_iff_contDiffOn.1 (hk.comp hψf fun z _ => hψh z)
  have hGd : ∀ z ∈ W, DifferentiableAt ℝ G z := fun z hz =>
    (hGW.contDiffAt (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have eT : h ∘ T = f := funext fun z => hhk _ (hfh z)
  have eG : h ∘ G = ψ ∘ f := funext fun z => hhk _ (hψh z)
  have hTi : Injective T := fun a b e' =>
    hfo.injective (by rw [← congrFun eT a, ← congrFun eT b, comp_apply, e', comp_apply])
  have hGi : Injective G := fun a b e' => hfo.injective (hψi (show (ψ ∘ f) a = (ψ ∘ f) b by
    rw [← congrFun eG a, ← congrFun eG b, comp_apply, e', comp_apply]))
  have hA : ∀ z, frameReading τ f z = (frameReading τ h (T z)).comp (fderiv ℝ T z) := fun z => by
    conv_lhs => rw [← eT]
    exact frameReading_comp (hh.mdifferentiableAt one_ne_zero) (hT.differentiable one_ne_zero z)
  have hMA : ∀ z ∈ W, (M (f z)).comp (frameReading τ f z) =
      (frameReading τ h (G z)).comp (fderiv ℝ G z) := fun z hz => by
    rw [← frameReading_comp (hh.mdifferentiableAt one_ne_zero) (hGd z hz), eG]
    refine ContinuousLinearMap.ext fun v => ?_
    show M (f z) (τ (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v)) = _
    rw [hM _ hz]
    show _ = τ (ψ (f z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ f) z v)
    rw [mfderiv_comp z
      ((hψs.contMDiffAt (hP.isOpen_compl.mem_nhds hz)).mdifferentiableAt one_ne_zero)
      (hf.mdifferentiableAt one_ne_zero)]
    rfl
  have hdet : ∀ (A B : ℂ →L[ℝ] ℂ), (A.comp B).det = A.det * B.det := fun A B =>
    LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) B
  have hTp : ∀ z, 0 < (fderiv ℝ T z).det := fun z => by
    have := hfp z
    rw [hA, hdet] at this
    exact (mul_pos_iff_of_pos_left (hhp _)).1 this
  have hGp : ∀ z ∈ W, 0 < (fderiv ℝ G z).det := fun z hz => by
    have h1 := congrArg ContinuousLinearMap.det (hMA z hz)
    rw [hdet, hdet] at h1
    exact (mul_pos_iff_of_pos_left (hhp _)).1 (h1 ▸ mul_pos (hMp _ hz) (hfp z))
  -- the base point
  have hz₀ : f (e x₀) = x₀ := by
    obtain ⟨z, hz⟩ := hKf (mem_insert x₀ K)
    rw [← hz, hef]
  have hxP : ∀ {z}, f z ∈ U → z ∈ W := fun {z} hz => disjoint_left.1 hUP hz
  have hz₀W : e x₀ ∈ W := hxP (by rwa [hz₀])
  -- logarithms of all linear parts
  have hlog : ∀ {N : ℂ → ℂ →L[ℝ] ℂ}, Continuous N → (∀ z, 0 < (N z).det) →
      ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z, Complex.exp (g z) = Complex.linearPart (N z) :=
    fun hN hNp => CircleLog.exists_continuous_log _ (Complex.continuous_linearPart.comp hN)
      fun z => Complex.linearPart_ne_zero_of_det_pos (hNp z)
  obtain ⟨b, hb, hbe⟩ := hlog (continuous_frameReading hτc hh) hhp
  obtain ⟨lT, hlT, hlTe⟩ := hlog (hT.continuous_fderiv one_ne_zero) hTp
  obtain ⟨-, lG, hlG, hlGe, -⟩ := PlaneSecant.exists_log hGc hGi hW hGW hGp ⟨_, hz₀W⟩
  -- the principal logarithm of a composite
  set c : (ℂ →L[ℝ] ℂ) → (ℂ →L[ℝ] ℂ) → ℂ := fun A B => Complex.log
    (Complex.linearPart (A.comp B) / (Complex.linearPart A * Complex.linearPart B))
  have hce : ∀ {A B : ℂ →L[ℝ] ℂ}, 0 < A.det → 0 < B.det →
      Complex.linearPart (A.comp B) =
        Complex.linearPart A * Complex.linearPart B * Complex.exp (c A B) := fun {A B} hA hB => by
    have h := Complex.re_pos_linearPart_comp hA hB
    have h0 := mul_ne_zero (Complex.linearPart_ne_zero_of_det_pos hA)
      (Complex.linearPart_ne_zero_of_det_pos hB)
    rw [Complex.exp_log (fun e => by simp [e] at h), mul_div_cancel₀ _ h0]
  have hcc : ∀ {A B : ℂ → ℂ →L[ℝ] ℂ} {s : Set ℂ}, ContinuousOn A s → ContinuousOn B s →
      (∀ z ∈ s, 0 < (A z).det) → (∀ z ∈ s, 0 < (B z).det) →
      ContinuousOn (fun z => c (A z) (B z)) s := fun {A B s} hA hB hAp hBp => by
    refine ContinuousOn.clog ?_ fun z hz =>
      Or.inl (Complex.re_pos_linearPart_comp (hAp z hz) (hBp z hz))
    exact (Complex.continuous_linearPart.comp_continuousOn (hA.clm_comp hB)).div
      ((Complex.continuous_linearPart.comp_continuousOn hA).mul
        (Complex.continuous_linearPart.comp_continuousOn hB))
      fun z hz => mul_ne_zero (Complex.linearPart_ne_zero_of_det_pos (hAp z hz))
        (Complex.linearPart_ne_zero_of_det_pos (hBp z hz))
  set μ : ℂ → ℂ := fun z =>
    b (G z) + lG z + c (frameReading τ h (G z)) (fderiv ℝ G z) - c (M (f z)) (frameReading τ f z) -
      (b (T z) + lT z + c (frameReading τ h (T z)) (fderiv ℝ T z))
  have hμ : ContinuousOn μ W := by
    have h1 := continuous_frameReading hτc hh
    have h2 := continuous_frameReading hτc hf
    exact ((((hb.comp hGc).continuousOn.add hlG).add (hcc (h1.comp hGc).continuousOn
      (hGW.continuousOn_fderiv_of_isOpen hW le_rfl) (fun z _ => hhp _) hGp)).sub
      (hcc (hMc.comp hf.continuous.continuousOn fun z hz => hz) h2.continuousOn
        (fun z hz => hMp _ hz) fun z _ => hfp z)).sub
      (((hb.comp hT.continuous).add hlT).continuousOn.add
        (hcc (h1.comp hT.continuous).continuousOn
          (hT.continuous_fderiv one_ne_zero).continuousOn (fun z _ => hhp _) fun z _ => hTp z))
  have hμe : ∀ z ∈ W, Complex.exp (μ z) = Complex.linearPart (M (f z)) := fun z hz => by
    have e1 := congrArg Complex.linearPart (hMA z hz)
    have e2 := congrArg Complex.linearPart (hA z)
    rw [hce (hMp _ hz) (hfp z), hce (hhp _) (hGp z hz)] at e1
    rw [hce (hhp _) (hTp z)] at e2
    simp only [μ, Complex.exp_sub, Complex.exp_add, hbe, hlGe z hz, hlTe]
    rw [← e2, ← e1]
    have := Complex.linearPart_ne_zero_of_det_pos (hfp z)
    field_simp
  -- at a fixed point only the two logarithms are left
  set V := f ⁻¹' U
  have hV : IsOpen V := hU.preimage hf.continuous
  have hGT : EqOn G T V := fun z hz => congrArg k (hfix _ hz)
  have hfixμ : ∀ z ∈ V, μ z = lG z - lT z := fun z hz => by
    have hd : fderiv ℝ G z = fderiv ℝ T z :=
      (hGT.eventuallyEq_of_mem (hV.mem_nhds hz)).fderiv_eq
    have hc1 : c (M (f z)) (frameReading τ f z) = 0 := by
      simp [c, apply_eq_of_fixed hτ hM hU hfix hz (disjoint_left.1 hUP hz),
        div_self (Complex.linearPart_ne_zero_of_det_pos (hfp z))]
    simp only [μ, hc1, hd, hGT hz]
    ring
  have hone : Complex.exp (μ (e x₀)) = 1 := by
    rw [hμe _ hz₀W, apply_eq_of_fixed hτ hM hU hfix (x := f (e x₀)) (by rwa [hz₀])
      (by rw [hz₀]; exact disjoint_left.1 hUP hx₀)]
    exact Complex.linearPart_id
  have heW : MapsTo e (range f \ P) W := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    rwa [hef]
  refine ⟨range f, fun q => μ (e q) - μ (e x₀), hfo.isOpen_range, hKf, hfc, ?_,
    (hμ.comp (he.continuousOn.mono sdiff_subset) heW).sub continuousOn_const, fun q hq => ?_,
    sub_self _, fun x hx hCx p hp hψp => ?_⟩
  · exact (isPreconnected_range_sdiff hfo hfc hPK).2
  · obtain ⟨z, rfl⟩ := hq.1
    rw [Complex.exp_sub, hone, div_one, hef, hμe z hq.2]
  -- the path in the disc
  set γ : I → ℂ := fun t => e (p t)
  have hfγ : ∀ t, f (γ t) = p t := fun t => by
    obtain ⟨z, hz⟩ := hp (mem_range_self t)
    show f (e (p t)) = p t
    rw [← hz, hef]
  have hγ : Continuous γ :=
    hfo.isInducing.continuous_iff.2 (p.continuous.congr fun t => (hfγ t).symm)
  choose γ' hγ' using fun t => hψp (mem_image_of_mem ψ (mem_range_self t))
  have hγ'c : Continuous γ' := hfo.isInducing.continuous_iff.2
    ((hψc.comp p.continuous).congr fun t => (hγ' t).symm)
  obtain ⟨r, hr⟩ := ((isCompact_range hγ).union (isCompact_range hγ'c)).isBounded.exists_norm_le
  set R := r + 1
  have hγR : ∀ t, ‖γ t‖ < R :=
    fun t => (hr _ (Or.inl (mem_range_self t))).trans_lt (lt_add_one r)
  have hTG : ∀ t, ∃ w, ‖w‖ < R ∧ T w = G (γ t) := fun t =>
    ⟨γ' t, (hr _ (Or.inr (mem_range_self t))).trans_lt (lt_add_one r), by
      show k (f (γ' t)) = k (ψ (f (γ t)))
      rw [hγ', hfγ]⟩
  have hx' : f (γ 0) = x₀ := (hfγ 0).trans p.source
  have hy' : f (γ 1) = x := (hfγ 1).trans p.target
  have hxV : γ 0 ∈ V := show f (γ 0) ∈ U by rwa [hx']
  have hyV : γ 1 ∈ V := show f (γ 1) ∈ U by rwa [hy']
  obtain ⟨Q, hQ, hQR⟩ := exists_mem_sphere_component hfo hU hxV (by rwa [hx']) (hγR 0)
  obtain ⟨Z, hZ, hZR⟩ := exists_mem_sphere_component hfo hU hyV (by rwa [hy']) (hγR 1)
  have key := PlaneSecant.log_linearPart_sub_eq hGc hGi hW hWc hGW hGp hT hTi hTp hlG hlGe hlT
    hlTe hV (fun z hz => hxP hz) hGT
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn hxV) hQ hQR isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn hyV) hZ hZR hγ rfl rfl hγR hTG
  rw [← hfixμ _ hxV, ← hfixμ _ hyV] at key
  show μ (e x) - μ (e x₀) = 0
  rw [← hy', ← hx', hef, hef, key, sub_self]

/-- **The logarithm on a plane.**  Off `P` the linear part has one continuous logarithm that
vanishes at the base point; it vanishes at every fixed point whose component leaves every compact
set, and there is no other. -/
theorem exists_log_on_plane [SimplyConnectedSpace X] [SecondCountableTopology X]
    [NoncompactSpace X] (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) X => τ v.1 v.2)
    (hτ : ∀ x, Injective (τ x)) (hψc : Continuous ψ) (hψi : Injective ψ) (hP : IsClosed P)
    (hPK : ∀ K, IsCompact K → (P ∩ K).Finite)
    (hψs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ Pᶜ)
    (hM : ∀ x ∉ P, ∀ v, M x (τ x v) = τ (ψ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x v))
    (hMc : ContinuousOn M Pᶜ) (hMp : ∀ x ∉ P, 0 < (M x).det) (hU : IsOpen U) (hUP : Disjoint U P)
    (hfix : ∀ x ∈ U, ψ x = x) {x₀ : X} (hx₀ : x₀ ∈ U)
    (hC₀ : ¬ IsCompact (closure (connectedComponentIn U x₀))) :
    ∃ l : X → ℂ, ContinuousOn l Pᶜ ∧ (∀ x ∉ P, Complex.exp (l x) = Complex.linearPart (M x)) ∧
      (∀ x ∈ U, ¬ IsCompact (closure (connectedComponentIn U x)) → l x = 0) ∧
      ∀ l' : X → ℂ, ContinuousOn l' Pᶜ →
        (∀ x ∉ P, Complex.exp (l' x) = Complex.linearPart (M x)) → l' x₀ = 0 → EqOn l' l Pᶜ := by
  choose D L hDo hKD hDc hDP hLc hLe hL₀ hLU using fun K : {K : Set X // IsCompact K} =>
    exists_log_on_disc hτc hτ hψc hψi hP hPK hψs hM hMc hMp hU hUP hfix hx₀ hC₀ K.2
  -- logarithms on a disc that agree at the base point agree
  have huniq : ∀ K (g g' : X → ℂ), ContinuousOn g (D K \ P) → ContinuousOn g' (D K \ P) →
      (∀ x ∈ D K \ P, Complex.exp (g x) = Complex.exp (g' x)) → g x₀ = g' x₀ →
      EqOn g g' (D K \ P) := fun K g g' hg hg' he h₀ x hx => by
    have : PreconnectedSpace ↥(D K \ P) := isPreconnected_iff_preconnectedSpace.1 (hDP K)
    exact PlaneSecant.eq_of_exp_eq (f := fun y : ↥(D K \ P) => g y) (g := fun y => g' y)
      (continuousOn_iff_continuous_domRestrict.1 hg) (continuousOn_iff_continuous_domRestrict.1 hg')
      (fun y => he y y.2) ⟨x₀, hKD K (mem_insert _ _), disjoint_left.1 hUP hx₀⟩ h₀ ⟨x, hx⟩
  let one : X → {K : Set X // IsCompact K} := fun x => ⟨{x}, isCompact_singleton⟩
  set l : X → ℂ := fun x => L (one x) x
  have hl : ∀ K, EqOn l (L K) (D K \ P) := fun K x hx => by
    let J : {K : Set X // IsCompact K} :=
      ⟨closure (D K) ∪ closure (D (one x)), (hDc K).union (hDc _)⟩
    have hJ : ∀ K', D K' ⊆ closure (D K) ∪ closure (D (one x)) → D K' \ P ⊆ D J \ P :=
      fun K' h => sdiff_subset_sdiff_left (h.trans ((subset_insert _ _).trans (hKD J)))
    have h1 : ∀ K', D K' ⊆ closure (D K) ∪ closure (D (one x)) →
        EqOn (L K') (L J) (D K' \ P) := fun K' h =>
      huniq K' _ _ (hLc K') ((hLc J).mono (hJ K' h))
        (fun y hy => by rw [hLe K' y hy, hLe J y (hJ K' h hy)]) (by rw [hL₀, hL₀])
    show L (one x) x = L K x
    rw [h1 K (subset_closure.trans subset_union_left) hx,
      h1 (one x) (subset_closure.trans subset_union_right)
        ⟨hKD (one x) (Or.inr rfl), hx.2⟩]
  refine ⟨l, fun x hx => ?_, fun x hx => hLe _ _ ⟨hKD (one x) (Or.inr rfl), hx⟩,
    fun x hx hC => ?_, fun l' hl' hle' h₀ x hx => ?_⟩
  · have hn : D (one x) \ P ∈ 𝓝 x :=
      ((hDo _).sdiff hP).mem_nhds ⟨hKD (one x) (Or.inr rfl), hx⟩
    exact (((hLc (one x)).congr (hl _)).continuousAt hn).continuousWithinAt
  · obtain ⟨p⟩ := PathConnectedSpace.joined x₀ x
    let J : {K : Set X // IsCompact K} :=
      ⟨range p ∪ ψ '' range p, (isCompact_range p.continuous).union
        ((isCompact_range p.continuous).image hψc)⟩
    have hJ := (subset_insert x₀ _).trans (hKD J)
    rw [hl J ⟨hJ (Or.inl ⟨1, p.target⟩), disjoint_left.1 hUP hx⟩]
    exact hLU J x hx hC p (subset_union_left.trans hJ) (subset_union_right.trans hJ)
  · have hsub : D (one x) \ P ⊆ Pᶜ := fun y hy => hy.2
    exact huniq (one x) l' (L (one x)) (hl'.mono hsub) (hLc _)
      (fun y hy => by rw [hle' y hy.2, hLe _ y hy]) (by rw [h₀, hL₀])
      ⟨hKD (one x) (Or.inr rfl), hx⟩

end Surface
