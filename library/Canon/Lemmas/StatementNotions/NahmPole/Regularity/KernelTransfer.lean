/-
Kernel elements near a window with expansions.
-/
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Lemmas.Gauge.NahmPole.LocalModel.BlockSystem
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.InteriorSolution
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ChartTransfer
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.KernelInGauge
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Transform

/-!
# Kernel elements near a window with expansions

Let the fields form a window with expansions in a chart and a gauge smooth up to `y = 0`.  A kernel
element read in this chart and gauge solves the linearised equations of the window, so it has
expansions there.  In each chart of an atlas it is the pullback of that by the change of
coordinates, so almost everywhere a polyhomogeneous function.

## Main results

* `KapustinWitten.StatementNotions.exists_kernel_contDiffOn`: kernel elements are smooth for `y > 0`.
* `KapustinWitten.StatementNotions.isPolyhomogeneousOn_kernel`: they are polyhomogeneous.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- Expansions on an open set are expansions on its open subsets. -/
theorem HasFullExpansion.mono_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W W' : Set Coord} {f : Coord → E} (hf : HasFullExpansion W f) (h : W' ⊆ W) :
    HasFullExpansion W' f := fun L N => by
  obtain ⟨T, hT, hR⟩ := hf L N
  refine ⟨T, Submodule.span_mono ?_ hT, fun U Y hU hY hUW => hR U Y hU hY (hUW.trans h)⟩
  rintro _ ⟨γ, p, c, hc, rfl⟩
  exact ⟨γ, p, c, hc.mono fun x hx => h hx, rfl⟩

/-- The coefficients of the divergence depend only on the Gram matrices near the point. -/
theorem divCoeff_eq_of_eventuallyEq {g g' : Coord → Matrix (Fin 4) (Fin 4) ℝ} {s s' : Set Coord}
    {z : Coord} (hs : s ∈ 𝓝 z) (hs' : s' ∈ 𝓝 z) (he : g =ᶠ[𝓝 z] g') :
    divCoeff g s z = divCoeff g' s' z := by
  funext ν
  simp only [divCoeff, he.eq_of_nhds]
  refine congrArg _ (Finset.sum_congr rfl fun μ _ => ?_)
  rw [fderivWithin_of_mem_nhds hs, fderivWithin_of_mem_nhds hs',
    EventuallyEq.fderiv_eq (f₁ := fun w => Real.sqrt (g w).det * (g w)⁻¹ μ ν)
      (f := fun w => Real.sqrt (g' w).det * (g' w)⁻¹ μ ν) (he.mono fun w hw => by simp only [hw])]

namespace StatementNotions

section Window

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
  {ε : ℝ} {Ω Ω' : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}

/-- A window restricts to its open subsets. -/
theorem IsPoleWindow.mono_set (hw : IsPoleWindow G t ε Ω e A Φ) (hΩ' : IsOpen Ω') (h : Ω' ⊆ Ω) :
    IsPoleWindow G t ε Ω' e A Φ where
  exponent := hw.exponent
  isOpen := hΩ'
  coframe a μ := (hw.coframe a μ).mono h
  det_pos z hz := hw.det_pos z (h hz)
  product z hz := hw.product z (h hz)
  tangential z hz z' hz' := hw.tangential z (h hz) z' (h hz')
  connection μ := (hw.connection μ).mono (inter_subset_inter_left _ h)
  higgs μ := (hw.higgs μ).mono (inter_subset_inter_left _ h)
  mem z hz := hw.mem z ⟨h hz.1, hz.2⟩
  equations z hz := by
    rw [divCoeff_eq_of_eventuallyEq (hΩ'.mem_nhds hz.1) (hw.isOpen.mem_nhds (h hz.1))
      EventuallyEq.rfl]
    exact hw.equations z ⟨h hz.1, hz.2⟩
  bound K hK hKΩ := hw.bound K hK (hKΩ.trans h)

/-- The jet of a conjugated one-form is the moved jet. -/
theorem jet_conjugate {O : Set Coord} {h k : Coord → 𝔸} (hO : IsOpen O)
    (hk : ContDiffOn ℝ ∞ k O) (hh : ContDiffOn ℝ ∞ h O)
    (hinv : ∀ z ∈ O, h z * k z = 1 ∧ k z * h z = 1) {η : Coord → Fin 4 → 𝔸} {z : Coord}
    (hz : z ∈ O) (hη : ∀ ν, DifferentiableAt ℝ (fun w => η w ν) z) :
    jet (fun w μ => k w * η w μ * h w) z = conjJet (LinearMap.mulLeftRight ℝ (k z, h z))
      (fun μ => k z * fderiv ℝ h z (Pi.single μ 1)) (jet η z) := by
  refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
  · simp [jet, conjJet]
  · simp [jet, conjJet, fderiv_conjugate hO hk hh hinv hz (hη ν)]

end Window

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {t : Fin 3 → 𝔸} {ε : ℝ} {Ω : Set Coord} {A Φ : Coord → Fin 4 → 𝔸}
  {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  {inc : V₀ →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V₀} {cl : Fin 3 → V₀ →ₗ[ℝ] V₀}
  {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}

/-- **The linearised equations in a gauge.**  Blocks that solve the system of a chart in a gauge
solve the linearised equations in the window of the fields in this gauge. -/
theorem systemOp_windowZero_of_gauge (hm : IsPoleModel G t inc proj cl)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} (h : IsGaugedCoframe g φ G e u v)
    (hw : IsPoleWindow G t ε Ω e A Φ) (hΩ : Ω ∩ upperPart ⊆ domain φ)
    (hA : ∀ z μ, A z μ =
      v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
    (hΦ : ∀ z μ, Φ z μ = v z * F.higgsIn φ i z μ * u z)
    {U : Coord → Blocks V₀} (hU : ContDiffOn ℝ ∞ U (Ω ∩ upperPart))
    (hsol : ∀ z ∈ Ω ∩ upperPart,
      systemOp (frameSymbol e) (frameZero g F φ i e u v inc proj) U z = 0)
    {z : Coord} (hz : z ∈ Ω ∩ upperPart) :
    systemOp (frameSymbol e) (windowZero Ω e inc proj t cl A Φ) U z = 0 := by
  have hinc := hm.range_inc
  have hO : IsOpen (Ω ∩ upperPart) := hw.isOpen.inter isOpen_upperPart
  have hn := hO.mem_nhds hz
  obtain ⟨hM, -, -, -⟩ := h.contDiffOn_frame inc proj
  have hdM : DifferentiableAt ℝ (frameField e u v inc) z :=
    ((hM.mono hΩ).contDiffAt hn).differentiableAt (by simp)
  have hdU : DifferentiableAt ℝ U z := (hU.contDiffAt hn).differentiableAt (by simp)
  set p : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun w => frameField e u v inc w (U w) with hp
  have hd : DifferentiableAt ℝ p z := hdM.clm_apply hdU
  have hinv : ∀ w ∈ Ω ∩ upperPart, u w * v w = 1 ∧ v w * u w = 1 := fun w hw =>
    (h.gauge w (hΩ hw)).2.2
  refine hw.systemOp_windowZero hm hz hdU (η := fun w μ => v w * (p w).1 μ * u w)
    (ζ := fun w μ => v w * (p w).2 μ * u w) (eventually_of_mem hn fun w hw' => ?_) ?_
  · obtain ⟨h1, h2⟩ := hinv w hw'
    have key : ∀ X : 𝔸, v w * (u w * X * v w) * u w = X := fun X => by
      rw [mul_assoc (u w), ← mul_assoc (v w), h2, one_mul, mul_assoc, h2, mul_one]
    refine Prod.ext (funext fun μ => ?_) (funext fun μ => ?_) <;>
      simp [p, frameField, fieldMap, formChange, pullOne, Finset.mul_sum, Finset.sum_mul, key]
  -- the linearised equations of the fields
  have h0 := h.linearizationAt_frameField F (i := i) hinc hm.proj_inc (hinc ▸ hm.commutator)
    (hΩ hz) hz.2 (U z) fun μ => fderiv ℝ U z (Pi.single μ 1)
  have hder : ∀ μ, fderiv ℝ p z (Pi.single μ 1) =
      frameField e u v inc z (fderiv ℝ U z (Pi.single μ 1)) +
        fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) (U z) := fun μ => by
    rw [hp, fderiv_clm_apply hdM hdU]
    simp
  have hs := hsol z hz
  simp only [systemOp] at hs
  simp only [← hder, hs, map_zero] at h0
  have hjet : ∀ Q : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] (Fin 4 → 𝔸),
      jet (fun w => Q (p w)) z = (Q (p z), fun μ => Q (fderiv ℝ p z (Pi.single μ 1))) := by
    intro Q
    refine Prod.ext rfl (funext₂ fun μ ν => ?_)
    exact congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1))
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp Q).hasFDerivAt.comp z
        hd.hasFDerivAt).fderiv)
  have hz0 : jetLinearization (gram g φ z) (divCoeff (gram g φ) (domain φ) z)
      (F.connectionIn φ i z) (F.higgsIn φ i z)
      (jet (fun w => (p w).1) z, jet (fun w => (p w).2) z) = 0 := by
    rw [show jet (fun w => (p w).1) z = _ from hjet (ContinuousLinearMap.fst ℝ _ _),
      show jet (fun w => (p w).2) z = _ from hjet (ContinuousLinearMap.snd ℝ _ _)]
    exact h0
  obtain ⟨hu, hv⟩ := h.contDiffOn_gauge
  rw [h.transpose_mul_self z (hΩ hz), divCoeff_eq_of_eventuallyEq (hw.isOpen.mem_nhds hz.1)
      (mem_of_superset hn hΩ) (eventually_of_mem hn fun w hw => h.transpose_mul_self w (hΩ hw)),
    jet_conjugate hO (hv.mono hΩ) (hu.mono hΩ) hinv hz fun ν => differentiableAt_pi.1 hd.fst ν,
    jet_conjugate hO (hv.mono hΩ) (hu.mono hΩ) hinv hz fun ν => differentiableAt_pi.1 hd.snd ν,
    show A z = fun μ => LinearMap.mulLeftRight ℝ (v z, u z) (F.connectionIn φ i z μ) +
        v z * fderiv ℝ u z (Pi.single μ 1) from
      funext fun μ => by rw [hA z μ, LinearMap.mulLeftRight_apply],
    show Φ z = fun μ => LinearMap.mulLeftRight ℝ (v z, u z) (F.higgsIn φ i z μ) from
      funext fun μ => by rw [hΦ z μ, LinearMap.mulLeftRight_apply]]
  refine (linearization_conjugate (mulLeftRight_automorphism (hinv z hz).2 (hinv z hz).1).1 _ _ _ _
    _ (jet (fun w => (p w).1) z, jet (fun w => (p w).2) z)).trans ?_
  rw [hz0]
  exact Prod.ext (funext₂ fun _ _ => map_zero _) (Prod.ext (map_zero _) (map_zero _))

/-- **Solutions of the system of a chart near a window with expansions.**  Let a second chart have
a gauge, smooth up to the boundary, in which the fields form a window with expansions, and let its
core lie over the window.  Where the cores meet, solutions in `y^λ L²`, `-1/2 < λ < 3/2`, of the
system of the first chart are polyhomogeneous. -/
theorem isPolyhomogeneousOn_frameField {𝒱 : Atlas P o} {c d : Fin 𝒱.size}
    (hm : IsPoleModel G t inc proj cl) {e' : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (h : IsGaugedCoframe g (𝒱.chart c) G e' 1 1) (h' : IsGaugedCoframe g (𝒱.chart d) G e u v)
    (hw : IsPoleWindow G t ε Ω e A Φ)
    (hΩ : domain (𝒱.chart d) ∩ param (𝒱.chart d) ⁻¹' 𝒱.core d ⊆ Ω)
    (hA : ∀ z μ, A z μ = v z * F.connectionIn (𝒱.chart d) (𝒱.triv d) z μ * u z +
      v z * fderiv ℝ u z (Pi.single μ 1))
    (hΦ : ∀ z μ, Φ z μ = v z * F.higgsIn (𝒱.chart d) (𝒱.triv d) z μ * u z)
    (hAe : HasFullExpansion Ω A) (hΦe : HasFullExpansion Ω Φ) {U : Coord → Blocks V₀}
    (hU : ContDiffOn ℝ ∞ U (𝒱.overlap c d))
    (hsol : ∀ z ∈ 𝒱.overlap c d, systemOp (frameSymbol e')
      (frameZero g F (𝒱.chart c) (𝒱.triv c) e' 1 1 inc proj) U z = 0)
    {lam : ℝ} (hlam : lam ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hint : ∀ K, IsCompact K → K ⊆ domain (𝒱.chart c) ∩ param (𝒱.chart c) ⁻¹' 𝒱.core c →
      IntegrableOn (fun z => z 3 ^ (-(2 * lam)) * ‖U z‖ ^ 2) (K ∩ upperPart)) :
    IsPolyhomogeneousOn (𝒱.coreWindow c d ∩ closedUpperPart)
      fun z => frameField e' 1 1 inc z (U z) := by
  have hinc := hm.range_inc
  have hproj := hm.proj_inc
  set T := 𝒱.change c d
  set T' := 𝒱.change d c
  set Ω' := Ω ∩ 𝒱.coreWindow d c
  have hΩ' : IsOpen Ω' := hw.isOpen.inter (isOpen_openExtension _)
  have hΩo : Ω' ∩ upperPart ⊆ 𝒱.overlap d c := fun w hw =>
    𝒱.coreWindow_inter_upperPart d c ▸ ⟨hw.1.2, hw.2⟩
  have h₂₁ := isSystemChange_frameChange h' h hinc hproj F (hinc ▸ hm.commutator)
  set Uφ : Coord → Blocks V₀ := fun w => frameChange 𝒱 d c e u v e' 1 1 inc proj w (U (T' w))
  have hUφ : ContDiffOn ℝ ∞ Uφ (Ω' ∩ upperPart) := fun w hw =>
    have hwo := hΩo hw
    ((contDiffAt_of_contDiffOn_closedUpperPart (isOpen_openExtension _) h₂₁.contDiffOn
      ⟨hw.1.2, hw.2⟩).clm_apply
      ((hU.contDiffAt ((𝒱.isOpen_overlap c d).mem_nhds (𝒱.change_mem_overlap hwo))).comp w
        ((𝒱.contDiffOn_change d c).contDiffAt
          ((𝒱.isOpen_overlap d c).mem_nhds hwo)))).contDiffWithinAt
  have hfull := (hw.mono_set hΩ' inter_subset_left).hasFullExpansion_kernel hm
    (hAe.mono_set inter_subset_left) (hΦe.mono_set inter_subset_left) hlam hUφ
    (fun w hw' => systemOp_windowZero_of_gauge hm h' (hw.mono_set hΩ' inter_subset_left)
      (fun z hz => (hΩo hz).1.1.1) hA hΦ hUφ (fun z hz => h₂₁.systemOp_eq_zero
        (by rwa [𝒱.coreWindow_inter_upperPart])
        (fun y hy => hsol y (𝒱.coreWindow_inter_upperPart c d ▸ hy)) ⟨hz.1.2, hz.2⟩) hw')
    fun K hK hKΩ => integrableOn_weight_change h₂₁.contDiffOn hU hint hK
      (hKΩ.trans inter_subset_right)
  -- back to the first chart
  have hT := 𝒱.isBoundaryMap_change c d
  have hTb : IsBoundaryMap (𝒱.coreWindow c d) Ω' T :=
    { hT with
      isOpen_target := hΩ'
      mapsTo := fun z hz => by
        have hz' := hT.mapsTo hz
        obtain ⟨h1, h2, -⟩ := (𝒱.coreWindow_inter_closedUpperPart d c).subset hz'
        exact ⟨⟨hΩ ⟨h1, h2⟩, hz'.1⟩, hz'.2⟩ }
  have hsub : 𝒱.coreWindow c d ∩ closedUpperPart ⊆
      domain (𝒱.chart c) ∩ param (𝒱.chart c) ⁻¹' (𝒱.chart d).source := fun z hz =>
    𝒱.mem_domain_of_mem_coreWindow hz
  refine isPolyhomogeneousOn_congr_upperPart (isOpen_openExtension _)
    (isPolyhomogeneousOn_affineChange hTb (((𝒱.contDiffOn_fieldChange c d).mono hsub).clm_comp
      ((h'.contDiffOn_frame inc proj).1.comp hT.contDiffOn fun z hz =>
        coords_mem_domain (hsub hz).2)) (contDiffOn_const (c := 0))
      (isPolyhomogeneousOn_of_hasExpansionTo hΩ' hUφ hfull)) fun z hz => ?_
  have hzd := hsub ⟨hz.1, upperPart_subset hz.2⟩
  have hTd : T z ∈ domain (𝒱.chart d) ∩ param (𝒱.chart d) ⁻¹' (𝒱.chart c).source :=
    ⟨coords_mem_domain hzd.2, by
      rw [mem_preimage, show param (𝒱.chart d) (T z) = param (𝒱.chart c) z from param_coords hzd.2]
      exact param_mem_source hzd.1⟩
  have hback : T' (T z) = z := by
    simp only [T, T', Atlas.change, param_coords hzd.2, coords_param hzd.1]
  have he : frameField e u v inc (T z) (Uφ (T z)) =
      𝒱.fieldChange d c (T z) (frameField e' 1 1 inc z (U z)) := by
    simp only [Uφ, frameChange, ContinuousLinearMap.comp_apply,
      show 𝒱.change d c (T z) = z from hback, hback]
    exact h'.frameField_frameReading hinc hproj hTd.1
      (𝒱.fieldChange_mem hTd (h.frameField_mem hinc hzd.1 _))
  exact (add_zero _).trans
    ((congrArg (𝒱.fieldChange c d z) he).trans (𝒱.fieldChange_fieldChange hzd _))

/-- An atlas with one more chart and a core in it. -/
def addChart (𝒰 : Atlas P o) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}
    (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i) {S : Set W} (hS : IsOpen S)
    (hSc : IsCompact (closure S)) (hSφ : closure S ⊆ φ.source) : Atlas P o where
  size := 𝒰.size + 1
  chart := Fin.snoc 𝒰.chart φ
  triv := Fin.snoc 𝒰.triv i
  core := Fin.snoc 𝒰.core S
  isOrientedChart := Fin.lastCases (by simpa using hφ) fun c => by
    simpa using 𝒰.isOrientedChart c
  source_subset := Fin.lastCases (by simpa using hi) fun c => by
    simpa using 𝒰.source_subset c
  isOpen_core := Fin.lastCases (by simpa using hS) fun c => by simpa using 𝒰.isOpen_core c
  isCompact_closure_core := Fin.lastCases (by simpa using hSc) fun c => by
    simpa using 𝒰.isCompact_closure_core c
  closure_core_subset := Fin.lastCases (by simpa using hSφ) fun c => by
    simpa using 𝒰.closure_core_subset c
  exists_mem_core x := by
    obtain ⟨c, hc⟩ := 𝒰.exists_mem_core x
    exact ⟨c.castSucc, by simpa using hc⟩

variable {𝒰 : Atlas P o} {lam : ℝ}
  {ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}

/-- In each chart a kernel element is almost everywhere a function smooth for `y > 0`. -/
theorem exists_kernel_contDiffOn (hm : IsPoleModel G t inc proj cl)
    (hψ : IsKernelElement g F 𝒰 lam ψ) (c : Fin 𝒰.size) :
    ∃ f, ψ c =ᵐ[volume.restrict (𝒰.region c)] f ∧ ContDiffOn ℝ ∞ f (𝒰.region c) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨e, h⟩ := exists_isGaugedCoframe (G := G) g (𝒰.isOrientedChart c)
  obtain ⟨U, hU, -, hUψ⟩ :=
    hψ.exists_systemOp_eq_zero h hm.range_inc hm.proj_inc (hm.range_inc ▸ hm.commutator)
  exact ⟨fun z => frameField e 1 1 inc z (U z), hUψ.mono fun z hz => hz.symm,
    ((h.contDiffOn_frame inc proj).1.mono fun z hz => hz.1.1).clm_apply hU⟩

/-- **Kernel elements near a window with expansions.**  Let `S` be an open set in a chart with a
gauge, smooth up to the boundary, in which the fields form a window with expansions.  A kernel
element whose component in a chart of an atlas is in `y^ν L²`, `-1/2 < ν < 3/2`, is polyhomogeneous
over `S` in that chart. -/
theorem isPolyhomogeneousOn_kernel (hm : IsPoleModel G t inc proj cl)
    (hψ : IsKernelElement g F 𝒰 lam ψ) {c : Fin 𝒰.size} {nu : ℝ}
    (hnu : nu ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hL : MemLp (fun z => z 3 ^ (-nu) • ψ c z) 2 (volume.restrict (𝒰.region c)))
    {f : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hf : ContDiffOn ℝ ∞ f (𝒰.region c))
    (hfψ : ψ c =ᵐ[volume.restrict (𝒰.region c)] f)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} (hφ : IsOrientedChart o φ)
    (hi : φ.source ⊆ P.baseSet i) (h' : IsGaugedCoframe g φ G e u v)
    (hw : IsPoleWindow G t ε Ω e A Φ)
    (hA : ∀ z μ, A z μ =
      v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
    (hΦ : ∀ z μ, Φ z μ = v z * F.higgsIn φ i z μ * u z)
    (hAe : HasFullExpansion Ω A) (hΦe : HasFullExpansion Ω Φ) {S : Set W} (hS : IsOpen S)
    (hSc : IsCompact (closure S)) (hSφ : closure S ⊆ φ.source)
    (hSΩ : domain φ ∩ param φ ⁻¹' S ⊆ Ω) :
    IsPolyhomogeneousOn (𝒰.coreDomain c ∩ param (𝒰.chart c) ⁻¹' S) f := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hinc := hm.range_inc
  obtain ⟨e', h⟩ := exists_isGaugedCoframe (G := G) g (𝒰.isOrientedChart c)
  obtain ⟨U, hU, hsol, hUψ⟩ :=
    hψ.exists_systemOp_eq_zero h hinc hm.proj_inc (hinc ▸ hm.commutator)
  have hfU : EqOn (fun z => frameField e' 1 1 inc z (U z)) f (𝒰.region c) :=
    Measure.eqOn_open_of_ae_eq (EventuallyEq.trans hUψ hfψ) (𝒰.isOpen_region c)
      (((h.contDiffOn_frame inc proj).1.mono fun z hz => hz.1.1).clm_apply hU).continuousOn
      hf.continuousOn
  set 𝒱 := addChart 𝒰 hφ hi hS hSc hSφ
  set c' : Fin 𝒱.size := c.castSucc
  set d' : Fin 𝒱.size := Fin.last 𝒰.size
  obtain ⟨hc₁, hc₂, hc₃⟩ : 𝒱.chart c' = 𝒰.chart c ∧ 𝒱.triv c' = 𝒰.triv c ∧
      𝒱.core c' = 𝒰.core c := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [𝒱, c', addChart]
  obtain ⟨hd₁, hd₂, hd₃⟩ : 𝒱.chart d' = φ ∧ 𝒱.triv d' = i ∧ 𝒱.core d' = S := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [𝒱, d', addChart]
  have hov : 𝒱.overlap c' d' ⊆ 𝒰.region c := by
    rintro z ⟨⟨⟨hz1, hz2⟩, hz3⟩, -⟩
    rw [hc₁] at hz1 hz2
    rw [hc₃] at hz2
    exact ⟨⟨hz1, hz2⟩, hz3⟩
  have key := isPolyhomogeneousOn_frameField (c := c') (d := d') (F := F) hm
    (by rw [hc₁]; exact h) (by rw [hd₁]; exact h') hw (by rw [hd₁, hd₃]; exact hSΩ)
    (by rw [hd₁, hd₂]; exact hA) (by rw [hd₁, hd₂]; exact hΦ) hAe hΦe (hU.mono hov)
    (fun z hz => by rw [hc₁, hc₂]; exact hsol z (hov hz)) hnu
    (fun K hK hKc => integrableOn_weight_of_memLp hL hm.proj_inc h hU hUψ hK
      (hKc.trans (by rw [hc₁, hc₃]; rfl)))
  replace key := isPolyhomogeneousOn_congr_upperPart (V := 𝒱.coreWindow c' d')
    (isOpen_openExtension _) key (hfU.mono
      ((𝒱.coreWindow_inter_upperPart c' d').le.trans hov))
  rwa [𝒱.coreWindow_inter_closedUpperPart, hc₁, hc₃, hd₃, preimage_inter, ← inter_assoc] at key

end StatementNotions

end KapustinWitten

end
