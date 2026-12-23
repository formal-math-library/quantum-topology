/-
The block systems of two charts as systems related at the boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.FieldChange
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Chart
import Canon.Lemmas.Gauge.NahmPole.OrientedChange
import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.SystemChange

/-!
# Systems of gauged coframes in two charts

On the common part of two cores, up to the boundary, the systems of gauged coframes of two charts
of an atlas are related by the change of coordinates and the change of the blocks: the linearisation
commutes with the changes of coordinates and gauge.

## Main definitions

* `KapustinWitten.openExtension S`: an open set with trace `S` on the closed half space.
* `KapustinWitten.Atlas.fieldChange`: the change of pairs of one-forms between two charts.
* `KapustinWitten.Atlas.coreWindow`, `KapustinWitten.frameChange`: the set and the change of blocks.

## Main results

* `KapustinWitten.isSystemChange_frameChange`: the systems are related.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- The largest open set whose part in the closed half space lies in `S`. -/
def openExtension (S : Set Coord) : Set Coord := interior (S ∪ closedUpperPartᶜ)

/-- It is open. -/
theorem isOpen_openExtension (S : Set Coord) : IsOpen (openExtension S) := isOpen_interior

/-- For a relatively open set its trace is the set. -/
theorem openExtension_inter_closedUpperPart {S : Set Coord}
    (hS : ∃ U, IsOpen U ∧ S = U ∩ closedUpperPart) : openExtension S ∩ closedUpperPart = S := by
  obtain ⟨U, hU, rfl⟩ := hS
  refine Subset.antisymm (fun z hz => (interior_subset hz.1).resolve_right (not_not.2 hz.2))
    fun z hz => ⟨interior_maximal (fun w hw => ?_) hU hz.1, hz.2⟩
  by_cases h : w ∈ closedUpperPart
  exacts [Or.inl ⟨hw, h⟩, Or.inr h]

/-- A derivative of a function with values in a subspace lies in it. -/
theorem fderiv_apply_mem_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Submodule ℝ E} {f : Coord → E} {z : Coord}
    (hf : DifferentiableAt ℝ f z) (h : ∀ᶠ w in 𝓝 z, f w ∈ S) (v : Coord) :
    fderiv ℝ f z v ∈ S := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have he : f =ᶠ[𝓝 z] fun w => S.subtypeL.comp p (f w) :=
    h.mono fun w hw => (congrArg Subtype.val (hp ⟨f w, hw⟩)).symm
  have hd : fderiv ℝ f z v = S.subtypeL.comp p (fderiv ℝ f z v) := DFunLike.congr_fun
    (hf.hasFDerivAt.unique
      (((S.subtypeL.comp p).hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq he)) v
  rw [hd]
  exact (p _).2

/-- A differentiable function on an open set has its derivatives as weak gradient. -/
theorem isWeakGradientOn_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set Coord} (hO : IsOpen O) {f : Coord → E}
    (hf : ContDiffOn ℝ ∞ f O) :
    IsWeakGradientOn O f fun μ z => fderiv ℝ f z (Pi.single μ 1) := by
  intro χ hχ hχc hχO μ
  obtain ⟨K, hK, hKχ, hKO⟩ := exists_compact_between hχc hO hχO
  obtain ⟨θ, hθ, hθc, hθO, -, N, hN, hKN, hθ1⟩ := DiracSystem.exists_cutoff hK hO hKO
  have hg : ContDiff ℝ ∞ fun z => θ z • f z := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport θ
    · exact hθ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds (hθO hz)))
    · exact contDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq (eventually_of_mem
        ((isClosed_tsupport θ).isOpen_compl.mem_nhds hz) fun w hw => by
          simp [image_eq_zero_of_notMem_tsupport hw])
  have hs : tsupport χ ⊆ N := hKχ.trans (interior_subset.trans hKN)
  have heq : ∀ z ∈ tsupport χ, f =ᶠ[𝓝 z] fun w => θ w • f w := fun z hz =>
    eventually_of_mem (hN.mem_nhds (hs hz)) fun w hw => by simp [hθ1 w hw]
  have e1 : (fun z => fderiv ℝ χ z (Pi.single μ 1) • f z) =
      fun z => fderiv ℝ χ z (Pi.single μ 1) • (θ z • f z) := funext fun z => by
    by_cases hz : z ∈ tsupport χ
    · rw [← (heq z hz).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hz]
  have e2 : (fun z => χ z • fderiv ℝ f z (Pi.single μ 1)) =
      fun z => χ z • fderiv ℝ (fun w => θ w • f w) z (Pi.single μ 1) := funext fun z => by
    by_cases hz : z ∈ tsupport χ
    · rw [(heq z hz).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [e1, e2, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hg.continuous |>.integrable_of_hasCompactSupport (hχc.fderiv_apply ℝ _).smul_right)
    ((hχ.continuous.smul ((hg.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hχc.smul_right)
    ((hχ.continuous.smul hg.continuous).integrable_of_hasCompactSupport hχc.smul_right)
    (fun z _ => hχ.differentiable (by simp) z) fun z _ => hg.differentiable (by simp) z, neg_neg]

/-- A system applied to a smooth function is continuous. -/
theorem continuousOn_systemOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : Fin 4 → Coord → H →L[ℝ] H} {b : Coord → H →L[ℝ] H} {U : Coord → H} {O : Set Coord}
    (hO : IsOpen O) (ha : ∀ μ, ContinuousOn (a μ) O) (hb : ContinuousOn b O)
    (hU : ContDiffOn ℝ ∞ U O) : ContinuousOn (systemOp a b U) O :=
  (continuousOn_finsetSum _ fun μ _ => (ha μ).clm_apply
    ((hU.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const)).add
    (hb.clm_apply hU.continuousOn)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W} (𝒰 : Atlas P o)

namespace Atlas

/-- The common part of the cores of two charts in the coordinates of the first. -/
def coreWindow (c d : Fin 𝒰.size) : Set Coord :=
  openExtension (domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.core c ∩ 𝒰.core d))

omit [FiniteDimensional ℝ 𝔸] in
/-- The trace of the window on the closed half space. -/
theorem coreWindow_inter_closedUpperPart (c d : Fin 𝒰.size) :
    𝒰.coreWindow c d ∩ closedUpperPart =
      domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.core c ∩ 𝒰.core d) := by
  refine openExtension_inter_closedUpperPart ?_
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq (𝒰.chart c)
  obtain ⟨u, hu, hue⟩ := continuousOn_iff'.1 (continuousOn_param (𝒰.chart c)) _
    ((𝒰.isOpen_core c).inter (𝒰.isOpen_core d))
  exact ⟨u ∩ U, hu.inter hU, by
    rw [inter_comm, hue, hUe, inter_assoc]; rfl⟩

omit [FiniteDimensional ℝ 𝔸] in
/-- Its trace on the open half space is the overlap. -/
theorem coreWindow_inter_upperPart (c d : Fin 𝒰.size) :
    𝒰.coreWindow c d ∩ upperPart = 𝒰.overlap c d := by
  rw [← inter_eq_right.2 upperPart_subset, ← inter_assoc, coreWindow_inter_closedUpperPart]
  ext z
  simp only [overlap, region, upperPart, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
  tauto

omit [FiniteDimensional ℝ 𝔸] in
/-- Its points in the closed half space are common to the two charts. -/
theorem mem_domain_of_mem_coreWindow {c d : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.coreWindow c d ∩ closedUpperPart) :
    z ∈ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source := by
  rw [coreWindow_inter_closedUpperPart] at hz
  exact ⟨hz.1, 𝒰.mem_source_of_mem_core hz.2.2⟩

omit [FiniteDimensional ℝ 𝔸] in
/-- The change of coordinates is a map of the windows that keeps the boundary. -/
theorem isBoundaryMap_change (c d : Fin 𝒰.size) :
    IsBoundaryMap (𝒰.coreWindow c d) (𝒰.coreWindow d c) (𝒰.change c d) where
  isOpen := isOpen_openExtension _
  isOpen_target := isOpen_openExtension _
  contDiffOn := (contDiffOn_coords_param (𝒰.isOrientedChart c).1 (𝒰.isOrientedChart d).1).mono
    fun _ hz => 𝒰.mem_domain_of_mem_coreWindow hz
  mapsTo z hz := by
    rw [coreWindow_inter_closedUpperPart] at hz ⊢
    have hs := 𝒰.mem_source_of_mem_core hz.2.2
    refine ⟨coords_mem_domain hs, ?_⟩
    rw [mem_preimage, change, param_coords hs]
    exact ⟨hz.2.2, hz.2.1⟩
  height_eq_zero z hz h0 := by
    obtain ⟨hd, hs⟩ := 𝒰.mem_domain_of_mem_coreWindow ⟨hz, h0.ge⟩
    exact le_antisymm (not_lt.1 fun h => h0.not_gt ((coords_param_pos_iff (𝒰.isOrientedChart c).1
      (𝒰.isOrientedChart d).1 hd hs).1 h)) (nonneg_of_mem_domain (coords_mem_domain hs))
  exists_le_height K hK hKV := by
    obtain ⟨a, _, ha, -, h⟩ := exists_mul_le_coords_le_mul (𝒰.isOrientedChart c).1
      (𝒰.isOrientedChart d).1 (hK.inter_right isClosed_closedUpperPart)
      fun z hz => 𝒰.mem_domain_of_mem_coreWindow ⟨hKV hz.1, hz.2⟩
    exact ⟨a, ha, fun z hz => (h z ⟨hz.1, upperPart_subset hz.2⟩).1⟩

/-- A pair of one-forms in the chart `d` and its trivialisation, moved to the chart `c`. -/
def fieldChange (c d : Fin 𝒰.size) (z : Coord) :
    (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
  let σ := LinearMap.mulLeftRight ℝ
    (P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z), 𝒰.gauge c d z)
  LinearMap.toContinuousLinearMap
    ((formChange (chartJacobian (𝒰.chart c) (𝒰.chart d) z) σ).prodMap
      (formChange (chartJacobian (𝒰.chart c) (𝒰.chart d) z) σ))

variable {c d : Fin 𝒰.size}

omit [FiniteDimensional ℝ 𝔸] in
/-- Where two charts are common both transitions are in the group and inverse to each other. -/
theorem gauge_mem_inverse {z : Coord}
    (hz : z ∈ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source) :
    let τ := P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z)
    τ ∈ G ∧ 𝒰.gauge c d z ∈ G ∧ τ * 𝒰.gauge c d z = 1 ∧ 𝒰.gauge c d z * τ = 1 := by
  have hc := 𝒰.source_subset c (param_mem_source hz.1)
  have hd := 𝒰.source_subset d hz.2
  exact ⟨P.transition_mem _ _ _ ⟨hc, hd⟩, P.transition_mem _ _ _ ⟨hd, hc⟩,
    (P.transition_mul _ _ _ _ ⟨⟨hc, hd⟩, hc⟩).trans (P.transition_self _ _ hc),
    (P.transition_mul _ _ _ _ ⟨⟨hd, hc⟩, hd⟩).trans (P.transition_self _ _ hd)⟩

/-- Moved pairs keep their values in the Lie algebra. -/
theorem fieldChange_mem {z : Coord}
    (hz : z ∈ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source)
    {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hp : p ∈ fieldValues G) :
    𝒰.fieldChange c d z p ∈ fieldValues G := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨hτ, hg, h1, h2⟩ := 𝒰.gauge_mem_inverse hz
  intro μ
  simp only [fieldChange, LinearMap.coe_toContinuousLinearMap', LinearMap.prodMap_apply, formChange,
    LinearMap.coe_mk, AddHom.coe_mk, pullOne, LinearMap.mulLeftRight_apply]
  exact ⟨sum_mem fun a _ => Submodule.smul_mem _ _
      (Gauge.units_conj_mem_span_lieAlgebra ⟨_, _, h1, h2⟩ hτ hg (hp a).1),
    sum_mem fun a _ => Submodule.smul_mem _ _
      (Gauge.units_conj_mem_span_lieAlgebra ⟨_, _, h1, h2⟩ hτ hg (hp a).2)⟩

/-- Moving back and forth is the identity. -/
theorem fieldChange_fieldChange {z : Coord}
    (hz : z ∈ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    𝒰.fieldChange c d z (𝒰.fieldChange d c (𝒰.change c d z) p) = p := by
  obtain ⟨-, -, h1, -⟩ := 𝒰.gauge_mem_inverse hz
  have hJ := chartJacobian_mul (𝒰.isOrientedChart c) (𝒰.isOrientedChart d).1 hz.1 hz.2
  have hx : param (𝒰.chart d) (𝒰.change c d z) = param (𝒰.chart c) z := param_coords hz.2
  simp only [fieldChange, Atlas.gauge, hx, LinearMap.coe_toContinuousLinearMap',
    LinearMap.prodMap_apply]
  refine Prod.ext ?_ ?_ <;>
  · refine formChange_formChange hJ (LinearMap.ext fun X => ?_) _
    simp only [LinearMap.comp_apply, LinearMap.mulLeftRight_apply, LinearMap.id_coe, id_eq]
    rw [Atlas.gauge] at h1
    rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]

/-- The change of pairs is smooth up to the boundary. -/
theorem contDiffOn_fieldChange (c d : Fin 𝒰.size) :
    ContDiffOn ℝ ∞ (𝒰.fieldChange c d)
      (domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source) := by
  have hφ := (𝒰.isOrientedChart c).1
  have hp := (contMDiffOn_param hφ).mono
    (inter_subset_left (t := param (𝒰.chart c) ⁻¹' (𝒰.chart d).source))
  have hm : ∀ z ∈ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source,
      param (𝒰.chart c) z ∈ P.baseSet (𝒰.triv c) ∩ P.baseSet (𝒰.triv d) := fun z hz =>
    ⟨𝒰.source_subset c (param_mem_source hz.1), 𝒰.source_subset d hz.2⟩
  have hτ : ContDiffOn ℝ ∞
      (fun z => P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z))
      (domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source) :=
    contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition _ _).comp hp hm)
  have hg : ContDiffOn ℝ ∞ (𝒰.gauge c d)
      (domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source) :=
    contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition _ _).comp hp
      fun z hz => ⟨(hm z hz).2, (hm z hz).1⟩)
  have hJ : ∀ a b, ContDiffOn ℝ ∞ (fun z => chartJacobian (𝒰.chart c) (𝒰.chart d) z a b)
      (domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source) := fun a b =>
    contDiffOn_pi.1 (((contDiffOn_coords_param hφ (𝒰.isOrientedChart d).1).fderivWithin
      (uniqueDiffOn_overlap hφ _) le_rfl).clm_apply contDiffOn_const) b
  exact contDiffOn_clm_apply.2 fun p =>
    (contDiffOn_formChange hJ hτ hg (p := fun _ => p.1) fun _ => contDiffOn_const).prodMk
      (contDiffOn_formChange hJ hτ hg (p := fun _ => p.2) fun _ => contDiffOn_const)

/-- Where `y > 0` the change of pairs is the change of the values of jets. -/
theorem fieldChange_eq_changeJet {z : Coord} (hz : z ∈ 𝒰.overlap c d)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))
    (q q' : Fin 4 → Fin 4 → 𝔸) :
    𝒰.fieldChange c d z p =
      ((𝒰.changeJet c d z (p.1, q)).1, (𝒰.changeJet c d z (p.2, q')).1) := by
  have hJ : chartJacobian (𝒰.chart c) (𝒰.chart d) z = jacobianOf (𝒰.change c d) z :=
    chartJacobian_eq_jacobianOf (𝒰.isOrientedChart c).1 hz.1.1.1 hz.1.2
      (𝒰.mem_source_of_mem_core hz.2)
  simp only [fieldChange, hJ, LinearMap.coe_toContinuousLinearMap', LinearMap.prodMap_apply]
  refine Prod.ext (funext fun μ => ?_) (funext fun μ => ?_) <;>
    simp [formChange, pullOne, changeJet, conjJet, pullJet, conjMap, Atlas.gauge, Finset.mul_sum,
      Finset.sum_mul]

/-- The derivatives of a moved one-form are the moved derivatives. -/
theorem ae_fderiv_changeJet {η : Coord → Fin 4 → 𝔸} (hη : ContDiffOn ℝ ∞ η (𝒰.overlap d c))
    (μ : Fin 4) :
    ∀ᵐ z, z ∈ 𝒰.overlap c d →
      fderiv ℝ (fun y => (𝒰.changeJet c d y (η (𝒰.change c d y),
          fun ν => fderiv ℝ η (𝒰.change c d y) (Pi.single ν 1))).1) z (Pi.single μ 1) =
        (𝒰.changeJet c d z (η (𝒰.change c d z),
          fun ν => fderiv ℝ η (𝒰.change c d z) (Pi.single ν 1))).2 μ := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hO := 𝒰.isOpen_overlap c d
  have hO' := 𝒰.isOpen_overlap d c
  set u : Coord → OneJet 𝔸 := fun w => (η w, fun ν => fderiv ℝ η w (Pi.single ν 1))
  have hd : ∀ ν, ContinuousOn (fun w => (u w).2 ν) (𝒰.overlap d c) := fun ν =>
    (hη.continuousOn_fderiv_of_isOpen hO' (by simp)).clm_apply continuousOn_const
  obtain ⟨h1, -, h3⟩ := isWeakGradientOn_changeJet (u := u)
    (isWeakGradientOn_of_contDiffOn hO' hη)
    (hη.continuousOn.locallyIntegrableOn hO'.measurableSet)
    fun ν => (hd ν).locallyIntegrableOn hO'.measurableSet
  have hs : ContDiffOn ℝ ∞ (fun y => (𝒰.changeJet c d y (u (𝒰.change c d y))).1)
      (𝒰.overlap c d) := by
    have hm : 𝒰.overlap c d ⊆ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source :=
      fun y hy => ⟨hy.1.1.1, 𝒰.mem_source_of_mem_core hy.2⟩
    have hηT := hη.comp (𝒰.contDiffOn_change c d) fun y hy => 𝒰.change_mem_overlap hy
    refine (((𝒰.contDiffOn_fieldChange c d).mono hm).clm_apply
      (hηT.prodMk (contDiffOn_const (c := (0 : Fin 4 → 𝔸))))).fst.congr fun y hy => ?_
    rw [𝒰.fieldChange_eq_changeJet hy _ (u (𝒰.change c d y)).2 0]
    rfl
  exact (isWeakGradientOn_of_contDiffOn hO hs).ae_eq hO h1
    (fun ν => ((hs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
      continuousOn_const).locallyIntegrableOn hO.measurableSet) h3 μ

end Atlas

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The blocks in the chart `c` of blocks in the chart `d`. -/
def frameChange (c d : Fin 𝒰.size) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸)
    (e' : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u' v' : Coord → 𝔸) (inc : V →ₗ[ℝ] 𝔸)
    (proj : 𝔸 →ₗ[ℝ] V) (z : Coord) : Blocks V →L[ℝ] Blocks V :=
  (frameReading e u v proj z).comp
    ((𝒰.fieldChange c d z).comp (frameField e' u' v' inc (𝒰.change c d z)))

variable {𝒰} {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {c d : Fin 𝒰.size} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}
  {e' : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u' v' : Coord → 𝔸}
  (h : IsGaugedCoframe g (𝒰.chart c) G e u v) (h' : IsGaugedCoframe g (𝒰.chart d) G e' u' v')
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
  (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
  (hproj : ∀ X, proj (inc X) = X)

include h h'

/-- The change of the blocks is smooth up to the boundary. -/
theorem contDiffOn_frameChange :
    ContDiffOn ℝ ∞ (frameChange 𝒰 c d e u v e' u' v' inc proj)
      (domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source) := by
  obtain ⟨-, hN, -, -⟩ := h.contDiffOn_frame inc proj
  obtain ⟨hM, -, -, -⟩ := h'.contDiffOn_frame inc proj
  refine contDiffOn_clm_apply.2 fun x => ?_
  exact (hN.mono inter_subset_left).clm_apply ((𝒰.contDiffOn_fieldChange c d).clm_apply
    ((hM.comp (contDiffOn_coords_param (𝒰.isOrientedChart c).1 (𝒰.isOrientedChart d).1)
      fun z hz => coords_mem_domain hz.2).clm_apply contDiffOn_const))

include hinc hproj

variable (F : Fields P)
  (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
    ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
include hlie

/-- **The systems of two charts are related up to the boundary.** -/
theorem isSystemChange_frameChange :
    IsSystemChange (frameSymbol (V := V) e)
      (frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj) (frameSymbol e')
      (frameZero g F (𝒰.chart d) (𝒰.triv d) e' u' v' inc proj) (𝒰.change c d)
      (frameChange 𝒰 c d e u v e' u' v' inc proj) (𝒰.coreWindow c d) (𝒰.coreWindow d c) := by
  refine ⟨𝒰.isBoundaryMap_change c d, (contDiffOn_frameChange h h').mono
    fun z hz => 𝒰.mem_domain_of_mem_coreWindow hz, fun z hz => ?_⟩
  set T := 𝒰.change c d
  set O := 𝒰.overlap c d
  have hO : IsOpen O := 𝒰.isOpen_overlap c d
  rw [𝒰.coreWindow_inter_upperPart] at hz
  set σ := fun y => LinearMap.mulLeftRight ℝ
    (P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) y), 𝒰.gauge c d y)
  set Φ : Coord → Blocks V →L[ℝ] Blocks V := fun y => (frameValueInv e u v proj y).comp
    ((LinearMap.toContinuousLinearMap (valueChange (jacobianOf T y) (σ y))).comp
      (frameValue e' u' v' inc (T y)))
  refine ⟨Φ z, fun U' hU => ?_⟩
  rw [𝒰.coreWindow_inter_upperPart] at hU
  obtain ⟨-, hN, -, hI⟩ := h.contDiffOn_frame inc proj
  obtain ⟨hM', -, hMv, -⟩ := h'.contDiffOn_frame inc proj
  have hOd : O ⊆ domain (𝒰.chart c) := fun y hy => hy.1.1.1
  have hOm : O ⊆ domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source :=
    fun y hy => ⟨hy.1.1.1, 𝒰.mem_source_of_mem_core hy.2⟩
  have hOd' : 𝒰.overlap d c ⊆ domain (𝒰.chart d) := fun y hy => hy.1.1.1
  have hT : MapsTo T O (𝒰.overlap d c) := fun y hy => 𝒰.change_mem_overlap hy
  have hTs : ContDiffOn ℝ ∞ T O := 𝒰.contDiffOn_change c d
  -- the pairs of one-forms
  set p' := fun w => frameField e' u' v' inc w (U' w) with hp'def
  have hp' : ContDiffOn ℝ ∞ p' (𝒰.overlap d c) := (hM'.mono hOd').clm_apply hU
  set p := fun y => 𝒰.fieldChange c d y (p' (T y)) with hpdef
  have hp : ContDiffOn ℝ ∞ p O :=
    ((𝒰.contDiffOn_fieldChange c d).mono hOm).clm_apply (hp'.comp hTs hT)
  have hpm : ∀ y ∈ O, p y ∈ fieldValues G := fun y hy =>
    𝒰.fieldChange_mem (hOm hy) (h'.frameField_mem hinc (hOd' (hT hy)) _)
  set U := fun y => frameChange 𝒰 c d e u v e' u' v' inc proj y (U' (T y))
  have hUp : ∀ y, U y = frameReading e u v proj y (p y) := fun y => rfl
  have hUs : ContDiffOn ℝ ∞ U O := ((hN.mono hOd).clm_apply hp).congr fun y _ => hUp y
  -- both sides are continuous
  have hl : ContinuousOn (systemOp (frameSymbol e)
      (frameZero g F (𝒰.chart c) (𝒰.triv c) e u v inc proj) U) O :=
    continuousOn_systemOp hO
      (fun μ => (h.contDiffOn_frameSymbol (V := V) μ).continuousOn.mono hOd)
      ((h.contDiffOn_frameZero (inc := inc) (proj := proj) F (𝒰.isOrientedChart c)
        (𝒰.source_subset c)).continuousOn.mono fun y hy => ⟨hOd hy, hy.1.2⟩) hUs
  have hΦ : ContDiffOn ℝ ∞ Φ O := by
    obtain ⟨hσ, hτ⟩ := 𝒰.contDiffOn_transition_overlap c d
    refine contDiffOn_clm_apply.2 fun x => ?_
    exact (hI.mono hOd).clm_apply (contDiffOn_valueChange
      (fun a b => contDiffOn_pi.1 ((hTs.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const) b)
      hσ hτ (((hMv.mono hOd').comp hTs hT).clm_apply contDiffOn_const))
  have hS : ContinuousOn (systemOp (frameSymbol e')
      (frameZero g F (𝒰.chart d) (𝒰.triv d) e' u' v' inc proj) U') (𝒰.overlap d c) :=
    continuousOn_systemOp (𝒰.isOpen_overlap d c)
      (fun μ => (h'.contDiffOn_frameSymbol (V := V) μ).continuousOn.mono hOd')
      ((h'.contDiffOn_frameZero (inc := inc) (proj := proj) F (𝒰.isOrientedChart d)
        (𝒰.source_subset d)).continuousOn.mono fun y hy => ⟨hOd' hy, hy.1.2⟩) hU
  have hr : ContinuousOn (fun y => Φ y (systemOp (frameSymbol e')
      (frameZero g F (𝒰.chart d) (𝒰.triv d) e' u' v' inc proj) U' (T y))) O :=
    hΦ.continuousOn.clm_apply (hS.comp hTs.continuousOn hT)
  refine MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hO hl hr hz
  rw [EventuallyEq, ae_restrict_iff' hO.measurableSet]
  filter_upwards [eventually_all.2 fun μ => 𝒰.ae_fderiv_changeJet hp'.fst μ,
    eventually_all.2 fun μ => 𝒰.ae_fderiv_changeJet hp'.snd μ] with y h1 h2 hy
  have hyn := hO.mem_nhds hy
  have hwn := (𝒰.isOpen_overlap d c).mem_nhds (hT hy)
  have hdp : DifferentiableAt ℝ p y := (hp.contDiffAt hyn).differentiableAt (by simp)
  have hdp' : DifferentiableAt ℝ p' (T y) := (hp'.contDiffAt hwn).differentiableAt (by simp)
  set q := fun μ => fderiv ℝ p y (Pi.single μ 1)
  set j₁ : OneJet 𝔸 :=
    ((p' (T y)).1, fun μ => (fderiv ℝ p' (T y) (Pi.single μ 1)).1) with hj₁
  set j₂ : OneJet 𝔸 :=
    ((p' (T y)).2, fun μ => (fderiv ℝ p' (T y) (Pi.single μ 1)).2) with hj₂
  have hev : ∀ᶠ a in 𝓝 y, a ∈ O := hyn
  have e₁ : j₁ = ((p' (T y)).1,
      fun μ => fderiv ℝ (fun w => (p' w).1) (T y) (Pi.single μ 1)) := by
    simp only [hj₁, fderiv.fst hdp']
    rfl
  have e₂ : j₂ = ((p' (T y)).2,
      fun μ => fderiv ℝ (fun w => (p' w).2) (T y) (Pi.single μ 1)) := by
    simp only [hj₂, fderiv.snd hdp']
    rfl
  have hjet : ((p y).1, fun μ => (q μ).1) = 𝒰.changeJet c d y j₁ ∧
      ((p y).2, fun μ => (q μ).2) = 𝒰.changeJet c d y j₂ := by
    have hv := 𝒰.fieldChange_eq_changeJet hy (p' (T y)) j₁.2 j₂.2
    refine ⟨Prod.ext ?_ (funext fun μ => ?_), Prod.ext ?_ (funext fun μ => ?_)⟩
    · exact (congrArg Prod.fst hv :)
    · rw [e₁]
      refine Eq.trans ?_ (h1 μ hy)
      have he : (fun a => (p a).1) =ᶠ[𝓝 y] fun a => (𝒰.changeJet c d a ((p' (T a)).1,
          fun ν => fderiv ℝ (fun w => (p' w).1) (T a) (Pi.single ν 1))).1 :=
        hev.mono fun a ha => (congrArg Prod.fst (𝒰.fieldChange_eq_changeJet ha (p' (T a))
          (fun ν => fderiv ℝ (fun w => (p' w).1) (T a) (Pi.single ν 1)) 0) :)
      rw [← he.fderiv_eq, fderiv.fst hdp]
      rfl
    · exact (congrArg Prod.snd hv :)
    · rw [e₂]
      refine Eq.trans ?_ (h2 μ hy)
      have he : (fun a => (p a).2) =ᶠ[𝓝 y] fun a => (𝒰.changeJet c d a ((p' (T a)).2,
          fun ν => fderiv ℝ (fun w => (p' w).2) (T a) (Pi.single ν 1))).1 :=
        hev.mono fun a ha => (congrArg Prod.snd (𝒰.fieldChange_eq_changeJet ha (p' (T a))
          0
          (fun ν => fderiv ℝ (fun w => (p' w).2) (T a) (Pi.single ν 1))) :)
      rw [← he.fderiv_eq, fderiv.snd hdp]
      rfl
  have hq : ∀ μ, q μ ∈ fieldValues G := fun μ =>
    fderiv_apply_mem_submodule hdp (hev.mono hpm) _
  have hdN : DifferentiableAt ℝ (frameReading e u v proj) y :=
    ((hN.mono hOd).contDiffAt hyn).differentiableAt (by simp)
  have hdM : DifferentiableAt ℝ (frameField e' u' v' inc) (T y) :=
    ((hM'.mono hOd').contDiffAt hwn).differentiableAt (by simp)
  have hdU' : DifferentiableAt ℝ U' (T y) := (hU.contDiffAt hwn).differentiableAt (by simp)
  have hdU : ∀ μ, fderiv ℝ U y (Pi.single μ 1) = frameReading e u v proj y (q μ) +
      fderiv ℝ (frameReading e u v proj) y (Pi.single μ 1) (p y) := fun μ => by
    rw [show U = fun a => frameReading e u v proj a (p a) from funext hUp,
      fderiv_clm_apply hdN hdp]
    simp [q]
  have hread := h.frameSystem_reading F (i := 𝒰.triv c) hinc hproj hlie (hOd hy) hy.1.2
    (hpm y hy) hq
  simp only [← hdU, ← hUp] at hread
  have hdp'' : ∀ μ, fderiv ℝ p' (T y) (Pi.single μ 1) =
      frameField e' u' v' inc (T y) (fderiv ℝ U' (T y) (Pi.single μ 1)) +
        fderiv ℝ (frameField e' u' v' inc) (T y) (Pi.single μ 1) (U' (T y)) := fun μ => by
    rw [hp'def, fderiv_clm_apply hdM hdU']
    simp
  have hlin := h'.linearizationAt_frameField F (i := 𝒰.triv d) hinc hproj hlie (hOd' (hT hy))
    (hT hy).1.2 (U' (T y)) fun μ => fderiv ℝ U' (T y) (Pi.single μ 1)
  simp only [← hdp''] at hlin
  simp only [systemOp, Φ, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [hread, hjet.1, hjet.2,
    show linearization g F (𝒰.chart c) (𝒰.triv c) y
        (𝒰.changeJet c d y j₁, 𝒰.changeJet c d y j₂) = _ from
      𝒰.linearizationAt_change g F hy (j₁, j₂), ← hlin]
  refine congrArg _ ?_
  simp only [valueChange, LinearMap.coe_mk, AddHom.coe_mk, σ, p', j₁, j₂]
  refine Prod.ext (funext₂ fun a b => ?_) (Prod.ext ?_ ?_) <;>
    simp [conjTarget, pullTarget, pullTwo, Atlas.conjMap, Atlas.gauge, map_sum, T]

end KapustinWitten

end
