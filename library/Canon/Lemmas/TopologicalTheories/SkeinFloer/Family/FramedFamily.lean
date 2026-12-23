/-
One family of charts over the whole intersection of the two framed Lagrangians.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.ConnectedFibres
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.Gluing
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.MarkedFamily
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.TransversalParameters
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordImage
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordVolume

/-!
# The family of all polarisations as one family of charts

For the framed pair of a marked splitting, clean along the intersection, the symplectic
coordinates of all the polarisations transversal to the second Lagrangian make one family of
charts.  An open set of its critical points maps onto the intersection by an open map with
connected fibres.

## Main definitions

* `FarTopology.SkeinFloer.coordParam`: the parameters as a coordinate space.

## Main results

* `FarTopology.SkeinFloer.SplittingMarking.exists_family_connected_fibres`: the family.
* `FarTopology.SkeinFloer.SplittingMarking.exists_chart_of_mem_intersection`: single charts cover.
-/

open Matrix Filter Topology Set Manifold3
open scoped unitInterval

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

/-- The parameters of the family as a coordinate space. -/
def coordParam (g : ℕ) :
    Coord (Module.finrank ℂ (PolarisationParam g)) ≃L[ℂ] PolarisationParam g :=
  ((Module.finBasis ℂ (PolarisationParam g)).equivFun.toContinuousLinearEquiv).symm

/-- The derivative along the fibre does not see a linear change of parameters. -/
theorem fderiv_comp_equiv {P P' F W : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup P'] [NormedSpace ℂ P'] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : P' →L[ℂ] P) {G : P × F → W} {y : P' × F}
    (hG : DifferentiableAt ℂ G (e y.1, y.2)) (u : F) :
    fderiv ℂ (fun y : P' × F => G (e y.1, y.2)) y (0, u) = fderiv ℂ G (e y.1, y.2) (0, u) := by
  have h := hG.hasFDerivAt.comp y
    ((e.hasFDerivAt.comp y hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  rw [show fderiv ℂ (fun y : P' × F => G (e y.1, y.2)) y = _ from h.fderiv]
  simp

variable {v v' : Fin g ⊕ Fin g → FreeGroup (Fin g)}
  {w w' : Fin g → FreeGroup (Fin g ⊕ Fin g)}

variable (v v' w w') in
/-- The polarisation minus the tangent space of the second Lagrangian, as one linear map. -/
def transversalityMap (t : PolarisationParam g) :
    (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ) →L[ℂ] Fin g ⊕ Fin g → Fin 3 → ℂ :=
  (complementFrame v w t).coprod (-wordTangent v' w' (wordMap v (paramTuple t.1)))

/-- The transversal parameters form an open set. -/
theorem isOpen_setOf_injective_transversalityMap
    (hv : FreeGroup.lift v (Surface.surfaceRelator g) = 1) :
    IsOpen {t ∈ polarisationParams g | Function.Injective (transversalityMap v v' w w' t)} := by
  refine isOpen_iff_eventually.2 fun t ⟨ht, hinj⟩ => ?_
  have hx : AnalyticAt ℂ (fun t : PolarisationParam g => wordMap v (paramTuple t.1)) t :=
    (analyticAt_wordMap v _).comp_of_eq
      ((analyticAt_paramTuple ht).comp_of_eq analyticAt_fst rfl) rfl
  have hT : AnalyticAt ℂ (fun t : PolarisationParam g =>
      wordTangent v' w' (wordMap v (paramTuple t.1))) t :=
    analyticAt_clmComp ((analyticAt_wordDifferential v' _).comp_of_eq
      ((analyticAt_wordMap w' _).comp_of_eq hx rfl) rfl) analyticAt_const
  have hM : ContinuousAt (transversalityMap v v' w w') t := by
    rw [show transversalityMap v v' w w' = fun t =>
        (complementFrame v w t).comp (ContinuousLinearMap.fst ℂ _ _) +
          (-wordTangent v' w' (wordMap v (paramTuple t.1))).comp (ContinuousLinearMap.snd ℂ _ _)
      from funext fun t => ContinuousLinearMap.ext fun u => by simp [transversalityMap]]
    exact ((analyticAt_clmComp (analyticAt_complementFrame hv ht) analyticAt_const).add
      (analyticAt_clmComp hT.neg analyticAt_const)).continuousAt
  exact ((isOpen_polarisationParams g).eventually_mem ht).and
    (hM.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hinj))

/-- The left translates at a tuple of determinant one are injective. -/
theorem injective_leftTangent {κ : Type*} [Fintype κ] {y : κ → Fin 2 → Fin 2 → ℂ}
    (hy : ∀ j, (Matrix.of (y j)).det = 1) : Function.Injective (leftTangent y) := fun a b h => by
  rw [← leftCoord_leftTangent hy a, h, leftCoord_leftTangent hy b]

section Lagrangians

variable (hv : FreeGroup.lift v (Surface.surfaceRelator g) = 1)
  (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j)

include hv hw in
/-- The germ is isotropic. -/
theorem eventually_form_fderiv_wordGerm {x : SurfaceTuple g} (hx : x ∈ wordImage v) :
    ∀ᶠ b in 𝓝 0, ∀ u u', twistedSurfaceForm stabilise (wordGerm v w x b)
      (fderiv ℂ (wordGerm v w x) b u) (fderiv ℂ (wordGerm v w x) b u') = 0 := by
  have hy : AnalyticAt ℂ (fun b => translate (wordMap w x) (blockEquiv g b)) 0 :=
    analyticAt_translate analyticAt_const
      ((blockEquiv g).toContinuousLinearMap.analyticAt _) (by simp)
  filter_upwards [(eventually_det_translate (y := fun _ : Fin (g * 3) → ℂ => wordMap w x)
    (a := fun b => blockEquiv g b) (blockEquiv g).continuous.continuousAt (map_zero _)
    (Eventually.of_forall fun _ => (det_wordMap_of_mem hw hx).1)).eventually_nhds,
    hy.eventually_analyticAt] with b hdet hb u u'
  exact twistedSurfaceForm_fderiv_wordMap hv hw hb.differentiableAt hdet u u'

include hw in
/-- The tangent space of the values is injective. -/
theorem injective_wordTangent {x : SurfaceTuple g} (hx : x ∈ wordImage v) :
    Function.Injective (wordTangent v w x) := fun a b h => by
  obtain ⟨hdet, -⟩ := det_wordMap_of_mem hw hx
  have h' := congrArg (wordDifferential w (wordMap v (wordMap w x))) h
  simp only [wordTangent, ContinuousLinearMap.comp_apply,
    wordDifferential_leftInverse hw hdet] at h'
  exact (blockEquiv g).injective h'

variable (hv' : FreeGroup.lift v' (Surface.surfaceRelator g) = 1)
  (hw' : ∀ j, FreeGroup.lift v' (w' j) = FreeGroup.of j)

include hv hw hv' hw' in
/-- The transversal parameters over a point of both are connected. -/
theorem isPathConnected_setOf_transversal {x : SurfaceTuple g} (hx : x ∈ wordImage v)
    (hx' : x ∈ wordImage v') :
    IsPathConnected {t ∈ polarisationParams g | wordMap v (paramTuple t.1) = x ∧
      Function.Injective (transversalityMap v v' w w' t)} := by
  obtain ⟨y, hy, rfl⟩ := hx
  set x := wordMap v y
  have hxdet : ∀ s, (Matrix.of (x s)).det = 1 := det_wordMap hy
  set δ := (leftTangent x).comp (wordTangent v' w' x) with hδdef
  have hδ : Function.Injective δ :=
    (injective_leftTangent hxdet).comp (injective_wordTangent hw' hx')
  have hset : {t ∈ polarisationParams g | wordMap v (paramTuple t.1) = x ∧
      Function.Injective (transversalityMap v v' w w' t)} = transversalParams v w x δ := by
    refine Set.ext fun t => and_congr_right fun ht => and_congr_right fun htx => ?_
    have hd : ∀ a, fderiv ℂ (polarisedMap v w) (t, 0) (0, (0 : Fin (g * 3) → ℂ), a) =
        leftTangent x (complementFrame v w t a) := fun a => by
      rw [fderiv_polarisedMap_base hv ht, htx, map_zero, zero_add]
    have hframe : Function.Injective (complementFrame v w t) := fun a b h => by
      have := injective_polarisedFrame (isInvertible_pointForm hv ht) (pointForm_skew t.1)
        (pointForm_lagrangianTangent hv ht hw) (lagrangianRetraction_tangent ht hw)
        (symmetricPart_dotProduct t.2) (a₁ := (0, a)) (a₂ := (0, b))
        (show lagrangianTangent v t.1 0 + complementFrame v w t a =
          lagrangianTangent v t.1 0 + complementFrame v w t b by rw [h])
      exact congrArg Prod.snd this
    constructor
    · intro h a c hac
      rw [hd] at hac
      have h' : transversalityMap v v' w w' t (a, c) = 0 := by
        simp only [transversalityMap, ContinuousLinearMap.coprod_apply,
          _root_.neg_apply, htx]
        rw [injective_leftTangent hxdet hac]
        exact sub_self _
      exact congrArg Prod.snd ((injective_iff_map_eq_zero _).1 h _ h')
    · refine fun h => (injective_iff_map_eq_zero _).2 fun ⟨a, c⟩ hac => ?_
      simp only [transversalityMap, ContinuousLinearMap.coprod_apply,
        _root_.neg_apply, htx, add_neg_eq_zero] at hac
      obtain rfl : c = 0 := h a c (by rw [hd, hac]; rfl)
      rw [map_zero] at hac
      rw [hframe (hac.trans (map_zero _).symm)]
      rfl
  rw [hset]
  refine isPathConnected_transversalParams hv hw hy hδ (fun c s => ?_) fun c c' => ?_
  · rw [hδdef, ContinuousLinearMap.comp_apply, leftTangent_apply, ← Matrix.mul_assoc,
      adjugate_mul, hxdet s, one_smul, Matrix.one_mul]
    exact trace_tracelessArray _
  · have h := (eventually_form_fderiv_wordGerm hv' hw' hx').self_of_nhds c c'
    rwa [wordGerm_zero hw' hx', fderiv_wordGerm hw' hx', fderiv_wordGerm hw' hx'] at h

end Lagrangians

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}

namespace SplittingMarking

variable (μ : SplittingMarking g U₀ U₁)

omit [T2Space Y] in
/-- **One family of charts over the intersection, with connected fibres.** -/
theorem exists_family_connected_fibres
    (hclean : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd, ∃ k, IsCleanAt μ.framedPair k x) :
    ∃ (c : ChartFamily μ.framedPair) (S : TopologicalSpace.Opens c.crit),
      (∀ x : μ.framedPair.intersection, ∃ z ∈ S, c.toIntersection z = x) ∧
      IsOpenMap (fun z : S => c.toIntersection z.1) ∧
      ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}) := by
  have hv := μ.lift_fstImage_surfaceRelator
  have hw := μ.lift_fstImage_fstWord
  have hv' := μ.lift_sndImage_surfaceRelator
  have hw' := μ.lift_sndImage_sndWord
  have hsnd := μ.snd_eq_wordImage
  set v' := μ.sndImage
  set w' := μ.sndWord
  set v := μ.fstImage
  set w := μ.fstWord
  have e := coordParam g
  let F := (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)
  obtain ⟨S₀, Φ, hS₀, hS₀dom, hΦan, hΦbase, hΦ, -, -⟩ :=
    exists_darboux (isDarbouxData_polarisedMap hv hw) (D := polarisationParams g)
      (fun t ht => mem_polarisedDomain hv ht) (fun t ht => fibreForm_polarisedMap_base hv ht hw)
  let κ₀ : Coord (Module.finrank ℂ (PolarisationParam g)) × F → SurfaceTuple g :=
    fun y => polarisedMap v w (e y.1, y.2)
  let Φ' : Coord (Module.finrank ℂ (PolarisationParam g)) × F → F := fun y => Φ (e y.1, y.2)
  let κ : Coord (Module.finrank ℂ (PolarisationParam g)) × F → SurfaceTuple g :=
    fun y => κ₀ (y.1, Φ' y)
  set P := e ⁻¹' {t ∈ polarisationParams g | Function.Injective (transversalityMap v v' w w' t)}
    with hPdef
  have hP : IsOpen P :=
    (isOpen_setOf_injective_transversalityMap hv).preimage e.continuous
  have hκzero : ∀ t, e t ∈ polarisationParams g →
      κ (t, 0) = wordMap v (paramTuple (e t).1) := fun t ht => by
    change polarisedMap v w (e t, Φ (e t, 0)) = _
    rw [(hΦbase _ ht).2.1, polarisedMap_zero]
  have hloc : ∀ t ∈ P, κ (t, 0) ∈ μ.framedPair.fst ∩ μ.framedPair.snd →
      ∃ (f : _) (U : _), IsChartData μ.framedPair κ f U ∧ (t, 0) ∈ U ∧
        coordGradient f (t, 0) = 0 := by
    rintro t ⟨ht, hinj⟩ hxI
    rw [hκzero t ht] at hxI
    set x := wordMap v (paramTuple (e t).1) with hxdef
    have hxv : x ∈ wordImage v := mem_image_of_mem _ (det_paramTuple ht)
    have hxv' : x ∈ wordImage v' := hsnd ▸ hxI.2
    obtain ⟨k, hclean⟩ := hclean x hxI
    have hxdet : ∀ s, (Matrix.of (x s)).det = 1 := det_wordMap (det_paramTuple ht)
    have hL : Continuous fun y : Coord (Module.finrank ℂ (PolarisationParam g)) × F =>
        (e y.1, y.2) := by fun_prop
    have hLan : AnalyticAt ℂ (fun y : Coord (Module.finrank ℂ (PolarisationParam g)) × F =>
        (e y.1, y.2)) (t, 0) :=
      ((e.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
    have hdom : ∀ᶠ y in 𝓝 (t, (0 : F)), (e y.1, y.2) ∈ polarisedDomain v w :=
      hL.continuousAt.eventually
        ((isDarbouxData_polarisedMap hv hw).isOpen.eventually_mem (mem_polarisedDomain hv ht))
    have hS : ∀ᶠ y in 𝓝 (t, (0 : F)), (e y.1, y.2) ∈ S₀ :=
      hL.continuousAt.eventually (hS₀.eventually_mem (hΦbase _ ht).1)
    have hd₀ : ∀ a, fderiv ℂ κ₀ (t, 0) (0, 0, a) = leftTangent x (complementFrame v w (e t) a) :=
      fun a => by
        rw [show fderiv ℂ κ₀ (t, 0) (0, ((0 : Fin (g * 3) → ℂ), a)) = _ from
          fderiv_comp_equiv e.toContinuousLinearMap (G := polarisedMap v w) (y := (t, (0 : F)))
            (analyticAt_polarisedMap hv ht).differentiableAt _]
        change fderiv ℂ (polarisedMap v w) (e t, 0) (0, (0 : Fin (g * 3) → ℂ), a) = _
        rw [fderiv_polarisedMap_base hv ht, map_zero, zero_add]
    refine Exists.imp (fun f => Exists.imp fun U hfU => ⟨hfU.1, hfU.2.1, hfU.2.2.2⟩)
      (exists_isChartData_of_darboux (d := _)
      (L := μ.framedPair) hclean (κ₀ := κ₀) (Φ := Φ') (t₀ := t)
      ((analyticAt_polarisedMap hv ht).comp_of_eq hLan rfl)
      ((polarisedMap_zero).trans hxdef.symm)
      (hdom.mono fun y hy => (interior_subset hy).2.1)
      ((Continuous.tendsto' (f := fun z : Coord (Module.finrank ℂ (PolarisationParam g)) ×
          (Fin (g * 3) → ℂ) => (z.1, z.2, (0 : Fin (g * 3) → ℂ))) (by fun_prop) (t, 0) (t, 0)
          rfl).eventually hdom |>.mono fun z hz => μ.polarisedMap_mem_fst hz rfl)
      ((hΦan _ (hΦbase _ ht).1).comp_of_eq hLan rfl) (hΦbase _ ht).2.1
      (fun u => ?_) (hS.mono fun y hy hy2 => (hΦ _ hy).2.2.1 (zeroMomentum_eq_zero.2 hy2))
      (hS.mono fun y hy u u' => ?_)
      (σ₀ := wordGerm v w x) (analyticAt_wordGerm v w x) (wordGerm_zero hw hxv)
      (μ.fst_eq_wordImage ▸ eventually_wordGerm_mem hw hxv)
      (μ.fst_eq_wordImage ▸ nhdsWithin_wordImage_le hw hxv)
      (eventually_wordVolume_wordGerm_ne_zero hw hxv) (fun a b h => ?_)
      (σ₁ := wordGerm v' w' x) (analyticAt_wordGerm v' w' x) (wordGerm_zero hw' hxv')
      (hsnd ▸ eventually_wordGerm_mem hw' hxv') (hsnd ▸ nhdsWithin_wordImage_le hw' hxv')
      (eventually_wordVolume_wordGerm_ne_zero hw' hxv')
      (fun a b h => ?_) (eventually_form_fderiv_wordGerm hv' hw' hxv') (N := univ) univ_mem)
    · exact (fderiv_comp_equiv e.toContinuousLinearMap
        (G := Φ) (y := (t, (0 : F))) (hΦan _ (hΦbase _ ht).1).differentiableAt u).trans
          ((hΦbase _ ht).2.2 u)
    · obtain ⟨hdom', -, -, hform, -, -⟩ := hΦ _ hy
      have hd : ∀ b, fderiv ℂ κ₀ (y.1, Φ' y) (0, b) =
          fderiv ℂ (polarisedMap v w) (e y.1, Φ' y) (0, b) := fun b =>
        fderiv_comp_equiv e.toContinuousLinearMap (G := polarisedMap v w) (y := (y.1, Φ' y))
          (interior_subset hdom').1.differentiableAt b
      have hΦd : ∀ b, fderiv ℂ Φ' y (0, b) = fderiv ℂ Φ (e y.1, y.2) (0, b) := fun b =>
        fderiv_comp_equiv e.toContinuousLinearMap (G := Φ) (y := y) (hΦan _ hy).differentiableAt b
      have hsum : stdForm (g * 3) u u' = ∑ i, (u.2 i * u'.1 i - u'.2 i * u.1 i) :=
        (stdForm_apply u u').trans (by simp [dotProduct, Finset.sum_sub_distrib])
      exact ((congrArg₂ (fun a b => twistedSurfaceForm stabilise
        (polarisedMap v w (e y.1, Φ' y)) a b)
        ((hd _).trans (congrArg (fun z => fderiv ℂ (polarisedMap v w) (e y.1, Φ' y) (0, z))
          (hΦd u)))
        ((hd _).trans (congrArg (fun z => fderiv ℂ (polarisedMap v w) (e y.1, Φ' y) (0, z))
          (hΦd u')))).trans ((fibreForm_apply _ _ _ _).symm.trans (hform u u'))).trans hsum
    · have hwt : wordTangent v w x = lagrangianTangent v (e t).1 := by
        rw [wordTangent, lagrangianTangent, hxdef, wordMap_wordMap hw (det_paramTuple ht)]
      have h' : complementFrame v w (e t) a = lagrangianTangent v (e t).1 b :=
        hwt ▸ injective_leftTangent hxdet ((hd₀ a).symm.trans (h.trans (fderiv_wordGerm hw hxv b)))
      have := injective_polarisedFrame (isInvertible_pointForm hv ht) (pointForm_skew _)
        (pointForm_lagrangianTangent hv ht hw) (lagrangianRetraction_tangent ht hw)
        (symmetricPart_dotProduct _) (a₁ := (0, a)) (a₂ := (b, 0))
        (show lagrangianTangent v (e t).1 0 + complementFrame v w (e t) a =
          lagrangianTangent v (e t).1 b + complementFrame v w (e t) 0 by
            rw [map_zero, map_zero, zero_add, add_zero]; exact h')
      exact (congrArg Prod.fst this).symm
    · have hab : complementFrame v w (e t) a = wordTangent v' w' x b :=
        injective_leftTangent hxdet ((hd₀ a).symm.trans (h.trans (fderiv_wordGerm hw' hxv' b)))
      have h' : transversalityMap v v' w w' (e t) (a, b) = 0 := by
        simp only [transversalityMap, ContinuousLinearMap.coprod_apply,
          ← hxdef]
        rw [hab]
        exact sub_self _
      exact congrArg Prod.snd ((injective_iff_map_eq_zero _).1 hinj _ h')
  have hamb : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd,
      ∃ χ : Coord μ.framedPair.halfDim × Coord μ.framedPair.halfDim → SurfaceTuple g,
        AnalyticAt ℂ χ 0 ∧ χ 0 = x ∧ Function.Injective (fderiv ℂ χ 0) ∧
          𝓝[μ.framedPair.ambient] x ≤ Filter.map χ (𝓝 0) := fun x hx => (hclean x hx).choose_spec.1
  obtain ⟨f, U, hdata, hUP, hcentre⟩ := exists_isChartData_glued hP hamb hloc
  have hfibre : ∀ x : μ.framedPair.intersection,
      {t ∈ P | hdata.family.map (t, 0) = x.1} = e ⁻¹' {t ∈ polarisationParams g |
        wordMap v (paramTuple t.1) = x.1 ∧
          Function.Injective (transversalityMap v v' w w' t)} := by
    intro x
    ext t
    constructor
    · rintro ⟨⟨ht, hinj⟩, htx⟩
      exact ⟨ht, (hκzero t ht).symm.trans htx, hinj⟩
    · rintro ⟨ht, htx, hinj⟩
      exact ⟨⟨ht, hinj⟩, (hκzero t ht).trans htx⟩
  let T : Coord (Module.finrank ℂ (PolarisationParam g)) × μ.framedPair.intersection →
      Coord (Module.finrank ℂ (PolarisationParam g)) :=
    fun p => e.symm (wordMap w p.2.1, (e p.1).2)
  have hcw : Continuous (wordMap w : SurfaceTuple g → _) :=
    continuous_iff_continuousAt.2 fun x => (analyticAt_wordMap w x).continuousAt
  have hmem : ∀ x : μ.framedPair.intersection, x.1 ∈ wordImage v := fun x =>
    μ.fst_eq_wordImage ▸ x.2.1
  have hseg : ∀ t x (s : I), e ((1 - (s : ℝ)) • t + (s : ℝ) • T (t, x)) =
      ((1 - (s : ℝ)) • (e t).1 + (s : ℝ) • wordMap w x.1, (e t).2) := fun t x s => by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul,
      Complex.coe_smul, Complex.coe_smul, show e (T (t, x)) = (wordMap w x.1, (e t).2) from
        e.apply_symm_apply _]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd]
    module
  have hTc : Continuous T := e.symm.continuous.comp
    ((hcw.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_snd.comp (e.continuous.comp continuous_fst)))
  have hTf : ∀ t ∈ P, ∀ x : μ.framedPair.intersection, κ (t, 0) = x.1 → ∀ s : I,
      (1 - (s : ℝ)) • t + (s : ℝ) • T (t, x) ∈ P ∧
        κ ((1 - (s : ℝ)) • t + (s : ℝ) • T (t, x), 0) = x.1 := by
    intro t ht x htx s
    obtain ⟨htp, htinj⟩ := ht
    have htx' := (hκzero t htp).symm.trans htx
    have hy : paramTuple (e t).1 = wordMap w x.1 := by
      rw [← htx', wordMap_wordMap hw (det_paramTuple htp)]
    set u := (1 - (s : ℝ)) • t + (s : ℝ) • T (t, x) with hu
    have hsegj := fun j => detNormalise_segment (htp j) s.2
    have hu1 : (e u).1 =
        fun j => (1 - (s : ℝ)) • (e t).1 j + (s : ℝ) • detNormalise ((e t).1 j) := by
      rw [hseg, ← hy]
      rfl
    have hup : e u ∈ polarisationParams g := fun j => by
      rw [hu1]
      exact (hsegj j).1
    have hpt : paramTuple (e u).1 = paramTuple (e t).1 := funext fun j => by
      rw [paramTuple, hu1]
      exact (hsegj j).2
    have hσ : (e u).2 = (e t).2 := by rw [hseg]
    have hM : transversalityMap v v' w w' (e u) = transversalityMap v v' w w' (e t) := by
      simp only [transversalityMap, complementFrame, lagrangianTangent, lagrangianRetraction,
        pointForm_congr hup htp hpt, hpt, hσ]
    refine ⟨⟨hup, by rwa [hM]⟩, (hκzero u hup).trans ?_⟩
    rw [hpt, htx']
  refine Exists.elim (hdata.family.exists_open_connected_fibres hamb
    (P := P) hcentre hUP (fun x => ?_) T hTc (fun t x hT => ?_) (fun t x s => ?_)
    hTf) fun S ⟨hS, hsurj, hopen, hconn⟩ =>
      ⟨hdata.family, ⟨S, hS⟩, fun x => (hsurj x).imp' Subtype.val fun z hz => ⟨z.2, hz⟩,
        hopen, hconn⟩
  · exact (congrArg IsConnected ((hfibre x).trans (e.image_symm_eq_preimage _).symm)).mpr
      (((isPathConnected_setOf_transversal hv hw hv' hw' (hmem x)
        (hsnd ▸ x.2.2)).image e.symm.continuous).isConnected)
  · have hT' : e (T (t, x)) = (wordMap w x.1, (e t).2) := e.apply_symm_apply _
    obtain ⟨hdet, hx⟩ := det_wordMap_of_mem hw (hmem x)
    exact (hκzero _ hT.1).trans ((congrArg (fun u : PolarisationParam g =>
      wordMap v (paramTuple u.1)) hT').trans ((congrArg (wordMap v)
        (funext fun j => detNormalise_of_det_eq_one (hdet j))).trans hx))
  · exact (congrArg (fun p : PolarisationParam g => e.symm (wordMap w x.1, p.2)) (hseg t x s) :)

omit [T2Space Y] in
/-- **Every point of the intersection lies in a single chart.** -/
theorem exists_chart_of_mem_intersection
    (hclean : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd, ∃ k, IsCleanAt μ.framedPair k x)
    (x : μ.framedPair.intersection) :
    ∃ c : ChartFamily μ.framedPair, c.paramDim = 0 ∧ x ∈ range c.toIntersection := by
  obtain ⟨c, S, hsurj, -, -⟩ := μ.exists_family_connected_fibres hclean
  obtain ⟨z, -, hz⟩ := hsurj x
  exact c.exists_chart_of_mem_range ⟨z, hz⟩

end SplittingMarking

end FarTopology.SkeinFloer

end
