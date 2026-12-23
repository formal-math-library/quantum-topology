/-
The differential of a dual representative of the second piece carried to the first.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.LeafDifferential

/-!
# A dual representative carried across the seam

A dual representative `χ'` of the second piece and the propagator of the first, integrated over the
seam point, give a form on the first piece off the seam, smooth up to the boundary.  Its
differential is the sum of the dual representatives of the first piece of the next degree,
weighted by the integrals over the seam of `χ'` against their representatives.

## Main definitions

* `QuantisationTheory.BVBFV.leafFormB`: the dual representative carried across.

## Main results

* `QuantisationTheory.BVBFV.isSmoothFormOn_leafFormB`: smoothness.
* `QuantisationTheory.BVBFV.extDeriv_legFst`: the differential of the propagator in coordinates.
* `QuantisationTheory.BVBFV.extDeriv_leafFormB`: the differential.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- The dual representative carried across the seam, as a form on the first piece. -/
def leafFormB (r : c₂.gaugeData.Res) : (x : P₁.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ :=
  fun x => seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r x)

/-- The two factors of the dual leaf in the coordinates of the point. -/
def leafReadingB (r : c₂.gaugeData.Res) (y₀ : P₁.M) (u : PointVector n) (s : G.S) :
    List (HomForm (PointVector n × SeamVector n)) :=
  let y := (extChartAt (𝓡∂ (n + 1)) y₀).symm u
  (crossLeafB G c₁ c₂ r y s).map
    (·.comp ((tangentCoordChange (𝓡∂ (n + 1)) y₀ y y).prodMap
      (ContinuousLinearMap.id ℝ (SeamVector n))))

/-- The dual representative on the seam in coordinates of the seam point, as a form in both. -/
def leafFactorB (r : c₂.gaugeData.Res) (c : G.S) : PointVector n × SeamVector n →
    (PointVector n × SeamVector n) [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ := fun p =>
  (Manifold.formInChartB (𝓡 n) c
    (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)) p.2
    ).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))

/-- The vectors of the point and of the seam point, exchanged. -/
def leafFlip : PointVector n × SeamVector n →L[ℝ] SeamVector n × PointVector n :=
  (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)).prod
    (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n))

/-- The propagator at a seam point, the seam point last. -/
def legFlip (y₀ : P₁.M) (c : G.S) : PointVector n × SeamVector n →
    (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ := fun p =>
  (legFst G c₁ y₀ c (leafFlip p)).compContinuousLinearMap leafFlip

/-- The reading of the two factors is their product in coordinates. -/
theorem seamReading_leafReadingB (r : c₂.gaugeData.Res) (y₀ : P₁.M) (c : G.S) {u : PointVector n}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target) {z : SeamVector n}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    seamReading (n + 1 - c₂.gaugeData.deg r) (leafReadingB G c₁ c₂ r y₀ u) c z =
      wedgeForm (n + 1 - c₂.gaugeData.deg r + n)
        [(⟨n + 1 - c₂.gaugeData.deg r, leafFactorB G c₂ r c (u, z)⟩ :
          HomForm (PointVector n × SeamVector n)), ⟨n, legFlip G c₁ y₀ c (u, z)⟩] := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, leafReadingB, ← wedgeValue_map_comp, List.map_map]
  refine congrArg (fun l => wedgeValue l v) ?_
  simp only [crossLeafB, List.map_cons, List.map_nil, Function.comp_apply, HomForm.comp,
    propagatorAt, representativeAt, leafFactorB, legFlip, formInChartB_representative G]
  rw [show leafFlip (u, z) = (z, u) from rfl,
    legFst_eq G c₁ ((extChartAt (𝓡 n) c).map_target hz)
      ((extChartAt (𝓡∂ (n + 1)) y₀).map_target hu)]
  rfl

/-- The dual representative on the seam is smooth in coordinates. -/
theorem contDiffOn_leafFactorB (r : c₂.gaugeData.Res) (c : G.S) :
    ContDiffOn ℝ ∞ (leafFactorB G c₂ r c) (univ ×ˢ (extChartAt (𝓡 n) c).target) := by
  have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₂.gaugeData.chiDual r) :=
    (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))).contDiff.comp_contDiffOn
      (((hχ.pullback (contMDiff_seamPointSnd G)) c).comp contDiff_snd.contDiffOn
        fun p (hp : p ∈ univ ×ˢ (extChartAt (𝓡 n) c).target) => hp.2)

/-- The propagator is smooth in coordinates off the seam, points of the boundary included. -/
theorem contDiffOn_legFlip (y₀ : P₁.M) (c : G.S) {s : Set (PointVector n)}
    (hs : s ⊆ (extChartAt (𝓡∂ (n + 1)) y₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) y₀).symm ⁻¹' (range (seamPointFst G))ᶜ) :
    ContDiffOn ℝ ∞ (legFlip G c₁ y₀ c) (s ×ˢ (extChartAt (𝓡 n) c).target) := by
  have h : ContDiffOn ℝ ∞ (legFst G c₁ y₀ c) ((extChartAt (𝓡 n) c).target ×ˢ s) := by
    refine contDiffOn_formInChartB_pullback gf₁.isPropagator.1
      ((contMDiff_seamPointFst G).prodMap contMDiff_id) (c, y₀) ?_ fun z hz => ?_
    · rw [extChartAt_prod]
      exact prod_mono subset_rfl fun u hu => (hs hu).1
    · rw [extChartAt_prod]
      exact fun he => (hs hz.2).2 ⟨_, he⟩
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM leafFlip).contDiff.comp_contDiffOn
    (h.comp leafFlip.contDiff.contDiffOn
      fun p (hp : p ∈ s ×ˢ (extChartAt (𝓡 n) c).target) => ⟨hp.2, hp.1⟩)

/-- The two factors are smooth in coordinates off the seam, points of the boundary included. -/
theorem contDiffOn_seamReading_leafReadingB (r : c₂.gaugeData.Res) (y₀ : P₁.M) (c : G.S)
    {s : Set (PointVector n)} (hs : s ⊆ (extChartAt (𝓡∂ (n + 1)) y₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) y₀).symm ⁻¹' (range (seamPointFst G))ᶜ) :
    ContDiffOn ℝ ∞ (fun p : PointVector n × SeamVector n =>
        seamReading (n + 1 - c₂.gaugeData.deg r) (leafReadingB G c₁ c₂ r y₀ p.1) c p.2)
      (s ×ˢ (extChartAt (𝓡 n) c).target) := by
  let d : Bool → ℕ := fun b => bif b then n + 1 - c₂.gaugeData.deg r else n
  let a : ∀ b, PointVector n × SeamVector n →
      (PointVector n × SeamVector n) [⋀^Fin (d b)]→L[ℝ] ℝ := fun b p => match b with
    | true => leafFactorB G c₂ r c p
    | false => legFlip G c₁ y₀ c p
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ ∞ (a b) (s ×ˢ (extChartAt (𝓡 n) c).target) := by
    intro b _
    cases b
    · exact contDiffOn_legFlip G c₁ y₀ c hs
    · exact (contDiffOn_leafFactorB G c₂ r c).mono (prod_mono (subset_univ _) subset_rfl)
  exact (contDiffOn_wedgeForm d a (N := n + 1 - c₂.gaugeData.deg r + n) [true, false] ha).congr
    fun p hp => seamReading_leafReadingB G c₁ c₂ r y₀ c (hs hp.1).1 hp.2

/-- The dual leaf in coordinates is the integral of the two factors in coordinates. -/
theorem formInChartB_leafFormB (r : c₂.gaugeData.Res) (y₀ : P₁.M) {u : PointVector n}
    (hu : (extChartAt (𝓡∂ (n + 1)) y₀).symm u ∉ range (seamPointFst G)) :
    Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (leafFormB G c₁ c₂ r) u =
      seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (leafReadingB G c₁ c₂ r y₀ u) :=
  (seamFibre_crossLeafB_comp G c₁ c₂ r hu _).symm

/-- **The dual representative carried across is smooth off the seam**, up to the boundary. -/
theorem isSmoothFormOn_leafFormB (r : c₂.gaugeData.Res) :
    Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) (range (seamPointFst G))ᶜ (leafFormB G c₁ c₂ r) := by
  intro x hx
  obtain ⟨O, hO, hxO, hOsub⟩ := exists_isOpen_coordinates (isClosed_range_seamPointFst G) hx
  rw [range_pointModel] at hOsub ⊢
  have hmem : extChartAt (𝓡∂ (n + 1)) x x ∈
      {u : PointVector n | 0 ≤ EuclideanSpace.proj (0 : Fin (n + 1)) u} :=
    range_pointModel.subset (mem_range_self _)
  have h := contDiffOn_seamFibre_halfSpace (oS := G.seamOrientation)
    (q := n + 1 - c₂.gaugeData.deg r) (EuclideanSpace.proj (0 : Fin (n + 1)))
    (e := EuclideanSpace.single (0 : Fin (n + 1)) 1) (by simp) hO
    fun c => contDiffOn_seamReading_leafReadingB G c₁ c₂ r x c hOsub
  refine ((h.congr fun u hu => formInChartB_leafFormB G c₁ c₂ r x (hOsub hu).2) _
    ⟨hxO, hmem⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)) self_mem_nhdsWithin

/-- **The differential of the propagator from a seam point in coordinates**, at interior points. -/
theorem extDeriv_legFst (y₀ : P₁.M) (c : G.S) {u : PointVector n} (hu : u ∈ interiorTarget y₀)
    {z : SeamVector n} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    extDeriv (legFst G c₁ y₀ c) (z, u) = ∑ k : c₁.gaugeData.Res,
      ((-1 : ℝ) ^ (n + (n + 1) * c₁.gaugeData.deg k)) • wedgeForm (n + 1)
        [HomForm.comp ⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
              (seamPointFst G) (c₁.gaugeData.chi k)) z⟩
            (ContinuousLinearMap.fst ℝ (SeamVector n) (PointVector n)),
          HomForm.comp ⟨_, Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (c₁.gaugeData.chiDual k) u⟩
            (ContinuousLinearMap.snd ℝ (SeamVector n) (PointVector n))] := by
  set J := (𝓡 n).prod (𝓡∂ (n + 1))
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set f : G.S × P₁.M → P₁.M × P₁.M := Prod.map (seamPointFst G) id
  have hfd : ContMDiff J II ∞ f := (contMDiff_seamPointFst G).prodMap contMDiff_id
  have hV : IsOpen (f ⁻¹' {p | p.1 ≠ p.2}) :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.preimage hfd.continuous
  have hη : Manifold.IsSmoothFormOn II {p : P₁.M × P₁.M | p.1 ≠ p.2} c₁.gaugeData.eta :=
    fun p hp => gf₁.isPropagator.1.contDiffWithinAt p hp
  set θ := Manifold.pullback J II f c₁.gaugeData.eta
  have hθ : Manifold.IsSmoothFormOn J (f ⁻¹' {p | p.1 ≠ p.2}) θ :=
    hη.pullback hV (fun p _ => hfd p) fun _ h => h
  have ht : (z, u) ∈ (extChartAt J (c, y₀)).target := by
    rw [extChartAt_prod]
    exact ⟨hz, hu.1⟩
  have hsymm : (extChartAt J (c, y₀)).symm (z, u) =
      ((extChartAt (𝓡 n) c).symm z, (extChartAt (𝓡∂ (n + 1)) y₀).symm u) := by
    rw [extChartAt_prod]; rfl
  have hp : (extChartAt J (c, y₀)).symm (z, u) ∈ f ⁻¹' {p | p.1 ≠ p.2} := by
    rw [hsymm]
    exact (symm_ne_incl hu _).symm
  have hrange : range J ∈ 𝓝 (z, u) := mem_of_superset
    ((isOpen_extChartAt_target c).prod (isOpen_interiorTarget y₀) |>.mem_nhds ⟨hz, hu⟩)
    fun w hw => by
      rw [ModelWithCorners.range_prod]
      exact ⟨extChartAt_target_subset_range c hw.1, extChartAt_target_subset_range y₀ hw.2.1⟩
  have h := Manifold.formInChart_extDeriv_of_differentiableWithinAt (η := θ) (c, y₀) ht
    ((hθ _ hp).differentiableWithinAt (by simp))
  rw [extDerivWithin, fderivWithin_of_mem_nhds hrange] at h
  refine h.symm.trans (ContinuousAlternatingMap.ext fun w => ?_)
  rw [Manifold.formInChart_apply, hη.extDeriv_pullback hV (fun p _ => hfd p) (fun _ h => h) hp]
  generalize (extChartAt J (c, y₀)).symm (z, u) = p at hsymm
  subst hsymm
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  have hy := (extChartAt (𝓡∂ (n + 1)) y₀).map_target hu.1
  have hs := (extChartAt (𝓡 n) c).map_target hz
  have hne : seamPointFst G ((extChartAt (𝓡 n) c).symm z) ≠
      (extChartAt (𝓡∂ (n + 1)) y₀).symm u := (symm_ne_incl hu _).symm
  generalize hyu : (extChartAt (𝓡∂ (n + 1)) y₀).symm u = y at hy hne
  generalize hsz : (extChartAt (𝓡 n) c).symm z = s at hs hne
  refine (c₁.extDeriv_propagator (seamPointFst G s, y) hne _).trans ?_
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeForm_apply]
  refine congrArg (_ * ·) ?_
  have hv : ∀ v : SeamVector n × PointVector n,
      mfderiv J II f (s, y) (tangentCoordChange J (c, y₀) (s, y) (s, y) v) =
        (((seamTangentFst G s).comp (tangentCoordChange (𝓡 n) c s s)).prodMap
          (tangentCoordChange (𝓡∂ (n + 1)) y₀ y y)) v := fun v => by
    rw [tangentCoordChange_prod (I := 𝓡 n) (J := 𝓡∂ (n + 1)) (p := (c, y₀)) (q := (s, y))
      (z := (s, y)) ⟨hs, mem_extChartAt_source s⟩ ⟨hy, mem_extChartAt_source y⟩]
    rw [mfderiv_prodMap (p := (s, y)) ((contMDiff_seamPointFst G).mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    rfl
  refine (congrArg (crossValue (c₁.gaugeData.chi k (seamPointFst G s))
    (c₁.gaugeData.chiDual k y)) (funext fun i => hv (w i))).trans ?_
  refine (crossValue_comp _ _
    (((seamTangentFst G s).comp (tangentCoordChange (𝓡 n) c s s)).comp
      (ContinuousLinearMap.fst ℝ (SeamVector n) (PointVector n)))
    ((tangentCoordChange (𝓡∂ (n + 1)) y₀ y y).comp
      (ContinuousLinearMap.snd ℝ (SeamVector n) (PointVector n))) w).trans ?_
  subst hyu
  subst hsz
  rw [formInChartB_representative G]
  rfl

/-- The dual representatives on the seam are closed in coordinates. -/
theorem extDeriv_leafFactorB (r : c₂.gaugeData.Res) (c : G.S) (u : PointVector n)
    {z : SeamVector n} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    extDeriv (leafFactorB G c₂ r c) (u, z) = 0 := by
  have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₂.gaugeData.chiDual r) :=
    (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1
  set θ := Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)
  have hθ : Manifold.IsSmoothForm (𝓡 n) θ := hχ.pullback (contMDiff_seamPointSnd G)
  have h0 : Manifold.extDeriv (𝓡 n) θ = 0 := by
    rw [Manifold.extDeriv_pullback hχ (contMDiff_seamPointSnd G),
      show Manifold.extDeriv (𝓡∂ (n + 1)) (c₂.gaugeData.chiDual r) = 0 from
        P₂.extDeriv_eq_zero (gf₂.repB _ (c₂.basisB r.1 r.2)), Manifold.pullback_zero]
  have hd : extDeriv (Manifold.formInChartB (𝓡 n) c θ) z = 0 := by
    have h := Manifold.formInChart_extDeriv hθ c hz
    rw [(𝓡 n).range_eq_univ, extDerivWithin_univ, h0, Manifold.formInChart_zero] at h
    exact h.symm
  have hfun : leafFactorB G c₂ r c = fun p => (Manifold.formInChartB (𝓡 n) c θ
      p.2).compContinuousLinearMap (fderiv ℝ Prod.snd p) := funext fun p => by
    rw [fderiv_snd]; rfl
  rw [hfun, _root_.extDeriv_pullback (r := ∞)
    (((hθ c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hz)).differentiableAt (by simp))
    contDiffAt_snd (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out), hd]
  exact ContinuousAlternatingMap.ext fun _ => rfl

/-- The differential of the flipped propagator at interior points. -/
theorem extDeriv_legFlip (y₀ : P₁.M) (c : G.S) {u : PointVector n} (hu : u ∈ interiorTarget y₀)
    {z : SeamVector n} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    extDeriv (legFlip G c₁ y₀ c) (u, z) = ∑ k : c₁.gaugeData.Res,
      ((-1 : ℝ) ^ (n + (n + 1) * c₁.gaugeData.deg k)) • wedgeForm (n + 1)
        [HomForm.comp ⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
              (seamPointFst G) (c₁.gaugeData.chi k)) z⟩
            (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)),
          HomForm.comp ⟨_, Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (c₁.gaugeData.chiDual k) u⟩
            (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n))] := by
  have hfun : legFlip G c₁ y₀ c = fun p => (legFst G c₁ y₀ c (leafFlip p)).compContinuousLinearMap
      (fderiv ℝ leafFlip p) := funext fun p => by
    rw [ContinuousLinearMap.fderiv]; rfl
  have hd : DifferentiableAt ℝ (legFst G c₁ y₀ c) (leafFlip (u, z)) :=
    ((contDiffOn_legFst G c₁ y₀ c).contDiffAt
      ((isOpen_extChartAt_target c).prod (isOpen_interiorTarget y₀) |>.mem_nhds
        ⟨hz, hu⟩)).differentiableAt (by simp)
  rw [hfun, _root_.extDeriv_pullback (r := ∞) hd leafFlip.contDiff.contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out),
    ContinuousLinearMap.fderiv, show leafFlip (u, z) = (z, u) from rfl,
    extDeriv_legFst G c₁ y₀ c hu hz]
  refine ContinuousAlternatingMap.ext fun w => ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgeForm_apply, ← wedgeValue_map_comp]
  rfl

/-- The signs in the differential of the dual leaf cancel. -/
theorem leafSign_eq_one {q j d : ℕ} (h : q + j = d) :
    (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (q * (d + 1)) * ((-1 : ℝ) ^ (d + (d + 1) * j) *
      ((-1 : ℝ) ^ (j * (q + 1)) * (-1 : ℝ) ^ (j * q)))) = 1 := by
  subst h
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  refine Even.neg_one_pow ?_
  simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, iff_false]
  tauto

/-- The differential at interior points. -/
theorem extDeriv_leafFormB_of_isInteriorPoint (r : c₂.gaugeData.Res) {x : P₁.M}
    (hi : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (leafFormB G c₁ c₂ r) x =
      ∑ k : c₁.gaugeData.Res,
        if h : n + 1 - c₁.gaugeData.deg k = n + 1 - c₂.gaugeData.deg r + 1 then
          seamProduct G c₁ c₂ r k • castForm h (c₁.gaugeData.chiDual k) x else 0 := by
  set q := n + 1 - c₂.gaugeData.deg r
  set U := interiorTarget x
  set ζ := extChartAt (𝓡∂ (n + 1)) x x with hζdef
  have hζ : ζ ∈ U := mem_interiorTarget (mem_extChartAt_source x) hi
  have hU : IsOpen U := isOpen_interiorTarget x
  have hUs : U ⊆ (extChartAt (𝓡∂ (n + 1)) x).target ∩
      (extChartAt (𝓡∂ (n + 1)) x).symm ⁻¹' (range (seamPointFst G))ᶜ := fun u hu =>
    ⟨hu.1, fun ⟨s, hs⟩ => symm_ne_incl hu _ hs.symm⟩
  refine ContinuousAlternatingMap.ext fun (v : Fin (q + 1) → PointVector n) => ?_
  have h1 : Manifold.extDeriv (𝓡∂ (n + 1)) (leafFormB G c₁ c₂ r) x v =
      extDeriv (fun u => seamFibre G.seamOrientation q (leafReadingB G c₁ c₂ r x u)) ζ v := by
    show extDerivWithin (Manifold.formInChartB (𝓡∂ (n + 1)) x (leafFormB G c₁ c₂ r))
      (range (𝓡∂ (n + 1))) ζ v = _
    rw [extDerivWithin, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hζ.2)]
    exact congrArg (fun a : PointVector n [⋀^Fin (q + 1)]→L[ℝ] ℝ => a v)
      (Filter.EventuallyEq.extDeriv_eq (eventually_of_mem (hU.mem_nhds hζ) fun u hu =>
        formInChartB_leafFormB G c₁ c₂ r x (hUs hu).2))
  rw [h1, extDeriv_seamFibre hU
    (fun c => contDiffOn_seamReading_leafReadingB G c₁ c₂ r x c hUs) hζ v]
  -- the value at the point and the integrand over the seam of each representative
  set A : c₁.gaugeData.Res → ℝ := fun k =>
    if h : n + 1 - c₁.gaugeData.deg k = q + 1 then castForm h (c₁.gaugeData.chiDual k) x v
    else 0 with hA
  set B : c₁.gaugeData.Res → G.S → SeamVector n → ℝ := fun k c z => wedgeValue
    [(⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
      (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)) z⟩ :
        HomForm (SeamVector n)),
    ⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
      (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi k)) z⟩]
    fun a => EuclideanSpace.single a (1 : ℝ) with hB
  have hpt : ∀ c : G.S, ∀ z ∈ (extChartAt (𝓡 n) c).target,
      extDeriv (fun p : PointVector n × SeamVector n =>
          seamReading q (leafReadingB G c₁ c₂ r x p.1) c p.2) (ζ, z)
          (Sum.elim (ContinuousLinearMap.inl ℝ (PointVector n) (SeamVector n) ∘ v)
            (fun a => (0, EuclideanSpace.single a 1)) ∘ (ContinuousAlternatingMap.appendSlots
              (show q + 1 + n = q + n + 1 by omega)).symm) =
        ∑ k : c₁.gaugeData.Res, A k * B k c z := by
    intro c z hz
    let L : List (FormField (PointVector n × SeamVector n)) :=
      [⟨q, leafFactorB G c₂ r c⟩, ⟨n, legFlip G c₁ x c⟩]
    have hn' := (hU.prod (isOpen_extChartAt_target (I := 𝓡 n) c)).mem_nhds
      (show (ζ, z) ∈ U ×ˢ (extChartAt (𝓡 n) c).target from ⟨hζ, hz⟩)
    rw [Filter.EventuallyEq.extDeriv_eq (ω₂ := fun p => wedgeForm (q + n)
      (L.map fun a => a.at' p)) (eventually_of_mem hn' fun p hp =>
        seamReading_leafReadingB G c₁ c₂ r x c hp.1.1 hp.2),
      ← extDerivWithin_univ]
    refine (congrArg _ (sumElim_appendSlots v (by omega))).trans ?_
    rw [extDerivWithin_wedgeForm L uniqueDiffWithinAt_univ (fun a ha => ?_)
      (show totalDegree L = q + n by simp [L, totalDegree])]
    swap
    · refine DifferentiableAt.differentiableWithinAt ?_
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ((contDiffOn_leafFactorB G c₂ r c).contDiffAt
          (mem_of_superset hn' (prod_mono (subset_univ _) subset_rfl))).differentiableAt (by simp)
      · exact ((contDiffOn_legFlip G c₁ x c hUs).contDiffAt hn').differentiableAt (by simp)
    refine (Fin.sum_univ_two _).trans ?_
    simp only [L, List.set_cons_zero, List.set_cons_succ, List.map_cons, List.map_nil,
      FormField.derivWithin, FormField.at', extDerivWithin_univ, extDeriv_legFlip G c₁ x c hζ hz,
      extDeriv_leafFactorB G c₂ r c ζ hz, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Fin.val_zero, Fin.val_one, List.take_zero, List.take_succ_cons,
      pow_zero, one_mul, totalDegree, List.sum_nil, List.sum_cons, add_zero]
    rw [wedgeValue_eq_zero_of_mem (l := [⟨q + 1, 0⟩, ⟨n, legFlip G c₁ x c (ζ, z)⟩])
      (q := q + 1) (by simp), zero_add,
      wedgeValue_swap, wedgeValue_cons_finsetSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← wedgeValue_congr_cast]
    have hdeg : (k.1 : ℕ) < n + 2 := k.1.2
    set a : HomForm (PointVector n × SeamVector n) := HomForm.comp
      ⟨_, Manifold.formInChartB (𝓡∂ (n + 1)) x (c₁.gaugeData.chiDual k) ζ⟩
      (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n))
    set b : HomForm (PointVector n × SeamVector n) := HomForm.comp
      ⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
        (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi k)) z⟩
      (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))
    set e : HomForm (PointVector n × SeamVector n) :=
      ⟨q, leafFactorB G c₂ r c (ζ, z)⟩
    set w := pairFrame v fun a : Fin n => EuclideanSpace.single a (1 : ℝ)
    have hdab : b.1 + a.1 = n + 1 := by
      show (k.1 : ℕ) + (n + 1 - (k.1 : ℕ)) = n + 1
      omega
    have hmove : wedgeValue [⟨n + 1, wedgeForm (n + 1) [b, a]⟩, e] w =
        (-1) ^ (b.1 * a.1) * ((-1) ^ (b.1 * e.1) * wedgeValue [a, e, b] w) := by
      refine (wedgeValue_merge [] [e] b a hdab w).symm.trans ?_
      show wedgeValue [b, a, e] w = _
      rw [wedgeValue_swap b a [e] w]
      refine congrArg (_ * ·) ?_
      refine wedgeValue_cons_congr (l' := [e, b]) a ?_ (fun M u => wedgeValue_swap b e [] u) w
      simp only [degreeSum]
      omega
    have hval : wedgeValue [a, e, b] w = if h : n + 1 - c₁.gaugeData.deg k = q + 1 then
        (Manifold.formInChartB (𝓡∂ (n + 1)) x (c₁.gaugeData.chiDual k) ζ) (v ∘ Fin.cast h) *
          B k c z else 0 :=
      wedgeValue_fst_pair (fun hk => by
        have hk' : n + 1 - (k.1 : ℕ) = q + 1 := hk
        change q + (k.1 : ℕ) = n
        omega) _ _ _ v _
    rw [hmove, hval]
    simp only [hA]
    by_cases hk : n + 1 - c₁.gaugeData.deg k = q + 1
    · rw [dif_pos hk, dif_pos hk]
      have hkq : q + c₁.gaugeData.deg k = n := by
        show q + (k.1 : ℕ) = n
        have hk' : n + 1 - (k.1 : ℕ) = q + 1 := hk
        omega
      have hsign := leafSign_eq_one hkq
      rw [← hk] at hsign
      have hcancel : ∀ {s₁ s₂ s₃ s₄ s₅ X : ℝ}, s₁ * (s₂ * (s₃ * (s₄ * s₅))) = 1 →
          s₁ * (s₂ * (s₃ * (s₄ * (s₅ * X)))) = X := fun {s₁ s₂ s₃ s₄ s₅ X} h =>
        calc _ = s₁ * (s₂ * (s₃ * (s₄ * s₅))) * X := by ring
          _ = X := by rw [h, one_mul]
      refine (hcancel hsign).trans ?_
      exact congrArg (· * _)
        ((Manifold.formInChart_self x _ _).trans (castForm_apply hk _ x v).symm)
    · rw [dif_neg hk, dif_neg hk]
      simp
  have hint : ∀ k c, Integrable fun z => (extChartAt (𝓡 n) c).target.indicator
      (fun z => seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) * B k c z)
        z := by
    intro k c
    refine integrable_indicator_seamPointWeight_mul c ?_
    let d : Bool → ℕ := fun b => bif b then q else c₁.gaugeData.deg k
    let a : ∀ b, SeamVector n → SeamVector n [⋀^Fin (d b)]→L[ℝ] ℝ := fun b z =>
      match b with
      | true => Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
          (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)) z
      | false => Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
          (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi k)) z
    have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := by
      intro b _
      cases b
      · exact contDiffOn_zero.2 (((gf₁.repA _ (c₁.basisA k.1 k.2)).1.2.1.pullback
          (contMDiff_seamPointFst G)) c).continuousOn
      · exact contDiffOn_zero.2 (((gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1.pullback
          (contMDiff_seamPointSnd G)) c).continuousOn
    exact ((continuous_eval_const fun a => EuclideanSpace.single a (1 : ℝ)).comp_continuousOn
      (contDiffOn_wedgeForm d a (N := n) [true, false] ha).continuousOn).congr fun z _ =>
        (wedgeForm_apply [_, _] _).symm
  refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply _ _).symm
  calc _ = ∑ c ∈ seamCharts (n := n), ∫ z, ∑ k, A k *
        (extChartAt (𝓡 n) c).target.indicator (fun z =>
          seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) * B k c z) z := by
        refine Finset.sum_congr rfl fun c _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
        · simp only [indicator_of_mem hz]
          refine (congrArg (_ * ·) (hpt c z hz)).trans ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
        · simp only [indicator_of_notMem hz, mul_zero, Finset.sum_const_zero]
    _ = ∑ k, A k * seamProduct G c₁ c₂ r k := by
        rw [Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun k _ => (hint k c).const_mul _,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [seamProduct_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hA]
        by_cases hk : n + 1 - c₁.gaugeData.deg k = q + 1
        · rw [dif_pos hk, dif_pos hk]
          exact mul_comm _ _
        · rw [dif_neg hk, dif_neg hk, zero_mul]
          rfl

/-- **The differential of the dual representative carried across the seam.** -/
theorem extDeriv_leafFormB (r : c₂.gaugeData.Res) {x : P₁.M}
    (hx : x ∉ range (seamPointFst G)) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (leafFormB G c₁ c₂ r) x =
      ∑ k : c₁.gaugeData.Res,
        if h : n + 1 - c₁.gaugeData.deg k = n + 1 - c₂.gaugeData.deg r + 1 then
          seamProduct G c₁ c₂ r k • castForm h (c₁.gaugeData.chiDual k) x else 0 := by
  set g := fun k : c₁.gaugeData.Res =>
    if h : n + 1 - c₁.gaugeData.deg k = n + 1 - c₂.gaugeData.deg r + 1 then
      seamProduct G c₁ c₂ r k • castForm h (c₁.gaugeData.chiDual k) else 0
  have hU : IsOpen (range (seamPointFst G))ᶜ := (isClosed_range_seamPointFst G).isOpen_compl
  have hg : ∀ y, (∑ k, g k) y = ∑ k : c₁.gaugeData.Res,
      if h : n + 1 - c₁.gaugeData.deg k = n + 1 - c₂.gaugeData.deg r + 1 then
        seamProduct G c₁ c₂ r k • castForm h (c₁.gaugeData.chiDual k) y else 0 := fun y => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : n + 1 - c₁.gaugeData.deg k = n + 1 - c₂.gaugeData.deg r + 1
    · simp only [g, dif_pos h, Pi.smul_apply]
    · simp only [g, dif_neg h, Pi.zero_apply]
  rw [← hg]
  refine eq_of_eq_interior hU ((isSmoothFormOn_leafFormB G c₁ c₂ r).extDeriv hU)
    (Manifold.isSmoothFormOn_sum _ fun k _ => ?_)
    (fun y _ hy => (extDeriv_leafFormB_of_isInteriorPoint G c₁ c₂ r hy).trans (hg y).symm) hx
  by_cases h : n + 1 - c₁.gaugeData.deg k = n + 1 - c₂.gaugeData.deg r + 1
  · simp only [g, dif_pos h]
    exact (((isSmoothForm_castForm h (gf₁.repB _ (c₁.basisB k.1 k.2)).1.2.1)
      ).isSmoothFormOn _).smul _
  · simp only [g, dif_neg h]
    exact Manifold.isSmoothFormOn_zero

end QuantisationTheory.BVBFV
