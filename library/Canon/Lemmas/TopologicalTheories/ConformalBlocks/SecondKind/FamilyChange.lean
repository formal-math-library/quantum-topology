/-
The complex structures of a smooth family read on one of them.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Change
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearIntegral
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyDensity
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A smooth family of complex structures on one curve

Two complex structures on one oriented surface differ by a positive change of structure, with a
Beltrami coefficient `μ`: a function is holomorphic for the second where `∂̄ = μ ∂` in the charts
of the first.  Along a family with smooth families of coordinates the coefficient is smooth in
parameter and point together, and the coordinates read in a chart of the first are smooth,
injective on a small disc and of positive Jacobian.

## Main definitions

* `FarTopology.ConformalBlocks.ComplexStructure.change`: the identity as a change of structure.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.isPositiveChange_change`.
* `FarTopology.ConformalBlocks.ComplexStructure.isSmoothFamilyOn_coefficientOf`.
* `FarTopology.ConformalBlocks.ComplexStructure.exists_reading`.
-/

open BordismB Filter Set StableMappingClass.Moduli FarTopology.Beltrami
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A map of the plane which preserves the orientation has positive Jacobian. -/
theorem det_fderiv_pos_of_preservesAt {T : ℂ → ℂ} {z : ℂ}
    (h : planeOrientation.PreservesAt planeOrientation T z) : 0 < (fderiv ℝ T z).det := by
  obtain ⟨A, hA, hAo⟩ := h
  let A' : ℂ ≃ₗ[ℝ] ℂ := A
  have h1 : 0 < LinearMap.det (A' : ℂ →ₗ[ℝ] ℂ) :=
    (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A' A'.finrank_eq
      (planeOrientation.toFun z : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))).1 hAo
  rw [ContinuousLinearMap.det]
  convert h1
  refine LinearMap.ext fun v => ?_
  exact ((congrFun (congrArg DFunLike.coe (mfderiv_eq_fderiv (f := T) (x := z))) v).symm.trans
    (hA v).symm)

namespace ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2} (C C' : ComplexStructure S)

/-- The identity of the surface, as a change from one complex structure to another. -/
def change : C.Curve ≃ₜ C'.Curve :=
  Homeomorph.refl S.carrier

/-- **The identity is a positive change of structure.** -/
theorem isPositiveChange_change : IsPositiveChange (C.change C') := fun e κ => by
  set T := changeMap (C.change C') e κ
  have hsrc : ∀ w ∈ T.source, w ∈ e.1.target ∧ (e.1.symm w : S.carrier) ∈ κ.1.source :=
    fun w hw => mem_changeMap_source.1 hw
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      ((κ.1 : S.carrier → ℂ) ∘ (e.1.symm : ℂ → S.carrier)) T.source :=
    (C'.contMDiffOn_chart κ.1 κ.2).comp ((C.contMDiffOn_symm e).mono fun w hw => (hsrc w hw).1)
      fun w hw => (hsrc w hw).2
  refine ⟨contMDiffOn_iff_contDiffOn.1 hs, fun z hz => ?_⟩
  set y : S.carrier := e.1.symm z
  have hy : y ∈ e.1.source := e.1.map_target (hsrc z hz).1
  have hez : e.1 y = z := e.1.right_inv (hsrc z hz).1
  have hed : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (e.1 : S.carrier → ℂ) y :=
    ((C.contMDiffOn_chart e.1 e.2).contMDiffAt (e.1.open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hTd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      ((κ.1 : S.carrier → ℂ) ∘ (e.1.symm : ℂ → S.carrier)) (e.1 y) := by
    rw [hez]
    exact (hs.contMDiffAt (T.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hev : (κ.1 : S.carrier → ℂ) =ᶠ[𝓝 y]
      ((κ.1 : S.carrier → ℂ) ∘ (e.1.symm : ℂ → S.carrier)) ∘ (e.1 : S.carrier → ℂ) := by
    filter_upwards [e.1.open_source.mem_nhds hy] with w hw
    exact congrArg κ.1 (e.1.left_inv hw).symm
  have hpos := det_fderiv_pos_of_preservesAt ((C.preservesAt_chart e.1 e.2 y hy).of_comp_right
    ((C'.preservesAt_chart κ.1 κ.2 y (hsrc z hz).2).congr_of_eventuallyEq hev) hTd hed)
  exact sub_pos.1 (lt_of_lt_of_eq hpos
    ((congrArg (fun w => (fderiv ℝ T w).det) hez).trans (det_fderiv _ _)))

/-- The Beltrami coefficient of one structure in the charts of another. -/
theorem wirtingerBar_eq_of_mdifferentiableAt {f : S.carrier → ℂ} (e : atlas ℂ C.Curve) {z : ℂ}
    (hz : z ∈ e.1.target)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) f (e.1.symm z : S.carrier)) :
    wirtingerBar (fun w => f (e.1.symm w)) z =
      coefficientOf (C.change C') e z * wirtinger (fun w => f (e.1.symm w)) z := by
  set y : C'.Curve := C.change C' (e.1.symm z)
  set κ : atlas ℂ C'.Curve := chartMem y
  have hy : y ∈ κ.1.source := mem_chart_source ℂ y
  have hz' : z ∈ (changeMap (C.change C') e κ).source := mem_changeMap_source.2 ⟨hz, hy⟩
  have hd : DifferentiableAt ℂ ((f : C'.Curve → ℂ) ∘ κ.1.symm)
      (changeMap (C.change C') e κ z) :=
    mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := C'.Curve) _
      (by rw [changeMap_apply, κ.1.left_inv hy]; exact hf)
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ω) κ.2)).contMDiffAt
        (κ.1.open_target.mem_nhds (κ.1.map_source hy))).mdifferentiableAt (by simp)))
  exact (Beltrami.wirtingerBar_eq_zero_iff (C.isPositiveChange_change C') hz'
    (v := (f : C'.Curve → ℂ)) (hd.restrictScalars ℝ)).2.1 (wirtinger_of_differentiableAt hd).2

/-- A function with `∂̄ = μ ∂` at a point is holomorphic there for the second structure. -/
theorem mdifferentiableAt_of_wirtingerBar_eq {f : S.carrier → ℂ} (e : atlas ℂ C.Curve) {z : ℂ}
    (hz : z ∈ e.1.target) (hf : DifferentiableAt ℝ (fun w => f (e.1.symm w)) z)
    (h : wirtingerBar (fun w => f (e.1.symm w)) z =
      coefficientOf (C.change C') e z * wirtinger (fun w => f (e.1.symm w)) z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) f (e.1.symm z : S.carrier) := by
  have hφ := C.isPositiveChange_change C'
  set y : C'.Curve := C.change C' (e.1.symm z)
  set κ : atlas ℂ C'.Curve := chartMem y
  have hy : y ∈ κ.1.source := mem_chart_source ℂ y
  set T := changeMap (C.change C') e κ
  have hz' : z ∈ T.source := mem_changeMap_source.2 ⟨hz, hy⟩
  have hsymm : T.symm (T z) = z := T.left_inv hz'
  have hd : DifferentiableAt ℝ ((f : C'.Curve → ℂ) ∘ κ.1.symm) (T z) := by
    have h1 : DifferentiableAt ℝ ((fun w => f (e.1.symm w)) ∘ T.symm) (T z) :=
      DifferentiableAt.comp (T z) (by rwa [hsymm])
        ((hφ.contDiffAt_symm (T.map_source hz')).differentiableAt (by simp))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [T.open_target.mem_nhds (T.map_source hz')] with w hw
    have hw' := mem_changeMap_source.1 (T.map_target hw)
    show f (κ.1.symm w) = f (e.1.symm (T.symm w))
    conv_lhs => rw [← T.right_inv hw, changeMap_apply, κ.1.left_inv hw'.2]
    rfl
  have h2 := differentiableAt_of_wirtingerBar_eq_zero hd
    ((Beltrami.wirtingerBar_eq_zero_iff hφ hz' (v := (f : C'.Curve → ℂ)) hd).2.2 h)
  refine ((h2.mdifferentiableAt.comp (I' := 𝓘(ℂ)) (M := C'.Curve) y
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ω) κ.2)).contMDiffAt
      (κ.1.open_source.mem_nhds hy)).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_)
  filter_upwards [κ.1.open_source.mem_nhds hy] with w hw
  exact congrArg f (κ.1.left_inv hw).symm

/-- A structure has no coefficient in its own charts. -/
theorem coefficientOf_change_self (e : atlas ℂ C.Curve) {z : ℂ} (hz : z ∈ e.1.target) :
    coefficientOf (C.change C) e z = 0 := by
  set κ : atlas ℂ C.Curve := chartMem (C.change C (e.1.symm z))
  have hz' : z ∈ (changeMap (C.change C) e κ).source :=
    mem_changeMap_source.2 ⟨hz, mem_chart_source ℂ _⟩
  have hev : (changeMap (C.change C) e κ : ℂ → ℂ) =ᶠ[𝓝 z] (e.1.symm ≫ₕ κ.1) :=
    Eventually.of_forall fun w => rfl
  have hd := differentiableAt_transition κ e (show z ∈ (e.1.symm ≫ₕ κ.1).source from
    ⟨hz, (mem_changeMap_source.1 hz').2⟩)
  rw [coefficientOf, (wirtinger_congr hev).2, (wirtinger_of_differentiableAt hd).2, zero_div]

/-- A holomorphic function with a bijective differential has `∂ ≠ 0`, and a positive Jacobian, in
the charts of any structure. -/
theorem wirtinger_ne_zero_of_bijective {f : S.carrier → ℂ} (e : atlas ℂ C.Curve) {z : ℂ}
    (hz : z ∈ e.1.target) (hfd : DifferentiableAt ℝ (fun w => f (e.1.symm w)) z)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) f (e.1.symm z : S.carrier))
    (hb : Function.Bijective (coordinateDifferential f (e.1.symm z : S.carrier))) :
    wirtinger (fun w => f (e.1.symm w)) z ≠ 0 ∧
      0 < (fderiv ℝ (fun w => f (e.1.symm w)) z).det := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  have heq := C.wirtingerBar_eq_of_mdifferentiableAt C' e hz hf
  have hne : wirtinger (fun w => f (e.1.symm w)) z ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hb.2 1
    have h1 := mfderiv_eq_wirtinger C.hasRegularCharts (e := e.1)
      (IsManifold.subset_maximalAtlas e.2) (y := (e.1.symm z : S.carrier)) (e.1.map_target hz)
      (G := f) (show DifferentiableAt ℝ _ (e.1 (e.1.symm z)) by
        rw [e.1.right_inv hz]; exact hfd) v
    set a : ℂ := coordinateDifferential (X := S.carrier) e.1 (e.1.symm z) v with ha
    have h2 : (1 : ℂ) = wirtinger (fun w => f (e.1.symm w)) z * a +
        wirtingerBar (fun w => f (e.1.symm w)) z * conj a :=
      (hv.symm.trans h1).trans (congrArg (fun w => wirtinger (fun w => f (e.1.symm w)) w * a +
        wirtingerBar (fun w => f (e.1.symm w)) w * conj a) (e.1.right_inv hz))
    rw [heq, h0] at h2
    simp at h2
  refine ⟨hne, ?_⟩
  rw [det_fderiv, heq, map_mul]
  have h1 := norm_coefficientOf_lt (C.isPositiveChange_change C') e hz
  have h2 : Complex.normSq (coefficientOf (C.change C') e z) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
  nlinarith [Complex.normSq_pos.2 hne]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Cs : P → ComplexStructure S}

/-- A smooth family of functions read in a chart is smooth. -/
theorem contDiffOn_reading {f : P → S.carrier → ℂ} {U : Set (P × S.carrier)}
    (hf : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => f q.1 q.2) U)
    (hU : IsOpen U) (e : atlas ℂ C.Curve) :
    IsOpen {q : P × ℂ | q.2 ∈ e.1.target ∧ (q.1, (e.1.symm q.2 : S.carrier)) ∈ U} ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => f q.1 (e.1.symm q.2))
        {q : P × ℂ | q.2 ∈ e.1.target ∧ (q.1, (e.1.symm q.2 : S.carrier)) ∈ U} := by
  set j : P × ℂ → P × S.carrier := fun q => (q.1, (e.1.symm q.2 : S.carrier))
  have hj : ContMDiffOn 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod (𝓡 2)) ∞ j (univ ×ˢ e.1.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((C.contMDiffOn_symm e).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  have hset : {q : P × ℂ | q.2 ∈ e.1.target ∧ (q.1, (e.1.symm q.2 : S.carrier)) ∈ U} =
      (univ ×ˢ e.1.target) ∩ j ⁻¹' U := by
    ext q
    exact ⟨fun h => ⟨⟨trivial, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [hset]
  exact ⟨hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.1.open_target) hU,
    contMDiffOn_iff_contDiffOn.1 (hf.comp (hj.mono inter_subset_left) fun q hq => hq.2)⟩

/-- **The coefficient of a smooth family is smooth in parameter and point.** -/
theorem isSmoothFamilyOn_coefficientOf
    (hC : ∀ p x, ∃ z : P → S.carrier → ℂ, ∃ U ∈ 𝓝 (p, x),
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => z q.1 q.2) U ∧
      (∀ s, (Cs s).IsHolomorphicOn (z s) {y | (s, y) ∈ U}) ∧
      Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z p) x)) :
    IsSmoothFamilyOn (fun p => coefficientOf (C.change (Cs p))) univ := fun e q hq => by
  obtain ⟨p, w⟩ := q
  obtain ⟨-, hw⟩ := hq
  obtain ⟨f, U, hU, hs, hh, hb⟩ := hC p (e.1.symm w)
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.1 hU
  obtain ⟨hW, hT⟩ := C.contDiffOn_reading (hs.mono hOU) hO e
  set W := {q : P × ℂ | q.2 ∈ e.1.target ∧ (q.1, (e.1.symm q.2 : S.carrier)) ∈ O}
  have hpW : (p, w) ∈ W := ⟨hw, hpO⟩
  obtain ⟨h1, h2⟩ := contDiffOn_wirtinger_param (T := fun p w => f p (e.1.symm w)) hW hT
  have hne : wirtinger (fun v => f p (e.1.symm v)) w ≠ 0 :=
    (C.wirtinger_ne_zero_of_bijective (Cs p) e hw
      ((contDiffAt_slice (T := fun p w => f p (e.1.symm w))
        (hT.contDiffAt (hW.mem_nhds hpW))).differentiableAt (by simp))
      (hh p _ (hOU hpO)) hb).1
  refine ContDiffAt.contDiffWithinAt (((h2.contDiffAt (hW.mem_nhds hpW)).mul
    ((h1.contDiffAt (hW.mem_nhds hpW)).inv hne)).congr_of_eventuallyEq ?_)
  filter_upwards [hW.mem_nhds hpW, (h1.contDiffAt (hW.mem_nhds hpW)).continuousAt.eventually_ne hne]
    with v hv hv0
  show coefficientOf (C.change (Cs v.1)) e v.2 = wirtingerBar (fun w => f v.1 (e.1.symm w)) v.2 *
    (wirtinger (fun w => f v.1 (e.1.symm w)) v.2)⁻¹
  rw [C.wirtingerBar_eq_of_mdifferentiableAt (Cs v.1) e hv.1 (hh v.1 _ (hOU hv.2)), mul_assoc,
    mul_inv_cancel₀ hv0, mul_one]

variable [FiniteDimensional ℝ P]

/-- **A smooth family of coordinates read in a chart**: smooth, injective on one disc and with
positive Jacobian, and with `∂̄ = μ ∂`. -/
theorem exists_reading {f : P → S.carrier → ℂ} {p₀ : P} {y₀ : S.carrier}
    {U : Set (P × S.carrier)} (hU : U ∈ 𝓝 (p₀, y₀))
    (hs : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => f q.1 q.2) U)
    (hh : ∀ s, (Cs s).IsHolomorphicOn (f s) {y | (s, y) ∈ U})
    (hb : Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (f p₀) y₀)) (e : atlas ℂ C.Curve)
    (hy : y₀ ∈ e.1.source) :
    ∃ (V : Set P) (O : Set ℂ), IsOpen V ∧ p₀ ∈ V ∧ IsOpen O ∧ e.1 y₀ ∈ O ∧ O ⊆ e.1.target ∧
      (∀ p ∈ V, ∀ w ∈ O, (p, (e.1.symm w : S.carrier)) ∈ U) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => f q.1 (e.1.symm q.2)) (V ×ˢ O) ∧
      ∀ p ∈ V, InjOn (fun w => f p (e.1.symm w)) O ∧ ∀ w ∈ O,
        0 < (fderiv ℝ (fun v => f p (e.1.symm v)) w).det ∧
        wirtingerBar (fun v => f p (e.1.symm v)) w =
          coefficientOf (C.change (Cs p)) e w * wirtinger (fun v => f p (e.1.symm v)) w := by
  obtain ⟨U', hUU, hU', hpU⟩ := mem_nhds_iff.1 hU
  obtain ⟨hW, hT⟩ := C.contDiffOn_reading (hs.mono hUU) hU' e
  set W := {q : P × ℂ | q.2 ∈ e.1.target ∧ (q.1, (e.1.symm q.2 : S.carrier)) ∈ U'}
  set T : P → ℂ → ℂ := fun p w => f p (e.1.symm w) with hTdef
  have hsymm : (e.1.symm (e.1 y₀) : S.carrier) = y₀ := e.1.left_inv hy
  have hpW : (p₀, e.1 y₀) ∈ W := ⟨e.1.map_source hy, by rw [hsymm]; exact hpU⟩
  have hdet₀ : 0 < (fderiv ℝ (T p₀) (e.1 y₀)).det :=
    (C.wirtinger_ne_zero_of_bijective (Cs p₀) e hpW.1
      ((contDiffAt_slice (T := T) (hT.contDiffAt (hW.mem_nhds hpW))).differentiableAt (by simp))
      (hh p₀ _ (hUU hpW.2)) (hsymm.symm ▸ hb)).2
  obtain ⟨V₁, hV₁, O₁, hO₁, hinj⟩ :=
    exists_injOn (T := T) (hT.contDiffAt (hW.mem_nhds hpW)) hdet₀.ne'
  obtain ⟨h1, h2⟩ := contDiffOn_wirtinger_param (T := T) hW hT
  have hJ : ContinuousOn (fun q : P × ℂ => Complex.normSq (wirtinger (T q.1) q.2) -
      Complex.normSq (wirtingerBar (T q.1) q.2)) W :=
    (Complex.continuous_normSq.comp_continuousOn h1.continuousOn).sub
      (Complex.continuous_normSq.comp_continuousOn h2.continuousOn)
  have hpos := (hJ.continuousAt (hW.mem_nhds hpW)).eventually
    (lt_mem_nhds (show (0 : ℝ) < _ by rwa [det_fderiv] at hdet₀))
  obtain ⟨V₂, hV₂, O₂, hO₂, hgood⟩ := mem_nhds_prod_iff.1 (inter_mem (hW.mem_nhds hpW) hpos)
  obtain ⟨V, hVsub, hV, hp₀V⟩ := mem_nhds_iff.1 (inter_mem hV₁ hV₂)
  obtain ⟨O, hOsub, hO, hzO⟩ := mem_nhds_iff.1 (inter_mem hO₁ hO₂)
  have hmem : ∀ p ∈ V, ∀ w ∈ O, (p, w) ∈ W ∧ 0 < Complex.normSq (wirtinger (T p) w) -
      Complex.normSq (wirtingerBar (T p) w) := fun p hp w hw =>
    hgood (mk_mem_prod (hVsub hp).2 (hOsub hw).2)
  refine ⟨V, O, hV, hp₀V, hO, hzO, fun w hw => (hmem p₀ hp₀V w hw).1.1,
    fun p hp w hw => hUU (hmem p hp w hw).1.2, hT.mono fun q hq => (hmem q.1 hq.1 q.2 hq.2).1,
    fun p hp => ⟨(hinj p (hVsub hp).1).mono fun w hw => (hOsub hw).1, fun w hw => ⟨?_, ?_⟩⟩⟩
  · rw [det_fderiv]
    exact (hmem p hp w hw).2
  · exact C.wirtingerBar_eq_of_mdifferentiableAt (Cs p) e (hmem p hp w hw).1.1
      (hh p _ (hUU (hmem p hp w hw).1.2))

end ComplexStructure

end FarTopology.ConformalBlocks

end
