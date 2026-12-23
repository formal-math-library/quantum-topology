/-
Charts of a three-manifold near a surface with a bicollar.
-/
import Canon.Lemmas.TopManifold.DomainImage
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Charts of a bicollar of a surface

Let `g` be a bicollar of a surface `X` in a three-manifold.  A chart of the surface gives a chart of
the manifold, in which the height is the coordinate of the bicollar.  Where the bicollar follows a
smooth flow and the chart of the surface is smooth, the new chart is smooth.

## Main definitions and results

* `SurfaceSmoothing.IsSliceChart`: the chart of a surface given by a chart of the manifold;
* `SurfaceSmoothing.contDiffAt_sliceCharts`: these are compatible;
* `SurfaceSmoothing.IsProductChart`: the charts of a bicollar;
* `SurfaceSmoothing.exists_productChart`: their existence;
* `SurfaceSmoothing.IsProductChart.contDiffAt`: they are compatible;
* `SurfaceSmoothing.IsProductChart.contMDiffAt_of_flow`: smoothness along a flow.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace SurfaceSmoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as the product of the height and a plane. -/
def heightPlane : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, ⟨v 1, v 2⟩)
      invFun := fun p => !₂[p.1, p.2.re, p.2.im]
      map_add' := fun v w => rfl
      map_smul' := fun r v => Prod.ext rfl (Complex.ext (by simp) (by simp))
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }

theorem heightPlane_fst (v : E3) : (heightPlane v).1 = v 0 := rfl

theorem continuous_heightPlane_fst : Continuous fun v => (heightPlane v).1 :=
  continuous_fst.comp heightPlane.continuous

theorem continuous_heightPlane_snd : Continuous fun v => (heightPlane v).2 :=
  continuous_snd.comp heightPlane.continuous

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The chart `χ` of the set `S` gives the last two coordinates of the chart `φ`, and the first one
vanishes there. -/
def IsSliceChart (φ : OpenPartialHomeomorph M E3) (χ : OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ x ∈ χ.source, (x : M) ∈ φ.source ∧ heightPlane (φ x) = (0, χ x)

namespace IsSliceChart

variable {φ : OpenPartialHomeomorph M E3} {χ : OpenPartialHomeomorph S ℂ}

theorem symm_apply (h : IsSliceChart φ χ) {z : ℂ} (hz : z ∈ χ.target) :
    (χ.symm z : M) = φ.symm (heightPlane.symm (0, z)) := by
  obtain ⟨h1, h2⟩ := h _ (χ.map_target hz)
  rw [χ.right_inv hz] at h2
  rw [← h2, ContinuousLinearEquiv.symm_apply_apply, φ.left_inv h1]

end IsSliceChart

/-- Where a set is given by the vanishing of the first coordinate of a chart, the others give a
chart of it. -/
theorem exists_sliceChart {φ : OpenPartialHomeomorph M E3}
    (h : ∀ y ∈ φ.source, y ∈ S ↔ φ y 0 = 0) {x : S} (hx : (x : M) ∈ φ.source) :
    ∃ χ : OpenPartialHomeomorph S ℂ, x ∈ χ.source ∧ IsSliceChart φ χ := by
  classical
  let T : Set ℂ := {z | heightPlane.symm (0, z) ∈ φ.target}
  have hT : IsOpen T := φ.open_target.preimage (by fun_prop)
  have hmem : ∀ z ∈ T, φ.symm (heightPlane.symm (0, z)) ∈ S := fun z hz => by
    rw [h _ (φ.map_target hz), φ.right_inv hz, ← heightPlane_fst,
      ContinuousLinearEquiv.apply_symm_apply]
  have hval : ∀ y : S, (y : M) ∈ φ.source → heightPlane (φ y) = (0, (heightPlane (φ y)).2) :=
    fun y hy => Prod.ext ((h y hy).1 y.2) rfl
  let inv : ℂ → S := fun z => if hz : z ∈ T then ⟨_, hmem z hz⟩ else x
  have hinv : ∀ z ∈ T, (inv z : M) = φ.symm (heightPlane.symm (0, z)) := fun z hz => by
    simp only [inv, dif_pos hz]
  refine ⟨{ toFun := fun y => (heightPlane (φ y)).2
            invFun := inv
            source := Subtype.val ⁻¹' φ.source
            target := T
            map_source' := fun y hy => ?_
            map_target' := fun z hz => ?_
            left_inv' := fun y hy => Subtype.ext ?_
            right_inv' := fun z hz => ?_
            open_source := φ.open_source.preimage continuous_subtype_val
            open_target := hT
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, hx, fun y hy => ⟨hy, hval y hy⟩⟩
  · show heightPlane.symm (0, (heightPlane (φ y)).2) ∈ φ.target
    rw [← hval y hy, ContinuousLinearEquiv.symm_apply_apply]
    exact φ.map_source hy
  · show (inv z : M) ∈ φ.source
    rw [hinv z hz]
    exact φ.map_target hz
  · have hy' : (heightPlane (φ y)).2 ∈ T := by
      show heightPlane.symm (0, (heightPlane (φ y)).2) ∈ φ.target
      rw [← hval y hy, ContinuousLinearEquiv.symm_apply_apply]
      exact φ.map_source hy
    rw [hinv _ hy', ← hval y hy, ContinuousLinearEquiv.symm_apply_apply, φ.left_inv hy]
  · show (heightPlane (φ (inv z))).2 = z
    rw [hinv z hz, φ.right_inv hz, ContinuousLinearEquiv.apply_symm_apply]
  · exact (continuous_snd.comp heightPlane.continuous).comp_continuousOn
      (φ.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ((φ.continuousOn_symm.comp
      (f := fun z => heightPlane.symm (0, z)) (by fun_prop) fun z hz => hz).congr fun z hz => ?_)
    exact hinv z hz

section Smooth

variable [ChartedSpace E3 M] {φ : OpenPartialHomeomorph M E3} {χ : OpenPartialHomeomorph S ℂ}

/-- The inverse of a slice chart of a smooth chart is a smooth map to the manifold. -/
theorem IsSliceChart.contMDiffAt_symm (h : IsSliceChart φ χ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {x : S} (hx : x ∈ χ.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (χ.symm z : M)) (χ x) := by
  have h1 := χ.map_source hx
  have h2 : heightPlane.symm (0, χ x) = φ x := by
    rw [← (h x hx).2, ContinuousLinearEquiv.symm_apply_apply]
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => φ.symm (heightPlane.symm (0, z))) (χ x) := by
    refine ContMDiffAt.comp (I' := 𝓡 3) (χ x) (g := φ.symm)
      (f := fun z => heightPlane.symm (0, z)) ?_ ?_
    · rw [h2]
      exact contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source (h x hx).1)
    · exact (heightPlane.symm.contDiff.comp (by fun_prop)).contMDiff.contMDiffAt
  exact h3.congr_of_eventuallyEq
    (eventually_of_mem (χ.open_target.mem_nhds h1) fun z hz => h.symm_apply hz)

/-- A slice chart is the restriction of a smooth function. -/
theorem IsSliceChart.contMDiffAt_snd (h : IsSliceChart φ χ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {x : S} (hx : x ∈ χ.source) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (heightPlane (φ y)).2) (x : M) :=
  ContMDiffAt.comp (I' := 𝓡 3) (x : M) (g := fun v => (heightPlane v).2)
    (contDiff_snd.comp heightPlane.contDiff).contMDiff.contMDiffAt
    (contMDiffAt_of_mem_maximalAtlas hφ (h x hx).1)

variable (M S) in
/-- The charts of a set given by the smooth charts of the manifold. -/
def sliceCharts : Set (OpenPartialHomeomorph S ℂ) :=
  {χ | ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, IsSliceChart φ χ}

/-- The slice charts of smooth charts change smoothly into each other. -/
theorem contDiffAt_sliceCharts : ∀ e ∈ sliceCharts M S, ∀ e' ∈ sliceCharts M S, ∀ x ∈ e.source,
    x ∈ e'.source → ContDiffAt ℝ ∞ (e' ∘ e.symm) (e x) := by
  rintro e ⟨φ, hφ, he⟩ e' ⟨φ', hφ', he'⟩ x hx hx'
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (heightPlane (φ' y)).2)
      ((fun z => (e.symm z : M)) (e x)) := by
    simp only [e.left_inv hx]
    exact he'.contMDiffAt_snd hφ' hx'
  refine (contMDiffAt_iff_contDiffAt.1 (h1.comp (e x)
    (he.contMDiffAt_symm hφ hx))).congr_of_eventuallyEq ?_
  filter_upwards [(e.continuousAt_symm (e.map_source hx)).eventually_mem
    (by rw [e.left_inv hx]; exact e'.open_source.mem_nhds hx')] with z hz
  exact (congrArg Prod.snd (he' _ hz).2).symm

end Smooth

section Product

variable {X : Type*} [TopologicalSpace X] {g : X × ℝ → M} {U : Set (X × ℝ)}

/-- The chart `e` gives at the point `g (x, s)` the height `s` and the coordinate `χ x`. -/
def IsProductChart (g : X × ℝ → M) (U : Set (X × ℝ)) (χ : OpenPartialHomeomorph X ℂ)
    (e : OpenPartialHomeomorph M E3) : Prop :=
  ∀ y ∈ e.source, ∃ p ∈ U, p.1 ∈ χ.source ∧ g p = y ∧ heightPlane (e y) = (p.2, χ p.1)

/-- A chart of the surface gives one of the manifold. -/
theorem exists_productChart
    (hM : ∀ y : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), y ∈ ψ.source)
    (hU : IsOpen U) (hg : ContinuousOn g U) (hi : InjOn g U) (χ : OpenPartialHomeomorph X ℂ)
    {p : X × ℝ} (hp : p ∈ U) (hpχ : p.1 ∈ χ.source) :
    ∃ e : OpenPartialHomeomorph M E3, g p ∈ e.source ∧ IsProductChart g U χ e := by
  let c : E3 → X × ℝ := fun v => (χ.symm (heightPlane v).2, (heightPlane v).1)
  let V₀ : Set E3 := {v | (heightPlane v).2 ∈ χ.target}
  have hV₀ : IsOpen V₀ := χ.open_target.preimage continuous_heightPlane_snd
  have hc : ContinuousOn c V₀ :=
    (χ.continuousOn_symm.comp continuous_heightPlane_snd.continuousOn fun v hv => hv).prodMk
      continuous_heightPlane_fst.continuousOn
  have hV : IsOpen (V₀ ∩ c ⁻¹' U) := hc.isOpen_inter_preimage hV₀ hU
  have hci : InjOn c V₀ := fun v hv w hw h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact heightPlane.injective (Prod.ext h2 (χ.symm.injOn hv hw h1))
  have hf : ContinuousOn (g ∘ c) (V₀ ∩ c ⁻¹' U) :=
    hg.comp (hc.mono inter_subset_left) fun v hv => hv.2
  have hfi : InjOn (g ∘ c) (V₀ ∩ c ⁻¹' U) := fun v hv w hw h =>
    hci hv.1 hw.1 (hi hv.2 hw.2 h)
  have hVc : ∀ v : ↥(V₀ ∩ c ⁻¹' U), ∃ φ : OpenPartialHomeomorph ↥(V₀ ∩ c ⁻¹' U)
      (EuclideanSpace ℝ (Fin 3)), v ∈ φ.source := fun v =>
    ⟨(⟨_, hV⟩ : TopologicalSpace.Opens E3).openPartialHomeomorphSubtypeCoe ⟨v⟩, mem_univ v⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hfi.toPartialEquiv _ _) hf
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts hVc hM hf.domRestrict
      hfi.injective) hV
  have hpv : c (heightPlane.symm (p.2, χ p.1)) = p := by
    simp only [c, ContinuousLinearEquiv.apply_symm_apply, χ.left_inv hpχ]
  have hpV : heightPlane.symm (p.2, χ p.1) ∈ V₀ ∩ c ⁻¹' U := by
    refine ⟨?_, ?_⟩
    · simpa [V₀] using χ.map_source hpχ
    · rw [mem_preimage, hpv]
      exact hp
  refine ⟨e.symm, ⟨_, hpV, congrArg g hpv⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have h1 : e.symm (e v) = v := e.left_inv hv
  refine ⟨c v, hv.2, χ.map_target hv.1, rfl, ?_⟩
  show heightPlane (e.symm (e v)) = _
  rw [h1]
  exact Prod.ext rfl (χ.right_inv hv.1).symm

namespace IsProductChart

variable {χ : OpenPartialHomeomorph X ℂ} {e : OpenPartialHomeomorph M E3}

theorem mem_source (h : IsProductChart g U χ e) (hi : InjOn g U) {p : X × ℝ} (hp : p ∈ U)
    (he : g p ∈ e.source) : p.1 ∈ χ.source ∧ heightPlane (e (g p)) = (p.2, χ p.1) := by
  obtain ⟨p', hp', h1, h2, h3⟩ := h _ he
  obtain rfl := hi hp' hp h2
  exact ⟨h1, h3⟩

/-- The charts of a bicollar given by compatible charts of the surface are compatible. -/
theorem contDiffAt (h : IsProductChart g U χ e) {χ' : OpenPartialHomeomorph X ℂ}
    {e' : OpenPartialHomeomorph M E3} (h' : IsProductChart g U χ' e') (hi : InjOn g U)
    (hχ : ∀ x ∈ χ.source, x ∈ χ'.source → ContDiffAt ℝ ∞ (χ' ∘ χ.symm) (χ x)) {y : M}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) : ContDiffAt ℝ ∞ (e' ∘ e.symm) (e y) := by
  obtain ⟨p, hp, hpχ, rfl, hpe⟩ := h y hy
  have h1 : ContDiffAt ℝ ∞ (χ' ∘ χ.symm) (heightPlane (e (g p))).2 := by
    rw [hpe]
    exact hχ _ hpχ (h'.mem_source hi hp hy').1
  have h2 : ContDiffAt ℝ ∞ (fun v : E3 => heightPlane.symm ((heightPlane v).1,
      (χ' ∘ χ.symm) (heightPlane v).2)) (e (g p)) :=
    heightPlane.symm.contDiff.contDiffAt.comp _
      ((contDiff_fst.comp heightPlane.contDiff).contDiffAt.prodMk
        (ContDiffAt.comp (f := fun v : E3 => (heightPlane v).2) _ h1
          (contDiff_snd.comp heightPlane.contDiff).contDiffAt))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hy),
    (e.continuousAt_symm (e.map_source hy)).eventually_mem
      (by rw [e.left_inv hy]; exact e'.open_source.mem_nhds hy')] with v hv hv'
  obtain ⟨q, hq, h3, h4, h5⟩ := h _ (e.map_target hv)
  rw [e.right_inv hv] at h5
  rw [← h4] at hv'
  rw [comp_apply, comp_apply, h5, χ.left_inv h3, ← h4, ← (h'.mem_source hi hq hv').2,
    ContinuousLinearEquiv.symm_apply_apply]

variable [ChartedSpace E3 M]

/-- Where a bicollar follows a smooth flow, a smooth chart of the surface gives a smooth one. -/
theorem contMDiffAt_of_flow {g : S × ℝ → M} {U : Set (S × ℝ)} {χ χ' : OpenPartialHomeomorph S ℂ}
    (h : IsProductChart g U χ e) (hi : InjOn g U) {φ : OpenPartialHomeomorph M E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hχ' : IsSliceChart φ χ') {p : S × ℝ} (hp : p ∈ U)
    (hpe : g p ∈ e.source) (hpχ' : p.1 ∈ χ'.source) (h₁ : ContDiffAt ℝ ∞ (χ ∘ χ'.symm) (χ' p.1))
    (h₂ : ContDiffAt ℝ ∞ (χ' ∘ χ.symm) (χ p.1)) {f : M → ℝ} {Θ : ℝ → M → M}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2) {μ : ℝ} (hμ : μ ≠ 0)
    (hflow : ∀ᶠ q in 𝓝 p, g q = Θ (μ * q.2) q.1 ∧ f (g q) = μ * q.2 ∧
      Θ (-(μ * q.2)) (g q) = q.1) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ e (g p) ∧ ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ e.symm (e (g p)) := by
  obtain ⟨hpχ, hpe'⟩ := h.mem_source hi hp hpe
  -- the point of the surface and the height depend continuously on the point of the manifold
  let c : E3 → S × ℝ := fun v => (χ.symm (heightPlane v).2, (heightPlane v).1)
  have hcp : c (e (g p)) = p := by simp only [c, hpe', χ.left_inv hpχ]
  have hc : ContinuousAt c (e (g p)) := by
    refine ContinuousAt.prodMk ?_ continuous_heightPlane_fst.continuousAt
    refine ContinuousAt.comp (g := χ.symm) (f := fun v => (heightPlane v).2) ?_
      continuous_heightPlane_snd.continuousAt
    rw [hpe']
    exact χ.continuousAt_symm (χ.map_source hpχ)
  have hev : ∀ᶠ v in 𝓝 (e (g p)), ((g (c v) = Θ (μ * (c v).2) (c v).1 ∧
      f (g (c v)) = μ * (c v).2 ∧ Θ (-(μ * (c v).2)) (g (c v)) = (c v).1) ∧
      (c v).1 ∈ χ'.source) ∧ v ∈ e.target :=
    (hc.eventually (by
      rw [hcp]
      exact hflow.and (continuous_fst.continuousAt.eventually_mem
        (χ'.open_source.mem_nhds hpχ')))).and (e.open_target.mem_nhds (e.map_source hpe))
  have hcv : ∀ v ∈ e.target, g (c v) = e.symm v ∧ (c v).1 ∈ χ.source ∧
      heightPlane v = ((c v).2, χ (c v).1) := fun v hv => by
    obtain ⟨q, -, h3, h4, h5⟩ := h _ (e.map_target hv)
    rw [e.right_inv hv] at h5
    have : c v = q := by simp only [c, h5, χ.left_inv h3]
    rw [this]
    exact ⟨h4, h3, h5⟩
  obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := hev.self_of_nhds.1
  rw [hcp] at hp1 hp2 hp3
  constructor
  · have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => Θ (-f y) y) (g p) :=
      (hΘ.comp (hf.neg.prodMk contMDiff_id)).contMDiffAt
    have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞
        ((fun y => (heightPlane (φ y)).2) ∘ fun y => Θ (-f y) y) (g p) :=
      ContMDiffAt.comp (g p) (by
        rw [hp2, hp3]
        exact hχ'.contMDiffAt_snd hφ hpχ') h3
    have h5 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ((χ ∘ χ'.symm) ∘
        (fun y => (heightPlane (φ y)).2) ∘ fun y => Θ (-f y) y) (g p) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g p) (by
        rw [comp_apply, hp2, hp3, (hχ' _ hpχ').2]
        exact h₁.contMDiffAt) h4
    have h6 : ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ (fun y => heightPlane.symm (μ⁻¹ * f y, ((χ ∘ χ'.symm) ∘
        (fun y => (heightPlane (φ y)).2) ∘ fun y => Θ (-f y) y) y)) (g p) :=
      heightPlane.symm.contDiff.contMDiff.contMDiffAt.comp _
        ((contMDiffAt_const.mul hf.contMDiffAt).prodMk_space h5)
    refine h6.congr_of_eventuallyEq ?_
    filter_upwards [(e.continuousAt hpe).eventually hev, e.open_source.mem_nhds hpe]
      with y ⟨⟨⟨h7, h8, h9⟩, h10⟩, hy⟩ hy'
    obtain ⟨h11, h12, h13⟩ := hcv _ hy
    rw [e.left_inv hy'] at h11
    rw [h11] at h8 h9
    rw [comp_apply, comp_apply, comp_apply, h8, h9, (hχ' _ h10).2, χ'.left_inv h10,
      inv_mul_cancel_left₀ hμ, ← h13, ContinuousLinearEquiv.symm_apply_apply]
  · have hpe2 : (heightPlane (e (g p))).2 = χ p.1 := by rw [hpe']
    have h3 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) ∞ (fun v : E3 => (χ' ∘ χ.symm) (heightPlane v).2)
        (e (g p)) :=
      (ContDiffAt.comp (f := fun v : E3 => (heightPlane v).2) (e (g p)) (by rwa [hpe2])
        (contDiff_snd.comp heightPlane.contDiff).contDiffAt).contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞
        ((fun z => (χ'.symm z : M)) ∘ fun v : E3 => (χ' ∘ χ.symm) (heightPlane v).2) (e (g p)) :=
      ContMDiffAt.comp (e (g p)) (by
        rw [hpe2, comp_apply, χ.left_inv hpχ]
        exact hχ'.contMDiffAt_symm hφ hpχ') h3
    have h5 : ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (fun v : E3 => Θ (μ * (heightPlane v).1)
        (((fun z => (χ'.symm z : M)) ∘ fun v : E3 => (χ' ∘ χ.symm) (heightPlane v).2) v))
        (e (g p)) :=
      hΘ.contMDiffAt.comp (e (g p)) (ContMDiffAt.prodMk
        (contDiff_const.mul (contDiff_fst.comp heightPlane.contDiff)).contMDiff.contMDiffAt h4)
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hev] with v ⟨⟨⟨h7, h8, h9⟩, h10⟩, hv⟩
    rw [← (hcv v hv).1, h7]
    exact congrArg (fun x : S => Θ (μ * (heightPlane v).1) x) (χ'.left_inv h10).symm

end IsProductChart

end Product

end SurfaceSmoothing
