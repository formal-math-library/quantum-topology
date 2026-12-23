/-
Compactly supported families of a space carried into a manifold by a chart.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Families implanted by a chart

A family of homeomorphisms of the target of a chart which are the identity outside a compact
subset of the image of the chart gives an isotopy of the space which is the identity outside a
compact subset of the domain.  The chart need only be topological.

* `TopologicalFour.exists_chartFamily`: the implanted isotopy.
-/

open Set Function
open scoped Topology

namespace TopologicalFour

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E]

omit [TopologicalSpace X] [T2Space X] [TopologicalSpace E] in
/-- A bijection which is the identity outside a set keeps every larger set. -/
theorem mapsTo_of_eq_of_notMem {f : E → E} (hf : Injective f) {C V : Set E} (hCV : C ⊆ V)
    (h : ∀ z ∉ C, f z = z) : MapsTo f V V := fun z hz => by
  by_cases hzC : f z ∈ C
  · exact hCV hzC
  · rwa [hf (h _ hzC)]

/-- A jointly continuous family which is the identity outside a compact subset of the image of a
chart, read in the chart and extended by the identity, is jointly continuous. -/
theorem continuous_uncurry_chartFamily (e : OpenPartialHomeomorph X E) {C : Set E}
    (hC : IsCompact C) (hCe : C ⊆ e.target) {Θ : ℝ → E → E} (hΘ : Continuous (uncurry Θ))
    (hinj : ∀ t, Injective (Θ t)) (hid : ∀ t, ∀ z ∉ C, Θ t z = z) [∀ x, Decidable (x ∈ e.source)] :
    Continuous (uncurry fun t x => if x ∈ e.source then e.symm (Θ t (e x)) else x) := by
  have hK : IsClosed (e.symm '' C) :=
    (hC.image_of_continuousOn (e.continuousOn_symm.mono hCe)).isClosed
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ e.source
  · have hmaps : ∀ t, ∀ x ∈ e.source, Θ t (e x) ∈ e.target := fun t x hx =>
      mapsTo_of_eq_of_notMem (hinj t) hCe (hid t) (e.map_source hx)
    have hcont : ContinuousOn (fun q : ℝ × X => e.symm (Θ q.1 (e q.2))) (univ ×ˢ e.source) :=
      e.continuousOn_symm.comp (hΘ.comp_continuousOn
        (continuousOn_fst.prodMk (e.continuousOn.comp continuousOn_snd fun q hq => hq.2)))
        fun q hq => hmaps q.1 q.2 hq.2
    refine (hcont.continuousAt
      ((isOpen_univ.prod e.open_source).mem_nhds ⟨trivial, hp⟩)).congr ?_
    filter_upwards [(isOpen_univ.prod e.open_source).mem_nhds
      (show p ∈ univ ×ˢ e.source from ⟨trivial, hp⟩)] with q hq
    simp [uncurry, hq.2]
  · have hpK : p.2 ∉ e.symm '' C := fun h => hp (by
      obtain ⟨z, hz, hzp⟩ := h
      exact hzp ▸ e.map_target (hCe hz))
    refine continuousAt_snd.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
      (show p ∈ Prod.snd ⁻¹' (e.symm '' C)ᶜ from hpK)] with q hq
    by_cases hqs : q.2 ∈ e.source
    · have hqC : e q.2 ∉ C := fun h => hq ⟨e q.2, h, e.left_inv hqs⟩
      simp [uncurry, hqs, hid q.1 _ hqC]
    · simp [uncurry, hqs]

/-- **A family implanted by a chart.**  A family `Θ` of homeomorphisms of `E`, given with its
inverse, both jointly continuous and the identity outside a compact subset `C` of the image of
the chart `e`, gives homeomorphisms `H t` of `X`, jointly continuous, which are the identity
outside the compact preimage of `C` and are `Θ t` read in the chart. -/
theorem exists_chartFamily (e : OpenPartialHomeomorph X E) {C : Set E} (hC : IsCompact C)
    (hCe : C ⊆ e.target) {Θ Θ' : ℝ → E → E} (hΘ : Continuous (uncurry Θ))
    (hΘ' : Continuous (uncurry Θ')) (hinv : ∀ t z, Θ' t (Θ t z) = z ∧ Θ t (Θ' t z) = z)
    (hid : ∀ t, ∀ z ∉ C, Θ t z = z) :
    ∃ H : ℝ → X ≃ₜ X, Continuous (uncurry fun t x => H t x) ∧
      (∀ t, ∀ x ∉ e.symm '' C, H t x = x) ∧
      (∀ t, ∀ x ∈ e.source, H t x ∈ e.source ∧ e (H t x) = Θ t (e x)) ∧
      ∀ t, Θ t = id → ∀ x, H t x = x := by
  classical
  have hinj : ∀ t, Injective (Θ t) := fun t => LeftInverse.injective fun z => (hinv t z).1
  have hinj' : ∀ t, Injective (Θ' t) := fun t => LeftInverse.injective fun z => (hinv t z).2
  have hid' : ∀ t, ∀ z ∉ C, Θ' t z = z := fun t z hz => by
    conv_lhs => rw [← hid t z hz]
    exact (hinv t z).1
  let F : (ℝ → E → E) → ℝ → X → X := fun Ψ t x =>
    if x ∈ e.source then e.symm (Ψ t (e x)) else x
  have hm : ∀ t, MapsTo (Θ t) e.target e.target := fun t =>
    mapsTo_of_eq_of_notMem (hinj t) hCe (hid t)
  have hm' : ∀ t, MapsTo (Θ' t) e.target e.target := fun t =>
    mapsTo_of_eq_of_notMem (hinj' t) hCe (hid' t)
  have key : ∀ (Ψ Ψ' : ℝ → E → E), (∀ t, MapsTo (Ψ t) e.target e.target) →
      (∀ t z, Ψ' t (Ψ t z) = z) → ∀ t x, F Ψ' t (F Ψ t x) = x := fun Ψ Ψ' hΨ hΨΨ t x => by
    by_cases hx : x ∈ e.source
    · simp only [F, hx, if_true, e.map_target (hΨ t (e.map_source hx)),
        e.right_inv (hΨ t (e.map_source hx)), hΨΨ, e.left_inv hx]
    · simp [F, hx]
  have hc := continuous_uncurry_chartFamily e hC hCe hΘ hinj hid
  have hc' := continuous_uncurry_chartFamily e hC hCe hΘ' hinj' hid'
  refine ⟨fun t =>
    { toFun := F Θ t
      invFun := F Θ' t
      left_inv := key Θ Θ' hm (fun t z => (hinv t z).1) t
      right_inv := key Θ' Θ hm' (fun t z => (hinv t z).2) t
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hc'.comp (continuous_const.prodMk continuous_id) }, hc,
    fun t x hx => ?_, fun t x hx => ?_, fun t ht x => ?_⟩
  · by_cases hxs : x ∈ e.source
    · have hxC : e x ∉ C := fun h => hx ⟨e x, h, e.left_inv hxs⟩
      show F Θ t x = x
      simp [F, hxs, hid t _ hxC]
    · show F Θ t x = x
      simp [F, hxs]
  · show F Θ t x ∈ e.source ∧ e (F Θ t x) = Θ t (e x)
    simp only [F, hx, if_true]
    exact ⟨e.map_target (hm t (e.map_source hx)), e.right_inv (hm t (e.map_source hx))⟩
  · show F Θ t x = x
    by_cases hxs : x ∈ e.source <;> simp [F, hxs, ht]

end TopologicalFour
