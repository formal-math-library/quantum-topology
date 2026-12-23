/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PuncturedDisc
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.PlanarSign
import Canon.Surface.PeripheralAround

/-!
# A chart at the puncture of a loop around it

An injective loop around a puncture bounds an embedded closed disc with the puncture inside.  The
open disc is a chart centred at the puncture without any other puncture, and in the punctured
disc the loop is homotopic to the unit circle of the chart or to its reverse.

## Main statements

* `Surface.isOpenEmbedding_of_injective_of_isPlanarAt`: invariance of domain for surfaces.
* `Surface.IsPeripheralLoopAround.exists_chart_homotopic`: the chart and the homotopy.
-/

open Topology Set Metric Function

noncomputable section

namespace Surface

/-- **Invariance of domain for surfaces.**  A continuous injective map of the plane into a space
all of whose points are planar is an open embedding. -/
theorem isOpenEmbedding_of_injective_of_isPlanarAt {M : Type*} [TopologicalSpace M]
    (hM : ∀ x : M, IsPlanarAt x) {E : ℂ → M} (hc : Continuous E) (hinj : Injective E) :
    IsOpenEmbedding E := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj fun O hO => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e, he, he0⟩ := (hM (E z)).exists_isOpenEmbedding
  let W : Set ℂ := O ∩ E ⁻¹' range e
  have hW : IsOpen W := hO.inter (he.isOpen_range.preimage hc)
  let G : ℂ → EuclideanSpace ℝ (Fin 2) := Function.invFun e ∘ E
  have hGe : ∀ w ∈ W, e (G w) = E w := fun w hw => Function.invFun_eq hw.2
  have hGc : ContinuousOn G W := by
    rw [continuousOn_iff_continuous_domRestrict, he.isEmbedding.continuous_iff]
    exact (hc.comp continuous_subtype_val).congr fun w => (hGe _ w.2).symm
  have hopen : IsOpen (G '' W) :=
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two Complex.finrank_real_complex
      finrank_euclideanSpace_fin hW hGc fun a ha b hb h =>
        hinj (by rw [← hGe a ha, ← hGe b hb, h])
  refine Filter.mem_of_superset ((he.isOpenMap _ hopen).mem_nhds
    ⟨G z, ⟨z, ⟨hz, 0, he0⟩, rfl⟩, hGe z ⟨hz, 0, he0⟩⟩) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨w, hw.1, (hGe w hw).symm⟩

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- **A chart for a loop around a puncture.**  An injective loop around the puncture `v` is
homotopic, possibly after reversal, to the unit circle of a chart centred at `v` that has no
other puncture. -/
theorem IsPeripheralLoopAround.exists_chart_homotopic (hM : ∀ x : Sbar, IsPlanarAt x)
    [T2Space Sbar] {ι : S → Sbar} (hι : IsEmbedding ι) {v : Sbar} {γ : C(Circle, S)}
    (hγ : Injective γ) (h : IsPeripheralLoopAround (range ι)ᶜ v (ι '' range γ)) :
    ∃ (E : ℂ → Sbar) (c : C(Circle, S)), IsOpenEmbedding E ∧ E 0 = v ∧
      (∀ z ≠ 0, E z ∈ range ι) ∧ (∀ z : Circle, ι (c z) = E z) ∧
      (γ.Homotopic c ∨ γ.Homotopic (c.comp Circle.invMap)) := by
  obtain ⟨hv, f, hf, hfC, ⟨z₀, hz₀, rfl⟩, hsub⟩ := h
  have hz₀' : ‖(z₀ : ℂ)‖ < 1 := hz₀
  have hneg : ‖-(z₀ : ℂ)‖ < 1 := by rwa [norm_neg]
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  -- the disc with its centre at the puncture
  let F : closedBall (0 : ℂ) 1 → Sbar := fun z => f ⟨PuncturedDisc.moebius z₀ z,
    mem_closedBall_zero_iff.2 (PuncturedDisc.norm_moebius_le_one hz₀' (hle z))⟩
  have hFc : Continuous F := hf.continuous.comp (Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (PuncturedDisc.continuousOn_moebius hz₀')) _)
  have hFi : Injective F := fun a b hab => by
    have e := congrArg (fun z : closedBall (0 : ℂ) 1 => PuncturedDisc.moebius (-(z₀ : ℂ)) z)
      (hf.injective hab)
    simp only [PuncturedDisc.moebius_neg_moebius hz₀' (hle _)] at e
    exact Subtype.ext e
  have hF0 : ∀ z, F z = f z₀ ↔ (z : ℂ) = 0 := fun z => by
    rw [← PuncturedDisc.moebius_eq_iff hz₀' (hle z)]
    exact hf.injective.eq_iff.trans Subtype.ext_iff
  have hFS : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ 0 → F z ∈ range ι := fun z hz => by
    by_contra h
    exact hz ((hF0 z).1 (hsub ⟨mem_range_self _, h⟩))
  -- the punctured closed disc in the surface
  let P : Set ℂ := closedBall 0 1 \ {0}
  let k : C(P, S) := ⟨fun z => hι.toHomeomorph.symm ⟨F ⟨z, z.2.1⟩, hFS _ z.2.2⟩,
    hι.toHomeomorph.symm.continuous.comp ((hFc.comp (by fun_prop :
      Continuous fun z : P => (⟨z, z.2.1⟩ : closedBall (0 : ℂ) 1))).subtype_mk _)⟩
  have hk : ∀ z, ι (k z) = F ⟨z, z.2.1⟩ := fun z =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
  have hmem : ∀ (t : unitInterval) (z : Circle), (1 - (t : ℝ) / 2) * (z : ℂ) ∈ P := fun t z => by
    have h1 := t.2.1
    have h2 := t.2.2
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one]
      norm_cast
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    · rcases mul_eq_zero.1 (mem_singleton_iff.1 h) with h | h
      · norm_cast at h
        linarith
      · exact Circle.coe_ne_zero z h
  let H : C(unitInterval × Circle, S) :=
    k.comp ⟨fun q => ⟨(1 - (q.1 : ℝ) / 2) * (q.2 : ℂ), by exact_mod_cast hmem q.1 q.2⟩,
      by fun_prop⟩
  let c : C(Circle, S) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  let d : C(Circle, S) := H.comp ⟨fun z => (0, z), by fun_prop⟩
  have hdc : d.Homotopic c := ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩
  -- the loop and the boundary circle differ by a homeomorphism of the circle
  have hmemC : ∀ z, γ z ∈ range d := fun z => by
    obtain ⟨u, hu, hue⟩ := hfC.symm.subset (mem_image_of_mem ι (mem_range_self z))
    have hu1 : ‖PuncturedDisc.moebius (-(z₀ : ℂ)) u‖ = 1 :=
      (PuncturedDisc.norm_moebius_eq_one_iff hneg (hle u)).2 hu
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hu1⟩, hι.injective ?_⟩
    refine ((hk _).trans ?_).trans hue
    refine congrArg f (Subtype.ext ?_)
    have := PuncturedDisc.moebius_neg_moebius hneg (hle u)
    rw [neg_neg] at this
    simpa using this
  have hdi : Injective d := fun a b hab => by
    have e := congrArg ι hab
    simp only [d, H, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hk] at e
    exact Circle.ext (by simpa using congrArg Subtype.val (hFi e))
  have hde : IsEmbedding d :=
    IsEmbedding.of_comp d.continuous hι.continuous
      (((hι.continuous.comp d.continuous).isClosedEmbedding (hι.injective.comp hdi)).isEmbedding)
  let h : Circle → Circle := fun z => hde.toHomeomorph.symm ⟨γ z, hmemC z⟩
  have hh : Continuous h := hde.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)
  have hdh : ∀ z, d (h z) = γ z := fun z =>
    congrArg Subtype.val (hde.toHomeomorph.apply_symm_apply _)
  have hsurj : range γ = range d := by
    refine (range_subset_iff.2 hmemC).antisymm ?_
    rintro _ ⟨z, rfl⟩
    have hzC : ι (d z) ∈ ι '' range γ := by
      rw [← hfC]
      refine ⟨⟨PuncturedDisc.moebius z₀ z, mem_closedBall_zero_iff.2
        (PuncturedDisc.norm_moebius_le_one hz₀' (Circle.norm_coe z).le)⟩,
        (PuncturedDisc.norm_moebius_eq_one_iff hz₀' (Circle.norm_coe z).le).2
          (Circle.norm_coe z), ?_⟩
      simp [d, H, hk, F]
    obtain ⟨y, hy, e⟩ := hzC
    rwa [← hι.injective e]
  have hhb : Bijective h := ⟨fun a b hab => hγ (by rw [← hdh a, ← hdh b, hab]), fun u => by
    obtain ⟨z, hz⟩ := hsurj.symm.subset (mem_range_self u)
    exact ⟨z, hdi (by rw [hdh, hz])⟩⟩
  let θ : Circle ≃ₜ Circle :=
    hh.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hhb)
  have hγd : γ = d.comp (θ : C(Circle, Circle)) := ContinuousMap.ext fun z => (hdh z).symm
  -- the chart
  let φ : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(1 / (1 + ‖z‖) : ℝ) * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith⟩
  have hφc : Continuous φ := Continuous.subtype_mk ((Complex.continuous_ofReal.comp
    (continuous_const.div (by fun_prop) fun z => by positivity)).mul continuous_id) _
  have hφi : Injective φ := fun a b hab => by
    have e := congrArg Subtype.val hab
    have en := congrArg (‖·‖) e
    simp only [φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (show (0 : ℝ) ≤ 1 / (1 + ‖a‖) by positivity), Real.norm_of_nonneg
      (show (0 : ℝ) ≤ 1 / (1 + ‖b‖) by positivity)] at en
    field_simp at en
    have hab' : ‖a‖ = ‖b‖ := by linarith
    simp only [φ, hab'] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) e
  refine ⟨fun z => F (φ z), c, isOpenEmbedding_of_injective_of_isPlanarAt hM (hFc.comp hφc)
    (hFi.comp hφi), (hF0 _).2 (by simp [φ]), fun z hz => hFS _ fun h => ?_, fun z => ?_, ?_⟩
  · rcases mul_eq_zero.1 h with h | h
    · have hpos : (0 : ℝ) < 1 / (1 + ‖z‖) := by positivity
      exact hpos.ne' (Complex.ofReal_eq_zero.1 h)
    · exact hz h
  · simp only [c, H, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hk]
    refine congrArg F (Subtype.ext ?_)
    simp [φ]
    rw [Circle.norm_coe]
    norm_num
  · have hid := Circle.degree_id
    have hinv := Circle.degree_invMap_comp (ContinuousMap.id Circle)
    rw [hid, ContinuousMap.comp_id] at hinv
    rcases Circle.degree_homeomorph θ with hd | hd
    · left
      have hom : (θ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) :=
        Circle.homotopic_of_degree_eq (hd.trans hid.symm)
      have h₁ := ContinuousMap.Homotopic.comp hdc hom
      rw [ContinuousMap.comp_id, ← hγd] at h₁
      exact h₁
    · right
      have hom : (θ : C(Circle, Circle)).Homotopic Circle.invMap :=
        Circle.homotopic_of_degree_eq (hd.trans hinv.symm)
      have h₁ := ContinuousMap.Homotopic.comp hdc hom
      rw [← hγd] at h₁
      exact h₁

end Surface
