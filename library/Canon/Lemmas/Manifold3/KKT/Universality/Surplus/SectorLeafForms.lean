/-
The sector forms of the leaves on the planar model of a Y-graph.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.LeafPair
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Model
import Canon.Lemmas.Manifold3.KKT.Universality.Surplus.LeafSector

/-!
# The sector forms on the planar model

Read on the planar model of a Y-graph without twists, the leaf forms supported in sectors are
one-forms with periods one around their own holes and zero around the others.  So they may serve
as the leaf forms of the normal form of a propagator.

## Main results

* `Manifold3.KKT.NormalForm.isLeafForms_sectorForm`: they are leaf forms.
* `Manifold3.KKT.NormalForm.leafWinding_planeMap`: the winding functions of the leaves in the
  model.
* `Manifold3.KKT.NormalForm.angularForm_leafWinding_planeMap`: the forms in the model.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Clasper
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold3.KKT.NormalForm

open Node (sectorCone sectorTurn leafWinding)

/-- The winding function of the sector at the slot `k` on the planar model. -/
def sectorWinding (k : Fin 3) (p : ℝ × ℂ) : ℂ := sectorTurn (leafCoord false k p).2

/-- Its angular form. -/
def sectorForm (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ :=
  (2 * π)⁻¹ • (Complex.imCLM ∘L
    (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (sectorWinding k p)) ∘L
      fderiv ℝ (sectorWinding k) p))

/-- On the model the cone of a leaf lies in the strip of its slot. -/
theorem mem_farStrip_of_mem_sectorCone {k : Fin 3} {p : ℝ × ℂ} (hp : p ∈ planeModel)
    (hc : (leafCoord false k p).2 ∈ sectorCone) : p ∈ farStrip k := by
  have hc' : 8 * |(leafCoord false k p).2.im| ≤ -(leafCoord false k p).2.re := hc
  have h1 : (leafCoord false k p).2 = (26 / 5 : ℂ) - (starRingEnd ℂ) (slotDir k) * p.2 := by
    simp [leafCoord, stdFlip]
  rw [h1, Complex.sub_re, Complex.sub_im, show (26 / 5 : ℂ).re = 26 / 5 by norm_num,
    show (26 / 5 : ℂ).im = 0 by norm_num, zero_sub, abs_neg, neg_sub] at hc'
  change 8 * |slotIm k p.2| ≤ slotRe k p.2 - 26 / 5 at hc'
  have hge : 26 / 5 ≤ slotRe k p.2 := by linarith [abs_nonneg (slotIm k p.2)]
  obtain ⟨⟨hh, hn | ⟨j, a, b, c⟩⟩, hr⟩ := hp
  · have hle : slotRe k p.2 ≤ ‖p.2‖ := by
      rw [norm_eq_slot k p.2]
      exact Complex.re_le_norm _
    linarith
  · rcases eq_or_ne j k with rfl | hjk
    · exact ⟨hh, by linarith, b, c, hr j⟩
    · obtain ⟨s, hs, h2, -⟩ := slot_coords_of_ne hjk p.2
      rw [abs_lt] at c
      have h3 : Real.sqrt 3 < 7 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rcases hs with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 3]

/-- The leaf coordinate misses the axis of its hole on the model. -/
theorem leafCoord_ne_zero {k : Fin 3} {p : ℝ × ℂ} (hp : p ∈ planeModel) :
    (leafCoord false k p).2 ≠ 0 := by
  intro e
  have h1 : (leafCoord false k p).2 = (26 / 5 : ℂ) - (starRingEnd ℂ) (slotDir k) * p.2 := by
    simp [leafCoord, stdFlip]
  have h2 := hp.2 k
  rw [norm_sub_leafCentre, norm_sub_rev] at h2
  rw [h1] at e
  push_cast at h2
  rw [e, norm_zero] at h2
  linarith

theorem contDiffAt_sectorWinding (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ planeModel) :
    ContDiffAt ℝ ∞ (sectorWinding k) p :=
  (Node.contDiffAt_sectorTurn (leafCoord_ne_zero hp)).comp p
    (contDiffAt_snd.comp p (contDiff_leafCoord false k).contDiffAt)

theorem norm_sectorWinding (k : Fin 3) (p : ℝ × ℂ) : ‖sectorWinding k p‖ = 1 :=
  Node.norm_sectorTurn _

/-- On the model, outside the strip of the slot, the function is one nearby. -/
theorem sectorWinding_eventually_eq_one {k : Fin 3} {p : ℝ × ℂ} (hp : p ∈ planeModel)
    (hk : p ∉ farStrip k) : sectorWinding k =ᶠ[𝓝 p] fun _ => 1 := by
  have hc : (leafCoord false k p).2 ∉ sectorCone := fun h =>
    hk (mem_farStrip_of_mem_sectorCone hp h)
  filter_upwards [(Node.isClosed_sectorCone.isOpen_compl.preimage
    (continuous_snd.comp (contDiff_leafCoord false k).continuous)).mem_nhds hc] with q hq
  exact Node.sectorTurn_eq_one hq


/-- **The sector forms are leaf forms.** -/
theorem isLeafForms_sectorForm : IsLeafForms sectorForm where
  smooth k p hp := by
    have h := contDiffAt_sectorWinding k hp
    refine ((contDiffAt_const (c := Complex.imCLM)).clm_comp
      (ContDiffAt.clm_comp ?_ (h.fderiv_right (by simp)))).const_smul (2 * π)⁻¹
    exact (ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp p
      (Complex.conjCLE.contDiff.contDiffAt.comp p h)
  potential k p hp := by
    set W := sectorWinding k
    have hne : W p ≠ 0 := fun e => by
      have := norm_sectorWinding k p
      rw [show sectorWinding k p = 0 from e, norm_zero] at this
      exact zero_ne_one this
    refine ⟨fun q => (2 * π)⁻¹ * (Complex.log (W q / W p)).im, ?_⟩
    have hc : ContinuousAt (fun q => W q / W p) p :=
      (contDiffAt_sectorWinding k hp).continuousAt.div_const _
    filter_upwards [isOpen_planeModel.mem_nhds hp, hc.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self hne]; exact Complex.one_mem_slitPlane))]
      with q hq hs
    have hd := ((contDiffAt_sectorWinding k hq).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun y => W y / W p) ((W p)⁻¹ • fderiv ℝ W q) q := by
      simpa only [div_eq_mul_inv] using hd.mul_const (W p)⁻¹
    refine (((Complex.imCLM.hasFDerivAt.comp q
      ((Complex.hasStrictFDerivAt_log_real hs).hasFDerivAt.comp q h1))).const_mul
      (2 * π)⁻¹).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have hq1 : W q ≠ 0 := fun e => by
      have := norm_sectorWinding k q
      rw [show sectorWinding k q = 0 from e, norm_zero] at this
      exact zero_ne_one this
    have hinv : (starRingEnd ℂ) (W q) = (W q)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq,
        show ‖W q‖ = 1 from norm_sectorWinding k q]
      simp
    show (2 * π)⁻¹ * (((W q / W p)⁻¹ • ((W p)⁻¹ • fderiv ℝ W q v)) : ℂ).im =
      (2 * π)⁻¹ * ((starRingEnd ℂ) (W q) * fderiv ℝ W q v).im
    rw [hinv, smul_eq_mul, smul_eq_mul]
    congr 2
    field_simp
  period k a := by
    set γ : ℝ → ℝ × ℂ := fun s => leafLoop a (s / (2 * π)) with hγdef
    have hγ : ContDiff ℝ ∞ γ := (contDiff_loop _ _).comp (contDiff_id.div_const _)
    have hmem : ∀ s, γ s ∈ farStrip a := fun s => leafLoop_mem_farStrip a _
    have key : (∫ u in (0 : ℝ)..1, sectorForm k (leafLoop a u) (deriv (leafLoop a) u)) =
        Manifold.loopIntegral γ (Manifold.angularForm 𝓘(ℝ, ℝ × ℂ) (sectorWinding k)) := by
      set G : ℝ → ℝ := fun u => sectorForm k (leafLoop a u) (deriv (leafLoop a) u)
      have hG : ∀ s : ℝ, Manifold.angularForm 𝓘(ℝ, ℝ × ℂ) (sectorWinding k) (γ s)
          ![mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) γ s (1 : ℝ)] = (2 * π)⁻¹ * G (s / (2 * π)) := by
        intro s
        have h2 : HasDerivAt γ ((2 * π)⁻¹ • deriv (leafLoop a) (s / (2 * π))) s := by
          have := (((contDiff_loop (leafCentre a) (-slotDir a)).differentiable (by simp))
            (s / (2 * π))).hasDerivAt.scomp s ((hasDerivAt_id s).div_const (2 * π))
          simpa [hγdef, Function.comp_def, leafLoop] using this
        rw [mfderiv_eq_fderiv]
        refine (congrArg (fun w : ℝ × ℂ =>
          Manifold.angularForm 𝓘(ℝ, ℝ × ℂ) (sectorWinding k) (γ s) ![w])
          (fderiv_apply_one_eq_deriv.trans h2.deriv)).trans ?_
        unfold Manifold.angularForm
        rw [mfderiv_eq_fderiv]
        exact (sectorForm k (γ s)).map_smul (2 * π)⁻¹ _
      rw [Manifold.loopIntegral, intervalIntegral.integral_congr fun s _ => hG s,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div G (by positivity : (2 * π : ℝ) ≠ 0)]
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      rw [zero_div, div_self hpi, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    rw [key]
    by_cases hka : k = a
    · subst hka
      rw [if_pos rfl]
      let g : C(Circle, Circle) :=
        ⟨fun z => ⟨sectorTurn (z : ℂ), mem_sphere_zero_iff_norm.2 (Node.norm_sectorTurn _)⟩,
          Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z =>
            ContinuousAt.comp (f := fun y : Circle => (y : ℂ))
              (Node.contDiffAt_sectorTurn (Circle.coe_ne_zero z)).continuousAt
              continuous_subtype_val.continuousAt) _⟩
      rw [Node.loopIntegral_angularForm (norm_sectorWinding k) hγ.contMDiff
        (fun s => (contDiffAt_sectorWinding k
          (farStrip_subset_planeModel k (hmem s))).contMDiffAt) g fun s => ?_,
        Node.degree_sectorTurn (c := 0) (r := 1) (by simp) g fun z => by show sectorTurn (z : ℂ) = _; simp]
      · norm_num
      · show sectorTurn (Circle.exp s : ℂ) = sectorTurn (leafCoord false k (γ s)).2
        have e : (γ s).2 = slotDir k * ((26 / 5 : ℝ) -
            Complex.exp ((2 * π * (s / (2 * π)) : ℝ) * Complex.I)) := by
          show leafCentre k + -slotDir k * _ = _
          rw [leafCentre]
          ring
        have h2 : (2 * π * (s / (2 * π)) : ℝ) = s := by field_simp
        simp only [leafCoord, e, conj_slotDir_mul_cancel, stdFlip, Bool.false_eq_true, if_false,
          h2, Circle.coe_exp]
        congr 1
        push_cast
        ring
    · rw [if_neg hka]
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s _ => ?_)
      have hev := sectorWinding_eventually_eq_one (k := k)
        (farStrip_subset_planeModel a (hmem s))
        fun h => hka (eq_of_mem_farStrip h (hmem s))
      unfold Manifold.angularForm
      rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_fun_const]
      show (2 * π)⁻¹ * ((starRingEnd ℂ) (sectorWinding k (γ s)) * (0 : ℂ)).im = 0
      simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {n : Fin nn} {leafAt : Fin 3 → Fin nl}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
  (hslot : ∀ k, (ends (Sum.inl (leafAt k))).1 = (ends (Sum.inr (Sum.inr (n, k)))).1)
  (htwist : ∀ k, twist (ends (Sum.inr (Sum.inr (n, k)))).1 = false)
include h hslot htwist

/-- **The winding function of a leaf in the model.** -/
theorem leafWinding_planeMap (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ planeModel) :
    leafWinding χ (leafAt k) (planeMap ends twist χ n leafAt p) = sectorWinding k p := by
  by_cases hk : p ∈ farStrip k
  · rw [planeMap_eq_leaf h hslot hk, htwist,
      Node.leafWinding_apply h _ (leafCoord_mem_leafDomain false hk)]
    rfl
  · have hone : sectorWinding k p = 1 :=
      Node.sectorTurn_eq_one fun hc => hk (mem_farStrip_of_mem_sectorCone hp hc)
    rw [hone]
    rcases mem_nodeDomain_or_farStrip hp with hn | ⟨j, hj⟩
    · rw [planeMap_eq_node _ _ _ _ _ hn]
      exact Node.leafWinding_eq_one h _
        (Node.chart_notMem_leafSector h _ (c := Sum.inr (Sum.inr n)) (by simp) hn)
    · have hne : leafAt j ≠ leafAt k := fun e => by
        have hjk : j ≠ k := fun e' => hk (e' ▸ hj)
        have h2 : (ends (Sum.inr (Sum.inr (n, k)))).1 = (ends (Sum.inr (Sum.inr (n, j)))).1 := by
          rw [← hslot k, ← hslot j, e]
        exact Sum.inr_ne_inl
          (eq_leaf_of_edge_eq hslot (y := Sum.inr (Sum.inr (n, k))) (k := j)
            (by simpa using hjk.symm) h2)
      rw [planeMap_eq_leaf h hslot hj]
      exact Node.leafWinding_eq_one h _
        (Node.chart_notMem_leafSector h _ (c := Sum.inl (leafAt j)) (by simpa using hne)
          (leafCoord_mem_leafDomain _ hj))

/-- **The leaf forms in the model are the sector forms.** -/
theorem angularForm_leafWinding_planeMap [T2Space M] (k : Fin 3) {p : ℝ × ℂ}
    (hp : p ∈ planeModel) (v : ℝ × ℂ) :
    Manifold.angularForm (𝓡 3) (leafWinding χ (leafAt k)) (planeMap ends twist χ n leafAt p)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (planeMap ends twist χ n leafAt) p v] =
      sectorForm k p v := by
  set F := planeMap ends twist χ n leafAt with hF
  have hN : F p ∈ ⋃ c, χ c '' chartDomain c := by
    rcases mem_nodeDomain_or_farStrip hp with hn | ⟨j, hj⟩
    · exact mem_iUnion.2 ⟨Sum.inr (Sum.inr n), p, hn, (planeMap_eq_node _ _ _ _ _ hn).symm⟩
    · exact mem_iUnion.2
        ⟨Sum.inl (leafAt j), _, leafCoord_mem_leafDomain _ hj, (planeMap_eq_leaf h hslot hj).symm⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p :=
    (contMDiffAt_planeMap h hslot hp).mdifferentiableAt (by simp)
  have hW := (Node.contMDiffAt_leafWinding h (leafAt k) hN).mdifferentiableAt
    (n := (⊤ : ℕ∞)) (by simp)
  have hev : (leafWinding χ (leafAt k) ∘ F) =ᶠ[𝓝 p] sectorWinding k :=
    eventually_of_mem (isOpen_planeModel.mem_nhds hp) fun q hq =>
      leafWinding_planeMap h hslot htwist k hq
  have hchain : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (leafWinding χ (leafAt k)) (F p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p v) = fderiv ℝ (sectorWinding k) p v :=
    congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ => L v)
      ((mfderiv_comp p hW hd).symm.trans (mfderiv_eq_fderiv.trans hev.fderiv_eq))
  unfold Manifold.angularForm
  show (2 * π)⁻¹ * ((starRingEnd ℂ) (leafWinding χ (leafAt k) (F p)) *
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (leafWinding χ (leafAt k)) (F p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p v))).im = _
  rw [show leafWinding χ (leafAt k) (F p) = sectorWinding k p from
    leafWinding_planeMap h hslot htwist k hp]
  exact congrArg (fun z : ℂ => (2 * π)⁻¹ * ((starRingEnd ℂ) (sectorWinding k p) * z).im) hchain

end Manifold3.KKT.NormalForm
