/-
The periods of the node forms along the meridians and parallels.
-/
import Canon.Lemmas.Clasper.CoreWindingClasp
import Canon.Lemmas.Clasper.CoreWindingSlots
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodeForm
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePrimitive

/-!
# The periods of the node forms

The integral of the angular form of a function of modulus one along a closed curve is the degree
of the function along it.  So the form of the slot `k` of the node `v` has period `1` on the
meridian of its component and `0` on all other meridians, and period `±1` on the parallel of the
other component of its edge and `0` on all other parallels.

## Main results

* `Manifold3.KKT.Node.loopIntegral_angularForm`: periods are degrees.
* `Manifold3.KKT.Node.loopIntegral_meridian`, `Manifold3.KKT.Node.loopIntegral_parallel`.
-/

open Set Filter Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT.Node

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- **Periods are degrees**: along a closed curve the integral of the angular form of a function
of modulus one is the degree of the function. -/
theorem loopIntegral_angularForm {F : M → ℂ} (hn : ∀ x, ‖F x‖ = 1) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hF : ∀ s, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ F (γ s))
    (g : C(Circle, Circle)) (hg : ∀ s, (g (Circle.exp s) : ℂ) = F (γ s)) :
    Manifold.loopIntegral γ (Manifold.angularForm I F) = Circle.degree g := by
  set G : ℝ → ℂ := fun s => F (γ s) with hGdef
  have hG : ContDiff ℝ ∞ G :=
    contMDiff_iff_contDiff.1 fun s => (hF s).comp s (hγ s)
  set φ : ℝ → ℝ := fun s => ((starRingEnd ℂ) (G s) * deriv G s).im
  have hφ : Continuous φ := Complex.continuous_im.comp
    ((Complex.continuous_conj.comp hG.continuous).mul (hG.continuous_deriv (by simp)))
  have hint : Manifold.loopIntegral γ (Manifold.angularForm I F) =
      (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi, φ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1)
      ((mfderiv_comp s ((hF s).mdifferentiableAt (by simp))
        ((hγ s).mdifferentiableAt (by simp))).symm.trans (mfderiv_eq_fderiv (f := F ∘ γ)))
    exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (G s) * z).im)
      (h.trans (fderiv_apply_one_eq_deriv (f := G)))
  have hone : ∀ s, (starRingEnd ℂ) (G s) * G s = 1 := fun s => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  have hode : ∀ s, deriv G s = ((φ s : ℂ) * Complex.I) * G s := fun s => by
    have hd : HasDerivAt G (deriv G s) s := ((hG.differentiable (by simp)) s).hasDerivAt
    have hc : HasDerivAt (fun t => (starRingEnd ℂ) (G t)) ((starRingEnd ℂ) (deriv G s)) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd
    have h0 : (starRingEnd ℂ) (deriv G s) * G s + (starRingEnd ℂ) (G s) * deriv G s = 0 := by
      refine (hc.mul hd).unique ?_
      exact (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall hone)
    have hre : ((starRingEnd ℂ) (G s) * deriv G s).re = 0 := by
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.zero_re] at this ⊢
      linarith
    have he : (starRingEnd ℂ) (G s) * deriv G s = (φ s : ℂ) * Complex.I :=
      Complex.ext (by simp [hre]) (by simp [φ])
    rw [← he, mul_right_comm, hone, one_mul]
  obtain ⟨a, ha⟩ := Circle.exp_surjective (g (Circle.exp 0))
  set θ : ℝ → ℝ := fun s => a + ∫ t in (0 : ℝ)..s, φ t
  have hθ : ∀ s, HasDerivAt θ (φ s) s := fun s =>
    ((hφ.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add a
  have hK : ∀ s, HasDerivAt (fun t => G t * Complex.exp (-((θ t : ℂ) * Complex.I))) 0 s := by
    intro s
    refine (((hG.differentiable (by simp)) s).hasDerivAt.mul
      (((hθ s).ofReal_comp.mul_const Complex.I).neg.cexp)).congr_deriv ?_
    rw [hode s]
    simp only [Pi.neg_apply]
    ring
  have hGθ : ∀ s, G s = Complex.exp ((θ s : ℂ) * Complex.I) := by
    intro s
    have h1 := is_const_of_deriv_eq_zero (fun t => (hK t).differentiableAt)
      (fun t => (hK t).deriv) s 0
    have h0 : G 0 = Complex.exp ((θ 0 : ℂ) * Complex.I) := by
      rw [hGdef]
      simp only [θ, intervalIntegral.integral_same, add_zero]
      rw [← hg 0, ← ha, Circle.coe_exp]
    rw [h0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at h1
    calc G s = G s * (Complex.exp (-((θ s : ℂ) * Complex.I)) *
          Complex.exp ((θ s : ℂ) * Complex.I)) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hlift : ∀ t, Circle.exp (θ t) = g (Circle.exp t) := fun t => Circle.ext (by
    rw [Circle.coe_exp, hg]
    exact (hGθ t).symm)
  have hd := Circle.lift_add_two_pi (continuous_iff_continuousAt.2 fun s => (hθ s).continuousAt)
    hlift 0
  simp only [θ, zero_add, intervalIntegral.integral_same, add_zero] at hd
  rw [hint, show ∫ s in (0 : ℝ)..2 * Real.pi, φ s = Circle.degree g * (2 * Real.pi) by linarith]
  field_simp

end

/-- Off the core of the standard solid torus a point is not over the rim at the level of it. -/
theorem not_rim_of_ne {p : ℝ × ℂ} (h : ∀ t, p ≠ stdTube (t, 0)) :
    ¬(‖p.2 - 1‖ = 2 ∧ p.1 = rimHeight p.2) := fun hr => by
  obtain ⟨t, ht⟩ := exists_eq_stdTube_of_rim hr
  exact h t ht

/-- The winding function of a dome along a closed curve off the core, as a map of the circle. -/
def domeLoop (T : ℝ) {c : Circle → ℝ × ℂ} (hc : Continuous c)
    (h : ∀ z t, c z ≠ stdTube (t, 0)) : C(Circle, Circle) :=
  ⟨fun z => ⟨domeWinding T (c z), mem_sphere_zero_iff_norm.2 (norm_domeWinding T _)⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z =>
      (contDiffAt_domeWinding T (not_rim_of_ne (h z))).continuousAt.comp hc.continuousAt) _⟩

/-- It is that of the winding function of the core. -/
theorem degree_domeLoop (T : ℝ) {c : Circle → ℝ × ℂ} (hc : Continuous c)
    (h : ∀ z t, c z ≠ stdTube (t, 0)) {d : ℤ}
    (hd : ∀ f : C(Circle, Circle), (∀ z, f z = coreWinding (c z)) → Circle.degree f = d) :
    Circle.degree (domeLoop T hc h) = d := by
  refine (degree_domeWinding_eq T hc (fun z => not_rim_of_ne (h z)) _
    ⟨fun z => coreWinding (c z), continuous_coreWinding_comp hc h⟩ (fun _ => rfl)
      fun _ => rfl).trans (hd _ fun _ => rfl)

/-- The meridian circle of the standard solid torus misses the core. -/
theorem stdTube_circle_ne (t : ℝ) (z : Circle) : stdTube (0, (z : ℂ)) ≠ stdTube (t, 0) := by
  intro h
  have hz := Circle.norm_coe z
  have h1 : ‖(stdTube (0, (z : ℂ))).2 - 1‖ = ‖(stdTube (t, 0)).2 - 1‖ := by rw [h]
  have hre : (z : ℂ).re = 0 := by
    rw [norm_stdTube_snd_sub_one 0 (by linarith [(abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans
      hz.le)).1]), norm_stdTube_snd_sub_one t (by norm_num)] at h1
    simpa using h1
  have h2 : rimHeight (stdTube (0, (z : ℂ))).2 = rimHeight (stdTube (t, 0)).2 := by rw [h]
  have h3 : (stdTube (0, (z : ℂ))).1 = (stdTube (t, 0)).1 := by rw [h]
  rw [rimHeight_stdTube 0 (by rw [hre]; norm_num), rimHeight_stdTube t (by norm_num)] at h2
  rw [(stdTube_coords 0 (z : ℂ)).1, (stdTube_coords t 0).1] at h3
  have him : (z : ℂ).im = 0 := by
    simp only [Complex.zero_im, zero_div, sub_zero] at h3
    linarith
  exact Circle.coe_ne_zero z (Complex.ext hre him)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

omit [T2Space M] in
/-- A point of a solid torus off the core of the torus is off every core of a node. -/
theorem tube_notMem_nodeCore (v : Fin nn) (k : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : ∀ t', stdTube (t, w) ≠ stdTube (t', 0)) :
    χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∉ nodeCore χ v k := by
  rintro ⟨t', ht'⟩
  rcases (h.2.2.2.2.2.2.1 _ _ _ _
      (slotRot_mem_nodeDomain_of_mem_windingBox k (stdTube_zero_mem_windingBox t'))
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two))).1 ht' with
    ⟨hc, e⟩ | ⟨y, y', hy, -, hyc, hyc', a, ha, e, e'⟩
  · by_cases hs : endSlot x = k
    · rw [hs] at e
      exact hne t' (slotRot_injective k e).symm
    · exact slotRot_stdTube_ne_of_ne hs t t' (hw.trans one_le_two) (by norm_num) e.symm
  · have ha' : a = stdTube (t', 0) := by
      have h1 : endSlot y = k := eq_of_slotRot_eq (stdTube_zero_mem_windingBox t') ha e
      rw [h1] at e
      exact (slotRot_injective k e).symm
    have h2 : endSlot y' = endSlot x :=
      eq_of_slotRot_stdTube_eq hw (stdOverlap_stdFlip_mem _ ha) e'
    rw [h2] at e'
    exact stdTube_ne_stdFlip_stdTube _ t t' (hw.trans one_le_two) (w' := 0) (by norm_num)
      ((slotRot_injective _ e').trans (by rw [ha']))

/-- The period of a node form along a closed curve on a solid torus. -/
theorem loopIntegral_tube (v : Fin nn) (k : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    {a : ℝ → ℝ × ℂ} (ha : ContDiff ℝ ∞ a) {c : Circle → ℝ × ℂ} (hc : Continuous c)
    (hac : ∀ s, stdTube (a s) = c (Circle.exp s)) (hw : ∀ s, ‖(a s).2‖ ≤ 1)
    (hne : ∀ z t, c z ≠ stdTube (t, 0)) {d : Fin 3 → ℤ} {b : Bool → ℤ}
    (hd : ∀ n, ∀ f : C(Circle, Circle), (∀ z, f z = coreWinding (slotRot n (c z))) →
      Circle.degree f = d n)
    (hb : ∀ e, ∀ f : C(Circle, Circle), (∀ z, f z = coreWinding (stdFlip e (c z))) →
      Circle.degree f = b e) :
    Manifold.loopIntegral
        (fun s => χ (endConstituent x) (slotRot (endSlot x) (stdTube (a s))))
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v k)) =
      ((if endConstituent x = Sum.inr (Sum.inr v) then d (endSlot x - k) else 0) +
        (if x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
          b (twist (ends x).1) else 0) : ℤ) := by
  have hflip : ∀ e, Continuous (stdFlip e) := fun e => by
    cases e
    · rw [show stdFlip false = fun p : ℝ × ℂ => (p.1, 26 / 5 - p.2) from
        funext fun p => by simp [stdFlip]]
      fun_prop
    · rw [show stdFlip true = fun p : ℝ × ℂ => (-p.1, 26 / 5 - (starRingEnd ℂ) p.2) from
        funext fun p => by simp [stdFlip]]
      fun_prop
  have hpos : ∀ z : Circle, ∃ s, c z = stdTube (a s) := fun z =>
    ⟨(z : ℂ).arg, by rw [hac, Circle.exp_arg]⟩
  have hA : ∀ n z t, slotRot n (c z) ≠ stdTube (t, 0) := fun n z t e => by
    by_cases hn : n = 0
    · rw [hn, slotRot_zero_apply] at e
      exact hne z t e
    · obtain ⟨s, hs⟩ := hpos z
      rw [hs, ← slotRot_zero_apply (stdTube (t, 0))] at e
      exact slotRot_stdTube_ne_of_ne hn _ t ((hw s).trans one_le_two) (by norm_num) e
  have hB : ∀ e z t, stdFlip e (c z) ≠ stdTube (t, 0) := fun e z t he => by
    obtain ⟨s, hs⟩ := hpos z
    rw [hs] at he
    exact stdTube_ne_stdFlip_stdTube e t _ (by norm_num : ‖(0 : ℂ)‖ ≤ 2)
      ((hw s).trans one_le_two) he.symm
  let one : C(Circle, Circle) := ContinuousMap.const Circle 1
  let A : C(Circle, Circle) := if endConstituent x = Sum.inr (Sum.inr v) then
    domeLoop (top k) ((contDiff_slotRot (endSlot x - k)).continuous.comp hc)
      (hA (endSlot x - k)) else one
  let B : C(Circle, Circle) := if x ≠ Sum.inr (Sum.inr (v, k)) ∧
      (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
    domeLoop (top k) ((hflip (twist (ends x).1)).comp hc) (hB (twist (ends x).1)) else one
  let g : C(Circle, Circle) := ⟨fun z => A z ^ (1 : ℤ) * B z ^ (1 : ℤ),
    ((continuous_zpow 1).comp A.continuous).mul ((continuous_zpow 1).comp B.continuous)⟩
  have hval : ∀ s, (g (Circle.exp s) : ℂ) = nodeWinding χ v k
      (χ (endConstituent x) (slotRot (endSlot x) (stdTube (a s)))) := fun s => by
    rw [show a s = ((a s).1, (a s).2) from rfl, nodeWinding_tube h v k x _ (hw s)]
    simp only [g, A, B, ContinuousMap.coe_mk, zpow_one, Circle.coe_mul]
    congr 1 <;> split_ifs <;> first | rfl | (show _ = _; rw [Prod.mk.eta, hac]; rfl)
  rw [loopIntegral_angularForm (norm_nodeWinding v k) (γ := fun s =>
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (a s)))) (fun s => ?_) (fun s => ?_) g hval]
  · rw [Circle.degree_zpow_mul_zpow]
    have eA : Circle.degree A =
        if endConstituent x = Sum.inr (Sum.inr v) then d (endSlot x - k) else 0 := by
      simp only [A]
      split_ifs
      · exact degree_domeLoop _ _ _ (hd _)
      · exact Circle.degree_const 1
    have eB : Circle.degree B = if x ≠ Sum.inr (Sum.inr (v, k)) ∧
        (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then b (twist (ends x).1) else 0 := by
      simp only [B]
      split_ifs
      · exact degree_domeLoop _ _ _ (hb _)
      · exact Circle.degree_const 1
    rw [eA, eB, one_mul, one_mul]
  · exact ((h.1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two x (a s).1
        ((hw s).trans one_le_two)))).comp s
          (((contDiff_slotRot _).comp (contDiff_stdTube.comp ha)).contMDiff.contMDiffAt)
  · refine contMDiffAt_nodeWinding h v k (tube_notMem_nodeCore h v k x (a s).1 (hw s) fun t e => ?_)
    exact hne (Circle.exp s) t ((hac s).symm.trans e)

/-- **The periods on the meridians**: one on the own component, zero on the others. -/
theorem loopIntegral_meridian (v : Fin nn) (k : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    Manifold.loopIntegral
        (fun s : ℝ => χ (endConstituent x)
          (slotRot (endSlot x) (stdTube (0, Complex.exp ((s : ℂ) * Complex.I)))))
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v k)) =
      if x = Sum.inr (Sum.inr (v, k)) then 1 else 0 := by
  rw [loopIntegral_tube h v k x (a := fun s : ℝ => (0, Complex.exp ((s : ℂ) * Complex.I)))
    (c := fun z : Circle => stdTube (0, (z : ℂ))) (d := fun n => if n = 0 then 1 else 0)
    (b := fun _ => 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_]
  · by_cases hx : x = Sum.inr (Sum.inr (v, k))
    · subst hx
      simp [endConstituent, endSlot]
    · rw [if_neg hx]
      have : ¬(endConstituent x = Sum.inr (Sum.inr v) ∧ endSlot x - k = 0) := fun e =>
        hx (eq_of_endConstituent_eq_of_endSlot_eq e.1 (sub_eq_zero.1 e.2))
      by_cases hc : endConstituent x = Sum.inr (Sum.inr v)
      · rw [if_pos hc, if_neg fun e => this ⟨hc, e⟩]
        simp
      · rw [if_neg hc]
        simp
  · exact contDiff_const.prodMk
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  · exact contDiff_stdTube.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  · intro s
    rw [Circle.coe_exp]
  · exact fun s => (Complex.norm_exp_ofReal_mul_I s).le
  · exact fun z t => stdTube_circle_ne t z
  · intro n f hf
    by_cases hn : n = 0
    · rw [if_pos hn]
      refine degree_coreWinding_meridian one_pos le_rfl f fun z => ?_
      rw [hf, hn, slotRot_zero_apply]
      simp
    · rw [if_neg hn]
      exact degree_coreWinding_slotRot_meridian hn f hf
  · exact degree_coreWinding_stdFlip_meridian

/-- **The periods on the parallels**: `±1` on the other component of the edge of the slot, zero
on the others. -/
theorem loopIntegral_parallel (v : Fin nn) (k : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    Manifold.loopIntegral
        (fun s : ℝ => χ (endConstituent x) (slotRot (endSlot x) (stdTube (s, 1))))
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v k)) =
      if x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
        (if twist (ends x).1 then 1 else -1) else 0 := by
  rw [loopIntegral_tube h v k x (a := fun s : ℝ => (s, (1 : ℂ)))
    (c := fun z : Circle => stdTube ((z : ℂ).arg, 1)) (d := fun _ => 0)
    (b := fun e => if e then 1 else -1) ?_ ?_ ?_ ?_ ?_ ?_ ?_]
  · split_ifs <;> simp
  · exact contDiff_id.prodMk contDiff_const
  · exact continuous_stdTube_arg continuous_id continuous_const
  · intro s
    refine stdTube_eq_of_exp_eq ?_ 1
    have e := congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg (Circle.exp s))
    simp only [Circle.coe_exp] at e
    exact e.symm
  · intro s
    simp
  · intro z t e
    have h1 := congrArg (fun p : ℝ × ℂ => ‖p.2 - 1‖) e
    rw [norm_stdTube_snd_sub_one _ (by norm_num), norm_stdTube_snd_sub_one _ (by norm_num)] at h1
    norm_num at h1
  · intro n f hf
    by_cases hn : n = 0
    · have : f = ContinuousMap.const Circle 1 := ContinuousMap.ext fun z => by
        rw [hf, hn, slotRot_zero_apply, coreWinding_stdTube_of_re_pos _ (by norm_num),
          ContinuousMap.const_apply]
      rw [this, Circle.degree_const]
    · exact degree_coreWinding_slotRot_parallel hn f hf
  · exact degree_coreWinding_stdFlip_parallel

end Manifold3.KKT.Node
