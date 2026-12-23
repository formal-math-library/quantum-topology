/-
The winding functions and forms of the slots of a node in a manifold.
-/
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.SpineSqueeze
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold3.KKT.Universality.Node.DomeTriple
import Canon.Lemmas.Manifold3.KKT.Universality.Node.DomeWinding

/-!
# The winding functions and forms of the slots of a node

The winding function of a dome, carried to the manifold by the star chart of a node at one of
its slots and extended by `1`, is a function of modulus one, smooth off the core of the
component of that slot.  Its angular form is the node form: closed off the core, it pulls back to
the dome form in the chart.  On the solid tori of the framed link it is given by the standard
model.

## Main results

* `Manifold3.KKT.Node.contMDiffAt_nodeWinding`: smooth off the core.
* `Manifold3.KKT.Node.angularForm_nodeWinding_chart`: the form in the chart.
* `Manifold3.KKT.Node.nodeWinding_tube`: the values on the solid tori.
-/

open Set Filter Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-! ### The standard box -/

/-- The cylinder outside of which the domes are absent. -/
def domeSupport : Set (ℝ × ℂ) := Icc (-(3 / 8)) (9 / 10) ×ˢ Metric.closedBall (1 : ℂ) 2

/-- The cylinder is compact. -/
theorem isCompact_domeSupport : IsCompact domeSupport :=
  isCompact_Icc.prod (isCompact_closedBall 1 2)

/-- The cylinder lies in the box of the winding function. -/
theorem domeSupport_subset_windingBox : domeSupport ⊆ windingBox := fun p hp =>
  ⟨abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    lt_of_le_of_lt (mem_closedBall_iff_norm.1 hp.2) (by norm_num)⟩

/-- The tops lie between `1/2` and `4/5`. -/
theorem top_mem (k : Fin 3) : top k ∈ Icc (1 / 2 : ℝ) (4 / 5) := by
  fin_cases k <;> norm_num [top]

/-- Outside the cylinder the domes of the node are absent. -/
theorem offDome_of_notMem_domeSupport (k : Fin 3) {p : ℝ × ℂ} (hp : p ∉ domeSupport) :
    OffDome (top k) p := by
  intro h
  obtain ⟨hT, hT'⟩ := top_mem k
  obtain ⟨h1, h2⟩ := domeHeight_mem (T := top k) (by linarith) p.2
  have hw := (domeWidth_mem h).2
  by_cases ht : p.1 ∈ Icc (-(3 / 8) : ℝ) (9 / 10)
  · exact absurd ⟨ht, mem_closedBall_iff_norm.2 h.le⟩ hp
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · refine lt_abs.2 (Or.inr ?_)
    linarith
  · refine lt_abs.2 (Or.inl ?_)
    linarith

/-- Outside the box the winding function of a dome of the node is `1`. -/
theorem domeWinding_of_notMem_windingBox (k : Fin 3) {p : ℝ × ℂ} (hp : p ∉ windingBox) :
    domeWinding (top k) p = 1 :=
  domeWinding_eq_one
    (offDome_of_notMem_domeSupport k fun h => hp (domeSupport_subset_windingBox h))

/-- A point at the level of the core over the rim is a point of the core. -/
theorem exists_eq_stdTube_of_rim {p : ℝ × ℂ} (h : ‖p.2 - 1‖ = 2 ∧ p.1 = rimHeight p.2) :
    ∃ t : ℝ, p = stdTube (t, 0) := by
  refine exists_eq_stdTube_of_coreLevel_eq_zero (Complex.ext ?_ ?_)
  · show ‖p.2 - 1‖ - 2 = 0
    rw [h.1, sub_self]
  · show p.1 + ((p.2 - 1) ^ 3).im / 32 = 0
    rw [h.2, rimHeight, h.1]
    ring

/-- A point of the core lies over the rim at its level. -/
theorem rim_stdTube (t : ℝ) :
    ‖(stdTube (t, 0)).2 - 1‖ = 2 ∧ (stdTube (t, 0)).1 = rimHeight (stdTube (t, 0)).2 := by
  refine ⟨?_, ?_⟩
  · rw [norm_stdTube_snd_sub_one t (by norm_num)]
    simp
  · rw [rimHeight_stdTube t (by norm_num), (stdTube_coords t 0).1]
    simp

/-! ### In the manifold -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M}

open Classical in
/-- The winding function of the slot `k` of the node `v`: that of the dome, carried by the chart
and extended by `1`. -/
def nodeWinding (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (v : Fin nn) (k : Fin 3) (x : M) : ℂ :=
  if h : ∃ p ∈ windingBox, χ (Sum.inr (Sum.inr v)) (slotRot k p) = x then
    domeWinding (top k) h.choose else 1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M] in
/-- The winding function has modulus one. -/
theorem norm_nodeWinding (v : Fin nn) (k : Fin 3) (x : M) : ‖nodeWinding χ v k x‖ = 1 := by
  unfold nodeWinding
  split_ifs
  exacts [norm_domeWinding _ _, norm_one]

/-- The core of the component at the slot `k` of the node `v`. -/
def nodeCore (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (v : Fin nn) (k : Fin 3) : Set M :=
  range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0)))

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The chart of a node at a slot is injective on the box of the winding function. -/
theorem injOn_windingBox (v : Fin nn) (k : Fin 3) :
    InjOn (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) windingBox := by
  intro p hp p' hp' heq
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_nodeDomain_of_mem_windingBox k hp)
      (slotRot_mem_nodeDomain_of_mem_windingBox k hp')).1 heq with
    ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, e, e'⟩
  · exact slotRot_injective k e
  · have h1 : endSlot x = k := eq_of_slotRot_eq hp hq e
    have h2 : endSlot y = k := eq_of_slotRot_eq hp' (stdOverlap_stdFlip_mem _ hq) e'
    exact absurd (eq_of_endConstituent_eq_of_endSlot_eq (hx.trans hy.symm) (h1.trans h2.symm)) hxy

/-- The value at a point of the box. -/
theorem nodeWinding_apply (v : Fin nn) (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ windingBox) :
    nodeWinding χ v k (χ (Sum.inr (Sum.inr v)) (slotRot k p)) = domeWinding (top k) p := by
  have hex : ∃ q ∈ windingBox, χ (Sum.inr (Sum.inr v)) (slotRot k q) =
      χ (Sum.inr (Sum.inr v)) (slotRot k p) := ⟨p, hp, rfl⟩
  rw [nodeWinding, dif_pos hex]
  exact congrArg _ (injOn_windingBox h v k hex.choose_spec.1 hp hex.choose_spec.2)

/-- Outside the image of the cylinder the winding function is `1`. -/
theorem nodeWinding_eq_one (v : Fin nn) (k : Fin 3) {x : M}
    (hx : x ∉ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport) :
    nodeWinding χ v k x = 1 := by
  by_cases hex : ∃ p ∈ windingBox, χ (Sum.inr (Sum.inr v)) (slotRot k p) = x
  · obtain ⟨p, hp, rfl⟩ := hex
    rw [nodeWinding_apply h v k hp]
    exact domeWinding_eq_one
      (offDome_of_notMem_domeSupport k fun hs => hx ⟨p, hs, rfl⟩)
  · rw [nodeWinding, dif_neg hex]

variable [T2Space M]

/-- Near a point outside the image of the cylinder the winding function is `1`. -/
theorem nodeWinding_eventually_eq_one (v : Fin nn) (k : Fin 3) {x : M}
    (hx : x ∉ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport) :
    nodeWinding χ v k =ᶠ[𝓝 x] fun _ => 1 := by
  have hcont : ContinuousOn (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) domeSupport :=
    (h.1 _).continuousOn.comp (contDiff_slotRot k).continuous.continuousOn fun p hp =>
      slotRot_mem_nodeDomain_of_mem_windingBox k (domeSupport_subset_windingBox hp)
  filter_upwards [(isCompact_domeSupport.image_of_continuousOn hcont).isClosed.isOpen_compl.mem_nhds
    hx] with y hy
  exact nodeWinding_eq_one h v k hy

/-- The node form vanishes outside the image of the cylinder. -/
theorem angularForm_nodeWinding_eq_zero (v : Fin nn) (k : Fin 3) {x : M}
    (hx : x ∉ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport) :
    Manifold.angularForm (𝓡 3) (nodeWinding χ v k) x = 0 := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  unfold Manifold.angularForm
  rw [(nodeWinding_eventually_eq_one h v k hx).mfderiv_eq, mfderiv_const]
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (nodeWinding χ v k x) *
    (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (u 0)).im = 0
  rw [show (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (u 0) = 0 from rfl, mul_zero, Complex.zero_im,
    mul_zero]

omit [T2Space M] in
/-- A local inverse of the chart carries the winding function of the dome to that of the node. -/
theorem exists_nodeWinding_local (v : Fin nn) (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ windingBox) :
    ∃ ψ : M → ℝ × ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ ψ (χ (Sum.inr (Sum.inr v)) (slotRot k p)) ∧
        ψ (χ (Sum.inr (Sum.inr v)) (slotRot k p)) = p ∧
        nodeWinding χ v k =ᶠ[𝓝 (χ (Sum.inr (Sum.inr v)) (slotRot k p))] domeWinding (top k) ∘ ψ := by
  obtain ⟨Φ, hq, hΦ⟩ := h.isLocalDiffeomorphAt
    (c := Sum.inr (Sum.inr v)) (slotRot_mem_nodeDomain_of_mem_windingBox k hp)
  have hx : Φ (slotRot k p) ∈ Φ.target := Φ.map_source hq
  rw [hΦ hq]
  have hsymm : Φ.symm (Φ (slotRot k p)) = slotRot k p := Φ.left_inv hq
  refine ⟨fun y => slotRotInvL k (Φ.symm y), ?_, ?_, ?_⟩
  · exact (slotRotInvL k).contDiff.contMDiff.contMDiffAt.comp _
      ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hx)))
  · show slotRotInvL k (Φ.symm (Φ (slotRot k p))) = p
    rw [hsymm, slotRotInvL_apply, slotRotInv_slotRot]
  · have hc : ContinuousAt (fun y => slotRotInvL k (Φ.symm y)) (Φ (slotRot k p)) :=
      (slotRotInvL k).continuous.continuousAt.comp
        (Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds hx))
    have hbox : ∀ᶠ y in 𝓝 (Φ (slotRot k p)), slotRotInvL k (Φ.symm y) ∈ windingBox :=
      hc.preimage_mem_nhds (isOpen_windingBox.mem_nhds (by
        rw [hsymm, slotRotInvL_apply, slotRotInv_slotRot]; exact hp))
    filter_upwards [hbox, Φ.open_target.mem_nhds hx] with y hy hyt
    have h1 : χ (Sum.inr (Sum.inr v)) (slotRot k (slotRotInvL k (Φ.symm y))) = y := by
      rw [slotRotInvL_apply, slotRot_slotRotInv, hΦ (Φ.symm.map_source hyt)]
      exact Φ.right_inv hyt
    show _ = domeWinding (top k) (slotRotInvL k (Φ.symm y))
    rw [← nodeWinding_apply h v k hy, h1]

/-- **The winding function is smooth off its core.** -/
theorem contMDiffAt_nodeWinding (v : Fin nn) (k : Fin 3) {x : M} (hx : x ∉ nodeCore χ v k) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (nodeWinding χ v k) x := by
  by_cases hs : x ∈ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport
  · obtain ⟨p, hp, rfl⟩ := hs
    obtain ⟨ψ, hψ, hψp, hev⟩ :=
      exists_nodeWinding_local h v k (domeSupport_subset_windingBox hp)
    have hcore : ¬(‖p.2 - 1‖ = 2 ∧ p.1 = rimHeight p.2) := fun hr => by
      obtain ⟨t, ht⟩ := exists_eq_stdTube_of_rim hr
      exact hx ⟨t, by rw [ht]⟩
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact ContDiffAt.comp_contMDiffAt (contDiffAt_domeWinding (top k) (hψp.symm ▸ hcore)) hψ
  · exact contMDiffAt_const.congr_of_eventuallyEq (nodeWinding_eventually_eq_one h v k hs)

/-- **The node form in the chart is the dome form of the slot.** -/
theorem angularForm_nodeWinding_chart (v : Fin nn) (k : Fin 3) {q : ℝ × ℂ}
    (hq : slotRotInv k q ∈ windingBox)
    (hcore : ¬(‖(slotRotInv k q).2 - 1‖ = 2 ∧
      (slotRotInv k q).1 = rimHeight (slotRotInv k q).2)) (u : ℝ × ℂ) :
    Manifold.angularForm (𝓡 3) (nodeWinding χ v k) (χ (Sum.inr (Sum.inr v)) q)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (χ (Sum.inr (Sum.inr v))) q u] =
      nodeForm k q u := by
  set f := χ (Sum.inr (Sum.inr v)) with hf
  set p := slotRotInv k q with hpdef
  have hqp : slotRot k p = q := slotRot_slotRotInv k q
  have hx : f q ∉ nodeCore χ v k := by
    rintro ⟨t, ht⟩
    have e : stdTube (t, 0) = p := injOn_windingBox h v k (stdTube_zero_mem_windingBox t) hq
      (by simpa [hqp] using ht)
    exact hcore (e ▸ rim_stdTube t)
  have hqd : q ∈ nodeDomain := hqp ▸ slotRot_mem_nodeDomain_of_mem_windingBox k hq
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f q :=
    ((h.1 (Sum.inr (Sum.inr v))).contMDiffAt
      ((isOpen_chartDomain (Sum.inr (Sum.inr v))).mem_nhds hqd)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (nodeWinding χ v k) (f q) :=
    (contMDiffAt_nodeWinding h v k hx).mdifferentiableAt (by simp)
  have hev : (nodeWinding χ v k ∘ f) =ᶠ[𝓝 q] fun y => domeWinding (top k) (slotRotInvL k y) := by
    filter_upwards [((slotRotInvL k).continuous.continuousAt).preimage_mem_nhds
      (isOpen_windingBox.mem_nhds (show slotRotInvL k q ∈ windingBox from hq))] with y hy
    show nodeWinding χ v k (f y) = _
    rw [← nodeWinding_apply h v k hy, slotRotInvL_apply, slotRot_slotRotInv]
  have hD : HasFDerivAt (fun y => domeWinding (top k) (slotRotInvL k y))
      ((fderiv ℝ (domeWinding (top k)) p).comp (slotRotInvL k)) q := by
    have h0 : HasFDerivAt (domeWinding (top k)) (fderiv ℝ (domeWinding (top k)) p)
        (slotRotInvL k q) :=
      ((contDiffAt_domeWinding (top k) hcore).differentiableAt (by simp)).hasFDerivAt
    exact h0.comp q (slotRotInvL k).hasFDerivAt
  have hchain : (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (nodeWinding χ v k) (f q))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f q u) =
        fderiv ℝ (domeWinding (top k)) p (slotRotInvL k u) := by
    have e := congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ => L u)
      ((mfderiv_comp q hF hfd).symm.trans
        ((mfderiv_eq_fderiv (f := nodeWinding χ v k ∘ f)).trans
          ((hD.congr_of_eventuallyEq hev).fderiv)))
    exact e
  have hval : nodeWinding χ v k (f q) = domeWinding (top k) p := by
    rw [← nodeWinding_apply h v k hq, hqp]
  unfold Manifold.angularForm
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (nodeWinding χ v k (f q)) *
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (nodeWinding χ v k) (f q)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f q u))).im = _
  rw [hval]
  exact (congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ *
    ((starRingEnd ℂ) (domeWinding (top k) p) * z).im) hchain).trans
      (angular_domeWinding (top k) hcore (slotRotInvL k u))

omit [T2Space M] in
/-- **The values on the solid tori**: at a place of the node the winding function of the dome
after the rotation between the slots, at the other end of the edge of the slot after the symmetry
of the band. -/
theorem nodeWinding_tube (v : Fin nn) (k : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    nodeWinding χ v k (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) =
      (if endConstituent x = Sum.inr (Sum.inr v) then
          domeWinding (top k) (slotRot (endSlot x - k) (stdTube (t, w))) else 1) *
        (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
            (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
          domeWinding (top k) (stdFlip (twist (ends x).1) (stdTube (t, w))) else 1) := by
  have hu := slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two)
  have hin : ∀ (b : Bool), domeWinding (top k) (stdFlip b (stdTube (t, w))) ≠ 1 →
      stdTube (t, w) ∈ stdOverlap ∧ stdFlip b (stdTube (t, w)) ∈ windingBox := fun b hb => by
    refine ⟨stdTube_mem_stdOverlap_of_stdFlip (b := b) hw (not_le.1 fun hr => hb ?_),
      by_contra fun hn => hb (domeWinding_of_notMem_windingBox k hn)⟩
    exact if_neg (not_lt.2 hr)
  by_cases hA : endConstituent x = Sum.inr (Sum.inr v) ∧
      slotRot (endSlot x - k) (stdTube (t, w)) ∈ windingBox
  · have hP : χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
        χ (Sum.inr (Sum.inr v)) (slotRot k (slotRot (endSlot x - k) (stdTube (t, w)))) := by
      rw [slotRot_slotRot, add_sub_cancel, hA.1]
    rw [hP, nodeWinding_apply h v k hA.2, if_pos hA.1]
    split_ifs with hB
    · by_cases hb : domeWinding (top k) (stdFlip (twist (ends x).1) (stdTube (t, w))) = 1
      · rw [hb, mul_one]
      · have hne : endSlot x ≠ k := fun e => hB.1 (eq_of_endConstituent_eq_of_endSlot_eq hA.1 e)
        exact absurd hA.2 (slotRot_notMem_windingBox (sub_ne_zero.2 hne) (hin _ hb).1)
    · rw [mul_one]
  have hA1 : (if endConstituent x = Sum.inr (Sum.inr v) then
      domeWinding (top k) (slotRot (endSlot x - k) (stdTube (t, w))) else 1) = 1 := by
    split_ifs with hc
    · exact domeWinding_of_notMem_windingBox k fun hm => hA ⟨hc, hm⟩
    · rfl
  rw [hA1, one_mul]
  by_cases hB : (x ≠ Sum.inr (Sum.inr (v, k)) ∧
      (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) ∧ stdTube (t, w) ∈ stdOverlap ∧
        stdFlip (twist (ends x).1) (stdTube (t, w)) ∈ windingBox
  · have hP : χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
        χ (Sum.inr (Sum.inr v)) (slotRot k (stdFlip (twist (ends x).1) (stdTube (t, w)))) :=
      (h.2.2.2.2.2.2.1 _ _ _ _ hu (slotRot_mem_nodeDomain_of_mem_windingBox k hB.2.2)).2
        (Or.inr ⟨x, Sum.inr (Sum.inr (v, k)), hB.1.1, hB.1.2, rfl, rfl, _, hB.2.1, rfl, rfl⟩)
    rw [hP, nodeWinding_apply h v k hB.2.2, if_pos hB.1]
  have hB1 : (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
      (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
        domeWinding (top k) (stdFlip (twist (ends x).1) (stdTube (t, w))) else 1) = 1 := by
    split_ifs with hc
    · exact by_contra fun hb => hB ⟨hc, hin _ hb⟩
    · rfl
  rw [hB1]
  refine nodeWinding_eq_one h v k ?_
  rintro ⟨q, hq, hqe⟩
  have hq' := domeSupport_subset_windingBox hq
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hu (slotRot_mem_nodeDomain_of_mem_windingBox k hq')).1
      hqe.symm with ⟨hc, e⟩ | ⟨x', y', hxy, hedge, hx', hy', a, ha, e, e'⟩
  · refine hA ⟨hc, ?_⟩
    have : q = slotRot (endSlot x - k) (stdTube (t, w)) :=
      slotRot_injective k (by rw [← e, slotRot_slotRot, add_sub_cancel])
    exact this ▸ hq'
  · have h1 : endSlot x' = endSlot x := eq_of_slotRot_stdTube_eq hw ha e
    have hxx : x' = x := eq_of_endConstituent_eq_of_endSlot_eq hx' h1
    subst hxx
    have hau : a = stdTube (t, w) := (slotRot_injective _ e).symm
    subst hau
    have h2 : endSlot y' = k := eq_of_slotRot_eq hq' (stdOverlap_stdFlip_mem _ ha) e'
    have hyy : y' = Sum.inr (Sum.inr (v, k)) := eq_of_endConstituent_eq_of_endSlot_eq hy' h2
    subst hyy
    have hqe' : q = stdFlip (twist (ends x').1) (stdTube (t, w)) := slotRot_injective k e'
    exact hB ⟨⟨hxy, hedge⟩, ha, hqe' ▸ hq'⟩

end Manifold3.KKT.Node
