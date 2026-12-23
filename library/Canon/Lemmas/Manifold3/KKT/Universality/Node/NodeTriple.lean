/-
The wedge product of the three forms of a node in a manifold.
-/
import Canon.Lemmas.Gauge.KirkKlassen.TubeIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodeForm

/-!
# The triple product of a node in a manifold

The wedge product of the three forms of a node is supported in the image, under the chart of the
node, of a compact set off all cores, where it is the triple product of the dome forms.

## Main results

* `Manifold3.KKT.Node.exists_of_nodeTriple_ne_zero`: the support.
* `Manifold3.KKT.Node.frameSign_mul_nodeTriple_chart`: the values in the chart.
-/

open Set Filter Topology Clasper Module MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-- The compact set of the chart which carries the triple product. -/
def tripleSupport : Set (ℝ × ℂ) :=
  Icc (39 / 80 : ℝ) (41 / 80) ×ˢ ⋂ k : Fin 3, Metric.closedBall (slotDir k) 2

/-- It is compact. -/
theorem isCompact_tripleSupport : IsCompact tripleSupport :=
  isCompact_Icc.prod ((isCompact_closedBall (slotDir 0) 2).of_isClosed_subset
    (isClosed_iInter fun _ => Metric.isClosed_closedBall) (iInter_subset _ 0))

/-- The triple product of the dome forms is carried by it. -/
theorem mem_tripleSupport_of_ne_zero {q : ℝ × ℂ} (h : tripleDensity q ≠ 0) :
    q ∈ tripleSupport := by
  obtain ⟨h1, hz⟩ := mem_of_tripleDensity_ne_zero h
  obtain ⟨-, -, h2⟩ := lensSet_spec hz
  refine ⟨h1, mem_iInter.2 fun k => mem_closedBall_iff_norm.2 ?_⟩
  fin_cases k
  · exact (hz.2.1.2.trans (by norm_num)).le
  · exact (hz.2.2.2.trans (by norm_num)).le
  · exact (h2.trans (by norm_num)).le

/-- In each slot it lies in the box and above the core. -/
theorem slotRotInv_mem_of_mem_tripleSupport {q : ℝ × ℂ} (hq : q ∈ tripleSupport) (k : Fin 3) :
    slotRotInv k q ∈ windingBox ∧
      (slotRotInv k q).1 ≠ rimHeight (slotRotInv k q).2 := by
  obtain ⟨⟨h1, h2⟩, hz⟩ := hq
  refine ⟨⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩, fun e => ?_⟩
  · show -1 < q.1
    linarith
  · show q.1 < 1
    linarith
  · rw [norm_slotRotInv_snd]
    exact lt_of_le_of_lt (mem_closedBall_iff_norm.1 (mem_iInter.1 hz k)) (by norm_num)
  · have h := (abs_le.1 (abs_rimHeight_le (slotRotInv k q).2)).2
    rw [← e] at h
    have : (slotRotInv k q).1 = q.1 := rfl
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M}
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The wedge product of three one-forms is the determinant of their values. -/
theorem wedgeOne_wedgeOne_apply
    (a : Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M)
    (u : Fin 3 → TangentSpace (𝓡 3) x) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (a 0)
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (a 1) (a 2)) x u =
      Matrix.det (Matrix.of fun i j => a i x ![u j]) := by
  have h : ∀ i : Fin 3, Fin.removeNth i u = ![u (i.succAbove 0), u (i.succAbove 1)] := fun i =>
    funext fun j => by fin_cases j <;> rfl
  rw [Manifold.wedgeOne_apply, Fin.sum_univ_three]
  simp only [h, Manifold.wedgeOne_apply_one, Matrix.det_fin_three, Matrix.of_apply,
    ContinuousLinearMap.mul_apply']
  simp [Fin.succAbove, Fin.castSucc, Fin.lt_def]
  ring

/-- The wedge product of the three forms of the node `v`. -/
def nodeTriple (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (v : Fin nn) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
    (Manifold.angularForm (𝓡 3) (nodeWinding χ v 0))
    (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (Manifold.angularForm (𝓡 3) (nodeWinding χ v 1))
      (Manifold.angularForm (𝓡 3) (nodeWinding χ v 2)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Its values are the determinants of those of the three forms. -/
theorem nodeTriple_apply (v : Fin nn) (x : M) (u : Fin 3 → TangentSpace (𝓡 3) x) :
    nodeTriple χ v x u = Matrix.det
      (Matrix.of fun i j => Manifold.angularForm (𝓡 3) (nodeWinding χ v i) x ![u j]) :=
  wedgeOne_wedgeOne_apply (fun i => Manifold.angularForm (𝓡 3) (nodeWinding χ v i)) x u

variable {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- A point in the images of the three boxes of a node comes from one point of the chart. -/
theorem exists_common_preimage (v : Fin nn) {x : M}
    (hx : ∀ k, x ∈ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' windingBox) :
    ∃ q, χ (Sum.inr (Sum.inr v)) q = x ∧ ∀ k, slotRotInv k q ∈ windingBox := by
  choose p hp hpx using hx
  have key : ∀ i j, slotRot i (p i) = slotRot j (p j) ∨
      (slotRot i (p i) ≠ slotRot j (p j) ∧
        (ends (Sum.inr (Sum.inr (v, i)))).1 = (ends (Sum.inr (Sum.inr (v, j)))).1 ∧
        ∃ a ∈ stdOverlap, p i = a ∧
          p j = stdFlip (twist (ends (Sum.inr (Sum.inr (v, i)))).1) a) := by
    intro i j
    rcases (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_nodeDomain_of_mem_windingBox i (hp i))
        (slotRot_mem_nodeDomain_of_mem_windingBox j (hp j))).1 ((hpx i).trans (hpx j).symm) with
      ⟨-, e⟩ | ⟨y, y', hy, he, hyc, hyc', a, ha, e, e'⟩
    · exact Or.inl e
    · by_cases hne : slotRot i (p i) = slotRot j (p j)
      · exact Or.inl hne
      have h1 : endSlot y = i := eq_of_slotRot_eq (hp i) ha e
      have h2 : endSlot y' = j := eq_of_slotRot_eq (hp j) (stdOverlap_stdFlip_mem _ ha) e'
      have hy1 : y = Sum.inr (Sum.inr (v, i)) := eq_of_endConstituent_eq_of_endSlot_eq hyc h1
      have hy2 : y' = Sum.inr (Sum.inr (v, j)) := eq_of_endConstituent_eq_of_endSlot_eq hyc' h2
      subst hy1 hy2
      exact Or.inr ⟨hne, he, a, ha, slotRot_injective i e, slotRot_injective j e'⟩
  have hall : ∀ i j, slotRot i (p i) = slotRot j (p j) := by
    intro i j
    rcases key i j with e | ⟨hne, he, a, ha, hi, hj⟩
    · exact e
    exfalso
    have hij : i ≠ j := fun e => hne (by subst e; rfl)
    obtain ⟨l, hli, hlj⟩ : ∃ l, l ≠ i ∧ l ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    rcases key i l with e | ⟨-, hel, -, -, -, -⟩
    · have hw : slotRot (i - l) a ∈ windingBox := by
        have e2 : p l = slotRot (i - l) a :=
          slotRot_injective l (by rw [← e, hi, slotRot_slotRot, add_sub_cancel])
        exact e2 ▸ hp l
      exact slotRot_notMem_windingBox (sub_ne_zero.2 (Ne.symm hli)) ha hw
    · have hinj : ∀ {a b : Fin 3}, (ends (Sum.inr (Sum.inr (v, a)))).2 =
          (ends (Sum.inr (Sum.inr (v, b)))).2 →
          (ends (Sum.inr (Sum.inr (v, a)))).1 = (ends (Sum.inr (Sum.inr (v, b)))).1 → a = b :=
        fun h2 h1 => by
          have := ends.injective (Prod.ext h1 h2)
          simpa using this
      revert hinj
      generalize (ends (Sum.inr (Sum.inr (v, i)))).2 = bi
      intro hinj
      rcases Bool.eq_or_eq_not (ends (Sum.inr (Sum.inr (v, j)))).2
          (ends (Sum.inr (Sum.inr (v, l)))).2 with e | e
      · exact hlj (hinj e (he.symm.trans hel)).symm
      · rcases Bool.eq_or_eq_not (ends (Sum.inr (Sum.inr (v, i)))).2
            (ends (Sum.inr (Sum.inr (v, l)))).2 with e' | e'
        · exact hli (hinj e' hel).symm
        · exact hij (hinj (e'.trans e.symm) he)
  refine ⟨slotRot 0 (p 0), hpx 0, fun k => ?_⟩
  rw [hall 0 k, slotRotInv_slotRot]
  exact hp k

variable [T2Space M]

/-- **Where the triple product is**: at a point at which it is nonzero the triple product of the
dome forms is nonzero in the chart. -/
theorem exists_of_nodeTriple_ne_zero (v : Fin nn) {x : M} (hx : nodeTriple χ v x ≠ 0) :
    ∃ q ∈ tripleSupport, tripleDensity q ≠ 0 ∧ χ (Sum.inr (Sum.inr v)) q = x := by
  have hzero : ∀ k, Manifold.angularForm (𝓡 3) (nodeWinding χ v k) x = 0 →
      nodeTriple χ v x = 0 := fun k hk => ContinuousAlternatingMap.ext fun u => by
    rw [nodeTriple_apply]
    refine Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_
    show Manifold.angularForm (𝓡 3) (nodeWinding χ v k) x ![u j] = 0
    rw [hk]
    rfl
  obtain ⟨q, hqx, hq⟩ := exists_common_preimage h v (x := x) fun k => by
    by_contra hk
    exact hx (hzero k (angularForm_nodeWinding_eq_zero h v k fun hs =>
      hk (image_mono domeSupport_subset_windingBox hs)))
  have hqd : q ∈ nodeDomain := by
    rw [← slotRot_slotRotInv 0 q]
    exact slotRot_mem_nodeDomain_of_mem_windingBox 0 (hq 0)
  have hcore : ∀ k, ¬(‖(slotRotInv k q).2 - 1‖ = 2 ∧
      (slotRotInv k q).1 = rimHeight (slotRotInv k q).2) := by
    intro k hr
    obtain ⟨t, ht⟩ := exists_eq_stdTube_of_rim hr
    -- the component two slots on has its dome off this core
    have h2 : slotRotInv (k + 2) q = slotRot 1 (stdTube (t, 0)) := by
      refine slotRot_injective (k + 2) ?_
      rw [slotRot_slotRotInv, slotRot_slotRot, show k + 2 + 1 = k by fin_cases k <;> rfl, ← ht,
        slotRot_slotRotInv]
    have hoff : OffDome (top (k + 2)) (slotRotInv (k + 2) q) :=
      h2 ▸ offDome_slotRot_one_stdTube (top_mem _).1 t (by simp)
    have hrim : ¬(‖(slotRotInv (k + 2) q).2 - 1‖ = 2 ∧
        (slotRotInv (k + 2) q).1 = rimHeight (slotRotInv (k + 2) q).2) := fun hr' => by
      obtain ⟨t', ht'⟩ := exists_eq_stdTube_of_rim hr'
      refine slotRot_stdTube_ne_of_ne (show k ≠ k + 2 by fin_cases k <;> decide) t t' (w := 0) (w' := 0) (by norm_num)
        (by norm_num) ?_
      rw [← ht, ← ht', slotRot_slotRotInv, slotRot_slotRotInv]
    refine hx (hzero (k + 2) (ContinuousAlternatingMap.ext fun u => ?_))
    have hA : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (χ (Sum.inr (Sum.inr v))) q) :=
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.1 (Sum.inr (Sum.inr v)) q hqd).2).2
    subst hqx
    obtain ⟨w, hw⟩ := hA (u 0)
    have := angularForm_nodeWinding_chart h v (k + 2) (hq _) hrim w
    rw [hw] at this
    rw [show u = ![u 0] from funext fun i => by fin_cases i; rfl, this]
    show nodeForm (k + 2) q w = 0
    rw [nodeForm, domeForm_eq_zero hoff]
    rfl
  have hne : tripleDensity q ≠ 0 := fun h0 => hx <| by
    subst hqx
    have hA := Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.1 (Sum.inr (Sum.inr v)) q hqd).2
    let A : (ℝ × ℂ) ≃ₗ[ℝ] TangentSpace (𝓡 3) (χ (Sum.inr (Sum.inr v)) q) :=
      LinearEquiv.ofBijective
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (χ (Sum.inr (Sum.inr v))) q).toLinearMap hA
    refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
    refine Basis.ext_alternating (Manifold3.realComplexBasis.map A) fun w hw => ?_
    obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), ⇑σ = w :=
      ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.1 hw), rfl⟩
    rw [show (fun i => Manifold3.realComplexBasis.map A (σ i)) =
      ⇑(Manifold3.realComplexBasis.map A) ∘ ⇑σ from rfl, AlternatingMap.map_perm]
    show _ • nodeTriple χ v _ (fun i => A (Manifold3.realComplexBasis i)) = 0
    rw [nodeTriple_apply, show (Matrix.of fun i j => Manifold.angularForm (𝓡 3)
      (nodeWinding χ v i) _ ![A (Manifold3.realComplexBasis j)]) =
        Matrix.of fun i j => nodeForm i q (Manifold3.realComplexBasis j) from
      Matrix.ext fun i j => angularForm_nodeWinding_chart h v i (hq i) (hcore i) _]
    show _ • tripleDensity q = 0
    rw [h0, smul_zero]
  exact ⟨q, mem_tripleSupport_of_ne_zero hne, hne, hqx⟩

/-- The core is closed. -/
theorem isClosed_nodeCore (v : Fin nn) (k : Fin 3) : IsClosed (nodeCore χ v k) := by
  have hp : Function.Periodic (fun t : ℝ => stdTube (t, 0)) (2 * Real.pi) := fun t =>
    stdTube_add_two_pi t 0
  have e : nodeCore χ v k = (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) ''
      ((fun t : ℝ => stdTube (t, 0)) '' Icc 0 (0 + 2 * Real.pi)) := by
    rw [hp.image_Icc Real.two_pi_pos 0, ← range_comp]
    rfl
  rw [e]
  refine ((isCompact_Icc.image
    (contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const))).image_of_continuousOn
      ((h.1 _).continuousOn.comp (contDiff_slotRot k).continuous.continuousOn ?_)).isClosed
  rintro p ⟨t, -, rfl⟩
  exact slotRot_mem_nodeDomain_of_mem_windingBox k (stdTube_zero_mem_windingBox t)

omit [T2Space M] in
/-- The solid tori of the framed link miss the set which carries the triple product. -/
theorem tube_notMem_image_tripleSupport (v : Fin nn) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∉
      χ (Sum.inr (Sum.inr v)) '' tripleSupport := by
  rintro ⟨q, hq, hqe⟩
  have hqd : q ∈ chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) := by
    show q ∈ nodeDomain
    rw [← slotRot_slotRotInv 0 q]
    exact slotRot_mem_nodeDomain_of_mem_windingBox 0 (slotRotInv_mem_of_mem_tripleSupport hq 0).1
  have h1 := abs_le.1 (stdTube_bounds t hw).1
  have h2 := hq.1.1
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hqd
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two))).1 hqe with
    ⟨-, e⟩ | ⟨y, y', -, -, -, -, a, -, e, e'⟩
  · have : q.1 = (stdTube (t, w)).1 := (congrArg Prod.fst e).trans rfl
    linarith
  · have e1 : q.1 = a.1 := (congrArg Prod.fst e).trans rfl
    have e2 : (stdTube (t, w)).1 = (stdFlip (twist (ends y).1) a).1 :=
      (show (slotRot (endSlot x) (stdTube (t, w))).1 = _ from congrArg Prod.fst e').trans rfl
    cases hb : twist (ends y).1 <;> simp [hb, stdFlip] at e2 <;> linarith

/-- In the chart of the node the triple product has the density of the three domes. -/
theorem frameSign_mul_nodeTriple_chart (v : Fin nn) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : Gauge.tubeCoord z ∈ tripleSupport) :
    Manifold.frameSign (o.toFun ((χ (Sum.inr (Sum.inr v)) ∘ Gauge.tubeCoord) z))
        (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
          (χ (Sum.inr (Sum.inr v)) ∘ Gauge.tubeCoord) z (Gauge.collarBasis i)) *
      nodeTriple χ v ((χ (Sum.inr (Sum.inr v)) ∘ Gauge.tubeCoord) z)
        (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
          (χ (Sum.inr (Sum.inr v)) ∘ Gauge.tubeCoord) z
          (Gauge.collarBasis (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm i))) =
      tripleDensity (Gauge.tubeCoord z) := by
  set f := χ (Sum.inr (Sum.inr v)) with hf
  have hbox := slotRotInv_mem_of_mem_tripleSupport hz
  have hdom : Gauge.tubeCoord z ∈ nodeDomain := by
    rw [← slotRot_slotRotInv 0 (Gauge.tubeCoord z)]
    exact slotRot_mem_nodeDomain_of_mem_windingBox 0 (hbox 0).1
  have hd : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (f ∘ Gauge.tubeCoord) z
      ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (Gauge.tubeCoord z)).comp
        (Gauge.tubeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)) :=
    ((((h.1 _).contMDiffAt ((isOpen_chartDomain (Sum.inr (Sum.inr v))).mem_nhds
      hdom))).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        Gauge.tubeCoord.hasFDerivAt.hasMFDerivAt
  obtain ⟨A, hA, hAo⟩ := (h.2.1 (Sum.inr (Sum.inr v)) _ hdom).2
  have hv : ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (f ∘ Gauge.tubeCoord) z
      (Gauge.collarBasis i) = A (Manifold3.realComplexBasis
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i)) := fun i => by
    rw [hd.mfderiv, ← Gauge.tubeCoord_collarBasis]
    exact (hA _).symm
  have hsign : Manifold.frameSign (o.toFun (f (Gauge.tubeCoord z))) (fun i =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (f ∘ Gauge.tubeCoord) z
        (Gauge.collarBasis i)) = 1 := by
    rw [funext hv]
    exact Gauge.frameSign_map_realComplexBasis (A := A) hAo
  rw [Function.comp_apply, hsign, one_mul, nodeTriple_apply]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  show Manifold.angularForm (𝓡 3) (nodeWinding χ v i) (f (Gauge.tubeCoord z))
    ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (f ∘ Gauge.tubeCoord) z
      (Gauge.collarBasis (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j))] = _
  rw [hv]
  refine (congrArg (fun w => Manifold.angularForm (𝓡 3) (nodeWinding χ v i)
    (f (Gauge.tubeCoord z)) ![w]) (hA _)).trans ?_
  exact angularForm_nodeWinding_chart h v i (hbox i).1 (fun hr => (hbox i).2 hr.2) _

variable [CompactSpace M]

end Manifold3.KKT.Node
