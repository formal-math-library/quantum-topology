/-
The existence of an end function on the decomposed surface.
-/
import Canon.Lemmas.Manifold.FlowLines
import Canon.Lemmas.Manifold.LineEnds
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunctionRho
import Canon.Lemmas.Sutured.LevelNearBoundary

/-!
# Existence of end functions

The lines of the end function follow, in the manifold, a field that is tangent to the level and
points off its ends.  So they have ends on the sutures and the edges.  Near an end over an edge
the edge function increases along the lines, so a line stays in one copy of the interior of the
region or outside, and the copy is told by the edge.

## Main results

* `Sutured.BalancedDiagram.exists_isEndFunction`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

namespace SurfaceCut

variable {S : Type} [TopologicalSpace S] (C : SurfaceCut S)

open Classical in
/-- A section of the projection over the first piece. -/
def sectionA (p : S) : C.Decomposed :=
  if h : p ∈ C.pieceA then C.liftA ⟨p, h⟩ else C.liftA (C.intoPieceA p)

open Classical in
/-- A section of the projection over the second piece. -/
def sectionB (p : S) : C.Decomposed :=
  if h : p ∈ C.pieceB then C.liftB ⟨p, h⟩ else C.liftB (C.intoPieceB p)

theorem sectionA_apply (x : C.pieceA) : C.sectionA x = C.liftA x := by
  rw [sectionA, dif_pos x.2]

theorem sectionB_apply (y : C.pieceB) : C.sectionB y = C.liftB y := by
  rw [sectionB, dif_pos y.2]

theorem sectionA_proj {z : C.Decomposed} (hz : z ∈ range C.liftA) : C.sectionA (C.proj z) = z := by
  obtain ⟨x, rfl⟩ := hz
  rw [proj_liftA, sectionA_apply]

theorem sectionB_proj {z : C.Decomposed} (hz : z ∈ range C.liftB) : C.sectionB (C.proj z) = z := by
  obtain ⟨y, rfl⟩ := hz
  rw [proj_liftB, sectionB_apply]

theorem continuousAt_sectionA {p : S} (hp : p ∉ C.edgeB) : ContinuousAt C.sectionA p := by
  have h : ContinuousOn C.sectionA (C.pieceA : Set S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact C.gluing.continuous_inl.congr fun x => (C.sectionA_apply x).symm
  exact h.continuousAt (C.pieceA.isOpen.mem_nhds hp)

theorem continuousAt_sectionB {p : S} (hp : p ∉ C.edgeA) : ContinuousAt C.sectionB p := by
  have h : ContinuousOn C.sectionB (C.pieceB : Set S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact C.gluing.continuous_inr.congr fun x => (C.sectionB_apply x).symm
  exact h.continuousAt (C.pieceB.isOpen.mem_nhds hp)

/-- Over the outside of the region every point is in both pieces. -/
theorem mem_range_of_notMem {z : C.Decomposed} (hz : C.proj z ∉ C.region) :
    z ∈ range C.liftA ∧ z ∈ range C.liftB := by
  obtain ⟨w, -, huniq⟩ := C.existsUnique_proj_eq (p := C.proj z) fun h => hz (interior_subset h)
  exact ⟨⟨_, (huniq _ (C.proj_liftA ⟨_, fun h => hz (C.edgeB_subset h)⟩)).trans (huniq z rfl).symm⟩,
    ⟨_, (huniq _ (C.proj_liftB ⟨_, fun h => hz (C.edgeA_subset h)⟩)).trans (huniq z rfl).symm⟩⟩

end SurfaceCut

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- Lines of a small function on the decomposed surface that move along the field at the ends,
with their ends. -/
structure IsEndLines (D : BalancedDiagram γ) (C : SurfaceCut D.Surface)
    (W : ∀ x : M, TangentSpace (𝓡∂ 3) x) (ρ : C.Decomposed → ℝ)
    (L : C.Decomposed → ℝ → C.Decomposed) (E : C.Decomposed → M) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous ρ
  /-- It is positive. -/
  pos : ∀ z, 0 < ρ z
  /-- Its superlevel sets are compact. -/
  isCompact_ge : ∀ c, 0 < c → IsCompact {z | c ≤ ρ z}
  /-- The lines are continuous. -/
  continuousOn_line :
    ContinuousOn (fun a : C.Decomposed × ℝ => L a.1 a.2) ({z | ρ z < 2} ×ˢ Ioo 0 2)
  /-- They are parametrised by the function. -/
  apply_line : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ρ (L z r) = r
  /-- A point is on its line. -/
  line_self : ∀ z, ρ z < 2 → L z (ρ z) = z
  /-- The lines do not branch. -/
  line_line : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ∀ s ∈ Ioo (0 : ℝ) 2, L (L z r) s = L z s
  /-- They run continuously into their ends. -/
  continuousOn_end : ContinuousOn
    (fun a : C.Decomposed × ℝ => if 0 < a.2 then D.inclusion (C.proj (L a.1 a.2)) else E a.1)
    ({z | ρ z < 2} ×ˢ Ico 0 2)
  /-- The end depends on the line only. -/
  end_line : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, E (L z r) = E z
  /-- Lines with one end meet near it. -/
  exists_common : ∀ z z', ρ z < 2 → ρ z' < 2 → E z = E z' → ∀ ε, 0 < ε →
    ∃ r ∈ Ioo 0 ε, ∃ r' ∈ Ioo 0 ε,
      D.inclusion (C.proj (L z r)) = D.inclusion (C.proj (L z' r'))
  /-- A function that increases along the field increases along the lines. -/
  lt_of_pos : ∀ z, ρ z < 2 → ∀ φ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ → ∀ r r', 0 ≤ r →
    r < r' → r' < 2 → (∀ t ∈ Ioo r r', 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ
      (D.inclusion (C.proj (L z t))) (W (D.inclusion (C.proj (L z t)))))) →
    φ (if 0 < r then D.inclusion (C.proj (L z r)) else E z) < φ (D.inclusion (C.proj (L z r')))

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)

/-- The lines of the end function. -/
theorem exists_isEndLines {ρ : C.Decomposed → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρ0 : ∀ z, 0 < ρ z) (hc : ∀ c, 0 < c → IsCompact {z | c ≤ ρ z})
    {W : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hW : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ 3) M))
    {V : ∀ z : C.Decomposed, TangentSpace 𝓘(ℝ, ℂ) z}
    (hV : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, ℂ) C.Decomposed))
    (hVW : ∀ z, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ C.proj) z (V z) =
      W (D.inclusion (C.proj z)))
    {c : ℝ} (hc0 : 0 < c)
    (hcρ : ∀ z, ρ z < 3 → c ≤ (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ z (V z))) :
    ∃ L E, D.IsEndLines C W ρ L E ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun a : C.Decomposed × ℝ => L a.1 a.2) ({z | ρ z < 2} ×ˢ Ioo 0 2) := by
  obtain ⟨L, hLs, happ, hself, hline, hLd⟩ :=
    Manifold.exists_flowLines hρ hρ0 hc hV fun z hz => hc0.trans_le (hcρ z hz)
  set κ := D.inclusion ∘ C.proj
  have hκ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ κ := D.contMDiff.comp C.contMDiff_proj_real
  let a : C.Decomposed → ℝ := fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ z (V z)
  have ha' : Continuous a := continuous_iff_continuousAt.2 fun z =>
    (Manifold.contMDiffAt_mfderiv_apply (hρ z) (hV z)).continuousAt
  have hd : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun r => κ (L z r)) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((a (L z r))⁻¹ • W (κ (L z r)))) := fun z hz r hr => by
    refine ((hκ.mdifferentiable (by simp) (L z r)).hasMFDerivAt.comp r
      (hLd z hz r hr)).congr_mfderiv (ContinuousLinearMap.ext fun b => ?_)
    let K : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) κ (L z r)
    let v : ℂ := V (L z r)
    let b' : ℝ := b
    show K (b' • ((a (L z r))⁻¹ • v)) = b' • ((a (L z r))⁻¹ • (show EuclideanSpace ℝ (Fin 3) from
      W (κ (L z r))))
    rw [map_smul, map_smul, show K v = (show EuclideanSpace ℝ (Fin 3) from W (κ (L z r))) from
      hVW _]
  obtain ⟨E, hEc, hEl, hEu⟩ := Manifold.exists_lineEnds hW hρ.continuous hLs.continuousOn happ
    hline hκ.continuous ha' hc0 (fun z hz => hcρ z (by linarith)) hd
  refine ⟨L, E, ⟨hρ.continuous, hρ0, hc, hLs.continuousOn, happ, hself, hline, hEc, hEl, hEu,
    fun z hz φ hφ r r' hr hrr' hr' hpos => ?_⟩, hLs⟩
  set X : ℝ → M := fun t => if 0 < t then κ (L z t) else E z
  have hXc : ContinuousOn (φ ∘ X) (Icc r r') := hφ.continuous.comp_continuousOn
    (hEc.comp (f := fun t => (z, t)) (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨hz, hr.trans ht.1, ht.2.trans_lt hr'⟩)
  have hder : ∀ t ∈ Ioo r r', 0 < deriv (φ ∘ X) t := fun t ht => by
    have ht' : t ∈ Ioo (0 : ℝ) 2 := ⟨hr.trans_lt ht.1, ht.2.trans hr'⟩
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => φ (κ (L z r))) t _ :=
      (hφ.mdifferentiable (by simp) (κ (L z t))).hasMFDerivAt.comp t (hd z hz t ht')
    let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (κ (L z t))
    let w : EuclideanSpace ℝ (Fin 3) := W (κ (L z t))
    have h2 : HasFDerivAt (fun r => φ (κ (L z r)))
        (F.comp ((1 : ℝ →L[ℝ] ℝ).smulRight ((a (L z t))⁻¹ • w))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 h1
    have h3 := (h2.congr_of_eventuallyEq (f₁ := φ ∘ X) (by
      filter_upwards [lt_mem_nhds ht'.1] with u hu
      simp [X, hu])).hasDerivAt.deriv
    rw [h3]
    show 0 < F ((1 : ℝ) • ((a (L z t))⁻¹ • w))
    rw [one_smul, map_smul]
    exact mul_pos (inv_pos.2 (hc0.trans_le (hcρ _ (by rw [happ z hz t ht']; linarith [ht'.2]))))
      (hpos t ht)
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc r r') hXc
    (fun t ht => hder t (by rwa [interior_Icc] at ht)) (left_mem_Icc.2 hrr'.le)
    (right_mem_Icc.2 hrr'.le) hrr'
  simp only [comp_apply, X, hr.trans_lt hrr', if_true] at hmono
  exact hmono

end IsAdaptedTo

namespace IsEndLines

variable {W : ∀ x : M, TangentSpace (𝓡∂ 3) x} {ρ : C.Decomposed → ℝ}
  {L : C.Decomposed → ℝ → C.Decomposed} {E : C.Decomposed → M}
  (h : D.IsEndLines C W ρ L E) {z : C.Decomposed}

include h

theorem isOpen_domain : IsOpen {z | ρ z < 2} :=
  isOpen_lt h.continuous continuous_const

/-- A line is continuous. -/
theorem continuousOn_apply (hz : ρ z < 2) : ContinuousOn (L z) (Ioo 0 2) :=
  h.continuousOn_line.comp (f := fun r => (z, r)) (continuous_const.prodMk continuous_id).continuousOn
    fun _ hr => ⟨hz, hr⟩

/-- A line tends to its end. -/
theorem tendsto_end (hz : ρ z < 2) :
    Tendsto (fun r => D.inclusion (C.proj (L z r))) (𝓝[>] 0) (𝓝 (E z)) := by
  have h1 := h.continuousOn_end (z, 0) ⟨hz, le_rfl, two_pos⟩
  have h2 : Tendsto (fun r : ℝ => (z, r)) (𝓝[>] 0)
      (𝓝[{z | ρ z < 2} ×ˢ Ico 0 2] ((z, 0) : C.Decomposed × ℝ)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT two_pos] with r hr using ⟨hz, hr.1.le, hr.2⟩
  have h3 := h1.tendsto.comp h2
  simp only [lt_irrefl, if_false] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [hr]

/-- The ends have height zero. -/
theorem height_end (hz : ρ z < 2) : D.height (E z) = 0 :=
  (isClosed_eq D.isGradientLike.2.1.continuous continuous_const).mem_of_tendsto (h.tendsto_end hz)
    (.of_forall fun _ => (D.range_inclusion.subset ⟨_, rfl⟩).2)

/-- A line does not converge in the surface. -/
theorem not_tendsto (hz : ρ z < 2) (y : C.Decomposed) : ¬ Tendsto (L z) (𝓝[>] 0) (𝓝 y) := by
  intro hy
  have h1 : Tendsto (fun r => ρ (L z r)) (𝓝[>] 0) (𝓝 (ρ y)) := (h.continuous.tendsto y).comp hy
  have h2 : Tendsto (fun r => ρ (L z r)) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' ?_ ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT two_pos] with r hr using (h.apply_line z hz r hr).symm
  exact (h.pos y).ne' (tendsto_nhds_unique h1 h2)

/-- A line with end over an interior point off the second edges is not in the first piece near
it. -/
theorem end_mem_edgeB (hz : ρ z < 2) {p : D.Surface} (hp : E z = D.inclusion p)
    (hr : ∀ᶠ r in 𝓝[>] 0, L z r ∈ range C.liftA) : p ∈ C.edgeB := by
  by_contra hB
  have h1 : Tendsto (fun r => C.proj (L z r)) (𝓝[>] 0) (𝓝 p) :=
    D.isEmbedding.isInducing.tendsto_nhds_iff.2 (hp ▸ h.tendsto_end hz)
  refine h.not_tendsto hz _ (((C.continuousAt_sectionA hB).tendsto.comp h1).congr' ?_)
  filter_upwards [hr] with r hr using C.sectionA_proj hr

/-- A line with end over an interior point off the first edges is not in the second piece near
it. -/
theorem end_mem_edgeA (hz : ρ z < 2) {p : D.Surface} (hp : E z = D.inclusion p)
    (hr : ∀ᶠ r in 𝓝[>] 0, L z r ∈ range C.liftB) : p ∈ C.edgeA := by
  by_contra hA
  have h1 : Tendsto (fun r => C.proj (L z r)) (𝓝[>] 0) (𝓝 p) :=
    D.isEmbedding.isInducing.tendsto_nhds_iff.2 (hp ▸ h.tendsto_end hz)
  refine h.not_tendsto hz _ (((C.continuousAt_sectionB hA).tendsto.comp h1).congr' ?_)
  filter_upwards [hr] with r hr using C.sectionB_proj hr

/-- Near a line the lines run in any neighbourhood of its end for small values. -/
theorem exists_mem_nhds (hz : ρ z < 2) {U : Set M} (hU : IsOpen U) (hzU : E z ∈ U) :
    ∃ N ∈ 𝓝 z, ∃ δ ∈ Ioo (0 : ℝ) 2, (∀ z' ∈ N, ρ z' < 2) ∧
      ∀ z' ∈ N, ∀ r ∈ Ioo (0 : ℝ) δ, D.inclusion (C.proj (L z' r)) ∈ U := by
  have hev : ∀ᶠ a in 𝓝[{z | ρ z < 2} ×ˢ Ico 0 2] ((z, 0) : C.Decomposed × ℝ),
      (if 0 < a.2 then D.inclusion (C.proj (L a.1 a.2)) else E a.1) ∈ U :=
    (h.continuousOn_end (z, 0) ⟨hz, le_rfl, two_pos⟩).tendsto.eventually
      (hU.mem_nhds (by simpa using hzU))
  rw [eventually_nhdsWithin_iff, nhds_prod_eq] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1 hQ
  refine ⟨_, inter_mem hP (h.isOpen_domain.mem_nhds hz), min δ 1,
    ⟨lt_min hδ one_pos, by linarith [min_le_right δ 1]⟩, fun z' hz' => hz'.2, ?_⟩
  intro z' hz' r hr
  have hr2 : r < 2 := by linarith [hr.2, min_le_right δ 1]
  have := hPQ hz'.1 (hδQ (y := r) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2, min_le_left δ 1]))
    ⟨hz'.2, hr.1.le, hr2⟩
  simpa [hr.1] using this

/-- Where an edge function increases along the field, a line over the interior of the region
stays over it, and a line ending at the edges starts over it. -/
theorem exists_stays_weight {E₀ E₁ : Set D.Surface} (hE : E₀ ⊆ C.edgeA ∪ C.edgeB)
    (ha : D.IsAdaptedTo C S) {O : Set M} {φ θ : M → ℝ} (hw : D.IsEdgeWeight C E₀ E₁ W O φ θ)
    (hz : ρ z < 2) (hzE : E z ∈ closure (D.inclusion '' E₀)) :
    ∃ N ∈ 𝓝 z, ∃ δ ∈ Ioo (0 : ℝ) 2, (∀ z' ∈ N, ρ z' < 2) ∧
      (∀ z' ∈ N, ∀ r r', 0 < r → r ≤ r' → r' < δ →
        C.proj (L z' r) ∈ interior C.region → C.proj (L z' r') ∈ interior C.region) ∧
      ∀ r ∈ Ioo (0 : ℝ) δ, C.proj (L z r) ∈ interior C.region := by
  obtain ⟨N, hN, δ, hδ, hN2, hU⟩ := h.exists_mem_nhds hz hw.isOpen (hw.subset hzE)
  have hint : ∀ p : D.Surface, D.inclusion p ∈ O → 0 < φ (D.inclusion p) →
      p ∈ interior C.region := fun p hpO hp => by
    have hopen : IsOpen (D.inclusion ⁻¹' (O ∩ φ ⁻¹' Ioi 0)) :=
      (hw.isOpen.inter (isOpen_Ioi.preimage hw.contMDiff.continuous)).preimage
        D.contMDiff.continuous
    refine mem_interior.2 ⟨_, fun q hq => ?_, hopen, hpO, hp⟩
    exact (hw.sign q hq.1).2.2 (le_of_lt hq.2)
  refine ⟨N, hN, δ, hδ, hN2, fun z' hz' r r' hr hrr' hr' hi => ?_, fun r hr => ?_⟩
  · rcases hrr'.eq_or_lt with rfl | hlt
    · exact hi
    refine hint _ (hU z' hz' r' ⟨hr.trans hlt, hr'⟩) ?_
    have h1 := h.lt_of_pos z' (hN2 z' hz') φ hw.contMDiff r r' hr.le hlt (hr'.trans hδ.2)
      fun t ht => hw.pos _ (hU z' hz' t ⟨hr.trans ht.1, ht.2.trans hr'⟩)
    rw [if_pos hr] at h1
    exact (ha.weight_pos hE hw hi (hU z' hz' r ⟨hr, hlt.trans hr'⟩)).trans h1
  · refine hint _ (hU z (mem_of_mem_nhds hN) r hr) ?_
    have h1 := h.lt_of_pos z hz φ hw.contMDiff 0 r le_rfl hr.1 (hr.2.trans hδ.2)
      fun t ht => hw.pos _ (hU z (mem_of_mem_nhds hN) t ⟨ht.1, ht.2.trans hr.2⟩)
    rwa [if_neg (lt_irrefl _), hw.eq_zero _ hzE] at h1

omit h in
/-- A point over the region off the edges is over the interior. -/
theorem mem_interior_of_notMem {p : D.Surface} (hp : p ∈ C.region)
    (hA : p ∉ C.edgeA ∪ C.edgeB) : p ∈ interior C.region := by
  by_contra hn
  exact hA (C.frontier_subset ⟨subset_closure hp, hn⟩)

omit h in
/-- A preconnected set of times on which a line is off the edges and somewhere over the interior
of the region is all over it. -/
theorem mapsTo_interior {T : Set ℝ} (hT : IsPreconnected T) {f : ℝ → D.Surface}
    (hf : ContinuousOn f T) (hoff : ∀ t ∈ T, f t ∉ C.edgeA ∪ C.edgeB) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h₀ : f t₀ ∈ interior C.region) : ∀ t ∈ T, f t ∈ interior C.region := fun t ht =>
  (hT.image f hf).subset_left_of_subset_union isOpen_interior C.isClosed_region.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
    (by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hr : f t ∈ C.region
      · exact Or.inl (mem_interior_of_notMem hr (hoff t ht))
      · exact Or.inr hr)
    ⟨_, mem_image_of_mem f ht₀, h₀⟩ (mem_image_of_mem f ht)

variable {OA OB : Set M} {φA θA φB θB : M → ℝ} (ha : D.IsAdaptedTo C S)
  (hA : D.IsEdgeWeight C C.edgeA C.edgeB W OA φA θA)
  (hB : D.IsEdgeWeight C C.edgeB C.edgeA W OB φB θB)

include ha hA hB

/-- Near the end a line does not meet the edges and, once over the interior of the region, stays
there; if it ends at an edge it is there from the start. -/
theorem exists_stays (hz : ρ z < 2) :
    ∃ N ∈ 𝓝 z, ∃ δ ∈ Ioo (0 : ℝ) 2, (∀ z' ∈ N, ρ z' < 2) ∧
      (∀ z' ∈ N, ∀ r r', 0 < r → r ≤ r' → r' < δ →
        C.proj (L z' r) ∈ interior C.region → C.proj (L z' r') ∈ interior C.region) ∧
      (∀ r ∈ Ioo (0 : ℝ) δ, C.proj (L z r) ∉ C.edgeA ∪ C.edgeB) ∧
      (E z ∈ closure (D.inclusion '' C.edgeA) ∪ closure (D.inclusion '' C.edgeB) →
        ∀ r ∈ Ioo (0 : ℝ) δ, C.proj (L z r) ∈ interior C.region) := by
  by_cases hEA : E z ∈ closure (D.inclusion '' C.edgeA)
  · obtain ⟨N, hN, δ, hδ, hN2, h1, h2⟩ := h.exists_stays_weight subset_union_left ha hA hz hEA
    exact ⟨N, hN, δ, hδ, hN2, h1, fun r hr hp => ha.notMem_interior_of_edge hp (h2 r hr),
      fun _ => h2⟩
  by_cases hEB : E z ∈ closure (D.inclusion '' C.edgeB)
  · obtain ⟨N, hN, δ, hδ, hN2, h1, h2⟩ := h.exists_stays_weight subset_union_right ha hB hz hEB
    exact ⟨N, hN, δ, hδ, hN2, h1, fun r hr hp => ha.notMem_interior_of_edge hp (h2 r hr),
      fun _ => h2⟩
  obtain ⟨N, hN, δ, hδ, hN2, hU⟩ := h.exists_mem_nhds hz
    (isClosed_closure.union isClosed_closure).isOpen_compl
    (show E z ∈ (closure (D.inclusion '' C.edgeA) ∪ closure (D.inclusion '' C.edgeB))ᶜ from
      fun h' => h'.elim hEA hEB)
  have hoff : ∀ z' ∈ N, ∀ r ∈ Ioo (0 : ℝ) δ, C.proj (L z' r) ∉ C.edgeA ∪ C.edgeB :=
    fun z' hz' r hr hp => hU z' hz' r hr (hp.imp
      (fun h' => subset_closure (mem_image_of_mem _ h'))
      fun h' => subset_closure (mem_image_of_mem _ h'))
  refine ⟨N, hN, δ, hδ, hN2, fun z' hz' r r' hr hrr' hr' hi => ?_,
    hoff z (mem_of_mem_nhds hN), fun h' => h'.elim (fun h' => absurd h' hEA)
      fun h' => absurd h' hEB⟩
  exact mapsTo_interior isPreconnected_Icc
    (C.continuous_proj.comp_continuousOn ((h.continuousOn_apply (hN2 z' hz')).mono fun t ht =>
      ⟨hr.trans_le ht.1, lt_of_le_of_lt ht.2 (hr'.trans hδ.2)⟩))
    (fun t ht => hoff z' hz' t ⟨hr.trans_le ht.1, ht.2.trans_lt hr'⟩) (left_mem_Icc.2 hrr') hi r'
    (right_mem_Icc.2 hrr')

omit ha hA hB in
/-- A line over the interior of the region stays in its copy. -/
theorem mapsTo_sheet {T : Set ℝ} (hT : IsPreconnected T) (hz : ρ z < 2) (hT2 : T ⊆ Ioo 0 2)
    (hi : ∀ t ∈ T, C.proj (L z t) ∈ interior C.region) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    (L z t₀ ∈ D.firstSheet C → ∀ t ∈ T, L z t ∈ D.firstSheet C) ∧
      (L z t₀ ∈ D.secondSheet C → ∀ t ∈ T, L z t ∈ D.secondSheet C) := by
  obtain ⟨h1, h2, h12⟩ := IsAdaptedTo.isOpen_sheets (D := D) (C := C)
  have hc := (h.continuousOn_apply hz).mono hT2
  have hsub : L z '' T ⊆ D.firstSheet C ∪ D.secondSheet C := by
    rintro _ ⟨t, ht, rfl⟩
    exact IsAdaptedTo.mem_sheet_of_proj (hi t ht)
  exact ⟨fun h₀ t ht => (hT.image _ hc).subset_left_of_subset_union h1 h2 h12 hsub
      ⟨_, mem_image_of_mem _ ht₀, h₀⟩ (mem_image_of_mem _ ht),
    fun h₀ t ht => (hT.image _ hc).subset_right_of_subset_union h1 h2 h12 hsub
      ⟨_, mem_image_of_mem _ ht₀, h₀⟩ (mem_image_of_mem _ ht)⟩

/-- Near its end a line is in one copy of the interior of the region or outside. -/
theorem eventually_sheet (hz : ρ z < 2) :
    (∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C) ∨ (∀ᶠ r in 𝓝[>] 0, L z r ∈ D.secondSheet C) ∨
      ∀ᶠ r in 𝓝[>] 0, C.proj (L z r) ∉ C.region := by
  obtain ⟨N, -, δ, hδ, -, -, hoff, -⟩ := h.exists_stays ha hA hB hz
  have hsub : Ioo 0 δ ⊆ Ioo (0 : ℝ) 2 := Ioo_subset_Ioo le_rfl hδ.2.le
  by_cases hi : ∃ r ∈ Ioo (0 : ℝ) δ, C.proj (L z r) ∈ interior C.region
  · obtain ⟨r₀, hr₀, hi₀⟩ := hi
    have hall := mapsTo_interior isPreconnected_Ioo
      (C.continuous_proj.comp_continuousOn ((h.continuousOn_apply hz).mono hsub)) hoff hr₀ hi₀
    rcases IsAdaptedTo.mem_sheet_of_proj hi₀ with hs | hs
    · exact Or.inl (eventually_of_mem (Ioo_mem_nhdsGT hδ.1)
        ((h.mapsTo_sheet isPreconnected_Ioo hz hsub hall hr₀).1 hs))
    · exact Or.inr (Or.inl (eventually_of_mem (Ioo_mem_nhdsGT hδ.1)
        ((h.mapsTo_sheet isPreconnected_Ioo hz hsub hall hr₀).2 hs)))
  · exact Or.inr (Or.inr (eventually_of_mem (Ioo_mem_nhdsGT hδ.1) fun r hr hp =>
      hi ⟨r, hr, mem_interior_of_notMem hp (hoff r hr)⟩))

/-- A line ends over the region from one of the copies, or from outside off its closure. -/
theorem end_cases (hz : ρ z < 2) :
    (E z ∈ closure (D.inclusion '' C.region) ∧
      ((∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C) ∧
          E z ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeB ∨
        (∀ᶠ r in 𝓝[>] 0, L z r ∈ D.secondSheet C) ∧
          E z ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeA)) ∨
    E z ∈ (𝓡∂ 3).boundary M \ closure (D.inclusion '' C.region) ∧
      ∀ᶠ r in 𝓝[>] 0, C.proj (L z r) ∉ C.region := by
  have hmem : E z ∉ (𝓡∂ 3).boundary M → ∃ p, E z = D.inclusion p := fun hb => by
    obtain ⟨p, hp⟩ := D.range_inclusion.superset
      ⟨((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb, h.height_end hz⟩
    exact ⟨p, hp.symm⟩
  have hcl : (∀ᶠ r in 𝓝[>] 0, C.proj (L z r) ∈ interior C.region) →
      E z ∈ closure (D.inclusion '' C.region) := fun hev =>
    mem_closure_of_tendsto (h.tendsto_end hz)
      (hev.mono fun r hr => mem_image_of_mem _ (interior_subset hr))
  rcases h.eventually_sheet ha hA hB hz with hs | hs | hs
  · refine Or.inl ⟨hcl (hs.mono fun r hr => IsAdaptedTo.proj_mem_interior (Or.inl hr)),
      Or.inl ⟨hs, ?_⟩⟩
    by_cases hb : E z ∈ (𝓡∂ 3).boundary M
    · exact Or.inl hb
    obtain ⟨p, hp⟩ := hmem hb
    exact Or.inr ⟨p, h.end_mem_edgeB hz hp (hs.mono fun r hr => image_subset_range _ _ hr),
      hp.symm⟩
  · refine Or.inl ⟨hcl (hs.mono fun r hr => IsAdaptedTo.proj_mem_interior (Or.inr hr)),
      Or.inr ⟨hs, ?_⟩⟩
    by_cases hb : E z ∈ (𝓡∂ 3).boundary M
    · exact Or.inl hb
    obtain ⟨p, hp⟩ := hmem hb
    exact Or.inr ⟨p, h.end_mem_edgeA hz hp (hs.mono fun r hr => image_subset_range _ _ hr),
      hp.symm⟩
  · have hb : E z ∈ (𝓡∂ 3).boundary M := by
      by_contra hb
      obtain ⟨p, hp⟩ := hmem hb
      exact disjoint_left.1 C.disjoint_edges
        (h.end_mem_edgeA hz hp (hs.mono fun r hr => (C.mem_range_of_notMem hr).2))
        (h.end_mem_edgeB hz hp (hs.mono fun r hr => (C.mem_range_of_notMem hr).1))
    refine Or.inr ⟨⟨hb, fun hc => ?_⟩, hs⟩
    obtain ⟨N, -, δ, hδ, -, -, -, hin⟩ := h.exists_stays ha hA hB hz
    by_cases hE : E z ∈ closure (D.inclusion '' C.edgeA) ∪ closure (D.inclusion '' C.edgeB)
    · obtain ⟨r, hr, hr'⟩ := (hs.and (eventually_of_mem (Ioo_mem_nhdsGT hδ.1) (hin hE))).exists
      exact hr (interior_subset hr')
    obtain ⟨U, hU, hUE, hUc⟩ := D.exists_nhds_isPreconnected_surface hb (h.height_end hz)
      ((isClosed_closure.union isClosed_closure).isOpen_compl.mem_nhds hE)
    rw [← ha.closure_image_interior] at hc
    obtain ⟨_, hqU, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hc U hU
    obtain ⟨r, hr, hrU⟩ := (hs.and ((h.tendsto_end hz).eventually hU)).exists
    have hpre : IsPreconnected (D.inclusion ⁻¹' U) := by
      refine D.isEmbedding.isInducing.isPreconnected_image.1 ?_
      rwa [image_preimage_eq_inter_range]
    refine hr (interior_subset (hpre.subset_left_of_subset_union isOpen_interior
      C.isClosed_region.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      (fun q hq => ?_) ⟨p, hqU, hp⟩ hrU))
    by_cases hq' : q ∈ C.region
    · refine Or.inl (mem_interior_of_notMem hq' fun he => hUE hq (he.imp
        (fun h' => subset_closure (mem_image_of_mem _ h'))
        fun h' => subset_closure (mem_image_of_mem _ h')))
    · exact Or.inr hq'

/-- Two lines from one side with one end are equal. -/
theorem eq_of_end_eq {z' : C.Decomposed} (hz : ρ z = 1) (hz' : ρ z' = 1) (he : E z = E z')
    (hiff : (∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C) ↔
      ∀ᶠ r in 𝓝[>] 0, L z' r ∈ D.firstSheet C) : z = z' := by
  have hz2 : ρ z < 2 := by linarith
  have hz2' : ρ z' < 2 := by linarith
  have h12 : Disjoint (D.firstSheet C) (D.secondSheet C) :=
    (IsAdaptedTo.isOpen_sheets (D := D) (C := C)).2.2
  have hcase : ∀ {y}, ρ y < 2 → ∃ ε, 0 < ε ∧ ε ≤ 2 ∧ ∀ r ∈ Ioo (0 : ℝ) ε,
      (L y r ∈ D.firstSheet C → ∀ᶠ t in 𝓝[>] 0, L y t ∈ D.firstSheet C) ∧
      ((∀ᶠ t in 𝓝[>] 0, L y t ∈ D.firstSheet C) → L y r ∈ D.firstSheet C) := by
    intro y hy
    rcases h.eventually_sheet ha hA hB hy with hs | hs | hs <;>
      obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hs) <;>
      refine ⟨min ε 2, lt_min hε two_pos, min_le_right _ _, fun r hr => ?_⟩ <;>
      have hr' := hεs ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    · exact ⟨fun _ => hs, fun _ => hr'⟩
    · refine ⟨fun hf => absurd hr' (disjoint_left.1 h12 hf), fun hf => ?_⟩
      obtain ⟨t, ht, ht'⟩ := (hf.and hs).exists
      exact absurd ht' (disjoint_left.1 h12 ht)
    · refine ⟨fun hf => absurd (interior_subset (IsAdaptedTo.proj_mem_interior (Or.inl hf))) hr',
        fun hf => ?_⟩
      obtain ⟨t, ht, ht'⟩ := (hf.and hs).exists
      exact absurd (interior_subset (IsAdaptedTo.proj_mem_interior (Or.inl ht))) ht'
  obtain ⟨ε, hε, hε2, hεz⟩ := hcase hz2
  obtain ⟨ε', hε', hε2', hεz'⟩ := hcase hz2'
  obtain ⟨r, hr, r', hr', heq⟩ := h.exists_common z z' hz2 hz2' he _ (lt_min hε hε')
  have hrI : r ∈ Ioo (0 : ℝ) ε := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hrI' : r' ∈ Ioo (0 : ℝ) ε' := ⟨hr'.1, hr'.2.trans_le (min_le_right _ _)⟩
  have hr2 : r ∈ Ioo (0 : ℝ) 2 := ⟨hr.1, hrI.2.trans_le hε2⟩
  have hr2' : r' ∈ Ioo (0 : ℝ) 2 := ⟨hr'.1, hrI'.2.trans_le hε2'⟩
  have hp : C.proj (L z r) = C.proj (L z' r') := D.isEmbedding.injective heq
  have hL : L z r = L z' r' := by
    by_cases hi : C.proj (L z r) ∈ interior C.region
    · by_cases hf : L z r ∈ D.firstSheet C
      · have hf' := (hεz' r' hrI').2 (hiff.1 ((hεz r hrI).1 hf))
        rw [← C.sectionA_proj (image_subset_range _ _ hf),
          ← C.sectionA_proj (image_subset_range _ _ hf'), hp]
      · have hf' : L z' r' ∉ D.firstSheet C := fun hf' =>
          hf ((hεz r hrI).2 (hiff.2 ((hεz' r' hrI').1 hf')))
        have hs := (IsAdaptedTo.mem_sheet_of_proj hi).resolve_left hf
        have hs' := (IsAdaptedTo.mem_sheet_of_proj (hp ▸ hi)).resolve_left hf'
        rw [← C.sectionB_proj (image_subset_range _ _ hs),
          ← C.sectionB_proj (image_subset_range _ _ hs'), hp]
    · obtain ⟨w, -, huniq⟩ := C.existsUnique_proj_eq hi
      rw [huniq (L z r) rfl, huniq (L z' r') hp.symm]
  have hone : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨one_pos, one_lt_two⟩
  calc z = L z 1 := by rw [← hz, h.line_self z hz2]
    _ = L (L z r) 1 := (h.line_line z hz2 r hr2 1 hone).symm
    _ = L (L z' r') 1 := by rw [hL]
    _ = L z' 1 := h.line_line z' hz2' r' hr2' 1 hone
    _ = z' := by rw [← hz', h.line_self z' hz2']

/-- Points with small values near a point give a line that ends there, from the first copy if
they are in it. -/
theorem exists_line {l : Filter C.Decomposed} [l.NeBot] {q : M}
    (hl : Tendsto (fun y => D.inclusion (C.proj y)) l (𝓝 q)) (hl0 : Tendsto ρ l (𝓝 0)) :
    ∃ z, ρ z = 1 ∧ E z = q ∧
      ((∀ᶠ y in l, y ∈ D.firstSheet C) → ∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C) ∧
      ((∀ᶠ y in l, y ∈ D.secondSheet C) → ∀ᶠ r in 𝓝[>] 0, L z r ∈ D.secondSheet C) := by
  have hone : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨one_pos, one_lt_two⟩
  set u := Ultrafilter.of l
  have hu : (u : Filter C.Decomposed) ≤ l := Ultrafilter.of_le l
  have hlt : ∀ᶠ y in (u : Filter C.Decomposed), ρ y < 2 :=
    hu (hl0.eventually_lt_const two_pos)
  obtain ⟨z, -, hz⟩ := (h.isCompact_ge 1 one_pos).ultrafilter_le_nhds (u.map fun y => L y 1)
    (le_principal_iff.2 (hlt.mono fun y hy => (h.apply_line y hy 1 hone).ge))
  have htend : Tendsto (fun y => L y 1) u (𝓝 z) := hz
  have hρz : ρ z = 1 := tendsto_nhds_unique ((h.continuous.tendsto z).comp htend)
    (tendsto_const_nhds.congr' (hlt.mono fun y hy => (h.apply_line y hy 1 hone).symm))
  have hz2 : ρ z < 2 := by linarith
  have hback : ∀ᶠ y in (u : Filter C.Decomposed), ρ (L y 1) < 2 ∧ L (L y 1) (ρ y) = y := by
    filter_upwards [hlt] with y hy
    refine ⟨by rw [h.apply_line y hy 1 hone]; exact one_lt_two, ?_⟩
    rw [h.line_line y hy 1 hone (ρ y) ⟨h.pos y, hy⟩, h.line_self y hy]
  have hEz : E z = q := by
    have h1 : Tendsto (fun y => (L y 1, ρ y)) u
        (𝓝[{z | ρ z < 2} ×ˢ Ico 0 2] ((z, 0) : C.Decomposed × ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨htend.prodMk_nhds (hl0.mono_left hu), ?_⟩
      filter_upwards [hback, hlt] with y hy hy2 using ⟨hy.1, (h.pos y).le, hy2⟩
    have h2 := (h.continuousOn_end (z, 0) ⟨hz2, le_rfl, two_pos⟩).tendsto.comp h1
    simp only [lt_irrefl, if_false] at h2
    refine tendsto_nhds_unique h2 ((hl.mono_left hu).congr' ?_)
    filter_upwards [hback] with y hy
    simp [h.pos y, hy.2]
  obtain ⟨N, hN, δ, hδ, hN2, hstay, -, -⟩ := h.exists_stays ha hA hB hz2
  have key : ∀ {P Q : Set C.Decomposed}, IsOpen Q → Disjoint P Q →
      (∀ {y : C.Decomposed} {a b : ℝ}, y ∈ N → 0 < a → a ≤ b → b < δ → L y a ∈ P → L y b ∈ P) →
      (∀ᶠ y in l, y ∈ P) → ¬ ∀ᶠ r in 𝓝[>] 0, L z r ∈ Q := by
    intro P Q hQ hPQ hP hev hevQ
    obtain ⟨t, htQ, ht⟩ := (hevQ.and (Ioo_mem_nhdsGT hδ.1)).exists
    have h1 : ∀ᶠ y in (u : Filter C.Decomposed), L (L y 1) t ∈ Q := by
      have hc : ContinuousAt (fun y => L y t) z :=
        (h.continuousOn_line.continuousAt ((h.isOpen_domain.prod isOpen_Ioo).mem_nhds
          (show (z, t) ∈ _ from ⟨hz2, ht.1, ht.2.trans hδ.2⟩))).comp (f := fun y => (y, t))
          (continuous_id.prodMk continuous_const).continuousAt
      exact htend.eventually (hc.preimage_mem_nhds (hQ.mem_nhds htQ))
    obtain ⟨y, ⟨⟨⟨hy1, hyP⟩, hy2, hyback⟩, hyρ⟩, hyN⟩ := ((((h1.and (hu hev)).and hback).and
      ((hl0.mono_left hu).eventually_lt_const ht.1)).and (htend.eventually hN)).exists
    exact disjoint_left.1 hPQ (hP hyN (h.pos y) hyρ.le ht.2 (by rw [hyback]; exact hyP)) hy1
  obtain ⟨h1o, h2o, h12⟩ := IsAdaptedTo.isOpen_sheets (D := D) (C := C)
  have hout : IsOpen (C.proj ⁻¹' C.regionᶜ) :=
    C.isClosed_region.isOpen_compl.preimage C.continuous_proj
  have hfirst : ∀ {y : C.Decomposed} {a b : ℝ}, y ∈ N → 0 < a → a ≤ b → b < δ →
      (L y a ∈ D.firstSheet C → L y b ∈ D.firstSheet C) ∧
      (L y a ∈ D.secondSheet C → L y b ∈ D.secondSheet C) := by
    intro y a b hy ha0 hab hb
    have hi : C.proj (L y a) ∈ interior C.region → ∀ t ∈ Icc a b,
        C.proj (L y t) ∈ interior C.region := fun hi t ht =>
      hstay y hy a t ha0 ht.1 (ht.2.trans_lt hb) hi
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) 2 := fun t ht =>
      ⟨ha0.trans_le ht.1, (ht.2.trans_lt hb).trans hδ.2⟩
    exact ⟨fun hf => (h.mapsTo_sheet isPreconnected_Icc (hN2 y hy) hsub
        (hi (IsAdaptedTo.proj_mem_interior (Or.inl hf))) (left_mem_Icc.2 hab)).1 hf b
        (right_mem_Icc.2 hab),
      fun hf => (h.mapsTo_sheet isPreconnected_Icc (hN2 y hy) hsub
        (hi (IsAdaptedTo.proj_mem_interior (Or.inr hf))) (left_mem_Icc.2 hab)).2 hf b
        (right_mem_Icc.2 hab)⟩
  refine ⟨z, hρz, hEz, fun hev => ?_, fun hev => ?_⟩
  · rcases h.eventually_sheet ha hA hB hz2 with hs | hs | hs
    · exact hs
    · exact absurd hs (key h2o h12 (fun hy h0 hab hb => (hfirst hy h0 hab hb).1) hev)
    · exact absurd hs (key hout (disjoint_left.2 fun w hw hw' =>
        hw' (interior_subset (IsAdaptedTo.proj_mem_interior (Or.inl hw))))
        (fun hy h0 hab hb => (hfirst hy h0 hab hb).1) hev)
  · rcases h.eventually_sheet ha hA hB hz2 with hs | hs | hs
    · exact absurd hs (key h1o h12.symm (fun hy h0 hab hb => (hfirst hy h0 hab hb).2) hev)
    · exact hs
    · exact absurd hs (key hout (disjoint_left.2 fun w hw hw' =>
        hw' (interior_subset (IsAdaptedTo.proj_mem_interior (Or.inr hw))))
        (fun hy h0 hab hb => (hfirst hy h0 hab hb).2) hev)

end IsEndLines

/-- The points of level zero on the boundary are in the closure of the surface. -/
theorem mem_closure_range_of_boundary {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (h0 : D.height q = 0) : q ∈ closure (range D.inclusion) := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨U, -, -, hUN, -, K, -, hKU, -, -, -, y, hy, -⟩ := D.exists_slit_surface hq h0 hN
  exact ⟨y, hUN (hKU hy), hy.2⟩

/-- A weighted bound makes small values at the zeros of the function. -/
theorem tendsto_zero_of_weight {X : Type*} {l : Filter X} {f g t : X → ℝ} {k : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hle : ∀ᶠ x in l, f x * t x ^ 2 ≤ k * |g x|)
    (ht : Tendsto t l (𝓝 1)) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have hg' : Tendsto (fun x => 4 * k * |g x|) l (𝓝 0) := by
    simpa using (hg.abs).const_mul (4 * k)
  refine squeeze_zero' (.of_forall hf) ?_ hg'
  filter_upwards [hle, ht.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx hx'
  have h1 : 1 / 4 ≤ t x ^ 2 := by nlinarith
  nlinarith [hf x, abs_nonneg (g x)]

/-- **An end function exists.** -/
theorem exists_isEndFunction (ha : D.IsAdaptedTo C S) :
    ∃ ρ L E, D.IsEndFunction C ρ L E := by
  obtain ⟨s, W, hs, hs0, hsb, hW, hWt, hWs, ⟨OA, φA, θA, hA⟩, OB, φB, θB, hB⟩ := ha.exists_endField
  obtain ⟨ρ, V, c, k, hρ, hρ0, hρc, hlow, hup, hV, hVW, hc, hcρ, hρs, hρB, hρA⟩ :=
    ha.exists_endFunctionData hs hs0 hsb hW hWt hWs hA hB
  obtain ⟨L, E, h, hLs⟩ := IsAdaptedTo.exists_isEndLines hρ hρ0 hρc hW hV hVW hc hcρ
  have hsmall : ∀ {l : Filter C.Decomposed} {q : M}, q ∈ (𝓡∂ 3).boundary M →
      Tendsto (fun y => D.inclusion (C.proj y)) l (𝓝 q) → Tendsto ρ l (𝓝 0) := fun {l q} hq hl =>
    squeeze_zero (fun y => (hρ0 y).le) hρs (by
      simpa [(hsb q).2 hq] using ((hs.continuous.tendsto q).comp hl).const_mul k)
  have hcomap : ∀ (q : M) (T : Set D.Surface), q ∈ closure (D.inclusion '' T) →
      (comap D.inclusion (𝓝 q) ⊓ 𝓟 T).NeBot := fun q T hT => by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
    obtain ⟨_, hxV, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hT V hV
    exact ⟨p, hVU hxV, hp⟩
  have hfirst : ∀ (q : M), q ∈ closure (D.inclusion '' C.region) →
      q ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeB →
      ∃ z, ρ z = 1 ∧ E z = q ∧ ∀ᶠ r in 𝓝[>] 0, L z r ∈ D.firstSheet C := by
    intro q hq hqe
    rw [← ha.closure_image_interior] at hq
    have := hcomap q _ hq
    set l := (comap D.inclusion (𝓝 q) ⊓ 𝓟 (interior C.region)).map C.sectionA
    have hmem : ∀ᶠ y in l, y ∈ D.firstSheet C := by
      refine eventually_map.2 (mem_inf_of_right (mem_principal.2 fun p hp => ?_))
      have hpB : p ∉ C.edgeB := fun h' => ha.notMem_interior_of_edge (Or.inr h') hp
      exact ⟨⟨p, hpB⟩, hp, (C.sectionA_apply ⟨p, hpB⟩).symm⟩
    have hl : Tendsto (fun y => D.inclusion (C.proj y)) l (𝓝 q) := by
      refine tendsto_map'_iff.2 ((tendsto_comap.mono_left inf_le_left).congr' ?_)
      refine mem_inf_of_right (mem_principal.2 fun p hp => ?_)
      have hpB : p ∉ C.edgeB := fun h' => ha.notMem_interior_of_edge (Or.inr h') hp
      show D.inclusion p = D.inclusion (C.proj (C.sectionA p))
      rw [C.sectionA_apply ⟨p, hpB⟩, C.proj_liftA]
    have hl0 : Tendsto ρ l (𝓝 0) := by
      rcases hqe with hb | ⟨p, hp, rfl⟩
      · exact hsmall hb hl
      have hcl := subset_closure (mem_image_of_mem D.inclusion hp)
      exact tendsto_zero_of_weight (fun y => (hρ0 y).le) (hmem.mono hρB)
        (hB.eq_one _ hcl ▸ (hB.contMDiff_weight.continuous.tendsto _).comp hl)
        (hB.eq_zero _ hcl ▸ (hB.contMDiff.continuous.tendsto _).comp hl)
    obtain ⟨z, hz, hzq, hz1, -⟩ := h.exists_line ha hA hB hl hl0
    exact ⟨z, hz, hzq, hz1 hmem⟩
  have hsecond : ∀ (q : M), q ∈ closure (D.inclusion '' C.region) →
      q ∈ (𝓡∂ 3).boundary M ∪ D.inclusion '' C.edgeA →
      ∃ z, ρ z = 1 ∧ E z = q ∧ ∀ᶠ r in 𝓝[>] 0, L z r ∈ D.secondSheet C := by
    intro q hq hqe
    rw [← ha.closure_image_interior] at hq
    have := hcomap q _ hq
    set l := (comap D.inclusion (𝓝 q) ⊓ 𝓟 (interior C.region)).map C.sectionB
    have hmem : ∀ᶠ y in l, y ∈ D.secondSheet C := by
      refine eventually_map.2 (mem_inf_of_right (mem_principal.2 fun p hp => ?_))
      have hpA : p ∉ C.edgeA := fun h' => ha.notMem_interior_of_edge (Or.inl h') hp
      exact ⟨⟨p, hpA⟩, hp, (C.sectionB_apply ⟨p, hpA⟩).symm⟩
    have hl : Tendsto (fun y => D.inclusion (C.proj y)) l (𝓝 q) := by
      refine tendsto_map'_iff.2 ((tendsto_comap.mono_left inf_le_left).congr' ?_)
      refine mem_inf_of_right (mem_principal.2 fun p hp => ?_)
      have hpA : p ∉ C.edgeA := fun h' => ha.notMem_interior_of_edge (Or.inl h') hp
      show D.inclusion p = D.inclusion (C.proj (C.sectionB p))
      rw [C.sectionB_apply ⟨p, hpA⟩, C.proj_liftB]
    have hl0 : Tendsto ρ l (𝓝 0) := by
      rcases hqe with hb | ⟨p, hp, rfl⟩
      · exact hsmall hb hl
      have hcl := subset_closure (mem_image_of_mem D.inclusion hp)
      exact tendsto_zero_of_weight (fun y => (hρ0 y).le) (hmem.mono hρA)
        (hA.eq_one _ hcl ▸ (hA.contMDiff_weight.continuous.tendsto _).comp hl)
        (hA.eq_zero _ hcl ▸ (hA.contMDiff.continuous.tendsto _).comp hl)
    obtain ⟨z, hz, hzq, -, hz2⟩ := h.exists_line ha hA hB hl hl0
    exact ⟨z, hz, hzq, hz2 hmem⟩
  refine ⟨ρ, L, E, hρ, hρ0, hρc, hlow, hup, hLs, h.apply_line, h.line_self, h.line_line,
    h.continuousOn_end, h.end_line, fun z hz => h.end_cases ha hA hB hz,
    fun z z' hz hz' he hiff => h.eq_of_end_eq ha hA hB hz hz' he hiff, fun i w hw => ?_,
    hfirst, hsecond⟩
  -- a suture off the closure of the region
  set q := γ.suture i w
  have hqb : q ∈ (𝓡∂ 3).boundary M := γ.collar_subset i ⟨_, rfl⟩
  have hq0 : D.height q = 0 := by
    obtain ⟨-, -, -, hsut⟩ := D.isGradientLike.2.2.2.2.2.2.1
    exact hsut i w
  have := hcomap q univ (by rw [image_univ]; exact mem_closure_range_of_boundary hqb hq0)
  set l := (comap D.inclusion (𝓝 q) ⊓ 𝓟 univ).map C.sectionA
  have hl : Tendsto (fun y => D.inclusion (C.proj y)) l (𝓝 q) := by
    refine tendsto_map'_iff.2 ((tendsto_comap.mono_left inf_le_left).congr' ?_)
    refine mem_inf_of_left (mem_comap.2 ⟨_, isClosed_closure.isOpen_compl.mem_nhds hw, ?_⟩)
    intro p hp
    have hpB : p ∉ C.edgeB := fun h' =>
      hp (subset_closure (mem_image_of_mem _ (C.edgeB_subset h')))
    show D.inclusion p = D.inclusion (C.proj (C.sectionA p))
    rw [C.sectionA_apply ⟨p, hpB⟩, C.proj_liftA]
  obtain ⟨z, hz, hzq, -⟩ := h.exists_line ha hA hB hl (hsmall hqb hl)
  exact ⟨z, hz, hzq⟩

end BalancedDiagram

end Sutured
