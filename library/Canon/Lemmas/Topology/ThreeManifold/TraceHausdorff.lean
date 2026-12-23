import Canon.Topology.ThreeManifold.Surgery
import Mathlib.Topology.TietzeExtension

/-!
# The trace of surgery is Hausdorff

The trace of surgery on a framed link `L` in `ℝ³` is the one-point compactification of the
quotient `Quot L.TraceGlue` of the closed half-space `ℝ³ × (-∞, 0]` and finitely many handles
`D² × I × I`, each glued to the level `0` along `S¹ × I × I` by the tube of its component.

The quotient is Hausdorff, since it injects continuously into a normed space
(`FramedLink.traceChart`): the half-space is sent identically, a handle by a Tietze extension of
its attaching map, and a further coordinate `(1 - ‖w‖) • (1, w, q)` in a summand of its own
separates the interiors of the handles from each other and from the half-space.  It is weakly
locally compact, since a large closed box of the half-space together with all handles maps onto a
compact set which contains the open set where the half-space coordinate of the chart is small.
Mathlib's instance for the one-point compactification concludes.
-/

open Set Topology unitInterval

noncomputable section

namespace FramedLink

variable (L : FramedLink (ℝ × ℝ × ℝ))

/-- The attaching region `S¹ × I × I` of a handle `D² × I × I`. -/
def traceRim : Set (Metric.closedBall (0 : ℂ) 1 × I × I) :=
  {p | ‖(p.1 : ℂ)‖ = 1}

/-- The attaching region `S¹ × I × I` is closed in the handle `D² × I × I`. -/
theorem isClosed_traceRim : IsClosed traceRim :=
  isClosed_eq (by fun_prop) continuous_const

/-- The attaching map of the `k`-th handle, on its rim. -/
def traceRimMap (k : L.ι) : C(traceRim, ℝ × ℝ × ℝ) :=
  (L.tubularNbhd.toFun k).comp
    ⟨fun p => (⟨(p.1.1 : ℂ), mem_sphere_zero_iff_norm.2 p.2⟩, p.1.2),
      (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)⟩

/-- The attaching map of the `k`-th handle, defined on its rim, extends to a continuous map on the
whole handle. -/
theorem exists_traceHandleMap (k : L.ι) :
    ∃ φ : C(Metric.closedBall (0 : ℂ) 1 × I × I, ℝ × ℝ × ℝ), φ.restrict traceRim = L.traceRimMap k :=
  haveI : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  (L.traceRimMap k).exists_restrict_eq isClosed_traceRim

/-- A continuous extension of the attaching map of the `k`-th handle to the whole handle. -/
def traceHandleMap (k : L.ι) : C(Metric.closedBall (0 : ℂ) 1 × I × I, ℝ × ℝ × ℝ) :=
  (L.exists_traceHandleMap k).choose

/-- On the rim of the `k`-th handle the extended attaching map is the tube of the `k`-th component
of the link. -/
theorem traceHandleMap_circle (k : L.ι) (ζ : Circle) (q : I × I) :
    L.traceHandleMap k (⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q) =
      L.tubularNbhd.toFun k (ζ, q) :=
  DFunLike.congr_fun (L.exists_traceHandleMap k).choose_spec
    ⟨(⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q), Circle.norm_coe ζ⟩

open Classical in
/-- The chart of the pieces of the trace: the half-space by the identity, a handle by its
extended attaching map at the level `0`, together with `(1 - ‖w‖) • (1, w, q)` in the summand of
the handle. -/
def tracePiecesChart : L.TracePieces → ((ℝ × ℝ × ℝ) × ℝ) × (L.ι → ℝ × ℂ × ℝ × ℝ)
  | .inl p => ((p.1, (p.2 : ℝ)), 0)
  | .inr ⟨k, w, q⟩ => ((L.traceHandleMap k (w, q), 0),
      Pi.single k (1 - ‖(w : ℂ)‖, (1 - ‖(w : ℂ)‖) • (w : ℂ), (1 - ‖(w : ℂ)‖) * (q.1 : ℝ),
        (1 - ‖(w : ℂ)‖) * (q.2 : ℝ)))

/-- The chart of the pieces of the trace is continuous. -/
theorem continuous_tracePiecesChart : Continuous L.tracePiecesChart := by
  classical
  refine continuous_sum_dom.2 ⟨?_, continuous_sigma fun k => ?_⟩
  · exact ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_const)
  · exact ((map_continuous (L.traceHandleMap k)).prodMk continuous_const).prodMk
      ((continuous_single k).comp (by fun_prop))

/-- The chart of the pieces of the trace takes glued points to the same point. -/
theorem tracePiecesChart_eq_of_traceGlue {a b : L.TracePieces} (h : L.TraceGlue a b) :
    L.tracePiecesChart a = L.tracePiecesChart b := by
  obtain ⟨k, ζ, q, rfl, rfl⟩ := h
  simp [tracePiecesChart, traceHandleMap_circle, Circle.norm_coe]

/-- The chart of the glued space: the continuous injection into a normed space which makes it
Hausdorff. -/
def traceChart : Quot L.TraceGlue → ((ℝ × ℝ × ℝ) × ℝ) × (L.ι → ℝ × ℂ × ℝ × ℝ) :=
  Quot.lift L.tracePiecesChart fun _ _ => L.tracePiecesChart_eq_of_traceGlue

/-- The chart of the glued space is continuous. -/
theorem continuous_traceChart : Continuous L.traceChart :=
  continuous_quot_lift _ L.continuous_tracePiecesChart

/-- A point on the rim of a handle is glued to its image under the extended attaching map. -/
theorem quot_inr_eq_of_norm_eq_one (k : L.ι) (w : Metric.closedBall (0 : ℂ) 1) (q : I × I)
    (hw : ‖(w : ℂ)‖ = 1) :
    Quot.mk L.TraceGlue (.inr ⟨k, w, q⟩) =
      Quot.mk L.TraceGlue (.inl (L.traceHandleMap k (w, q), ⟨0, self_mem_Iic⟩)) := by
  refine Quot.sound ⟨k, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩, q, rfl, ?_⟩
  rw [← L.traceHandleMap_circle k ⟨w, mem_sphere_zero_iff_norm.2 hw⟩ q]

/-- The chart of the glued space is injective. -/
theorem injective_traceChart : Function.Injective L.traceChart := by
  classical
  rintro ⟨a⟩ ⟨b⟩ h
  change L.tracePiecesChart a = L.tracePiecesChart b at h
  rcases a with p | ⟨k, w, q⟩ <;> rcases b with p' | ⟨k', w', q'⟩
  · obtain ⟨x, t⟩ := p
    obtain ⟨x', t'⟩ := p'
    simp only [tracePiecesChart, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, ht⟩, -⟩ := h
    obtain rfl := Subtype.ext ht
    rfl
  · obtain ⟨x, t⟩ := p
    simp only [tracePiecesChart, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, ht⟩, h0⟩ := h
    have hc := congrArg Prod.fst (congrFun h0 k')
    simp only [Pi.zero_apply, Pi.single_eq_same, Prod.fst_zero] at hc
    rw [L.quot_inr_eq_of_norm_eq_one k' w' q' (by linarith)]
    exact congrArg _ (congrArg _ (Prod.ext rfl (Subtype.ext ht)))
  · obtain ⟨x', t'⟩ := p'
    simp only [tracePiecesChart, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, ht⟩, h0⟩ := h
    have hc := congrArg Prod.fst (congrFun h0 k)
    simp only [Pi.zero_apply, Pi.single_eq_same, Prod.fst_zero] at hc
    rw [L.quot_inr_eq_of_norm_eq_one k w q (by linarith)]
    exact congrArg _ (congrArg _ (Prod.ext rfl (Subtype.ext ht)))
  · simp only [tracePiecesChart, Prod.mk.injEq, and_true] at h
    obtain ⟨hφ, hs⟩ := h
    by_cases hw : ‖(w : ℂ)‖ = 1
    · have hw' : ‖(w' : ℂ)‖ = 1 := by
        have hc := congrArg Prod.fst (congrFun hs k')
        rw [Pi.single_eq_same] at hc
        by_cases hk : k' = k
        · subst hk
          rw [Pi.single_eq_same] at hc
          simp only at hc
          linarith
        · rw [Pi.single_eq_of_ne hk] at hc
          simp only [Prod.fst_zero] at hc
          linarith
      rw [L.quot_inr_eq_of_norm_eq_one k w q hw, L.quot_inr_eq_of_norm_eq_one k' w' q' hw', hφ]
    · have hc : (1 : ℝ) - ‖(w : ℂ)‖ ≠ 0 := fun h0 => hw (by linarith)
      have hk : k = k' := by
        by_contra hk
        have hc' := congrArg Prod.fst (congrFun hs k)
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hk] at hc'
        exact hc hc'
      subst hk
      have hv := congrFun hs k
      simp only [Pi.single_eq_same, Prod.mk.injEq] at hv
      obtain ⟨h1, h2, h3, h4⟩ := hv
      rw [← h1] at h2 h3 h4
      have hw2 : w = w' := Subtype.ext (smul_right_injective ℂ hc h2)
      have hq1 : q.1 = q'.1 := Subtype.ext (mul_left_cancel₀ hc h3)
      have hq2 : q.2 = q'.2 := Subtype.ext (mul_left_cancel₀ hc h4)
      rw [hw2, Prod.ext hq1 hq2]

/-- The glued space `Quot L.TraceGlue` of the half-space and the handles is Hausdorff. -/
theorem t2Space_quot_traceGlue : T2Space (Quot L.TraceGlue) :=
  T2Space.of_injective_continuous L.injective_traceChart L.continuous_traceChart

/-- The compact part of the glued space: the box `‖x‖ ≤ r`, `-r ≤ t` of the half-space together
with all the handles. -/
def traceBox (r : ℝ) : Set (Quot L.TraceGlue) :=
  Quot.mk L.TraceGlue ''
    (Sum.inl '' (Metric.closedBall (0 : ℝ × ℝ × ℝ) r ×ˢ (Subtype.val ⁻¹' Icc (-r) 0)) ∪
      range Sum.inr)

/-- The box `traceBox r` of the glued space is compact. -/
theorem isCompact_traceBox (r : ℝ) : IsCompact (L.traceBox r) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine IsCompact.image (IsCompact.union (IsCompact.image ?_ continuous_inl)
    (isCompact_range continuous_inr)) continuous_quot_mk
  exact (isCompact_closedBall _ _).prod
    (isClosed_Iic.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc)

/-- The box contains the open set where the half-space coordinate of the chart is less than
`r`. -/
theorem traceChart_preimage_subset_traceBox (r : ℝ) :
    L.traceChart ⁻¹' {y | ‖y.1.1‖ < r ∧ -r < y.1.2} ⊆ L.traceBox r := by
  rintro ⟨a⟩ ha
  change (‖(L.tracePiecesChart a).1.1‖ < r ∧ -r < (L.tracePiecesChart a).1.2) at ha
  rcases a with p | s
  · exact ⟨.inl p, .inl ⟨p, ⟨mem_closedBall_zero_iff.2 ha.1.le, ha.2.le, p.2.2⟩, rfl⟩, rfl⟩
  · exact ⟨.inr s, .inr ⟨s, rfl⟩, rfl⟩

/-- The glued space `Quot L.TraceGlue` of the half-space and the handles is weakly locally compact.
-/
theorem weaklyLocallyCompactSpace_quot_traceGlue :
    WeaklyLocallyCompactSpace (Quot L.TraceGlue) where
  exists_compact_mem_nhds x := by
    set y := L.traceChart x with hy
    refine ⟨L.traceBox (max ‖y.1.1‖ (-y.1.2) + 1), L.isCompact_traceBox _,
      Filter.mem_of_superset ((IsOpen.preimage L.continuous_traceChart ?_).mem_nhds ?_)
        (L.traceChart_preimage_subset_traceBox _)⟩
    · exact IsOpen.and (isOpen_lt (by fun_prop) continuous_const)
        (isOpen_lt continuous_const (by fun_prop))
    · have h1 := le_max_left ‖y.1.1‖ (-y.1.2)
      have h2 := le_max_right ‖y.1.1‖ (-y.1.2)
      exact ⟨by rw [← hy]; linarith, by rw [← hy]; linarith⟩

end FramedLink

/-- The trace of surgery on a framed link in `ℝ³` is a Hausdorff space. -/
theorem FramedLink.t2Space_trace (L : FramedLink (ℝ × ℝ × ℝ)) : T2Space L.Trace :=
  have := L.t2Space_quot_traceGlue
  have := L.weaklyLocallyCompactSpace_quot_traceGlue
  inferInstance
