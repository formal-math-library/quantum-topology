/-
The linearised equation along a rectangle in two frames.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.Published5.RegularRectangle.SmoothFamily
import Canon.Published5.RegularRectangle

/-!
# Frames along a rectangle

Two frames along one rectangle differ by a field of invertible maps that is smooth off the four
vertices and has limits there, so it carries the admitted right-hand sides and unknowns to admitted
ones, and the one linearised operator to the other.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5

variable {d : ℕ} {h : ℝ}

theorem vertexPoint_zero : vertexPoint 0 = cornerPoint :=
  funext fun q => add_zero (cornerPoint q)

theorem mem_rectangleStrip_of_mem_interior {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : p ∈ rectangleStrip h :=
  ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, fun e => by
    rcases e with rfl | rfl <;> exact lt_irrefl _ hp.1.1⟩

/-- The rectangle is a neighbourhood of each of its points in the strip. -/
theorem rectangleStrip_mem_nhdsWithin {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    rectangleStrip h ∈ 𝓝[strip] p :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((toFinite {((0 : ℝ), (0 : ℝ)), (0, h)}).isClosed.isOpen_compl.mem_nhds hp.2))

/-- Far out the strip has no vertex. -/
theorem endRegion_subset_rectangleStrip (σ : ℤˣ) :
    Orientation.endRegion σ |h| ⊆ rectangleStrip h := fun p hp => ⟨hp.1, fun e => by
  have h2 := hp.2
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases e with rfl | rfl <;> simp at h2 <;>
    cases abs_cases h <;> linarith⟩

/-- Deep in the ends at the two vertices on the edge their coordinates are those of points of the
rectangle. -/
theorem exists_vertexPoint_mem (hh : 0 < h) : ∃ N, 1 ≤ N ∧ ∀ q ∈ Orientation.endRegion (-1) N,
    q.2 < 0 ∧ vertexPoint 0 q ∈ rectangleStrip h ∧ vertexPoint h q ∈ rectangleStrip h := by
  obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt hh
  refine ⟨max 1 R, le_max_left _ _, fun q hq => ?_⟩
  have h2 : max 1 R < -q.2 := by simpa using hq.2
  obtain ⟨hm, hneg⟩ := cornerPoint_mem_of_endRegion (q := q) ⟨hq.1, by
    simpa using (le_max_left 1 R).trans_lt h2⟩
  have hn := hR q (by linarith [le_max_right 1 R])
  have hlt : |(cornerPoint q).2| < h := (norm_snd_le _).trans_lt hn
  have h0 : cornerPoint q ≠ 0 := hm.2
  rw [vertexPoint_zero]
  refine ⟨hneg, ⟨hm.1, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro (e | e)
    · exact h0 e
    · rw [e, abs_of_pos hh] at hlt
      exact lt_irrefl _ hlt
  · exact ⟨by simpa [vertexPoint] using hm.1.1, mem_univ _⟩
  · rintro (e | e)
    · have := congrArg Prod.snd e
      simp [vertexPoint] at this
      rw [eq_neg_of_add_eq_zero_left this, abs_neg, abs_of_pos hh] at hlt
      exact lt_irrefl _ hlt
    · exact h0 (by simpa [vertexPoint, Prod.ext_iff] using e)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {r r' : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-! ### The linearised equation is local -/

/-- A function that is smooth near an inner point agrees there with one of compact support. -/
theorem exists_eventuallyEq_of_contDiffOn {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    {ξ : ℝ × ℝ → Fin d → ℂ} {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝 p) (hξ : ContDiffOn ℝ ∞ ξ O) :
    ∃ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η ∧ η =ᶠ[𝓝 p] ξ ∧ ∃ a b R : ℝ, 0 < a ∧ b < 1 ∧
      ∀ q : ℝ × ℝ, q.1 < a ∨ b < q.1 ∨ R < |q.2| → η q = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hO ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp))
  set ρ := ε / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hε
  let β : ContDiffBump p := ⟨ρ / 2, ρ, half_pos hρ0, half_lt_self hρ0⟩
  set η : ℝ × ℝ → Fin d → ℂ := fun q => β q • ξ q with hη
  have hβ : ∀ q, ρ ≤ dist q p → η q = 0 := fun q hq => by
    simp [hη, β.zero_of_le_dist hq]
  have hfst : ∀ a : ℝ, |a - p.1| ≤ ρ → a ∈ Ioo (0 : ℝ) 1 := fun a ha =>
    (hball (show (a, p.2) ∈ Metric.ball p ε by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact ha.trans_lt (half_lt_self hε))).2.1
  refine ⟨η, contDiff_iff_contDiffAt.2 fun q => ?_, ?_, p.1 - ρ, p.1 + ρ, |p.2| + ρ,
    (hfst _ (by simp [abs_of_pos hρ0])).1, (hfst _ (by simp [abs_of_pos hρ0])).2, fun q hq =>
      hβ q ?_⟩
  · rcases lt_or_ge (dist q p) ε with hq | hq
    · exact β.contDiffAt.smul (hξ.contDiffAt (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds hq) fun q' hq' => (hball hq').1))
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (show ρ < dist q p from (half_lt_self hε).trans_le hq)] with q' hq'
      exact hβ q' hq'.le
  · filter_upwards [β.eventuallyEq_one] with q hq
    simp [hη, hq]
  · rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq]
    rcases hq with hq | hq | hq
    · left
      linarith [neg_abs_le (q.1 - p.1)]
    · left
      linarith [le_abs_self (q.1 - p.1)]
    · right
      linarith [abs_sub_abs_le_abs_sub q.2 p.2]

/-- The linearised equation at an inner point, for a section that is smooth near it: the equation is
local. -/
theorem frame_triangleOperator_of_contDiffOn (hl : IsTriangleLinearization r K) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {ξ : ℝ × ℝ → Fin d → ℂ} {O : Set (ℝ × ℝ)}
    (hO : O ∈ 𝓝 p) (hξ : ContDiffOn ℝ ∞ ξ O) :
    r.frame p (triangleOperator r K ξ p) = triangleWeight p •
      (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
        (show Fin d → ℂ from K (stripPoint p) (r.map p)
          (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
        fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K (r.map p) (stripPoint p, e))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1))) := by
  obtain ⟨η, hη, hev, a, b, R, ha, hb, h0⟩ := exists_eventuallyEq_of_contDiffOn hp hO hξ
  have hev' : (fun p' => r.frameInChart (r.map p) p' (η p')) =ᶠ[𝓝 p]
      fun p' => r.frameInChart (r.map p) p' (ξ p') := by
    filter_upwards [hev] with q hq
    rw [hq]
  have h := hl η (mem_triangleSections_of_eq_zero hη ha hb h0) p hp
  rwa [triangleOperator_congr r K hev, hev'.fderiv_eq, hev.self_of_nhds] at h

/-- Smooth functions with compact support inside the rectangle are admitted unknowns. -/
theorem mem_rectangleSections_of_eq_zero {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiff ℝ ∞ η)
    {a b R : ℝ} (ha : 0 < a) (hb : b < 1)
    (h0 : ∀ p : ℝ × ℝ, p.1 < a ∨ b < p.1 ∨ R < |p.2| → η p = 0) : η ∈ rectangleSections d h := by
  have h1 := mem_triangleSections_of_eq_zero hη ha hb h0
  have h2 := mem_triangleSections_of_eq_zero (η := fun p => η (p + (0, h)))
    (hη.comp (contDiff_id.add contDiff_const)) (R := R + |h|) ha hb fun p hp => h0 _ (by
      refine hp.imp (fun e => by simpa using e) (Or.imp (fun e => by simpa using e) fun e => ?_)
      have := abs_sub_abs_le_abs_sub p.2 (-h)
      rw [abs_neg, sub_neg_eq_add] at this
      exact (lt_sub_iff_add_lt.2 e).trans_le this)
  refine ⟨⟨fun p hp => ?_, hη.contDiffOn, h1.1.2.2.1, h1.1.2.2.2.1, ?_, h2.1.2.2.2.2⟩, h1.2⟩
  · by_contra hc
    refine hp (mem_rectangleStrip_of_mem_interior ⟨⟨?_, ?_⟩, mem_univ _⟩)
    · by_contra e
      exact hc (h0 p (Or.inl ((not_lt.1 e).trans_lt ha)))
    · by_contra e
      exact hc (h0 p (Or.inr (Or.inl (hb.trans_le (not_lt.1 e)))))
  · rw [vertexPoint_zero]
    exact h1.1.2.2.2.2

/-- The linearised equation at inner points of the rectangle is that at those of the triangle. -/
theorem isRectangleLinearization_iff :
    IsRectangleLinearization r K h ↔ IsTriangleLinearization r K := by
  have hO : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    fun p hp => (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  refine ⟨fun hl ξ hξ p hp => ?_, fun hl ξ hξ p hp => ?_⟩
  · obtain ⟨η, hη, hev, a, b, R, ha, hb, h0⟩ := exists_eventuallyEq_of_contDiffOn hp (hO p hp)
      (hξ.1.2.1.mono fun q hq => mem_triangleStrip_of_mem_interior hq)
    have hev' : (fun p' => r.frameInChart (r.map p) p' (η p')) =ᶠ[𝓝 p]
        fun p' => r.frameInChart (r.map p) p' (ξ p') := by
      filter_upwards [hev] with q hq
      rw [hq]
    have e := hl η (mem_rectangleSections_of_eq_zero hη ha hb h0) p hp
    rw [rectangleOperator, map_smul, triangleOperator_congr r K hev, hev'.fderiv_eq,
      hev.self_of_nhds, mul_smul] at e
    exact smul_right_injective _ (triangleWeight_pos (p := p - (0, h)) fun e' =>
      hp.1.1.ne' (by simpa using congrArg Prod.fst e')).ne' e
  · rw [rectangleOperator, map_smul, frame_triangleOperator_of_contDiffOn hl hp (hO p hp)
      (hξ.1.2.1.mono fun q hq => mem_rectangleStrip_of_mem_interior hq), smul_smul]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

namespace IsRectangleFrame

variable (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)

include hr

theorem map_eq : ∀ p ∈ rectangleStrip h, r.map p = diskExtension u (stripPoint p) :=
  hr.1

/-- The frame is one on the rectangle. -/
theorem isFramedOn : IsFramedOn r (rectangleStrip h) :=
  ⟨hr.2.1, hr.2.2.1⟩

theorem contDiffOn_potential : ContDiffOn ℝ ∞ r.potential (rectangleStrip h) :=
  hr.2.2.2.1

theorem image_realVectors (t : ℝ) :
    r.frame (1, t) '' realVectors d = tangentVectors Tα (r.map (1, t)) ∧
      (t < 0 → r.frame (0, t) '' realVectors d = tangentVectors Tβ (r.map (0, t))) ∧
      (0 < t → t < h → r.frame (0, t) '' realVectors d = tangentVectors Tγ (r.map (0, t))) ∧
      (h < t → r.frame (0, t) '' realVectors d = tangentVectors Tδ (r.map (0, t))) :=
  hr.2.2.2.2.1 t

theorem hasEnd : r.HasEnd x (-1) ∧ (vertexRep r K 0).HasEnd y (-1) ∧
    (vertexRep r K h).HasEnd v (-1) ∧ r.HasEnd w 1 :=
  hr.2.2.2.2.2.1

theorem isLinearization : IsTriangleLinearization r K :=
  isRectangleLinearization_iff.1 hr.2.2.2.2.2.2

end IsRectangleFrame


/-- Two frames along one rectangle have one map. -/
theorem IsRectangleFrame.map_eq_map (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)
    (hr' : IsRectangleFrame r' K h Tα Tβ Tγ Tδ x y v w u) {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    r'.map p = r.map p :=
  (hr'.map_eq p hp).trans (hr.map_eq p hp).symm

/-- Deep in the end at a vertex on the edge the representative read there is smooth. -/
theorem isFramedOn_vertexRep {h' N : ℝ} (hr : IsFramedOn r (rectangleStrip h))
    (hN : ∀ q ∈ Orientation.endRegion (-1) N, q.2 < 0 ∧ vertexPoint h' q ∈ rectangleStrip h) :
    IsFramedOn (vertexRep r K h') (Orientation.endRegion (-1) N) := by
  refine ⟨fun q hq => hr.1 _ (hN q hq).2, ?_⟩
  have h1 : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (vertexPoint h' a.1, a.2))
      (Orientation.endRegion (-1) N ×ˢ univ) :=
    ((contDiffOn_cornerPoint.comp contDiff_fst.contDiffOn fun a ha => (hN _ ha.1).1).add
      contDiffOn_const).prodMk contDiff_snd.contDiffOn
  exact hr.2.comp h1.contMDiffOn fun a ha => ⟨(hN _ ha.1).2, mem_univ _⟩

/-- A function that decays at a vertex on the edge still does so after a change of frame. -/
theorem convergesAtEnd_reframe_vertex {h' N : ℝ} {z : X} (hr : IsFramedOn r (rectangleStrip h))
    (hr' : IsFramedOn r' (rectangleStrip h)) (hm : ∀ p ∈ rectangleStrip h, r'.map p = r.map p)
    (hN : ∀ q ∈ Orientation.endRegion (-1) N, q.2 < 0 ∧ vertexPoint h' q ∈ rectangleStrip h)
    (he : (vertexRep r K h').HasEnd z (-1)) (he' : (vertexRep r' K h').HasEnd z (-1))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ (rectangleStrip h))
    (hd : ConvergesAtEnd (ξ ∘ vertexPoint h') (fun _ => 0) (-1)) :
    ConvergesAtEnd (r.reframe r' 0 ξ ∘ vertexPoint h') (fun _ => 0) (-1) := by
  have h := convergesAtEnd_reframe (Subset.refl _) (isFramedOn_vertexRep hr hN)
    (isFramedOn_vertexRep hr' hN) (fun q hq => hm _ (hN q hq).2) he he' (ξ := ξ ∘ vertexPoint h')
    (hξ.comp ((contDiffOn_cornerPoint.mono fun q hq => (hN q hq).1).add contDiffOn_const)
      fun q hq => (hN q hq).2) hd
  convert h using 1
  funext q
  show r'.coframe (vertexPoint h' q) _ = r'.coframe (vertexPoint h' q) _
  simp only [Function.comp_apply, sub_zero, Prod.mk.eta]
  rfl

/-- **The change of frame keeps the admitted right-hand sides.** -/
theorem reframe_mem_rectangleTargets (hh : 0 < h)
    (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)
    (hr' : IsRectangleFrame r' K h Tα Tβ Tγ Tδ x y v w u) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ rectangleTargets d h) : r.reframe r' 0 ξ ∈ rectangleTargets d h := by
  obtain ⟨h0, hs, hl, hu, hy, hv⟩ := hξ
  have e : r.reframe r' 0 ξ = fun p => Orientation.frameChange r r' 0 p (ξ p) := by
    funext p
    simp [Orientation.reframe_eq, stripShift]
  have hm := fun p hp => hr.map_eq_map hr' (p := p) hp
  obtain ⟨N, -, hN⟩ := exists_vertexPoint_mem hh
  exact ⟨fun p hp => by rw [e]; simp [h0 p hp],
    e ▸ (contDiffOn_frameChange_zero hr.isFramedOn hr'.isFramedOn hm).clm_apply hs,
    convergesAtEnd_reframe (endRegion_subset_rectangleStrip _) hr.isFramedOn hr'.isFramedOn hm
      hr.hasEnd.1 hr'.hasEnd.1 hs hl,
    convergesAtEnd_reframe (endRegion_subset_rectangleStrip _) hr.isFramedOn hr'.isFramedOn hm
      hr.hasEnd.2.2.2 hr'.hasEnd.2.2.2 hs hu,
    convergesAtEnd_reframe_vertex hr.isFramedOn hr'.isFramedOn hm
      (fun q hq => ⟨(hN q hq).1, (hN q hq).2.1⟩) hr.hasEnd.2.1 hr'.hasEnd.2.1 hs hy,
    convergesAtEnd_reframe_vertex hr.isFramedOn hr'.isFramedOn hm
      (fun q hq => ⟨(hN q hq).1, (hN q hq).2.2⟩) hr.hasEnd.2.2.1 hr'.hasEnd.2.2.1 hs hv⟩

/-- **The change of frame keeps the admitted unknowns.** -/
theorem reframe_mem_rectangleSections (hh : 0 < h)
    (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)
    (hr' : IsRectangleFrame r' K h Tα Tβ Tγ Tδ x y v w u) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ rectangleSections d h) : r.reframe r' 0 ξ ∈ rectangleSections d h := by
  have hmem := reframe_mem_rectangleTargets hh hr hr' hξ.1
  have hm := fun p hp => hr.map_eq_map hr' (p := p) hp
  have key : ∀ q ∈ rectangleStrip h, ∀ T : Set X,
      r.frame q '' realVectors d = tangentVectors T (r.map q) →
      r'.frame q '' realVectors d = tangentVectors T (r'.map q) →
      ξ q ∈ realVectors d → r.reframe r' 0 ξ q ∈ realVectors d := by
    intro q hq T h h' hξq
    obtain ⟨w, hw, hwe⟩ : r.frame q (ξ q) ∈ r'.frame q '' realVectors d := by
      rw [h', hm q hq, ← h]
      exact mem_image_of_mem _ hξq
    show r'.coframe q (r.frame (q.1, q.2 - 0) (ξ (q.1, q.2 - 0))) ∈ realVectors d
    rwa [sub_zero, Prod.mk.eta, ← hwe, hr'.isFramedOn.coframe_frame hq]
  have hzero : ∀ p ∉ rectangleStrip h, r.reframe r' 0 ξ p ∈ realVectors d := fun p hp => by
    rw [hmem.1 p hp]
    exact fun _ => rfl
  refine ⟨hmem, fun t => ⟨?_, ?_⟩⟩
  · by_cases ht : ((0 : ℝ), t) ∈ rectangleStrip h
    · have h0 := hr.image_realVectors t
      have h0' := hr'.image_realVectors t
      rcases lt_trichotomy t 0 with h1 | rfl | h1
      · exact key _ ht Tβ (h0.2.1 h1) (h0'.2.1 h1) (hξ.2 t).1
      · exact absurd (Or.inl rfl) ht.2
      rcases lt_trichotomy t h with h2 | rfl | h2
      · exact key _ ht Tγ (h0.2.2.1 h1 h2) (h0'.2.2.1 h1 h2) (hξ.2 t).1
      · exact absurd (Or.inr rfl) ht.2
      · exact key _ ht Tδ (h0.2.2.2 h2) (h0'.2.2.2 h2) (hξ.2 t).1
    · exact hzero _ ht
  · by_cases ht : ((1 : ℝ), t) ∈ rectangleStrip h
    · exact key _ ht Tα (hr.image_realVectors t).1 (hr'.image_realVectors t).1 (hξ.2 t).2
    · exact hzero _ ht

/-- The changes of frame in the two directions are inverse. -/
theorem reframe_reframe_rectangle (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)
    (hr' : IsRectangleFrame r' K h Tα Tβ Tγ Tδ x y v w u) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ∀ p ∉ rectangleStrip h, ξ p = 0) : r'.reframe r 0 (r.reframe r' 0 ξ) = ξ := by
  funext p
  simp only [StripRep.reframe, sub_zero, Prod.mk.eta]
  by_cases hp : p ∈ rectangleStrip h
  · rw [hr'.isFramedOn.frame_coframe hp, hr.isFramedOn.coframe_frame hp]
  · simp [hξ p hp]

/-! ### The operator -/

/-- **The change of frame carries the one linearised operator to the other** at inner points. -/
theorem triangleOperator_reframe_interior {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S)
    (hr' : IsFramedOn r' S) (hm : ∀ q ∈ S, r'.map q = r.map q) (hl : IsTriangleLinearization r K)
    (hl' : IsTriangleLinearization r' K) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ S)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hS : S ∈ 𝓝 p) :
    triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p := by
  have hps := mem_of_mem_nhds hS
  have hfr : ∀ q ∈ S, r'.frame q (r.reframe r' 0 ξ q) = r.frame q (ξ q) := fun q hq => by
    simp only [StripRep.reframe, sub_zero, Prod.mk.eta]
    exact hr'.frame_coframe hq _
  have hsm : ContDiffOn ℝ ∞ (r.reframe r' 0 ξ) S := by
    have e : r.reframe r' 0 ξ = fun p => Orientation.frameChange r r' 0 p (ξ p) := by
      funext p
      simp [Orientation.reframe_eq, stripShift]
    exact e ▸ (contDiffOn_frameChange_zero hr hr' hm).clm_apply hξ
  have e := frame_triangleOperator_of_contDiffOn hl hp hS hξ
  have e' := frame_triangleOperator_of_contDiffOn hl' hp hS hsm
  have hg : (fun q => r'.frameInChart (r'.map p) q (r.reframe r' 0 ξ q)) =ᶠ[𝓝 p]
      fun q => r.frameInChart (r.map p) q (ξ q) := by
    filter_upwards [hS] with q hq
    simp only [StripRep.frameInChart]
    show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p))
      (r'.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r'.frame q (r.reframe r' 0 ξ q)) = _
    rw [hfr q hq, hm p hps, hm q hq]
    rfl
  have hu : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q)) =ᶠ[𝓝 p]
      fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q) := by
    filter_upwards [hS] with q hq
    rw [hm p hps, hm q hq]
  rw [hg.fderiv_eq, hu.fderiv_eq, hfr p hps, hm p hps, ← e] at e'
  rw [← hr'.coframe_frame hps (triangleOperator r' K _ p), e', StripRep.reframe, sub_zero]

/-- The rectangles with heights in `H`, in the coordinates of the strip. -/
def rectangleStrips (H : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {a | a.1 ∈ H ∧ a.2 ∈ rectangleStrip a.1}

/-- The coordinates of the strip are smooth. -/
theorem contDiffAt_stripPoint {p : ℝ × ℝ} (hp : p ∈ strip) : ContDiffAt ℝ ∞ stripPoint p := by
  rw [show stripPoint = fun q : ℝ × ℝ => stripMap ((q.1 : ℂ) + q.2 * Complex.I) from
    funext Orientation.stripPoint_eq_stripMap]
  have hre : ((p.1 : ℂ) + p.2 * Complex.I).re = p.1 := by simp
  refine (StripDisc.contDiffAt_stripMap (exp_pi_I_mul_add_I_ne_zero (hre.symm ▸ hp.1.1)
    (hre.symm ▸ hp.1.2))).comp p ?_
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt

/-- The points of the rectangle are those of the disk without the four vertices. -/
theorem stripPoint_mem_rectangle {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    ‖stripPoint p‖ ≤ 1 ∧
      stripPoint p ∉ ({-Complex.I, -1, fourthVertex h, Complex.I} : Set ℂ) := by
  have h1 := continuousOn_stripPoint_triangle.2
    (show p ∈ FarFloer.ContactIndependence.triangleStrip from ⟨hp.1, fun e => hp.2 (Or.inl e)⟩)
  refine ⟨mem_closedBall_zero_iff.1 h1.1, ?_⟩
  rintro (e | e | e | e)
  · exact h1.2 (Or.inl e)
  · exact h1.2 (Or.inr (Or.inl e))
  · exact hp.2 (Or.inr (TrianglePlane.stripPoint_injOn hp.1
      ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ e))
  · exact h1.2 (Or.inr (Or.inr e))

/-- A smooth family is smooth in the coordinates of the strip. -/
theorem IsSmoothOverRectangles.contMDiffOn_strip {H : Set ℝ}
    {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsSmoothOverRectangles H J) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (ℝ × ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨a.2.1, J a.1.1 (stripPoint a.1.2) a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (rectangleStrips H ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ => (a.1, stripPoint a.2)) (rectangleStrips H) :=
    fun a ha => contDiffWithinAt_fst.prodMk
      ((contDiffAt_stripPoint ha.2.1).comp a contDiffAt_snd).contDiffWithinAt
  exact hJ.comp ((h1.contMDiffOn.comp contMDiffOn_fst fun a ha => ha.1).prodMk contMDiffOn_snd)
    fun a ha => ⟨⟨ha.1.1, stripPoint_mem_rectangle ha.1.2⟩, mem_univ _⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the rectangle the operator is given by its formula. -/
theorem rectangleOperator_of_mem {ξ : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    rectangleOperator r K h ξ p = (triangleWeight (p - (0, h)) * triangleWeight p) •
      (fderivWithin ℝ ξ strip p (1, 0) +
        frameStructure r K p (fderivWithin ℝ ξ strip p (0, 1)) + r.potential p (ξ p)) := by
  have hp' : p ∈ FarFloer.ContactIndependence.triangleStrip := ⟨hp.1, fun e => hp.2 (Or.inl e)⟩
  rw [rectangleOperator, triangleOperator, if_pos hp', smul_smul]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Off the rectangle the operator is zero. -/
theorem rectangleOperator_of_notMem {ξ : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ}
    (hp : p ∉ rectangleStrip h) : rectangleOperator r K h ξ p = 0 := by
  by_cases hp' : p ∈ FarFloer.ContactIndependence.triangleStrip
  · obtain rfl : p = (0, h) := by
      by_contra e
      exact hp ⟨hp'.1, fun h' => h'.elim hp'.2 e⟩
    simp [rectangleOperator, triangleWeight]
  · rw [rectangleOperator, triangleOperator, if_neg hp', smul_zero]

/-- The weights are continuous. -/
theorem continuous_triangleWeight : Continuous triangleWeight :=
  Real.continuous_sqrt.comp (continuous_const.sub
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg.rexp)

variable {H : Set ℝ} {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The operator is continuous up to the edges.** -/
theorem continuousOn_rectangleOperator (hJ : IsSmoothOverRectangles H J) (hH : h ∈ H)
    (hr : IsFramedOn r (rectangleStrip h)) (hB : ContDiffOn ℝ ∞ r.potential (rectangleStrip h))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ (rectangleStrip h)) :
    ContinuousOn (rectangleOperator r (J h) h ξ) (rectangleStrip h) := by
  have hD : ContinuousOn (fderivWithin ℝ ξ strip) (rectangleStrip h) := fun p hp =>
    ((((hξ p hp).mono_of_mem_nhdsWithin (rectangleStrip_mem_nhdsWithin hp)).fderivWithin_right
      Orientation.uniqueDiffOn_strip (m := 0) (by simp) hp.1).continuousWithinAt).mono sdiff_subset
  refine ContinuousOn.congr (f := fun p => (triangleWeight (p - (0, h)) * triangleWeight p) •
    (fderivWithin ℝ ξ strip p (1, 0) + r.coframe p (J h (stripPoint p) (r.map p)
      (r.frame p (fderivWithin ℝ ξ strip p (0, 1)))) + r.potential p (ξ p)))
    ?_ fun p hp => rectangleOperator_of_mem hp
  refine ((continuous_triangleWeight.comp (continuous_id.sub continuous_const)).mul
    continuous_triangleWeight).continuousOn.smul
      (((hD.clm_apply continuousOn_const).add ?_).add
        (hB.continuousOn.clm_apply hξ.continuousOn))
  exact continuousOn_coframe_apply hr (A := fun q => J h (stripPoint q))
    (hJ.contMDiffOn_strip.continuousOn.comp
      ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      fun a ha => ⟨⟨hH, ha.1⟩, mem_univ _⟩)
    (hD.clm_apply continuousOn_const)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Functions that are continuous on the rectangle are equal if they are so inside. -/
theorem eqOn_rectangleStrip {F : Type*} [TopologicalSpace F] [T2Space F] {f g : ℝ × ℝ → F}
    (hf : ContinuousOn f (rectangleStrip h)) (hg : ContinuousOn g (rectangleStrip h))
    (he : EqOn f g (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) : EqOn f g (rectangleStrip h) :=
  EqOn.of_subset_closure he hf hg (fun _ hp => mem_rectangleStrip_of_mem_interior hp)
    (sdiff_subset.trans Orientation.strip_subset_closure_interior)

/-- **The change of frame carries the one linearised operator to the other.** -/
theorem rectangleOperator_reframe (hh : 0 < h) (hJ : IsSmoothOverRectangles H J) (hH : h ∈ H)
    (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hr' : IsRectangleFrame r' (J h) h Tα Tβ Tγ Tδ x y v w u) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ rectangleTargets d h) :
    rectangleOperator r' (J h) h (r.reframe r' 0 ξ) =
      r.reframe r' 0 (rectangleOperator r (J h) h ξ) := by
  have hm := fun p hp => hr.map_eq_map hr' (p := p) hp
  have e : r.reframe r' 0 (rectangleOperator r (J h) h ξ) =
      fun p => Orientation.frameChange r r' 0 p (rectangleOperator r (J h) h ξ p) := by
    funext p
    simp [Orientation.reframe_eq, stripShift]
  have key : EqOn (rectangleOperator r' (J h) h (r.reframe r' 0 ξ))
      (r.reframe r' 0 (rectangleOperator r (J h) h ξ)) (rectangleStrip h) := by
    refine eqOn_rectangleStrip (continuousOn_rectangleOperator hJ hH hr'.isFramedOn
      hr'.contDiffOn_potential (reframe_mem_rectangleTargets hh hr hr' hξ).2.1) ?_ fun p hp => ?_
    · exact e ▸ (contDiffOn_frameChange_zero hr.isFramedOn hr'.isFramedOn hm).continuousOn.clm_apply
        (continuousOn_rectangleOperator hJ hH hr.isFramedOn hr.contDiffOn_potential hξ.2.1)
    · have h1 := triangleOperator_reframe_interior hr.isFramedOn hr'.isFramedOn hm
        hr.isLinearization hr'.isLinearization hξ.2.1 hp (Filter.mem_of_superset
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq =>
            mem_rectangleStrip_of_mem_interior hq)
      simp only [StripRep.reframe, sub_zero, Prod.mk.eta] at h1 ⊢
      rw [rectangleOperator, h1, rectangleOperator, map_smul, map_smul]
  funext p
  by_cases hp : p ∈ rectangleStrip h
  · exact key hp
  · simp [rectangleOperator_of_notMem hp, StripRep.reframe]

/-- **The change of frame carries the one derivative in the height to the other.** -/
theorem heightDerivative_reframe (hr : IsFramedOn r (rectangleStrip h))
    (hm : ∀ p ∈ rectangleStrip h, r'.map p = r.map p) (χ : ℝ → ℝ) :
    heightDerivative r' J h χ = r.reframe r' 0 (heightDerivative r J h χ) := by
  funext p
  simp only [StripRep.reframe, sub_zero, Prod.mk.eta]
  by_cases hp : p ∈ rectangleStrip h
  · have hu : (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map p')) =ᶠ[𝓝[strip] p]
        fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p') := by
      filter_upwards [rectangleStrip_mem_nhdsWithin hp] with q hq
      rw [hm p hp, hm q hq]
    simp only [heightDerivative, if_pos hp, map_smul]
    rw [hr.frame_coframe hp, hu.fderivWithin_eq (by rw [hm p hp]), hm p hp]
  · simp [heightDerivative, if_neg hp]

end Published5

end
