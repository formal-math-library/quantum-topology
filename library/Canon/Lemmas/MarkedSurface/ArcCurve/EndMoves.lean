/-
The outcomes of the reduction of itineraries: closed edges, monogons and digons.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.FoldedFace
import Canon.Lemmas.MarkedSurface.ArcCurve.Lift
import Canon.Lemmas.MarkedSurface.ArcCurve.Reduce
import Canon.MarkedSurface.TaggedArc.Arc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The outcomes of the reduction

A reduced itinerary without crossings runs along a side, an outcome of the reduction is a loop in
one face or a monogon.  An itinerary along an interior side is ambient isotopic to the closed
edge; along a boundary side it cuts out a digon; the two loops cut out monogons, and the lifts
of a loop in one face have equal cusps at both ends.

## Main results

* `MarkedSurface.Itinerary.ambientIsotopic_closure_edgeSet_of_n_eq_zero`
* `MarkedSurface.Itinerary.cutsOutUnpuncturedPolygon_of_isBoundaryEdge`
* `MarkedSurface.Itinerary.cutsOutUnpuncturedPolygon_of_isMonogon`
* `MarkedSurface.IsFaceLoop.cutsOutUnpuncturedPolygon`
* `MarkedSurface.IsFaceLoop.exists_isLiftedArc`
-/

open Set Metric Topology Filter Surface Surface.TriangleDisc
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

section General

variable {P : Set S} {F E : Type*} {T : Surface.IdealTriangulation {x : S // x ∉ P} F E}

omit [T2Space S] in
/-- The curve of an itinerary without crossings is the image of its one piece. -/
theorem Itinerary.carrier_eq_of_n_eq_zero {Q : Itinerary T} (hn : Q.n = 0) :
    Q.carrier = discMap T (Q.face 0) '' Q.arc 0 := by
  ext x
  simp only [Itinerary.carrier, mem_iUnion, exists_prop, hn, Nat.le_zero, exists_eq_left]

omit [T2Space S] in
/-- A closed piece between the corners at the ends of a side is the chord of that side. -/
theorem Itinerary.arc_eq_of_corners {Q : Itinerary T} (hst : Q.IsStraight) (hn : Q.n = 0)
    {k : Fin 3}
    (hends : Q.start 0 = corner k ∧ Q.finish 0 = corner (k + 1) ∨
      Q.start 0 = corner (k + 1) ∧ Q.finish 0 = corner k) :
    Q.arc 0 = segment ℝ (corner k) (corner (k + 1)) := by
  rw [hst 0 (by omega)]
  rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  exact segment_symm ℝ _ _

variable [CompactSpace S]

/-- **An itinerary along an interior side is the closed edge** up to ambient isotopy. -/
theorem Itinerary.ambientIsotopic_closure_edgeSet_of_n_eq_zero (hP : P.Finite) {Q : Itinerary T}
    (hst : Q.IsStraight) (hn : Q.n = 0) {k : Fin 3}
    (hends : Q.start 0 = corner k ∧ Q.finish 0 = corner (k + 1) ∨
      Q.start 0 = corner (k + 1) ∧ Q.finish 0 = corner k)
    (hne : ¬ T.IsBoundaryEdge (T.side (Q.face 0) k)) :
    AmbientIsotopic P Q.carrier (closure (Subtype.val '' T.edgeSet (T.side (Q.face 0) k))) := by
  rw [Q.carrier_eq_of_n_eq_zero hn, Q.arc_eq_of_corners hst hn hends]
  set f := Q.face 0
  -- the partner side
  obtain ⟨⟨g, l⟩, hgl, hside⟩ : ∃ c : F × Fin 3, (f, k) ≠ c ∧ T.side f k = T.side c.1 c.2 := by
    by_contra hcon
    push Not at hcon
    refine hne ⟨(f, k), rfl, fun c hc => ?_⟩
    by_contra hcne
    exact hcon c (Ne.symm hcne) hc.symm
  obtain ⟨D, rfl, hDa, hDb⟩ := exists_capData k le_rfl zero_lt_one le_rfl
  obtain ⟨D', rfl, hDa', hDb'⟩ := exists_capData l le_rfl zero_lt_one le_rfl
  let W : DoubleCell T :=
    ⟨f, g, D, D', hgl, hside, by rw [hDa', hDb, sub_self], by rw [hDb', hDa, sub_zero]⟩
  obtain ⟨Φ⟩ := W.exists_cellMap hP
  have hl : D.left = corner D.k := by rw [CapData.left, hDa, sideArc_zero]
  have hr : D.right = corner (D.k + 1) := by rw [CapData.right, hDb, sideArc_one]
  rw [← hl, ← hr]
  obtain ⟨m, hm⟩ := D.interior_region_nonempty
  obtain ⟨hA, hAr, hAi⟩ :=
    D.isArc_bent (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hm D.left_ne_right
  set A := segment ℝ D.left m ∪ segment ℝ m D.right
  -- the chord to the bent arc, in the face
  have hseg : segment ℝ D.left D.right ⊆ ball (0 : ℂ) 1 ∪ {D.left, D.right} := by
    intro z hz
    by_cases h : z ∈ ({D.left, D.right} : Set ℂ)
    · exact Or.inr h
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
      exact Or.inl (mem_ball_zero_iff.2
        (norm_lt_one_of_mem_segment D.norm_left D.norm_right D.left_ne_right hz h.1 h.2))
  have hAb : A ⊆ ball (0 : ℂ) 1 ∪ {D.left, D.right} := by
    intro z hz
    by_cases h : z ∈ ({D.left, D.right} : Set ℂ)
    · exact Or.inr h
    · have h' := hAi ⟨hz, h⟩
      rw [D.interior_region] at h'
      exact Or.inl (mem_ball_zero_iff.2 h'.1)
  have hdis : Disjoint (discMap T f '' ball (0 : ℂ) 1) (discMap T f '' sphere (0 : ℂ) 1) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    obtain ⟨-, rfl⟩ := eq_of_discMap_eq_of_mem_ball hP hz (sphere_subset_closedBall hw) e.symm
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
  have hdisP : Disjoint (discMap T f '' ball (0 : ℂ) 1) P := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzP
    obtain ⟨i, rfl⟩ := (discMap_mem_iff hP (ball_subset_closedBall hz)).1 hzP
    exact (mem_ball_zero_iff.1 hz).ne (norm_corner i)
  have h1 := ambientIsotopic_union_of_crosscuts (continuousOn_discMap hP f)
    (fun z hz w hw e => (eq_of_discMap_eq_of_mem_ball hP hz (ball_subset_closedBall hw) e).2)
    (isOpen_image_discMap hP f isOpen_ball subset_rfl) hdis hdisP
    (O := ∅) (empty_disjoint _) (Jordan.isArc_segment D.left_ne_right) hA D.norm_left
    D.norm_right hseg hAb
  rw [empty_union, empty_union] at h1
  refine exists_isotopy_trans h1 ?_
  -- the bent arc to the diameter, in the double cell
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hPm : Φ.P ((-1 : ℝ) : ℂ) = D.left := by
    rw [Φ.P_diameter _ hm1, CapData.left]
    congr 1
    show (D.a * (1 - -1) + D.b * (1 + -1)) / 2 = D.a
    ring
  have hPp : Φ.P ((1 : ℝ) : ℂ) = D.right := by
    rw [Φ.P_diameter _ hp1, CapData.right]
    congr 1
    show (D.a * (1 - 1) + D.b * (1 + 1)) / 2 = D.b
    ring
  have hL : Jordan.IsArc ({z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∩ Φ.P ⁻¹' A) ((-1 : ℝ) : ℂ)
      ((1 : ℝ) : ℂ) :=
    hA.inter_preimage (DoubleCell.CellMap.isCompact_half _) Φ.continuousOn_P Φ.injOn_P
      (Φ.image_P.symm ▸ hAr) (DoubleCell.CellMap.ofReal_mem_half hm1 _)
      (DoubleCell.CellMap.ofReal_mem_half hp1 _) hPm hPp
  have hLb : {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∩ Φ.P ⁻¹' A ⊆
      ball (0 : ℂ) 1 ∪ {((-1 : ℝ) : ℂ), ((1 : ℝ) : ℂ)} := by
    rintro z ⟨hz, hzA⟩
    by_cases he : Φ.P z ∈ ({D.left, D.right} : Set ℂ)
    · exact Or.inr (he.imp
        (fun e => Φ.injOn_P hz (DoubleCell.CellMap.ofReal_mem_half hm1 _) (e.trans hPm.symm))
        fun e => Φ.injOn_P hz (DoubleCell.CellMap.ofReal_mem_half hp1 _) (e.trans hPp.symm))
    · have h := hAi ⟨hzA, he⟩
      rw [D.interior_region] at h
      exact Or.inl (mem_ball_zero_iff.2 ((Φ.form_P_pos_iff hz).1 h.2))
  have hne1 : ((-1 : ℝ) : ℂ) ≠ ((1 : ℝ) : ℂ) := by
    rw [Ne, Complex.ofReal_inj]
    norm_num
  have hdiam : segment ℝ ((-1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ⊆
      ball (0 : ℂ) 1 ∪ {((-1 : ℝ) : ℂ), ((1 : ℝ) : ℂ)} := by
    intro z hz
    by_cases h : z ∈ ({((-1 : ℝ) : ℂ), ((1 : ℝ) : ℂ)} : Set ℂ)
    · exact Or.inr h
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
      exact Or.inl (mem_ball_zero_iff.2
        (norm_lt_one_of_mem_segment (by simp) (by simp) hne1 hz h.1 h.2))
  have h2 := ambientIsotopic_union_of_crosscuts (M := P) Φ.continuousOn Φ.injOn
    (Φ.image_ball ▸ W.isOpen_openCell hP) Φ.disjoint_sphere
    (Φ.image_ball ▸ W.disjoint_openCell hP) (O := ∅) (empty_disjoint _) hL
    (Jordan.isArc_segment hne1) (by simp) (by simp) hLb hdiam
  rw [empty_union, empty_union, Φ.image_inter_preimage_P hAr] at h2
  suffices himgψ : closure (Subtype.val '' T.edgeSet (T.side f D.k)) =
      Φ.ψ '' segment ℝ ((-1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) by
    rw [himgψ]
    exact h2
  rw [closure_edgeSet_eq_image_sideArc T hP]
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨((2 * t - 1 : ℝ) : ℂ), ?_, ?_⟩
    · refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
      simp only [Complex.real_smul]
      push_cast
      ring
    · have hx : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Φ.eq_P _ (DoubleCell.CellMap.ofReal_mem_half hx 1).1 (by simp), Φ.P_diameter _ hx]
      show discMap T f (sideArc D.k _) = _
      congr 2
      rw [hDa, hDb]
      ring
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    have hx : b - a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨sideArc D.k b, ⟨b, ⟨hb, by linarith⟩, rfl⟩, ?_⟩
    rw [show a • ((-1 : ℝ) : ℂ) + b • ((1 : ℝ) : ℂ) = ((b - a : ℝ) : ℂ) by
      simp only [Complex.real_smul]; push_cast; ring]
    rw [Φ.eq_P _ (DoubleCell.CellMap.ofReal_mem_half hx 1).1 (by simp), Φ.P_diameter _ hx]
    show _ = discMap T f (sideArc D.k _)
    congr 2
    show b = (D.a * (1 - (b - a)) + D.b * (1 + (b - a))) / 2
    rw [hDa, hDb]
    linarith

/-- A homeomorphism of the plane which carries the closed disc to the closed cell of a loop in a
face, the point `1` to its corner. -/
theorem exists_homeomorph_faceLoop {J : Set ℂ} {i : Fin 3} (hJ : Jordan.IsJordanCurve J)
    (hJb : J ⊆ ball (0 : ℂ) 1 ∪ {corner i}) (hi : corner i ∈ J) :
    ∃ Φ : ℂ ≃ₜ ℂ, Φ '' sphere (0 : ℂ) 1 = J ∧ Φ 1 = corner i ∧
      Φ '' closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 ∪ {corner i} := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hc : ‖Ψ (corner i)‖ = 1 := mem_sphere_zero_iff_norm.1 (hΨ ▸ mem_image_of_mem Ψ hi)
  have hc0 : Ψ (corner i) ≠ 0 := fun h => by simp [h] at hc
  let R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (Ψ (corner i)) hc0
  have hR : R '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
    ext z
    simp only [mem_image, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨w, hw, rfl⟩
      show ‖Ψ (corner i) * w‖ = 1
      rw [norm_mul, hc, hw, mul_one]
    · intro hz
      refine ⟨(Ψ (corner i))⁻¹ * z, by rw [norm_mul, norm_inv, hc, hz]; norm_num, ?_⟩
      show Ψ (corner i) * ((Ψ (corner i))⁻¹ * z) = z
      rw [mul_inv_cancel_left₀ hc0]
  set Φ := R.trans Ψ.symm
  have himg : Φ '' sphere (0 : ℂ) 1 = J := by
    show (Ψ.symm ∘ R) '' sphere (0 : ℂ) 1 = J
    rw [image_comp, hR, ← hΨ, Homeomorph.image_symm, Ψ.injective.preimage_image]
  refine ⟨Φ, himg, ?_, ?_⟩
  · show Ψ.symm (Ψ (corner i) * 1) = corner i
    rw [mul_one, Ψ.symm_apply_apply]
  have hcell : Jordan.cell (sphere (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero]
    exact Jordan.cell_frontier_of_convex (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
  rw [← hcell, ← Jordan.cell_image, himg]
  refine union_subset ?_ hJb
  have hsub : Jordan.inside J ⊆ closedBall (0 : ℂ) 1 :=
    Jordan.inside_subset_closedBall (hJb.trans (union_subset ball_subset_closedBall
      (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 (norm_corner i).le))))
  intro z hz
  rw [← hJ.interior_cell] at hz
  refine Or.inl ?_
  rw [← interior_closedBall (0 : ℂ) one_ne_zero]
  exact interior_mono (union_subset hsub (hJb.trans (union_subset ball_subset_closedBall
    (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 (norm_corner i).le))))) hz

/-- **The lifts of a loop in one face have one cusp at both ends.** -/
theorem IsFaceLoop.exists_isLiftedArc {G C X ι : Type*} [Group G] [CircularOrder C]
    [MulAction G C] [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
    {p : X → {x : S // x ∉ P}} {cusp : C → Filter X}
    {U : FareySet.IdealTriangulation G p cusp ι} {m : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ P} (Fin m) ι}
    {π : C × C × C → Fin m × Fin 3} (hP : P.Finite)
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) {A : Set S} (hA : IsFaceLoop T₀ A) :
    ∃ (γ : I → S) (u : Ioo (0 : ℝ) 1 → X) (a : C), Continuous γ ∧ range γ = A ∧ γ 0 ∈ P ∧
      γ 1 ∈ P ∧
      (∀ s t, γ (FareySet.toUnitInterval s) = γ (FareySet.toUnitInterval t) → s = t) ∧
      FareySet.IsLiftedArc p cusp γ u a a := by
  obtain ⟨g, J, i, hJ, hJb, hi, rfl⟩ := hA
  obtain ⟨Φ, himg, h1, hball⟩ := exists_homeomorph_faceLoop hJ hJb hi
  obtain ⟨c, hc⟩ := FareySet.IdealTriangulation.exists_isLiftedFace hπ g
  obtain ⟨L, hLc, hLp, hLlim⟩ := hc.exists_lift hL
  let q : ℝ → ℂ := fun t => Φ (Circle.exp (2 * Real.pi * t))
  have hqc : Continuous q := Φ.continuous.comp
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))
  have hq0 : q 0 = corner i := by simp [q, h1]
  have hq1 : q 1 = corner i := by simp [q, h1]
  have hqJ : ∀ t, q t ∈ J := fun t =>
    himg ▸ mem_image_of_mem Φ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))
  have hqin : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → q t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rcases hJb (hqJ t) with h | h
    · exact h
    · have he : (Circle.exp (2 * Real.pi * t) : ℂ) = 1 :=
        Φ.injective ((show q t = _ from h).trans h1.symm)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Subtype.ext he)
      have hn' : t = n := mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) (by linarith)
      rw [hn'] at ht
      have h1 : (0 : ℤ) < n := by exact_mod_cast ht.1
      have h2 : n < 1 := by exact_mod_cast ht.2
      omega
  have hqJb : ∀ t, q t ∈ closedBall (0 : ℂ) 1 := fun t =>
    hball.trans (union_subset ball_subset_closedBall
      (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 (norm_corner i).le)))
      (mem_image_of_mem Φ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le))
  have hdom : ∀ t : Ioo (0 : ℝ) 1, q t ∈ closedBall (0 : ℂ) 1 \ range corner := fun t =>
    ⟨hqJb t, fun ⟨j, hj⟩ => (mem_ball_zero_iff.1 (hqin t.2)).ne (hj ▸ norm_corner j)⟩
  refine ⟨fun t => discMap T₀ g (q t), fun t => L (toTriangle (q t)), c i,
    (continuousOn_discMap hP g).comp_continuous (hqc.comp continuous_subtype_val)
      (fun t => hqJb t), ?_, ?_, ?_, fun s t hst => ?_, ?_, fun t => ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem _ (hqJ t)
    · rintro _ ⟨w, hw, rfl⟩
      rw [← himg] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = ⟨z, hz⟩ := ⟨_, Circle.exp_arg _⟩
      obtain ⟨s, hs, hsθ⟩ : ∃ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * s) = Circle.exp θ := by
        refine ⟨Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        rw [Circle.exp_eq_exp]
        refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
        rw [Int.fract]
        field_simp
        push_cast
        ring
      refine ⟨⟨s, hs⟩, ?_⟩
      show discMap T₀ g (Φ (Circle.exp (2 * Real.pi * s))) = _
      rw [hsθ]
      exact congrArg (fun w => discMap T₀ g (Φ w)) (congrArg Subtype.val hθ)
  · show discMap T₀ g (q 0) ∈ P
    rw [hq0, discMap_corner]
    exact cornerPoint_mem T₀ hP g i
  · show discMap T₀ g (q 1) ∈ P
    rw [hq1, discMap_corner]
    exact cornerPoint_mem T₀ hP g i
  · have h := Φ.injective (eq_of_discMap_eq_of_mem_ball hP (hqin s.2) (hqJb t) hst).2
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Subtype.ext h)
    have hn' : (s : ℝ) - t = n := mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0)
      (by linarith)
    have h1 : (n : ℝ) < 1 := by linarith [s.2.2, t.2.1]
    have h2 : -1 < (n : ℝ) := by linarith [s.2.1, t.2.2]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    obtain rfl : n = 0 := by omega
    exact Subtype.ext (sub_eq_zero.1 (by simpa using hn'))
  · exact hLc.comp (continuousOn_toTriangle.comp_continuous (hqc.comp continuous_subtype_val) hdom)
  · show (p (L (toTriangle (q t)))).1 = discMap T₀ g (q t)
    rw [hLp, discMap_eq (coord_mem_idealTriangle (hdom t).1 (hdom t).2)]
    exact congrArg (fun u => (T₀.faceMap g u).1) (Subtype.ext (coe_toTriangle (hdom t)))
  · refine (hLlim i).comp ((tendsto_toTriangle i).comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall hdom⟩))
    exact hq0 ▸ (hqc.tendsto 0).comp tendsto_comap
  · refine (hLlim i).comp ((tendsto_toTriangle i).comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall hdom⟩))
    exact hq1 ▸ (hqc.tendsto 1).comp tendsto_comap

end General

section Polygons

variable [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S} {F E : Type*}
  {T : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} F E}

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The upper half circle of the segment of a disc goes onto its chord. -/
theorem exists_norm_eq_one_of_mem_chord (D : CapData) {h : ℂ → ℂ}
    (himg : h '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} = D.region)
    (hd : ∀ x ∈ Icc (-1 : ℝ) 1, h x = sideArc D.k ((D.a * (1 - x) + D.b * (1 + x)) / 2))
    (hint : ∀ z, ‖z‖ < 1 → 0 < 1 * z.im → h z ∈ interior D.region) {x : ℂ}
    (hx : x ∈ segment ℝ D.left D.right) : ∃ z, ‖z‖ = 1 ∧ 0 ≤ z.im ∧ h z = x := by
  obtain ⟨z, hz, rfl⟩ : x ∈ h '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} := by
    rw [himg]
    exact ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
      (mem_closedBall_zero_iff.2 D.norm_left.le) (mem_closedBall_zero_iff.2 D.norm_right.le) hx),
      (D.form_eq_zero hx).ge⟩
  refine ⟨z, le_antisymm hz.1 (not_lt.1 fun hlt => ?_), by linarith [hz.2], rfl⟩
  have h0 := D.form_eq_zero hx
  rcases eq_or_lt_of_le hz.2 with hi | hi
  · have hzr : (z.re : ℂ) = z := Complex.ext rfl (by simp; linarith)
    obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hlt)
    rw [← hzr, hd _ ⟨h1.le, h2.le⟩] at h0
    have := mul_lt_mul_of_pos_right D.lt (sub_pos.2 h2)
    have := mul_lt_mul_of_pos_right D.lt (neg_lt_iff_pos_add'.1 h1)
    refine (D.form_pos ⟨?_, ?_⟩).ne' h0 <;> linarith
  · have h' := hint z hlt hi
    rw [D.interior_region] at h'
    exact h'.2.ne' h0

/-- **An itinerary along a boundary side cuts out a digon.** -/
theorem Itinerary.cutsOutUnpuncturedPolygon_of_isBoundaryEdge {Q : Itinerary T}
    (hst : Q.IsStraight) (hn : Q.n = 0) {k : Fin 3}
    (hends : Q.start 0 = corner k ∧ Q.finish 0 = corner (k + 1) ∨
      Q.start 0 = corner (k + 1) ∧ Q.finish 0 = corner k)
    (hbd : T.IsBoundaryEdge (T.side (Q.face 0) k)) :
    CutsOutUnpuncturedPolygon (𝓡∂ 2) M Q.carrier := by
  have hP : (↑M : Set S).Finite := M.finite_toSet
  rw [Q.carrier_eq_of_n_eq_zero hn, Q.arc_eq_of_corners hst hn hends]
  set f := Q.face 0
  obtain ⟨D, rfl, hDa, hDb⟩ := exists_capData k le_rfl zero_lt_one le_rfl
  have hl : D.left = corner D.k := by rw [CapData.left, hDa, sideArc_zero]
  have hr : D.right = corner (D.k + 1) := by rw [CapData.right, hDb, sideArc_one]
  rw [← hl, ← hr]
  obtain ⟨h, hc, hi, himg, hd, hs, hint⟩ :=
    D.exists_param (ε := 1) (Or.inl rfl) (c := D.a) (d := D.b) (Or.inl ⟨rfl, rfl⟩)
  -- the disc squeezed onto the upper half disc
  let squash : ℂ → ℂ := fun z => ⟨z.re, (z.im + Real.sqrt (1 - z.re ^ 2)) / 2⟩
  have hsquashc : Continuous squash := Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun z : ℂ => (z.re, (z.im + Real.sqrt (1 - z.re ^ 2)) / 2))
  have hsquashre : ∀ z, (squash z).re = z.re := fun z => rfl
  have hsquashim : ∀ z, (squash z).im = (z.im + Real.sqrt (1 - z.re ^ 2)) / 2 := fun z => rfl
  have hsquashinj : Function.Injective squash := fun z w e => by
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    rw [hsquashre, hsquashre] at h1
    rw [hsquashim, hsquashim, h1] at h2
    exact Complex.ext h1 (by linarith)
  have hsq : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im ^ 2 ≤ 1 - z.re ^ 2 := fun z hz => by
    have h1 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h1
    nlinarith [norm_nonneg z]
  have himabs : ∀ z : ℂ, ‖z‖ ≤ 1 → |z.im| ≤ Real.sqrt (1 - z.re ^ 2) := fun z hz =>
    Real.abs_le_sqrt (hsq z hz)
  have hsquashH : ∀ z : ℂ, ‖z‖ ≤ 1 → squash z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} := by
    intro z hz
    obtain ⟨h1, h2⟩ := abs_le.1 (himabs z hz)
    refine ⟨?_, by rw [one_mul, hsquashim]; linarith⟩
    have h3 := Real.sq_sqrt ((sq_nonneg z.im).trans (hsq z hz))
    rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply, hsquashre, hsquashim]
    nlinarith
  have hupper : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → squash z = z := by
    intro z hz hzi
    refine Complex.ext rfl ?_
    have h1 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h1
    rw [hsquashim, show 1 - z.re ^ 2 = z.im ^ 2 by nlinarith, Real.sqrt_sq hzi]
    ring
  have hlower : ∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → squash z = (z.re : ℂ) := by
    intro z hz hzi
    refine Complex.ext rfl ?_
    have h1 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h1
    rw [hsquashim, show 1 - z.re ^ 2 = (-z.im) ^ 2 by nlinarith,
      Real.sqrt_sq (neg_nonneg.2 hzi), Complex.ofReal_im]
    ring
  have hreg : ∀ z : closedBall (0 : ℂ) 1, h (squash z) ∈ D.region := fun z =>
    himg ▸ mem_image_of_mem h (hsquashH z (mem_closedBall_zero_iff.1 z.2))
  have hcb : ∀ z : closedBall (0 : ℂ) 1, h (squash z) ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (hreg z).1
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hsquash1 : squash ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := hupper _ (by simp) (by simp)
  have hsquashm1 : squash ((-1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := hupper _ (by simp) (by simp)
  have hh1 : h ((1 : ℝ) : ℂ) = D.right := by
    rw [hd _ hp1, CapData.right]
    ring_nf
  have hhm1 : h ((-1 : ℝ) : ℂ) = D.left := by
    rw [hd _ hm1, CapData.left]
    ring_nf
  have hsig : ∀ {z : closedBall (0 : ℂ) 1} {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → squash (x : ℂ) = (x : ℂ) →
      h (squash z) = h (x : ℂ) → (z : ℂ) = (x : ℂ) := fun {z x} hx hsquashx e =>
    hsquashinj ((hi (hsquashH z (mem_closedBall_zero_iff.1 z.2))
      ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx, by simp⟩ e).trans
        hsquashx.symm)
  -- the vertices
  have hvert : ∀ z : closedBall (0 : ℂ) 1, h (squash z) ∈ range corner →
      ((z : ℂ) = 1 ∧ h (squash z) = D.right) ∨ ((z : ℂ) = -1 ∧ h (squash z) = D.left) := by
    rintro z ⟨j, hj⟩
    obtain ⟨t, ht, hte⟩ := D.mem_arc_of_mem_region (hreg z) (hj ▸ norm_corner j)
    rw [hDa, hDb] at ht
    rcases Itinerary.eq_zero_or_one_of_mem_range_corner ht ⟨j, hj.trans hte.symm⟩ with rfl | rfl
    · have e : h (squash z) = D.left := by rw [← hte, hl, sideArc_zero]
      exact Or.inr ⟨(hsig hm1 hsquashm1 (e.trans hhm1.symm)).trans (by simp), e⟩
    · have e : h (squash z) = D.right := by rw [← hte, hr, sideArc_one]
      exact Or.inl ⟨(hsig hp1 hsquash1 (e.trans hh1.symm)).trans (by simp), e⟩
  refine ⟨fun z => discMap T f (h (squash z)),
    (continuousOn_discMap hP f).comp_continuous
      (hc.comp_continuous (hsquashc.comp continuous_subtype_val) fun z =>
        hsquashH z (mem_closedBall_zero_iff.1 z.2)) hcb,
    fun z w e => ?_, ?_, ?_, fun z hz => ?_⟩
  · replace e : discMap T f (h (squash z)) = discMap T f (h (squash w)) := e
    by_cases hzc : h (squash z) ∈ range corner
    · have hwc : h (squash w) ∈ range corner :=
        (discMap_mem_iff hP (hcb w)).1 (e ▸ (discMap_mem_iff hP (hcb z)).2 hzc)
      have hzM : discMap T f (h (squash z)) ∈ M := (discMap_mem_iff hP (hcb z)).2 hzc
      rcases hvert z hzc with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases hvert w hwc with ⟨b, -⟩ | ⟨b, -⟩
      · exact Or.inl (Subtype.ext (a.trans b.symm))
      · exact Or.inr ⟨hzM, Or.inl ⟨a, b⟩⟩
      · exact Or.inr ⟨hzM, Or.inr ⟨a, b⟩⟩
      · exact Or.inl (Subtype.ext (a.trans b.symm))
    left
    refine Subtype.ext (hsquashinj (hi (hsquashH z (mem_closedBall_zero_iff.1 z.2))
      (hsquashH w (mem_closedBall_zero_iff.1 w.2)) ?_))
    rcases eq_or_lt_of_le (hreg z).1 with hn1 | hn1
    · have hwn : ‖h (squash w)‖ = 1 := by
        by_contra hne'
        obtain ⟨-, e'⟩ := eq_of_discMap_eq_of_mem_ball hP
          (mem_ball_zero_iff.2 (lt_of_le_of_ne (hreg w).1 hne')) (hcb z) e.symm
        exact hne' (e'.symm ▸ hn1)
      have hwc : h (squash w) ∉ range corner := fun hwc =>
        hzc ((discMap_mem_iff hP (hcb z)).1 (e.symm ▸ (discMap_mem_iff hP (hcb w)).2 hwc))
      obtain ⟨t, ht, hte⟩ := D.mem_arc_of_mem_region (hreg z) hn1
      obtain ⟨s, hs, hse⟩ := D.mem_arc_of_mem_region (hreg w) hwn
      rw [hDa, hDb] at ht hs
      have ht' : 0 < t ∧ t < 1 :=
        ⟨lt_of_le_of_ne ht.1 fun h0 => hzc ⟨D.k, by rw [← hte, ← h0, sideArc_zero]⟩,
          lt_of_le_of_ne ht.2 fun h0 => hzc ⟨D.k + 1, by rw [← hte, h0, sideArc_one]⟩⟩
      have hs' : 0 < s ∧ s < 1 :=
        ⟨lt_of_le_of_ne hs.1 fun h0 => hwc ⟨D.k, by rw [← hse, ← h0, sideArc_zero]⟩,
          lt_of_le_of_ne hs.2 fun h0 => hwc ⟨D.k + 1, by rw [← hse, h0, sideArc_one]⟩⟩
      simp only [← hte, ← hse] at e ⊢
      rcases (discMap_sideArc_eq_iff ht'.1 ht'.2 hs'.1 hs'.2).1 e with ⟨-, rfl⟩ | ⟨hne', -⟩
      · rfl
      · exact absurd rfl hne'
    · exact (eq_of_discMap_eq_of_mem_ball hP (mem_ball_zero_iff.2 hn1) (hcb w) e).2
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz1, hzi, rfl⟩ := exists_norm_eq_one_of_mem_chord D himg hd hint hx
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz1.le⟩, mem_sphere_zero_iff_norm.2 hz1,
      show discMap T f (h (squash z)) = _ by rw [hupper z hz1 hzi]⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    rcases le_or_gt 0 (z : ℂ).im with hzi | hzi
    · refine Or.inl ⟨h (squash z), ?_, rfl⟩
      rw [hupper _ hz1 hzi]
      exact hs _ hz1 (by linarith)
    · have hre : |(z : ℂ).re| < 1 := by
        have h1 := Complex.sq_norm (z : ℂ)
        rw [hz1, Complex.normSq_apply] at h1
        rw [abs_lt]
        constructor <;> nlinarith
      obtain ⟨h1, h2⟩ := abs_lt.1 hre
      refine Or.inr ?_
      show discMap T f (h (squash z)) ∈ _
      rw [hlower _ hz1 hzi.le, hd _ ⟨h1.le, h2.le⟩, hDa, hDb]
      exact (discMap_sideArc_mem_boundary_iff hP f D.k (by linarith) (by linarith)).2 hbd
  · rcases hvert z ((discMap_mem_iff hP (hcb z)).1 hz) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨Or.inl a, _, right_mem_segment ℝ _ _, congrArg (discMap T f) b.symm⟩
    · exact ⟨Or.inr a, _, left_mem_segment ℝ _ _, congrArg (discMap T f) b.symm⟩

omit [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A point of the circle off the diameter goes to a point inside the chord of its segment. -/
theorem DoubleCell.CellMap.norm_lt_one_of_sphere {W : DoubleCell T} (Φ : W.CellMap) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (0 < z.im → ‖Φ.P z‖ < 1) ∧ (z.im < 0 → ‖Φ.N z‖ < 1) := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  constructor <;> intro hi
  · have hzH : z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} := ⟨hz.le, by linarith⟩
    refine norm_lt_one_of_mem_segment W.D.norm_left W.D.norm_right W.D.left_ne_right
      (Φ.P_circle z hz hi.le) (fun e => ?_) fun e => ?_
    · have h0 : Φ.P ((-1 : ℝ) : ℂ) = W.D.left := by
        rw [Φ.P_diameter _ hm1, CapData.left]; ring_nf
      have h' := congrArg Complex.im
        (Φ.injOn_P hzH (ofReal_mem_half hm1 _) (e.trans h0.symm))
      rw [Complex.ofReal_im] at h'
      linarith
    · have h0 : Φ.P ((1 : ℝ) : ℂ) = W.D.right := by
        rw [Φ.P_diameter _ hp1, CapData.right]; ring_nf
      have h' := congrArg Complex.im
        (Φ.injOn_P hzH (ofReal_mem_half hp1 _) (e.trans h0.symm))
      rw [Complex.ofReal_im] at h'
      linarith
  · have hzH : z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} := ⟨hz.le, by linarith⟩
    refine norm_lt_one_of_mem_segment W.D'.norm_left W.D'.norm_right W.D'.left_ne_right
      (Φ.N_circle z hz hi.le) (fun e => ?_) fun e => ?_
    · have h0 : Φ.N ((1 : ℝ) : ℂ) = W.D'.left := by
        rw [Φ.N_diameter _ hp1, CapData.left, W.left_eq]; ring_nf
      have h' := congrArg Complex.im
        (Φ.injOn_N hzH (ofReal_mem_half hp1 _) (e.trans h0.symm))
      rw [Complex.ofReal_im] at h'
      linarith
    · have h0 : Φ.N ((-1 : ℝ) : ℂ) = W.D'.right := by
        rw [Φ.N_diameter _ hm1, CapData.right, W.right_eq]; ring_nf
      have h' := congrArg Complex.im
        (Φ.injOn_N hzH (ofReal_mem_half hm1 _) (e.trans h0.symm))
      rw [Complex.ofReal_im] at h'
      linarith

/-- **The chords of a double cell from a marked point cut out a monogon**, when one end of the
interval is an end of the side and the other is not, and the two chords meet only on the
circle. -/
theorem DoubleCell.cutsOutUnpuncturedPolygon (W : DoubleCell T)
    (hab : W.D.a = 0 ∧ W.D.b < 1 ∨ 0 < W.D.a ∧ W.D.b = 1)
    (hdisj : W.f = W.g → segment ℝ W.D.left W.D.right ∩ segment ℝ W.D'.left W.D'.right ⊆
      sphere (0 : ℂ) 1) :
    CutsOutUnpuncturedPolygon (𝓡∂ 2) M (discMap T W.f '' segment ℝ W.D.left W.D.right ∪
      discMap T W.g '' segment ℝ W.D'.left W.D'.right) := by
  have hP : (↑M : Set S).Finite := M.finite_toSet
  obtain ⟨Φ⟩ := W.exists_cellMap hP
  set H : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im}
  set H' : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im}
  have hup : ∀ z, ‖z‖ = 1 → 0 < z.im → ‖Φ.P z‖ < 1 := fun z hz =>
    (Φ.norm_lt_one_of_sphere hz).1
  have hdown : ∀ z, ‖z‖ = 1 → z.im < 0 → ‖Φ.N z‖ < 1 := fun z hz =>
    (Φ.norm_lt_one_of_sphere hz).2
  have hreal : ∀ z : ℂ, ‖z‖ = 1 → z.im = 0 →
      z = ((1 : ℝ) : ℂ) ∨ z = ((-1 : ℝ) : ℂ) := fun z hz hzi => by
    have h1 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, hzi] at h1
    rcases mul_self_eq_one_iff.1 (show z.re * z.re = 1 by linarith) with e | e
    · exact Or.inl (Complex.ext e (by rw [hzi, Complex.ofReal_im]))
    · exact Or.inr (Complex.ext e (by rw [hzi, Complex.ofReal_im]))
  have hcbP : ∀ z, ‖z‖ = 1 → 0 ≤ z.im → Φ.P z ∈ closedBall (0 : ℂ) 1 := fun z hz hi =>
    mem_closedBall_zero_iff.2 (Φ.image_P ▸ mem_image_of_mem Φ.P
      (show z ∈ H from ⟨hz.le, by linarith⟩) : Φ.P z ∈ W.D.region).1
  have hcbN : ∀ z, ‖z‖ = 1 → z.im ≤ 0 → Φ.N z ∈ closedBall (0 : ℂ) 1 := fun z hz hi =>
    mem_closedBall_zero_iff.2 (Φ.image_N ▸ mem_image_of_mem Φ.N
      (show z ∈ H' from ⟨hz.le, by linarith⟩) : Φ.N z ∈ W.D'.region).1
  have hψ1 : Φ.ψ ((1 : ℝ) : ℂ) = discMap T W.f (sideArc W.D.k W.D.b) := by
    rw [Φ.eq_P _ (by simp) (by simp), Φ.P_diameter _ ⟨by norm_num, le_rfl⟩]
    ring_nf
  have hψm1 : Φ.ψ ((-1 : ℝ) : ℂ) = discMap T W.f (sideArc W.D.k W.D.a) := by
    rw [Φ.eq_P _ (by simp) (by simp), Φ.P_diameter _ ⟨le_rfl, by norm_num⟩]
    ring_nf
  have hball : ∀ {z : ℂ}, ‖z‖ < 1 → Φ.ψ z ∉ M := fun {z} hz hzM =>
    disjoint_left.1 (W.disjoint_openCell hP)
      (Φ.image_ball ▸ mem_image_of_mem Φ.ψ (mem_ball_zero_iff.2 hz)) hzM
  have hnotcorner : ∀ {f : F} {x : ℂ}, ‖x‖ < 1 → discMap T f x ∉ M := fun {f x} hx hxM => by
    obtain ⟨i, rfl⟩ := (discMap_mem_iff hP (mem_closedBall_zero_iff.2 hx.le)).1 hxM
    exact hx.ne (norm_corner i)
  have hendsne : Φ.ψ ((1 : ℝ) : ℂ) ≠ Φ.ψ ((-1 : ℝ) : ℂ) := by
    rw [hψ1, hψm1]
    intro e
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, sideArc_zero] at e
      exact sideArc_notMem_range_corner W.D.k (W.D.nonneg.trans_lt W.D.lt) hb
        ((discMap_mem_iff hP (sphere_subset_closedBall (sideArc_mem_sphere _
          ⟨W.D.nonneg.trans W.D.lt.le, hb.le⟩))).1 (e ▸ discMap_corner (T := T) W.f W.D.k ▸
            cornerPoint_mem T hP W.f W.D.k))
    · rw [hb, sideArc_one] at e
      exact sideArc_notMem_range_corner W.D.k ha (W.D.lt.trans_le W.D.le_one)
        ((discMap_mem_iff hP (sphere_subset_closedBall (sideArc_mem_sphere _
          ⟨ha.le, W.D.lt.le.trans W.D.le_one⟩))).1
            (e.symm ▸ discMap_corner (T := T) W.f (W.D.k + 1) ▸
            cornerPoint_mem T hP W.f (W.D.k + 1)))
  -- a point off the diameter determines its partner
  have hupper : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → 0 < z.im → Φ.ψ z = Φ.ψ w → z = w := by
    intro z w hz hw hzi e
    rw [Φ.eq_P z hz.le hzi.le] at e
    rcases le_or_gt 0 w.im with hwi | hwi
    · rw [Φ.eq_P w hw.le hwi] at e
      exact Φ.injOn_P ⟨hz.le, by linarith⟩ ⟨hw.le, by linarith⟩ (eq_of_discMap_eq_of_mem_ball hP
        (mem_ball_zero_iff.2 (hup z hz hzi)) (hcbP w hw hwi) e).2
    · rw [Φ.eq_N w hw.le hwi.le] at e
      obtain ⟨hfg, e'⟩ := eq_of_discMap_eq_of_mem_ball hP (mem_ball_zero_iff.2 (hup z hz hzi))
        (hcbN w hw hwi.le) e
      exact absurd (mem_sphere_zero_iff_norm.1
        (hdisj hfg ⟨Φ.P_circle z hz hzi.le, e'.symm ▸ Φ.N_circle w hw hwi.le⟩))
        (hup z hz hzi).ne
  have hlower : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z.im < 0 → w.im ≤ 0 → Φ.ψ z = Φ.ψ w → z = w := by
    intro z w hz hw hzi hwi e
    rw [Φ.eq_N z hz.le hzi.le, Φ.eq_N w hw.le hwi] at e
    exact Φ.injOn_N ⟨hz.le, by linarith⟩ ⟨hw.le, by linarith⟩ (eq_of_discMap_eq_of_mem_ball hP
      (mem_ball_zero_iff.2 (hdown z hz hzi)) (hcbN w hw hwi) e).2
  have hinjS : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → Φ.ψ z = Φ.ψ w → z = w := by
    intro z w hz hw e
    rcases lt_trichotomy z.im 0 with hzi | hzi | hzi
    · rcases le_or_gt w.im 0 with hwi | hwi
      · exact hlower z w hz hw hzi hwi e
      · exact (hupper w z hw hz hwi e.symm).symm
    · rcases lt_trichotomy w.im 0 with hwi | hwi | hwi
      · exact (hlower w z hw hz hwi hzi.le e.symm).symm
      · rcases hreal z hz hzi with rfl | rfl <;> rcases hreal w hw hwi with rfl | rfl
        · rfl
        · exact absurd e hendsne
        · exact absurd e.symm hendsne
        · rfl
      · exact (hupper w z hw hz hwi e.symm).symm
    · exact hupper z w hz hw hzi e
  refine ⟨fun z => Φ.ψ z, Φ.continuousOn.comp_continuous continuous_subtype_val fun z => z.2,
    fun z w e => Or.inl ?_, ?_, ?_, fun z hz => ?_⟩
  · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 z.2) with hz | hz <;>
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 w.2) with hw | hw
    · exact Subtype.ext (hinjS _ _ hz hw e)
    · exact absurd ⟨_, mem_sphere_zero_iff_norm.2 hz, e⟩ (disjoint_left.1 Φ.disjoint_sphere
        (mem_image_of_mem Φ.ψ (mem_ball_zero_iff.2 hw)))
    · exact absurd ⟨_, mem_sphere_zero_iff_norm.2 hw, e.symm⟩ (disjoint_left.1 Φ.disjoint_sphere
        (mem_image_of_mem Φ.ψ (mem_ball_zero_iff.2 hz)))
    · exact Subtype.ext (Φ.injOn (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 hw) e)
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ : x ∈ Φ.P '' H := Φ.image_P.symm ▸
        (⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
          (mem_closedBall_zero_iff.2 W.D.norm_left.le)
          (mem_closedBall_zero_iff.2 W.D.norm_right.le) hx), (W.D.form_eq_zero hx).ge⟩ :
          x ∈ W.D.region)
      have hz1 : ‖z‖ = 1 := le_antisymm hz.1 (not_lt.1 fun h =>
        ((Φ.form_P_pos_iff hz).2 h).ne' (W.D.form_eq_zero hx))
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.1⟩, mem_sphere_zero_iff_norm.2 hz1,
        Φ.eq_P z hz.1 (by linarith [hz.2])⟩
    · obtain ⟨z, hz, rfl⟩ : x ∈ Φ.N '' H' := Φ.image_N.symm ▸
        (⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
          (mem_closedBall_zero_iff.2 W.D'.norm_left.le)
          (mem_closedBall_zero_iff.2 W.D'.norm_right.le) hx), (W.D'.form_eq_zero hx).ge⟩ :
          x ∈ W.D'.region)
      have hz1 : ‖z‖ = 1 := le_antisymm hz.1 (not_lt.1 fun h =>
        ((Φ.form_N_pos_iff hz).2 h).ne' (W.D'.form_eq_zero hx))
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.1⟩, mem_sphere_zero_iff_norm.2 hz1,
        Φ.eq_N z hz.1 (by linarith [hz.2])⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    refine Or.inl ?_
    rcases le_total 0 (z : ℂ).im with hi | hi
    · exact Or.inl ⟨_, Φ.P_circle _ hz1 hi, (Φ.eq_P _ hz1.le hi).symm⟩
    · exact Or.inr ⟨_, Φ.N_circle _ hz1 hi, (Φ.eq_N _ hz1.le hi).symm⟩
  · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 z.2) with hz1 | hz1
    swap
    · exact absurd hz (hball hz1)
    replace hz : Φ.ψ z ∈ M := hz
    rcases lt_trichotomy (z : ℂ).im 0 with hi | hi | hi
    · exact absurd (Φ.eq_N _ hz1.le hi.le ▸ hz) (hnotcorner (hdown _ hz1 hi))
    · refine ⟨?_, Or.inl ⟨_, Φ.P_circle _ hz1 hi.ge, (Φ.eq_P _ hz1.le hi.ge).symm⟩⟩
      rcases hreal _ hz1 hi with e | e <;> rw [e] <;> simp
    · exact absurd (Φ.eq_P _ hz1.le hi.le ▸ hz) (hnotcorner (hup _ hz1 hi))

/-- **A monogon itinerary cuts out a monogon.** -/
theorem Itinerary.cutsOutUnpuncturedPolygon_of_isMonogon {Q : Itinerary T} (hst : Q.IsStraight)
    (hQ : Q.IsMonogon) : CutsOutUnpuncturedPolygon (𝓡∂ 2) M Q.carrier := by
  obtain ⟨hn, k, l, t, ht0, ht1, hne, hside, hk, hl, hor⟩ := hQ
  have hcar : Q.carrier = discMap T (Q.face 0) '' segment ℝ (Q.start 0) (Q.finish 0) ∪
      discMap T (Q.face 1) '' segment ℝ (Q.start 1) (Q.finish 1) := by
    rw [← hst 0 (by omega), ← hst 1 (by omega)]
    ext x
    simp only [Itinerary.carrier, mem_iUnion, exists_prop, hn, mem_union]
    exact ⟨fun ⟨i, hi, hx⟩ => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      exacts [Or.inl hx, Or.inr hx], fun h => h.elim (fun h => ⟨0, by omega, h⟩)
        fun h => ⟨1, le_rfl, h⟩⟩
  have hint : Q.face 0 = Q.face 1 →
      segment ℝ (Q.start 0) (Q.finish 0) ∩ segment ℝ (Q.start 1) (Q.finish 1) ⊆
        sphere (0 : ℂ) 1 := fun h => by
    rw [← hst 0 (by omega), ← hst 1 (by omega)]
    exact Q.inter_subset 0 (by omega) 1 (by omega) zero_ne_one h
  rw [hcar]
  rcases hor with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · obtain ⟨D, rfl, hDa, hDb⟩ := exists_capData k le_rfl ht0 ht1.le
    obtain ⟨D', rfl, hDa', hDb'⟩ :=
      exists_capData l (sub_nonneg.2 ht1.le) (by linarith : 1 - t < 1) le_rfl
    let W : DoubleCell T := ⟨Q.face 0, Q.face 1, D, D', hne, hside,
      by rw [hDa', hDb], by rw [hDb', hDa, sub_zero]⟩
    have hD : segment ℝ (Q.start 0) (Q.finish 0) = segment ℝ D.left D.right := by
      rw [CapData.left, CapData.right, hDa, hDb, sideArc_zero, e0, hk]
    have hD' : segment ℝ (Q.start 1) (Q.finish 1) = segment ℝ D'.left D'.right := by
      rw [CapData.left, CapData.right, hDa', hDb', sideArc_one, e1, hl]
    rw [hD, hD'] at hint ⊢
    exact W.cutsOutUnpuncturedPolygon (Or.inl ⟨hDa, hDb.trans_lt ht1⟩) hint
  · obtain ⟨D, rfl, hDa, hDb⟩ := exists_capData k ht0.le ht1 le_rfl
    obtain ⟨D', rfl, hDa', hDb'⟩ :=
      exists_capData l le_rfl (sub_pos.2 ht1) (by linarith : 1 - t ≤ 1)
    let W : DoubleCell T := ⟨Q.face 0, Q.face 1, D, D', hne, hside,
      by rw [hDa', hDb, sub_self], by rw [hDb', hDa]⟩
    have hD : segment ℝ (Q.start 0) (Q.finish 0) = segment ℝ D.left D.right := by
      rw [CapData.left, CapData.right, hDa, hDb, sideArc_one, e0, hk, segment_symm]
    have hD' : segment ℝ (Q.start 1) (Q.finish 1) = segment ℝ D'.left D'.right := by
      rw [CapData.left, CapData.right, hDa', hDb', sideArc_zero, e1, hl, segment_symm]
    rw [hD, hD'] at hint ⊢
    exact W.cutsOutUnpuncturedPolygon (Or.inr ⟨hDa.symm ▸ ht0, hDb⟩) hint

/-- **A loop inside one face cuts out a monogon.** -/
theorem IsFaceLoop.cutsOutUnpuncturedPolygon {A : Set S} (hA : IsFaceLoop T A) :
    CutsOutUnpuncturedPolygon (𝓡∂ 2) M A := by
  have hP : (↑M : Set S).Finite := M.finite_toSet
  obtain ⟨g, J, i, hJ, hJb, hi, rfl⟩ := hA
  obtain ⟨Φ, himg, h1, hball⟩ := exists_homeomorph_faceLoop hJ hJb hi
  have hmem : ∀ z : closedBall (0 : ℂ) 1, Φ z ∈ ball (0 : ℂ) 1 ∪ {corner i} := fun z =>
    hball (mem_image_of_mem Φ z.2)
  have hcb : ∀ z : closedBall (0 : ℂ) 1, Φ z ∈ closedBall (0 : ℂ) 1 := fun z =>
    union_subset ball_subset_closedBall
      (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 (norm_corner i).le)) (hmem z)
  refine ⟨fun z => discMap T g (Φ z),
    (continuousOn_discMap hP g).comp_continuous (Φ.continuous.comp continuous_subtype_val) hcb,
    fun z w e => Or.inl (Subtype.ext (Φ.injective ?_)), ?_, ?_, fun z hz => ?_⟩
  · rcases hmem z with hz | hz
    · exact (eq_of_discMap_eq_of_mem_ball hP hz (hcb w) e).2
    rcases hmem w with hw | hw
    · exact (eq_of_discMap_eq_of_mem_ball hP hw (hcb z) e.symm).2.symm
    · exact (mem_singleton_iff.1 hz).trans (mem_singleton_iff.1 hw).symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [← himg] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Or.inl ⟨Φ z, himg ▸ mem_image_of_mem Φ hz, rfl⟩
  · have hzi : Φ z = corner i := by
      rcases hmem z with h | h
      · obtain ⟨j, hj⟩ := (discMap_mem_iff hP (hcb z)).1 hz
        exact absurd (hj ▸ norm_corner j) (mem_ball_zero_iff.1 h).ne
      · exact h
    exact ⟨Or.inl (Φ.injective (hzi.trans h1.symm)), Φ z, hzi ▸ hi, rfl⟩

end Polygons

end MarkedSurface
