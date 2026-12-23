import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Bordered
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The curves of a cut level

The curves and faces of a cut level are finitely many. A clean curve misses the sheets and is a
trivial curve, free of crossings, of one of the two patterns. An arc or circle of the sheets on
the level lies in one curve of each pattern, which it is when it misses the old edge; a free chord
carries its crossings on one copy.

## Main results

* `Canon.Sutured.IsCutLevel.finite_curves`, `Canon.Sutured.IsCutLevel.finite_curves_pattern`
* `Canon.Sutured.IsCutLevel.clean_curve`
* `Canon.Sutured.IsCutLevel.exists_curve_superset`
* `Canon.Sutured.IsCutLevel.existsUnique_carrier`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Sutured

/-- The lower half of the unit circle is connected. -/
theorem isPreconnected_lower_semicircle : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} := by
  have h : {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} =
      (fun x : ℝ => (x : ℂ) - (√(1 - x ^ 2) : ℝ) * Complex.I) '' Icc (-1) 1 := by
    ext z
    constructor
    · rintro ⟨hn, hi⟩
      have h2 : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      refine ⟨z.re, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      dsimp only
      rw [show 1 - z.re ^ 2 = (-z.im) ^ 2 by nlinarith, Real.sqrt_sq (by linarith)]
      exact Complex.ext (by simp) (by simp)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, by simp⟩
      rw [Complex.norm_def, Complex.normSq_apply]
      have := Real.mul_self_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2])
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
        add_zero, zero_sub, neg_mul_neg, this]
      rw [show x * x + (1 - x ^ 2) = 1 by ring]
      exact Real.sqrt_one
  rw [h]
  exact isPreconnected_Icc.image _ (by fun_prop)

/-- A set homeomorphic to the two sphere is preconnected. -/
theorem isPreconnected_of_homeomorph_sphere {X : Type*} [TopologicalSpace X] {L : Set X}
    (hL : Nonempty (L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : IsPreconnected L := by
  obtain ⟨e⟩ := hL
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact isPreconnected_iff_preconnectedSpace.2
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)

namespace IsCutLevel

variable {N : Type*} [TopologicalSpace N] {p : Pattern N} {q : Bool → Pattern N} {L : Set N}
  {c γ : Set N}

/-- The level is connected. -/
theorem isPreconnected_level (h : IsCutLevel p q L) : IsPreconnected L :=
  isPreconnected_of_homeomorph_sphere h.sphere

/-- A side lies in the uncut side. -/
theorem side_subset (h : IsCutLevel p q L) (b : Bool) : (q b).side ⊆ p.side := by
  rw [← h.union_side]
  cases b
  exacts [subset_union_left, subset_union_right]

omit [TopologicalSpace N] in
/-- The sheets lie in both sides. -/
theorem sheet_subset_side (b : Bool) : sheet q ⊆ (q b).side := by
  cases b
  exacts [inter_subset_left, inter_subset_right]

/-- The sheets lie on both edges. -/
theorem sheet_subset_edge (h : IsCutLevel p q L) (b : Bool) : sheet q ⊆ (q b).edge := by
  rw [h.edge_eq b]
  exact subset_union_right

/-- The edge of each pattern lies in its side. -/
theorem edge_subset_side (h : IsCutLevel p q L) (b : Bool) : (q b).edge ⊆ (q b).side := by
  rw [h.edge_eq b]
  exact union_subset inter_subset_right (sheet_subset_side b)

omit [TopologicalSpace N] in
/-- A point of a side off the sheets is off the other side. -/
theorem notMem_side_not {b : Bool} {x : N} (hx : x ∈ (q b).side) (hs : x ∉ sheet q) :
    x ∉ (q !b).side := fun h => hs (by cases b; exacts [⟨hx, h⟩, ⟨h, hx⟩])

omit [TopologicalSpace N] in
/-- A point on both sides is on the sheets. -/
theorem mem_sheet {b : Bool} {x : N} (hx : x ∈ (q b).side) (hx' : x ∈ (q !b).side) :
    x ∈ sheet q := by
  cases b
  exacts [⟨hx, hx'⟩, ⟨hx', hx⟩]

variable [T2Space N]

/-- The curves and faces of the two patterns are finitely many. -/
theorem finite_curves (h : IsCutLevel p q L) (b : Bool) :
    ((q b).curves L).Finite ∧ ((q b).faces L).Finite :=
  ⟨(h.bordered_side b).finite_border, (h.bordered_side b).finite_components h.isPreconnected_level
    fun e => h.not_subset (e ▸ fun _ hx => h.side_subset b hx.1)⟩

/-- The curves and faces of the uncut pattern are finitely many. -/
theorem finite_curves_pattern (h : IsCutLevel p q L) :
    (p.curves L).Finite ∧ (p.faces L).Finite :=
  ⟨h.bordered.finite_border, h.bordered.finite_components h.isPreconnected_level
    fun e => h.not_subset (e ▸ inter_subset_left)⟩

omit [T2Space N] in
/-- A clean curve misses the sheets and the sutures. -/
theorem disjoint_sheet_of_isClean (h : IsCutLevel p q L) (hc : p.IsClean L c) :
    Disjoint c (sheet q) ∧ Disjoint c p.sutures := by
  obtain ⟨f, -, hf, rfl⟩ := h.trivial_clean c hc.1 hc.2
  have key : f '' Metric.sphere 0 1 ⊆ p.edge \ (p.sutures ∪ seam p q) :=
    (hf.mono_left sphere_subset_closedBall).image_subset
  exact ⟨disjoint_left.2 fun x hx hs => (key hx).2 (Or.inr ⟨(key hx).1, hs⟩),
    disjoint_left.2 fun x hx hs => (key hx).2 (Or.inl hs)⟩

omit [T2Space N] in
/-- A preconnected part of the edge off the seams lies in one side, and off the other. -/
theorem exists_side_of_isPreconnected (h : IsCutLevel p q L) {S : Set N} (hS : IsPreconnected S)
    (hsub : S ⊆ p.edge \ seam p q) :
    ∃ b, S ⊆ (q b).side ∧ Disjoint S (q !b).side := by
  have hoff : ∀ x ∈ S, x ∈ sheet q → False := fun x hx hs => (hsub hx).2 ⟨(hsub hx).1, hs⟩
  have hcov : S ⊆ (q false).side ∪ (q true).side := fun x hx =>
    h.union_side.symm ▸ h.edge_subset (hsub hx).1
  have hdisj : S ∩ ((q false).side ∩ (q true).side) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => hoff x hx.1 hx.2
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hS) _ _ (h.isClosed_side false)
    (h.isClosed_side true) hcov hdisj with h' | h'
  · exact ⟨false, h', disjoint_left.2 fun x hx hx' => hoff x hx ⟨h' hx, hx'⟩⟩
  · exact ⟨true, h', disjoint_left.2 fun x hx hx' => hoff x hx ⟨hx', h' hx⟩⟩

/-- A clean curve is a trivial curve, free of crossings, of exactly one of the patterns. -/
theorem clean_curve (h : IsCutLevel p q L) (hc : p.IsClean L c) :
    (∃! b, c ∈ (q b).curves L) ∧
      ∀ b, c ∈ (q b).curves L → (q b).IsTrivial c ∧ c ∩ (q b).sutures = ∅ := by
  obtain ⟨f, hf, hfm, hfc⟩ := h.trivial_clean c hc.1 hc.2
  have hD : f '' closedBall 0 1 ⊆ p.edge \ seam p q := fun x ⟨w, hw, e⟩ =>
    e ▸ ⟨(hfm hw).1, fun hs => (hfm hw).2 (Or.inr hs)⟩
  obtain ⟨b₀, hb₀, hb₀'⟩ := h.exists_side_of_isPreconnected hf.isPreconnected_image hD
  have hcD : c ⊆ f '' closedBall 0 1 := hfc ▸ image_mono sphere_subset_closedBall
  have hcL : c ⊆ p.edge ∩ L := Pattern.subset_of_mem_curves L hc.1
  have hsd := h.disjoint_sheet_of_isClean hc
  obtain ⟨x, hx⟩ : c.Nonempty := hfc ▸ (NormedSpace.sphere_nonempty.2 zero_le_one).image f
  -- it is a curve of that pattern
  have hcurve : c ∈ (q b₀).curves L := by
    have hxe : x ∈ (q b₀).edge ∩ L := by
      rw [h.edge_eq]
      exact ⟨Or.inl ⟨(hcL hx).1, hb₀ (hcD hx)⟩, (hcL hx).2⟩
    refine ⟨x, hxe, Subset.antisymm ?_ ?_⟩
    · intro y hy
      have hclosed : ∀ d ∈ p.curves L, IsClosed d := by
        rintro _ ⟨z, hz, rfl⟩
        exact closure_subset_iff_isClosed.1
          (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
            (subset_closure (mem_connectedComponentIn hz))
            (closure_minimal (connectedComponentIn_subset _ _) h.bordered.isClosed_border))
      have hothers : IsClosed (sheet q ∪ ⋃ d ∈ p.curves L \ {c}, d) :=
        ((h.isClosed_side false).inter (h.isClosed_side true)).union
          ((h.finite_curves_pattern.1.subset sdiff_subset).isClosed_biUnion
            fun d hd => hclosed d hd.1)
      have hcov : (q b₀).edge ∩ L ⊆ c ∪ (sheet q ∪ ⋃ d ∈ p.curves L \ {c}, d) := by
        rw [h.edge_eq]
        rintro z ⟨⟨hz, -⟩ | hz, hzL⟩
        · by_cases hzc : connectedComponentIn (p.edge ∩ L) z = c
          · exact Or.inl (hzc ▸ mem_connectedComponentIn ⟨hz, hzL⟩)
          · exact Or.inr (Or.inr (mem_biUnion ⟨⟨z, ⟨hz, hzL⟩, rfl⟩, hzc⟩
              (mem_connectedComponentIn ⟨hz, hzL⟩)))
        · exact Or.inr (Or.inl hz)
      have hdis : c ∩ (sheet q ∪ ⋃ d ∈ p.curves L \ {c}, d) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨hzc, hz | hz⟩
        · exact disjoint_left.1 hsd.1 hzc hz
        · obtain ⟨d, ⟨hd, hdc⟩, hzd⟩ := mem_iUnion₂.1 hz
          obtain ⟨u, -, rfl⟩ := hd
          obtain ⟨v, -, rfl⟩ := hc.1
          exact hdc ((connectedComponentIn_eq hzd).trans (connectedComponentIn_eq hzc).symm)
      rcases (isPreconnected_iff_subset_of_disjoint_closed.1
          (isPreconnected_connectedComponentIn (F := (q b₀).edge ∩ L) (x := x))) _ _
            (hclosed c hc.1)
          hothers ((connectedComponentIn_subset _ _).trans hcov)
          (by rw [hdis, inter_empty]) with h' | h'
      · exact h' hy
      · exact absurd (h' (mem_connectedComponentIn hxe))
          (fun hxo => eq_empty_iff_forall_notMem.1 hdis x ⟨hx, hxo⟩)
    · exact (hfc ▸ ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image f
        (hf.continuousOn.mono sphere_subset_closedBall))).subset_connectedComponentIn hx fun y hy =>
          by rw [h.edge_eq]; exact ⟨Or.inl ⟨(hcL hy).1, hb₀ (hcD hy)⟩, (hcL hy).2⟩
  refine ⟨⟨b₀, hcurve, fun b hb => by_contra fun _ => ?_⟩, fun b hb => ?_⟩
  · have h' : x ∈ (q b).side := h.edge_subset_side b (Pattern.subset_of_mem_curves L hb hx).1
    rw [show b = !b₀ by cases b <;> cases b₀ <;> simp_all] at h'
    exact disjoint_left.1 hb₀' (hcD hx) h'
  · obtain rfl : b = b₀ := by_contra fun _ => by
      have h' : x ∈ (q b).side := h.edge_subset_side b (Pattern.subset_of_mem_curves L hb hx).1
      rw [show b = !b₀ by cases b <;> cases b₀ <;> simp_all] at h'
      exact disjoint_left.1 hb₀' (hcD hx) h'
    have hns : ∀ w ∈ closedBall (0 : ℂ) 1, f w ∉ (q b).sutures := fun w hw hs =>
      (hfm hw).2 (Or.inl ((h.sutures_iff b _ ⟨(hfm hw).1, hb₀ ⟨w, hw, rfl⟩⟩
        (disjoint_left.1 hb₀' ⟨w, hw, rfl⟩)).1 hs))
    refine ⟨⟨f, hf, fun w hw => ⟨?_, fun hF => hns w hw (h.filled_subset b hF)⟩, hfc⟩, ?_⟩
    · rw [h.edge_eq]
      exact Or.inl ⟨(hfm hw).1, hb₀ ⟨w, hw, rfl⟩⟩
    · rw [← hfc]
      exact eq_empty_iff_forall_notMem.2 fun y ⟨⟨w, hw, e⟩, hy⟩ =>
        hns w (sphere_subset_closedBall hw) (e.symm ▸ hy)

/-- An arc or circle of the sheets lies in one curve of each pattern; it is the curve when it
misses the old edge. -/
theorem exists_curve_superset (h : IsCutLevel p q L) (hγ : γ ∈ sheetCurves q L) (b : Bool) :
    ∃! c, c ∈ (q b).curves L ∧ γ ⊆ c ∧ ¬ p.IsClean L c ∧ (Disjoint γ p.edge → c = γ) := by
  obtain ⟨x, hx, rfl⟩ := hγ
  have hxe : x ∈ (q b).edge ∩ L := ⟨h.sheet_subset_edge b hx.1, hx.2⟩
  have hxγ := mem_connectedComponentIn hx
  refine ⟨connectedComponentIn ((q b).edge ∩ L) x, ⟨⟨x, hxe, rfl⟩,
    connectedComponentIn_mono x (inter_subset_inter_left _ (h.sheet_subset_edge b)),
    fun hcl => disjoint_left.1 (h.disjoint_sheet_of_isClean hcl).1
      (mem_connectedComponentIn hxe) hx.1, fun hd => ?_⟩, ?_⟩
  · set γ := connectedComponentIn (sheet q ∩ L) x with hγdef
    set v := p.edge ∩ L ∩ (q b).side ∪ ⋃ δ ∈ sheetCurves q L \ {γ}, δ
    have hS : IsClosed (sheet q ∩ L) := by
      have hL : IsClosed L := by
        obtain ⟨e⟩ := h.sphere
        have := e.symm.compactSpace
        exact (isCompact_iff_compactSpace.2 this).isClosed
      exact ((h.isClosed_side false).inter (h.isClosed_side true)).inter hL
    have hclosed : ∀ δ ∈ sheetCurves q L, IsClosed δ := by
      rintro _ ⟨z, hz, rfl⟩
      exact closure_subset_iff_isClosed.1
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hz))
          (closure_minimal (connectedComponentIn_subset _ _) hS))
    have hv : IsClosed v := (h.bordered.isClosed_border.inter (h.isClosed_side b)).union
      ((h.sheet_components.subset sdiff_subset).isClosed_biUnion fun δ hδ => hclosed δ hδ.1)
    have hcov : (q b).edge ∩ L ⊆ γ ∪ v := by
      rw [h.edge_eq]
      rintro z ⟨⟨hz, hzs⟩ | hz, hzL⟩
      · exact Or.inr (Or.inl ⟨⟨hz, hzL⟩, hzs⟩)
      · by_cases hzc : connectedComponentIn (sheet q ∩ L) z = γ
        · exact Or.inl (hzc ▸ mem_connectedComponentIn ⟨hz, hzL⟩)
        · exact Or.inr (Or.inr (mem_biUnion ⟨⟨z, ⟨hz, hzL⟩, rfl⟩, hzc⟩
            (mem_connectedComponentIn ⟨hz, hzL⟩)))
    have hdis : γ ∩ v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hzγ, hz | hz⟩
      · exact disjoint_left.1 hd hzγ hz.1.1
      · obtain ⟨δ, ⟨⟨u, -, rfl⟩, hne⟩, hzδ⟩ := mem_iUnion₂.1 hz
        exact hne ((connectedComponentIn_eq hzδ).trans (connectedComponentIn_eq hzγ).symm)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_connectedComponentIn (F := (q b).edge ∩ L) (x := x))) _ _
        (hclosed γ ⟨x, hx, rfl⟩) hv ((connectedComponentIn_subset _ _).trans hcov)
        (by rw [hdis, inter_empty]) with h' | h'
    · exact h'.antisymm
        (connectedComponentIn_mono x (inter_subset_inter_left _ (h.sheet_subset_edge b)))
    · exact absurd (h' (mem_connectedComponentIn hxe))
        fun hxv => eq_empty_iff_forall_notMem.1 hdis x ⟨hxγ, hxv⟩
  · rintro c ⟨⟨y, -, rfl⟩, hsub, -, -⟩
    exact connectedComponentIn_eq (hsub hxγ)

omit [T2Space N] in
/-- The points of a free chord on the old edge are its two ends, which are joined in the seam. -/
theorem exists_segment_of_mem_freeChords (h : IsCutLevel p q L) (hγ : γ ∈ freeChords p q L) :
    ∃ S : Set N, IsPreconnected S ∧ S ⊆ seam p q \ p.sutures ∧ γ ∩ p.edge ⊆ S ∧
      (γ ∩ p.edge).Nonempty := by
  obtain ⟨⟨x, hx, rfl⟩, f, hf, -, hup, hlo⟩ := hγ
  set S := f '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
  have hS : S ⊆ seam p q \ p.sutures := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hlo hw).1, fun hs => (hlo hw).2 (Or.inl (Or.inl hs))⟩
  have hends : ∀ w : ℂ, ‖w‖ = 1 → w.im = 0 →
      f w ∈ connectedComponentIn (sheet q ∩ L) x ∧ f w ∈ p.edge ∧ f w ∈ S := fun w hw hi =>
    ⟨hup ▸ mem_image_of_mem f ⟨hw, hi.ge⟩, (hS ⟨w, ⟨hw, hi.le⟩, rfl⟩).1.1, ⟨w, ⟨hw, hi.le⟩, rfl⟩⟩
  obtain ⟨hp, hpe, hpS⟩ := hends 1 (by simp) (by simp)
  obtain ⟨hm, hme, hmS⟩ := hends (-1) (by simp) (by simp)
  refine ⟨S, ?_, hS, fun y hy => ?_, ⟨_, hp, hpe⟩⟩
  · exact isPreconnected_lower_semicircle.image f
      (hf.continuousOn.mono fun w hw => mem_closedBall_zero_iff.2 hw.1.le)
  have hne : f 1 ≠ f (-1) := fun e => by
    have := hf.injOn (by simp) (by simp) e
    norm_num at this
  rcases h.sheet_arc_or_circle x hx with ⟨δ, -, hδ, hδe⟩ | ⟨δ, -, -, hδ, hδe⟩
  · rw [← hδ] at hp
    obtain ⟨t, ht⟩ := hp
    exact absurd (ht ▸ hpe) (hδe t)
  · have key : ∀ z ∈ connectedComponentIn (sheet q ∩ L) x ∩ p.edge, z = δ 0 ∨ z = δ 1 := by
      rintro z ⟨hz, hze⟩
      rw [← hδ] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rcases (hδe t ht).1 hze with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    rcases key _ ⟨hp, hpe⟩ with e1 | e1 <;> rcases key _ ⟨hm, hme⟩ with e2 | e2 <;>
      rcases key y hy with e3 | e3
    all_goals first | exact absurd (e1.trans e2.symm) hne | exact e3 ▸ e1 ▸ hpS |
      exact e3 ▸ e2 ▸ hmS

omit [T2Space N] in
/-- A free chord has its crossings on exactly one of its copies. -/
theorem existsUnique_carrier (h : IsCutLevel p q L) (hγ : γ ∈ freeChords p q L) :
    ∃! b, (γ ∩ (q b).sutures).Nonempty := by
  obtain ⟨S, hS, hsub, hends, z, hz⟩ := h.exists_segment_of_mem_freeChords hγ
  have hzs := h.sutures_seam z (hsub (hends hz)).1
  have hall : ∀ b, (γ ∩ (q b).sutures).Nonempty → z ∈ (q b).sutures := fun b ⟨y, hyγ, hy⟩ =>
    h.sutures_preconnected b S hsub hS ⟨y, hends ⟨hyγ, (h.sutures_subset b hy).1⟩, hy⟩ (hends hz)
  have hone := hzs.2 (hsub (hends hz)).2
  by_cases hf : z ∈ (q false).sutures
  · refine ⟨false, ⟨z, hz.1, hf⟩, fun b hb => ?_⟩
    cases b
    exacts [rfl, absurd (hall true hb) (hone.1 hf)]
  · refine ⟨true, ⟨z, hz.1, by_contra fun ht => hf (hone.2 ht)⟩, fun b hb => ?_⟩
    cases b
    exacts [absurd (hall false hb) hf, rfl]

end IsCutLevel

end Canon.Sutured

end
