/-
Collars of the free boundary of a marked surface.
-/
import Canon.Lemmas.Checks.OpenClosed.CornerSwap
import Canon.Lemmas.Checks.OpenClosed.FaceCurve
import Canon.Lemmas.Checks.OpenClosed.FacedCobordism
import Canon.Lemmas.Links2.Proofs.OpenClosed.MarkedSurface
import Canon.Lemmas.Links3.Proofs.Bordism.MarkedSurface
import Canon.Lemmas.OpenClosedBordism.WordObjects

/-!
# Collars of the free boundary

If every component of the free boundary of a marked surface meets a marked interval, the free
boundary consists of arcs, each from the last point of an interval to the first point of its
successor, and these arcs have disjoint collars between the marked intervals.

## Main result

* `OpenClosedTFT.MarkedSurface.exists_freeCollar`.
-/

open Set Function Manifold Topology
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α : Type} (M : MarkedSurface γ α)

/-- The free boundary is a curve with a collar. -/
theorem exists_freeCurve [Finite γ] [Finite α] :
    ∃ (l : List (Fin 2))
      (f : EuclideanHalfSpace 1 × (CompactOrientedCurve.ofSeq l).carrier → M.carrier),
      IsLocalDiffeomorph quarterPlane quarterPlane ∞ f ∧ Injective f ∧
        (BordismB.halfLine.prod (CompactOrientedCurve.ofSeq l).orientation).Preserves
          M.orientation f ∧ range (fun z => f (halfLineMk 0, z)) = M.free := by
  obtain ⟨X, ⟨P⟩⟩ := Published2.Links.OpenClosed.exists_curvePieces γ α
  obtain ⟨W, ψ, hψ, -, -, hfree⟩ := Published3.Links.MarkedSurface.exists_bordism M P
  let V := Checks.FacedCobordism.ofBordism W
  obtain ⟨Q, c, hc, hci, hco, hcr⟩ := Checks.exists_faceCollar V.faces 1 V.orientation
  obtain ⟨l, e, he⟩ := Q.exists_diffeomorph_ofSeq_preserves
  let φ : V.carrier ≃ₘ^∞⟮Checks.𝓠 2, quarterPlane⟯ M.carrier :=
    (Checks.overQuadrant W.carrier).symm.trans ψ
  have hφ : V.orientation.Preserves M.orientation φ :=
    (ModelChange.preserves_equiv_symm _ _ W.orientation).diffeomorph_trans hψ
  have hf : IsLocalDiffeomorph quarterPlane quarterPlane ∞ (φ ∘ c) := fun p =>
    (hc p).comp quarterPlane _ (φ.isLocalDiffeomorph _)
  refine ⟨l, (φ ∘ c) ∘ Prod.map id e, isLocalDiffeomorph_piece hf e.isLocalDiffeomorph,
    (φ.injective.comp hci).comp (injective_id.prodMap e.injective),
    preserves_piece hf (fun p => (hφ _).comp (hco p) (φ.mdifferentiable (by simp) _)
      ((hc p).mdifferentiableAt (by simp))) e.isLocalDiffeomorph he, ?_⟩
  refine (e.surjective.range_comp fun z => φ (c (halfLineMk 0, z))).trans
    ((range_comp φ fun z => c (halfLineMk 0, z)).trans ?_)
  rw [hcr, Checks.FacedCobordism.ofBordism_face_one, ← hfree]
  exact (image_comp φ (Checks.overQuadrant W.carrier) _).symm.trans (congrArg (· '' _)
    (funext fun x => congrArg ψ ((Checks.overQuadrant W.carrier).symm_apply_apply x)))

variable {M}

/-- The marked intervals do not meet and have no double points. -/
theorem intervalEnd_injective {a a' : α} {s s' : Icc (0 : ℝ) 1}
    (h : M.intervalEnd a s = M.intervalEnd a' s') : a = a' ∧ s = s' := by
  obtain rfl : a = a' := by
    by_contra hne
    exact disjoint_left.1 (M.disjoint_interval hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
  exact ⟨rfl, congrArg Prod.snd (M.injective_intervalCollar _ h)⟩

theorem circleEnd_ne_intervalEnd (c : γ) (z : OverHalfSpace 1 Circle) (a : α) (s : Icc (0 : ℝ) 1) :
    M.circleEnd c z ≠ M.intervalEnd a s := fun h =>
  disjoint_left.1 (M.disjoint_circle_interval c a) ⟨_, h⟩ ⟨_, rfl⟩

/-- The free points of a marked interval are its ends. -/
theorem intervalEnd_mem_free_iff {a : α} {s : Icc (0 : ℝ) 1} :
    M.intervalEnd a s ∈ M.free ↔ s = 0 ∨ s = 1 := by
  rw [mem_free_iff]
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun h0 => by_contra fun h1 => h.2.2 a s ⟨?_, ?_⟩ rfl
    · exact lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
    · exact lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)
  · refine fun hs => ⟨M.intervalEnd_mem_edge a s, fun c z => circleEnd_ne_intervalEnd c z a s,
      fun a' s' hs' h => ?_⟩
    obtain ⟨-, rfl⟩ := intervalEnd_injective h
    rcases hs with rfl | rfl <;> simp at hs'

/-- The corners are the ends of the marked intervals. -/
theorem exists_intervalEnd_eq_of_isCornerPoint {x : M.carrier} (h : IsCornerPoint x) :
    ∃ a s, (s = 0 ∨ s = 1) ∧ M.intervalEnd a s = x := by
  obtain ⟨a, p, hp, rfl⟩ := M.corner_mem x h
  refine ⟨a, p.2, ?_, congrArg (M.intervalCollar a) (exists_eq_bottom_of_mem_stripCorners hp).symm⟩
  exact hp.imp (fun h => Subtype.ext (congrArg Complex.re h))
    fun h => Subtype.ext (congrArg Complex.re h)

section Collar

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 1) P]
  [IsManifold (𝓡∂ 1) ∞ P] {f : EuclideanHalfSpace 1 × P → M.carrier}
  (hf : IsLocalDiffeomorph quarterPlane quarterPlane ∞ f)
  (hfree : ∀ p, f p ∈ M.free ↔ p.1 = halfLineMk 0)

include hf hfree

theorem exists_intervalEnd_eq_of_isBoundaryPoint [Finite γ] [Finite α] {z : P}
    (hz : (𝓡∂ 1).IsBoundaryPoint z) (t : EuclideanHalfSpace 1) :
    ∃ a s, M.intervalEnd a s = f (t, z) := by
  have : CompactSpace (OverHalfSpace 1 Circle) :=
    (OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.compactSpace
  have hU : IsClosed (⋃ a, range (M.intervalEnd a)) := isClosed_iUnion_of_finite fun a =>
    (isCompact_range (M.continuous_intervalEnd a)).isClosed
  have hV : IsClosed (⋃ c, range (M.circleEnd c)) := isClosed_iUnion_of_finite fun c =>
    (isCompact_range (M.continuous_circleEnd c)).isClosed
  have hcor : IsCornerPoint (f (halfLineMk 0, z)) :=
    (hf _).isCornerPoint_iff.2 ((Checks.isCornerPoint_prod_iff _ _).2 ⟨rfl, hz⟩)
  obtain ⟨a, s, -, h0⟩ := exists_intervalEnd_eq_of_isCornerPoint hcor
  have hsub : range (fun t => f (t, z)) ⊆
      (⋃ a, range (M.intervalEnd a)) ∪ ⋃ c, range (M.circleEnd c) := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : t = halfLineMk 0
    · rw [ht]
      exact .inl (mem_iUnion.2 ⟨a, s, h0⟩)
    · have h1 : f (t, z) ∈ M.edge := by
        refine ((hf _).isBoundaryPoint_iff (by simp)).1 ?_
        show (t, z) ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _
        rw [ModelWithCorners.boundary_prod]
        exact .inl ⟨mem_univ _, hz⟩
      have h2 := mt (hfree (t, z)).1 ht
      rw [mem_free_iff] at h2
      push Not at h2
      by_cases h3 : ∀ c z', M.circleEnd c z' ≠ f (t, z)
      · obtain ⟨a, s, -, h⟩ := h2 h1 h3
        exact .inl (mem_iUnion.2 ⟨a, s, h⟩)
      · push Not at h3
        obtain ⟨c, z', h⟩ := h3
        exact .inr (mem_iUnion.2 ⟨c, z', h⟩)
  have hcon : IsPreconnected (range fun t => f (t, z)) := by
    have hc : Continuous fun t => f (t, z) :=
      hf.contMDiff.continuous.comp (Continuous.prodMk_left z)
    exact isPreconnected_range hc
  have hdis : Disjoint (⋃ a, range (M.intervalEnd a)) (⋃ c, range (M.circleEnd c)) := by
    rw [disjoint_left]
    intro x h h'
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 h
    obtain ⟨c, z', h'⟩ := mem_iUnion.1 h'
    exact circleEnd_ne_intervalEnd c z' a s h'
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hcon _ _ hU hV hsub
    (by rw [hdis.inter_eq, inter_empty]) with h | h
  · obtain ⟨a, s, h⟩ := mem_iUnion.1 (h ⟨t, rfl⟩)
    exact ⟨a, s, h⟩
  · obtain ⟨c, z', h⟩ := mem_iUnion.1 (h ⟨halfLineMk 0, rfl⟩)
    exact absurd (h.trans h0.symm) (circleEnd_ne_intervalEnd c z' a s)

/-- A point of the collar is on a marked interval exactly if it is at the side. -/
theorem exists_intervalEnd_eq_collar_iff [Finite γ] [Finite α] {p : EuclideanHalfSpace 1 × P} :
    (∃ a s, M.intervalEnd a s = f p) ↔ (𝓡∂ 1).IsBoundaryPoint p.2 := by
  refine ⟨fun ⟨a, s, h⟩ => ?_, fun h =>
    exists_intervalEnd_eq_of_isBoundaryPoint hf hfree h p.1⟩
  have hp : p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _ :=
    ((hf p).isBoundaryPoint_iff (by simp)).2 (h ▸ M.intervalEnd_mem_edge a s)
  rw [ModelWithCorners.boundary_prod] at hp
  rcases hp with hp | hp
  · exact hp.2
  · have h0 : p.1 = halfLineMk 0 := (isBoundaryPoint_halfLine_iff _).1 hp.1
    have hs := intervalEnd_mem_free_iff.1 (h ▸ (hfree p).2 h0)
    have hc : IsCornerPoint (M.intervalEnd a s) :=
      (M.isLocalDiffeomorph_intervalCollar a _).isCornerPoint_iff.2
        ((Checks.isCornerPoint_prod_iff _ _).2 ⟨rfl, by rw [boundary_Icc]; exact hs⟩)
    rw [h] at hc
    exact ((Checks.isCornerPoint_prod_iff _ _).1 ((hf p).isCornerPoint_iff.1 hc)).2

/-- The collar does not meet the marked circles. -/
theorem circleEnd_ne_collar [Finite γ] [Finite α] (c : γ) (z : OverHalfSpace 1 Circle)
    (p : EuclideanHalfSpace 1 × P) : M.circleEnd c z ≠ f p := by
  intro h
  have hp : p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _ :=
    ((hf p).isBoundaryPoint_iff (by simp)).2 (h ▸ M.circleEnd_mem_edge c z)
  rw [ModelWithCorners.boundary_prod] at hp
  rcases hp with hp | hp
  · obtain ⟨a, s, h'⟩ := (exists_intervalEnd_eq_collar_iff hf hfree).2 hp.2
    exact circleEnd_ne_intervalEnd c z a s (h.trans h'.symm)
  · exact (mem_free_iff M |>.1 ((hfree p).2 ((isBoundaryPoint_halfLine_iff _).1 hp.1))).2.1 c z h

/-- **Directions of the free boundary.**  The free boundary leads from the last points of the marked
intervals to the first points. -/
theorem toFun_eq_line_iff_eq_one [Finite γ] [Finite α] {o : Manifold.Orientation (𝓡∂ 1) P}
    (ho : (BordismB.halfLine.prod o).Preserves M.orientation f) {z : P}
    (hz : (𝓡∂ 1).IsBoundaryPoint z) {a : α} {s : Icc (0 : ℝ) 1}
    (h : f (halfLineMk 0, z) = M.intervalEnd a s) :
    o.toFun z = Manifold.Orientation.line ↔ s = 1 := by
  have hs : s = 0 ∨ s = 1 := intervalEnd_mem_free_iff.1 (h ▸ (hfree _).2 rfl)
  have hopen := (M.isLocalDiffeomorph_intervalCollar a).isLocalHomeomorph.isOpenMap
  have hcont := hf.contMDiff.continuous
  refine (Checks.toFun_eq_line_iff_of_collars (q := s) (M.isLocalDiffeomorph_intervalCollar a)
    (M.injective_intervalCollar a) hf (M.preserves_intervalCollar a) ho hz
    (by show s ∈ (𝓡∂ 1).boundary _; rw [boundary_Icc]; exact hs) h ?_ ?_).trans ?_
  · filter_upwards [(hcont.comp (Continuous.prodMk_left z)).continuousAt.eventually
      (hopen.isOpen_range.mem_nhds ⟨_, h.symm⟩)] with t ⟨p, hp⟩
    obtain ⟨a', s', h'⟩ := exists_intervalEnd_eq_of_isBoundaryPoint hf hfree hz t
    obtain rfl : a = a' := by
      by_contra hne
      exact disjoint_left.1 (M.disjoint_interval hne) ⟨p, hp⟩ ⟨_, h'⟩
    exact ⟨s', h'.symm⟩
  · have hV : IsOpen {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 | dist p.2 s < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [(hcont.comp (Continuous.prodMk_right (halfLineMk 0))).continuousAt.eventually
      ((hopen _ hV).mem_nhds ⟨(halfLineMk 0, s), by simp, h.symm⟩)] with y ⟨⟨t, s'⟩, hs', hp⟩
    have h1 : M.intervalCollar a (t, s') ∈ M.free := by
      rw [hp]
      exact (hfree _).2 rfl
    have h2 : s' = 0 ∨ s' = 1 := by
      have hb := ((M.isLocalDiffeomorph_intervalCollar a (t, s')).isBoundaryPoint_iff
        (by simp)).2 (M.free_subset_edge h1)
      change (t, s') ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _ at hb
      rw [ModelWithCorners.boundary_prod] at hb
      rcases hb with hb | hb
      · have h3 : s' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := hb.2
        rwa [boundary_Icc] at h3
      · obtain rfl : t = halfLineMk 0 := (isBoundaryPoint_halfLine_iff _).1 hb.1
        exact intervalEnd_mem_free_iff.1 h1
    refine ⟨t, hp.symm.trans (congrArg (fun s => M.intervalCollar a (t, s)) ?_)⟩
    change dist s' s < 1 at hs'
    rcases hs with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · simp [Subtype.dist_eq] at hs'
    · simp [Subtype.dist_eq] at hs'
    · rfl
  · rcases hs with rfl | rfl
    · exact iff_of_false (fun h => h (Manifold.Orientation.icc_toFun_of_lt (by simp))) zero_ne_one
    · rw [Manifold.Orientation.icc_toFun_of_le (by simp)]
      exact iff_of_true (Module.Ray.ne_neg_self _).symm rfl

end Collar

/-- **Collars of the free boundary.**  If the free boundary has no windows, it consists of arcs from
the last points of the marked intervals to the first points of their successors, with disjoint
collars which run along the marked intervals. -/
theorem exists_freeCollar [Finite γ] [Finite α] (M : MarkedSurface γ α) (A : BoundaryArcs M.free α)
    (hs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0)
    (hf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) (hw : IsEmpty A.Window) :
    ∃ c : α → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → M.carrier,
      (∀ a, IsLocalDiffeomorph quarterPlane quarterPlane ∞ (c a)) ∧ (∀ a, Injective (c a)) ∧
      (Pairwise fun a a' => Disjoint (range (c a)) (range (c a'))) ∧
      (∀ a, (BordismB.halfLine.prod (Orientation.icc 0 1)).Preserves M.orientation (c a)) ∧
      (∀ a, c a (halfLineMk 0, 0) = M.intervalEnd a 1) ∧
      (∀ a, c a (halfLineMk 0, 1) = M.intervalEnd (A.succ a) 0) ∧
      (∀ x ∈ M.free, ∃ a s, c a (halfLineMk 0, s) = x) ∧
      (∀ a p, (∃ a' s, M.intervalEnd a' s = c a p) ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ a p c' z, M.circleEnd c' z ≠ c a p := by
  obtain ⟨l, f, hfd, hfi, hfo, hfr⟩ := M.exists_freeCurve
  have hfree : ∀ p, f p ∈ M.free ↔ p.1 = halfLineMk 0 := fun p => by
    rw [← hfr]
    exact ⟨fun ⟨z, hz⟩ => congrArg Prod.fst (hfi hz.symm), fun h =>
      ⟨p.2, congrArg f (Prod.ext h.symm rfl)⟩⟩
  let Q := CurvePieces.ofSeq l
  -- the free boundary has no closed curves
  have hcirc : IsEmpty (Circles l) := by
    refine ⟨fun c => ?_⟩
    let φ (y : (CompactOrientedCurve.ofSeq l).carrier) : M.free :=
      ⟨f (halfLineMk 0, y), (hfree _).2 rfl⟩
    have hφ : Continuous φ :=
      (hfd.contMDiff.continuous.comp (Continuous.prodMk_right _)).subtype_mk _
    have hφb : Bijective φ := by
      refine ⟨fun y z h => congrArg Prod.snd (hfi (congrArg Subtype.val h)), fun x => ?_⟩
      obtain ⟨y, hy⟩ := hfr.symm.subset x.2
      exact ⟨y, Subtype.ext hy⟩
    let h : (CompactOrientedCurve.ofSeq l).carrier ≃ₜ M.free :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb) hφ
    have : CompactSpace (OverHalfSpace 1 Circle) :=
      (OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.compactSpace
    have hd := Q.isLocalDiffeomorph_circle c
    have hclopen : IsClopen (h '' range (Q.circle c)) :=
      ⟨h.isClosed_image.2 (isCompact_range hd.contMDiff.continuous).isClosed,
        h.isOpen_image.2 hd.isLocalHomeomorph.isOpenMap.isOpen_range⟩
    let z₀ : OverHalfSpace 1 Circle := OverHalfSpace.diffeomorph 1 Circle ∞ 1
    obtain ⟨a, ha⟩ : ConnectedComponents.mk (h (Q.circle c z₀)) ∈
        range fun a => ConnectedComponents.mk (A.finish a) := by_contra fun h => hw.false ⟨_, h⟩
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hclopen.connectedComponent_subset
      (mem_image_of_mem h ⟨z₀, rfl⟩) (ConnectedComponents.coe_eq_coe'.1 ha)
    have hb := (exists_intervalEnd_eq_collar_iff (isLocalDiffeomorph_piece hfd hd)
      (fun p => hfree _) (p := (halfLineMk 0, z))).1
        ⟨a, 1, (hf a).symm.trans (congrArg Subtype.val hz).symm⟩
    have hb' : z ∈ (𝓡∂ 1).boundary (OverHalfSpace 1 Circle) := hb
    rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb'
  -- the collars of the arcs
  let g (b : Intervals l) := f ∘ Prod.map id (Q.interval b)
  have hgd (b) : IsLocalDiffeomorph quarterPlane quarterPlane ∞ (g b) :=
    isLocalDiffeomorph_piece hfd (Q.isLocalDiffeomorph_interval b)
  have hgi (b) : Injective (g b) := hfi.comp (injective_id.prodMap (Q.injective_interval b))
  have hgo (b) : (BordismB.halfLine.prod (Orientation.icc 0 1)).Preserves M.orientation (g b) :=
    preserves_piece hfd hfo (Q.isLocalDiffeomorph_interval b) (Q.preserves_interval b)
  have hgfree (b p) : g b p ∈ M.free ↔ p.1 = halfLineMk 0 := hfree _
  have hgg {b b' p p'} (h : g b p = g b' p') : b = b' := by
    by_contra hne
    exact disjoint_left.1 (Q.disjoint_interval hne) ⟨_, rfl⟩ ⟨_, congrArg Prod.snd (hfi h.symm)⟩
  have hside (b p) : (∃ a s, M.intervalEnd a s = g b p) ↔ p.2 = 0 ∨ p.2 = 1 := by
    rw [exists_intervalEnd_eq_collar_iff (hgd b) (hgfree b)]
    show p.2 ∈ (𝓡∂ 1).boundary _ ↔ _
    rw [boundary_Icc]
    rfl
  have hcov : ∀ x ∈ M.free, ∃ b s, g b (halfLineMk 0, s) = x := fun x hx => by
    obtain ⟨y, rfl⟩ := hfr.symm.subset hx
    rcases Q.cover y with ⟨c, -⟩ | ⟨b, s, rfl⟩
    · exact hcirc.elim c
    · exact ⟨b, s, rfl⟩
  have hend {s : Icc (0 : ℝ) 1} (h : s = 0 ∨ s = 1) : s ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]
    exact h
  have h0 (b) : ∃ a, g b (halfLineMk 0, 0) = M.intervalEnd a 1 := by
    obtain ⟨a, s, h⟩ := (hside b (halfLineMk 0, 0)).2 (.inl rfl)
    obtain rfl := (toFun_eq_line_iff_eq_one (hgd b) (hgfree b) (hgo b) (hend (.inl rfl)) h.symm).1
      (Manifold.Orientation.icc_toFun_of_lt (by simp))
    exact ⟨a, h.symm⟩
  have h1 (b) : ∃ a, g b (halfLineMk 0, 1) = M.intervalEnd a 0 := by
    obtain ⟨a, s, h⟩ := (hside b (halfLineMk 0, 1)).2 (.inr rfl)
    rcases intervalEnd_mem_free_iff.1 (h ▸ (hgfree b _).2 rfl) with rfl | rfl
    · exact ⟨a, h.symm⟩
    · have h2 := (toFun_eq_line_iff_eq_one (hgd b) (hgfree b) (hgo b) (hend (.inr rfl))
        h.symm).2 rfl
      rw [Manifold.Orientation.icc_toFun_of_le (by simp)] at h2
      exact absurd h2.symm (Module.Ray.ne_neg_self _)
  choose σ hσ using h0
  choose τ hτ using h1
  have hsucc (b) : A.succ (σ b) = τ b := by
    have hc : Continuous fun s : Icc (0 : ℝ) 1 =>
        (⟨g b (halfLineMk 0, s), (hgfree b _).2 rfl⟩ : M.free) :=
      ((hgd b).contMDiff.continuous.comp (Continuous.prodMk_right _)).subtype_mk _
    have e0 : A.finish (σ b) = ⟨g b (halfLineMk 0, 0), (hgfree b _).2 rfl⟩ :=
      Subtype.ext ((hf _).trans (hσ b).symm)
    have e1 : A.start (τ b) = ⟨g b (halfLineMk 0, 1), (hgfree b _).2 rfl⟩ :=
      Subtype.ext ((hs _).trans (hτ b).symm)
    rw [A.succ_eq_iff, e0, e1]
    exact mk_eq_mk_of_preconnectedSpace hc 0 1
  have hbij : Bijective σ := by
    refine ⟨fun b b' h => hgg
      ((hσ b).trans ((congrArg (M.intervalEnd · 1) h).trans (hσ b').symm)), fun a => ?_⟩
    obtain ⟨b, s, h⟩ := hcov (M.intervalEnd a 1) (intervalEnd_mem_free_iff.2 (.inr rfl))
    rcases (hside b (halfLineMk 0, s)).1 ⟨a, 1, h.symm⟩ with h' | h'
    · obtain rfl : s = 0 := h'
      exact ⟨b, (intervalEnd_injective ((hσ b).symm.trans h)).1⟩
    · obtain rfl : s = 1 := h'
      exact absurd (intervalEnd_injective ((hτ b).symm.trans h)).2 zero_ne_one
  let E := Equiv.ofBijective σ hbij
  refine ⟨fun a => g (E.symm a), fun a => hgd _, fun a => hgi _, fun a a' h => ?_, fun a => hgo _,
    fun a => ?_, fun a => ?_, fun x hx => ?_, fun a => hside _,
    fun a p c z => circleEnd_ne_collar (hgd _) (hgfree _) c z p⟩
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨p', hp'⟩ =>
      h (E.symm.injective (hgg (hp.trans hp'.symm)))
  · obtain ⟨b, rfl⟩ := E.surjective a
    exact (congrArg (g · _) (E.symm_apply_apply b)).trans (hσ b)
  · obtain ⟨b, rfl⟩ := E.surjective a
    exact (congrArg (g · _) (E.symm_apply_apply b)).trans
      ((hτ b).trans (congrArg (M.intervalEnd · 0) (hsucc b).symm))
  · obtain ⟨b, s, h⟩ := hcov x hx
    exact ⟨E b, s, (congrArg (g · _) (E.symm_apply_apply b)).trans h⟩

end OpenClosedTFT.MarkedSurface
