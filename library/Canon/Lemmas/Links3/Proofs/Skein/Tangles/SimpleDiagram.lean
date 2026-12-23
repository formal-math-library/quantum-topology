import Canon.Lemmas.Surface.Curve
import Canon.Other.Proofs.Skein.Stated.Simple
import Canon.Skein.SimpleTangleDiagram

/-!
# Simple diagrams of tangles

A tangle with vertical framing whose projection has no double points represents a simple diagram in
the sense of `Canon.Skein.Tangle.IsSimple` exactly if its projection to the surface is a simple
tangle diagram in the sense of `Skein.IsSimpleTangleDiagram`.

## Main results

* `Published3.Links.Tangles.isSimple_iff`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.Tangles

open Canon.Skein

section Pieces

variable {X : Type*} [TopologicalSpace X]

/-- A connected subset of a finite union of disjoint closed sets lies in one of them. -/
theorem exists_subset_of_isConnected {ι : Type*} [Finite ι] {P : ι → Set X}
    (hP : ∀ i, IsClosed (P i)) (hd : Pairwise (Function.onFun Disjoint P)) {A : Set X}
    (hA : IsConnected A) (h : A ⊆ ⋃ i, P i) : ∃ i, A ⊆ P i := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx)
  refine ⟨i, ?_⟩
  have hV : IsClosed (⋃ j ∈ {j | j ≠ i}, P j) :=
    (toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hP j
  have hdis : Disjoint (P i) (⋃ j ∈ {j | j ≠ i}, P j) :=
    disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hA.isPreconnected _ _ (hP i) hV
    (fun y hy => ?_) (by rw [hdis.inter_eq, inter_empty])).resolve_right fun hr =>
      disjoint_left.1 hdis hi (hr hx)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h hy)
  by_cases e : j = i
  exacts [.inl (e ▸ hj), .inr (mem_iUnion₂.2 ⟨j, e, hj⟩)]

/-- Two decompositions of a set into finitely many disjoint closed connected sets have the same
parts. -/
theorem exists_eq_of_iUnion_eq {ι κ : Type*} [Finite ι] [Finite κ] {P : ι → Set X} {Q : κ → Set X}
    (hP : ∀ i, IsClosed (P i)) (hPc : ∀ i, IsConnected (P i))
    (hPd : Pairwise (Function.onFun Disjoint P)) (hQ : ∀ i, IsClosed (Q i))
    (hQc : ∀ i, IsConnected (Q i)) (hQd : Pairwise (Function.onFun Disjoint Q))
    (h : ⋃ i, P i = ⋃ i, Q i) (i : ι) : ∃ k, P i = Q k := by
  obtain ⟨k, hk⟩ := exists_subset_of_isConnected hQ hQd (hPc i) (h ▸ subset_iUnion P i)
  obtain ⟨i', hi'⟩ := exists_subset_of_isConnected hP hPd (hQc k) (h ▸ subset_iUnion Q k)
  obtain rfl : i = i' := by
    by_contra hne
    obtain ⟨x, hx⟩ := (hPc i).nonempty
    exact disjoint_left.1 (hPd hne) hx (hi' (hk hx))
  exact ⟨k, hk.antisymm hi'⟩

/-- The image of a continuous curve of period `1` that takes no value twice in a period is a simple
closed curve. -/
theorem isSimpleClosedCurve_of_periodic [T2Space X] {f : ℝ → X} (hf : Continuous f)
    (hp : Function.Periodic f 1) (hi : ∀ s t, f s = f t → ∃ k : ℤ, t = s + k) :
    Surface.IsSimpleClosedCurve (range f) := by
  let g : AddCircle (1 : ℝ) → X := hp.lift
  have hg : Continuous g := continuous_coinduced_dom.2 hf
  have hgi : Function.Injective g := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | H s
    induction y using QuotientAddGroup.induction_on with | H t
    intro e
    obtain ⟨k, rfl⟩ := hi s t e
    simp
  let e := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  have := Surface.isSimpleClosedCurve_range_of_injective ⟨g ∘ e.symm, hg.comp e.symm.continuous⟩
    (hgi.comp e.symm.injective)
  convert this using 1
  show range f = range (g ∘ e.symm)
  rw [e.symm.surjective.range_comp]
  exact (QuotientAddGroup.mk_surjective.range_comp g).symm ▸ rfl

end Pieces

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The projection of an arc of a tangle to the surface, as a map of the unit interval. -/
def arcPath (T : Canon.Skein.Tangle F) (j : Fin T.numArcs) (t : unitInterval) : F :=
  (T.arc j t).proj.1

/-- The projections of the loops and arcs of a tangle. -/
def piece (T : Canon.Skein.Tangle F) : Fin T.numLoops ⊕ Fin T.numArcs → Set F :=
  Sum.elim (fun i => range fun t => (T.loop i t).proj.1) fun j => range (arcPath T j)

/-- The projection of a tangle is the union of those of its loops and arcs. -/
theorem iUnion_piece (T : Canon.Skein.Tangle F) : ⋃ k, piece T k = Prod.fst '' T.image := by
  ext x
  simp only [piece, iUnion_sum, Sum.elim_inl, Sum.elim_inr, Canon.Skein.Tangle.image,
    Canon.Skein.Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
  refine or_congr Iff.rfl ?_
  simp [mem_iUnion, arcPath, exists_prop]

/-- The projection of an arc is continuous. -/
theorem continuous_arcPath (T : Canon.Skein.Tangle F) (j : Fin T.numArcs) :
    Continuous (arcPath T j) :=
  continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp
    (continuousOn_iff_continuous_domRestrict.1 (T.isTangleBand.smooth j).continuousOn))

/-- The projection of an arc meets the boundary exactly at its ends. -/
theorem arcPath_mem_boundary_iff (T : Canon.Skein.Tangle F) (j : Fin T.numArcs)
    (t : unitInterval) : arcPath T j t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra ht
    rw [not_or] at ht
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (T.isTangleBand.arc_interior j t
      ⟨unitInterval.pos_iff_ne_zero.2 ht.1, unitInterval.lt_one_iff_ne_one.2 ht.2⟩) h
  · rintro (rfl | rfl)
    exacts [T.isTangleBand.end_boundary j false, T.isTangleBand.end_boundary j true]

variable {T : Canon.Skein.Tangle F}

/-- The projection of an arc of a diagram without double points is injective. -/
theorem injective_arcPath (hT : T.IsEmbeddedDiagram) (j : Fin T.numArcs) :
    Function.Injective (arcPath T j) := fun s t h =>
  Subtype.ext (hT.2.2.2.2 j j s s.2 t t.2 h).2

/-- The projections of different components of a diagram without double points are disjoint. -/
theorem disjoint_piece (hT : T.IsEmbeddedDiagram) :
    Pairwise (Function.onFun Disjoint (piece T)) := by
  rintro (i | i) (j | j) hij
  all_goals
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
  · exact hij (congrArg _ (hT.2.2.1 i j s t h.symm).1)
  · exact hT.2.2.2.1 i j s t t.2 h.symm
  · exact hT.2.2.2.1 j i t s s.2 h
  · exact hij (congrArg _ (hT.2.2.2.2 i j s s.2 t t.2 h.symm).1)

/-- An arc of a tangle that is trivial in the sense of `Canon.Skein.Tangle.IsTrivialArc` is trivial
in the sense of `Skein.IsTrivialArcOf`, for every parametrisation of its projection. -/
theorem isTrivialArcOf_of_isTrivialArc [T2Space F] (hT : T.IsEmbeddedDiagram) {j : Fin T.numArcs}
    (h : T.IsTrivialArc j) {γ : unitInterval → F} (hγ : IsEmbedding γ)
    (hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) (hr : range γ = range (arcPath T j)) :
    Skein.IsTrivialArcOf (𝓡∂ 2) (Prod.fst '' T.image) γ := by
  obtain ⟨H, hH, h0, h1, he, ha⟩ := h
  let e := ((continuous_arcPath T j).isClosedEmbedding
    (injective_arcPath hT j)).isEmbedding.toHomeomorph
  let φ : unitInterval → unitInterval := fun t => e.symm ⟨γ t, hr ▸ mem_range_self t⟩
  have hφ : Continuous φ := e.symm.continuous.comp (hγ.continuous.subtype_mk _)
  have hφγ : ∀ t, arcPath T j (φ t) = γ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨γ t, hr ▸ mem_range_self t⟩)
  have hcont : Continuous fun p : unitInterval × unitInterval => H (p.1, φ p.2) :=
    hH.comp_continuous (by fun_prop) fun p => ⟨p.1.2, (φ p.2).2⟩
  have hends : ∀ s t : unitInterval, t = 0 ∨ t = 1 → H (s, φ t) = γ t := fun s t ht => by
    rcases (arcPath_mem_boundary_iff T j _).1 ((hφγ t).symm ▸ (hb t).2 ht) with h' | h'
    · rw [← hφγ t, h']
      exact (he s s.2).1
    · rw [← hφγ t, h']
      exact (he s s.2).2
  refine ⟨fun p => H (p.1, φ p.2), hcont, fun t => (h0 _ (φ t).2).trans (hφγ t),
    fun s => ⟨hends s 0 (.inl rfl), hends s 1 (.inr rfl)⟩, fun p hp => ?_, H (1, φ 0), fun t => ?_⟩
  · rw [← iUnion_piece, mem_iUnion] at hp
    have := ha (p.1, φ p.2) ⟨p.1.2, (φ p.2).2⟩
    rcases hp with ⟨i | j', ⟨u, hu⟩⟩
    · exact absurd hu.symm (this.1 i u)
    · by_cases e : j' = j
      · subst e
        exact hr ▸ ⟨u, hu⟩
      · exact absurd hu.symm (this.2 j' e u u.2)
  · have hc : Continuous fun t : unitInterval => H (1, φ t) :=
      hcont.comp (Continuous.prodMk_right (1 : unitInterval))
    exact (isPreconnected_range hc).subset_connectedComponentIn ⟨0, rfl⟩
      (range_subset_iff.2 fun t => h1 _ (φ t).2) ⟨t, rfl⟩

/-- An arc of a tangle whose projection is trivial in the sense of `Skein.IsTrivialArcOf` is trivial
in the sense of `Canon.Skein.Tangle.IsTrivialArc`. -/
theorem isTrivialArc_of_isTrivialArcOf (hT : T.IsEmbeddedDiagram) {j : Fin T.numArcs}
    (h : Skein.IsTrivialArcOf (𝓡∂ 2) (Prod.fst '' T.image) (arcPath T j)) : T.IsTrivialArc j := by
  obtain ⟨h, hc, h0, he, ha, x, hx⟩ := h
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), pr t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  have hpr0 : pr 0 = 0 := hpr 0 (by simp)
  have hpr1 : pr 1 = 1 := hpr 1 (by simp)
  have hD : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs) {y : F}, y ∈ piece T k →
      (∃ q, h q = y) → k = .inr j := fun k y hk hq => by
    obtain ⟨q, rfl⟩ := hq
    by_contra hne
    exact disjoint_left.1 (disjoint_piece hT hne) hk
      (ha q (iUnion_piece T ▸ mem_iUnion.2 ⟨k, hk⟩))
  refine ⟨fun q => h (pr q.1, pr q.2), (hc.comp (by fun_prop)).continuousOn, fun t ht => ?_,
    fun t _ => ?_, fun s _ => ?_, fun q _ => ⟨fun i u e => ?_, fun j' hj' u hu e => ?_⟩⟩
  · simp only [hpr0, hpr t ht]
    exact h0 _
  · simp only [hpr1]
    exact connectedComponentIn_subset ((𝓡∂ 2).boundary F) x (hx (pr t))
  · simp only [hpr0, hpr1]
    exact he _
  · exact absurd (hD (.inl i) ⟨u, rfl⟩ ⟨_, e⟩) (by simp)
  · exact hj' (Sum.inr.inj (hD (.inr j') ⟨⟨u, hu⟩, rfl⟩ ⟨_, e⟩))

/-- **Simple diagrams agree.**  A tangle is simple exactly if its framing is vertical, its
projection has no double points, and this projection is a simple tangle diagram. -/
theorem isSimple_iff [T2Space F] {T : Canon.Skein.Tangle F} :
    T.IsSimple ↔ T.IsEmbeddedDiagram ∧
      Skein.IsSimpleTangleDiagram (𝓡∂ 2) (Prod.fst '' T.image) := by
  have hloop : ∀ i, Continuous fun t => (T.loop i t).proj.1 := fun i =>
    continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp
      (T.isTangleBand.loops.smooth i).continuous)
  have hcc : ∀ k, IsClosed (piece T k) ∧ IsConnected (piece T k) := by
    rintro (i | j)
    · have hp : Function.Periodic (fun t => (T.loop i t).proj.1) 1 := fun t =>
        congrArg (fun q : FramedPoint F => q.proj.1) (T.isTangleBand.loops.periodic i t)
      refine ⟨?_, isConnected_range (hloop i)⟩
      show IsClosed (range fun t => (T.loop i t).proj.1)
      rw [← hp.image_Icc one_pos 0]
      exact (isCompact_Icc.image (hloop i)).isClosed
    · exact ⟨(isCompact_range (continuous_arcPath T j)).isClosed,
        isConnected_range (continuous_arcPath T j)⟩
  have hint : ∀ i, Disjoint (piece T (.inl i)) ((𝓡∂ 2).boundary F) := fun i =>
    disjoint_left.2 fun _ ⟨t, ht⟩ => ht ▸
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (T.isTangleBand.loop_interior i t)
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hT, n, m, c, γ, hc, hγ, hcd, hγd, hcγ, hD⟩ => ⟨hT, ?_⟩⟩
  · have hd := disjoint_piece h.1
    refine ⟨T.numLoops, T.numArcs, fun i => piece T (.inl i), arcPath T, fun i =>
      ⟨isSimpleClosedCurve_of_periodic (hloop i) (fun t => congrArg
        (fun q : FramedPoint F => q.proj.1) (T.isTangleBand.loops.periodic i t))
        fun s t e => (h.1.2.2.1 i i s t e).2, hint i, h.2.1 i⟩, fun j =>
      ⟨((continuous_arcPath T j).isClosedEmbedding (injective_arcPath h.1 j)).isEmbedding,
        arcPath_mem_boundary_iff T j, fun hj => h.2.2 j (isTrivialArc_of_isTrivialArcOf h.1 hj)⟩,
      fun i i' hi => hd (by simpa using hi), fun j j' hj => hd (i := .inr j) (j := .inr j')
        (by simpa using hj), fun i j => hd (i := .inl i) (j := .inr j) (by simp), ?_⟩
    rw [← iUnion_piece, iUnion_sum]
    rfl
  · -- the two decompositions of the diagram have the same parts
    let Q : Fin n ⊕ Fin m → Set F := Sum.elim c fun j => range (γ j)
    have hQ : ∀ k, IsClosed (Q k) ∧ IsConnected (Q k) := by
      rintro (i | j)
      · obtain ⟨δ, hδ, e⟩ := (hc i).1
        show IsClosed (c i) ∧ IsConnected (c i)
        rw [← e]
        exact ⟨(isCompact_range hδ.continuous).isClosed, isConnected_range hδ.continuous⟩
      · exact ⟨(isCompact_range (hγ j).1.continuous).isClosed,
          isConnected_range (hγ j).1.continuous⟩
    have hQd : Pairwise (Function.onFun Disjoint Q) := by
      rintro (i | i) (j | j) hij
      exacts [hcd (by simpa using hij), hcγ i j, (hcγ j i).symm, hγd (by simpa using hij)]
    have heq : ∀ k, ∃ k', piece T k = Q k' := exists_eq_of_iUnion_eq (fun k => (hcc k).1)
      (fun k => (hcc k).2) (disjoint_piece hT) (fun k => (hQ k).1) (fun k => (hQ k).2) hQd
      (by rw [iUnion_piece, hD, iUnion_sum]; rfl)
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨i' | j', e⟩ := heq (.inl i)
      · refine (hc i').2.2 ?_
        rwa [← show piece T (.inl i) = c i' from e]
      · exact disjoint_left.1 (hint i) (e ▸ mem_range_self 0 : γ j' 0 ∈ piece T (.inl i))
          (((hγ j').2.1 0).2 (.inl rfl))
    · obtain ⟨i' | j', e⟩ := heq (.inr j)
      · exact disjoint_left.1 (hc i').2.1 ((show piece T (.inr j) = c i' from e).le
          (mem_range_self 0)) ((arcPath_mem_boundary_iff T j 0).2 (.inl rfl))
      · exact (hγ j').2.2 (isTrivialArcOf_of_isTrivialArc hT hj (hγ j').1 (hγ j').2.1 e.symm)

end Published3.Links.Tangles
