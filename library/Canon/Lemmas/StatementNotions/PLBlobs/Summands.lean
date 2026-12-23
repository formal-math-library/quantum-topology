import Canon.Lemmas.StatementNotions.BallDecomposition.Interior
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Summands of the first stage of a gluing decomposition

Interior points of a compact piecewise-linear manifold are neither identified with other points nor
become boundary points under gluings.  So if the first stage of a gluing decomposition is a disjoint
union, the image of one summand is the closure of the complement of the image of the other one.
A gluing onto a disjoint union is the disjoint union of two gluings.

## Main results

* `PLBlob.GluingSequence.mem_rim_of_proj`: boundary points come from boundary points.
* `PLBlob.Manifold.dense_compl_rim`: the interior is dense.
* `PLBlob.GluingSequence.range_comp_right`: the image of the rest.
* `PLBlob.Gluing.exists_summands`: the restrictions of a gluing to two summands.
-/

open Set Function Topology PLTopology

namespace PLBlob

variable {k : ℕ}

/-- Boundary points of the glued manifold come from boundary points. -/
theorem Gluing.mem_rim_of_proj {X Z : Manifold (k + 1)} (g : Gluing X Z) {x : X}
    (hx : g.proj x ∈ Z.rim) : x ∈ X.rim :=
  not_not.1 fun h => g.proj_notMem_range_incl h hx

namespace Manifold

theorem mem_rim_of_homeo {X Y : Manifold k} (e : X.Homeo Y) {x : X} (hx : e x ∈ Y.rim) :
    x ∈ X.rim := by
  cases k with
  | zero => exact hx.elim
  | succ k =>
    obtain ⟨y, hy⟩ := hx
    exact ⟨(Homeo.boundary e).symm y, (EquivLike.injective e) (by
      rw [← hy, ← incl_boundary, PLHomeo.apply_symm_apply])⟩

/-- The interior of a manifold is dense. -/
theorem dense_compl_rim (X : Manifold k) : Dense (X.rim)ᶜ := by
  cases k with
  | zero => simp [rim]
  | succ k =>
    intro x
    obtain ⟨B, hBP, hB, ⟨e⟩⟩ := X.isLocallyCube x x.2
    have hxB : (x : Fin X.ambientDim → ℝ) ∈ B := mem_of_mem_nhdsWithin x.2 hB
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    have hU : {v : B | B ∈ 𝓝[X.carrier] (v : Fin X.ambientDim → ℝ)} ∈ 𝓝 (⟨x, hxB⟩ : B) := by
      rw [← preimage_ofPred_eq (p := fun v => B ∈ 𝓝[X.carrier] v), preimage_coe_mem_nhds_subtype,
        ← nhdsWithin_eq_of_subset hBP hB]
      exact eventually_eventually_nhdsWithin.2 hB
    have hd : Dense {w : cube (k + 1) | (w : Fin (k + 1) → ℝ) ∈ interior (cube (k + 1))} :=
      fun w => closure_subtype.2 <| by
        rw [show {w : cube (k + 1) | (w : Fin (k + 1) → ℝ) ∈ interior (cube (k + 1))} =
          Subtype.val ⁻¹' interior (cube (k + 1)) from rfl, Subtype.image_preimage_coe,
          inter_eq_right.2 interior_subset,
          (convex_Icc (𝕜 := ℝ) _ _).closure_interior_eq_closure_of_nonempty_interior
            ⟨fun _ => 1 / 2, by rw [interior_Icc_pi]; exact fun i => by norm_num⟩]
        exact subset_closure w.2
    obtain ⟨v, ⟨hv, hvN⟩, hvi⟩ := mem_closure_iff_nhds.1
      (hd.preimage e.toHomeomorph.isOpenMap ⟨x, hxB⟩) _
      (Filter.inter_mem hU ((continuous_inclusion hBP).continuousAt.preimage_mem_nhds hN))
    refine ⟨inclusion hBP v, hvN, fun hb => ?_⟩
    have := (mem_boundarySet_iff_of_germ hBP subset_rfl e.toHomeomorph v hv
      self_mem_nhdsWithin).1 ((mem_boundarySet_iff _).2 (mem_range_incl_iff.1 hb))
    obtain ⟨i, hi⟩ := (mem_boundarySet_Icc_iff (a := (0 : Fin (k + 1) → ℝ)) (b := 1)
      (fun _ => zero_lt_one) (Subtype.coe_prop _)).1 this
    rw [mem_preimage, mem_ofPred_eq, interior_Icc_pi] at hvi
    exact hi.elim (hvi i).1.ne' (hvi i).2.ne

theorem IsBall.preconnectedSpace {D : Manifold k} (h : D.IsBall) : PreconnectedSpace D := by
  obtain ⟨e⟩ := h
  have : PreconnectedSpace (cube k) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc (𝕜 := ℝ) _ _).isPreconnected
  exact e.symm.toHomeomorph.surjective.denseRange.preconnectedSpace e.symm.toHomeomorph.continuous

/-- An embedded open and closed manifold is a summand. -/
theorem exists_isSum {P X : Manifold k} {c : P → X} (hc : IsPL c) (hinj : Injective c)
    (h : IsClopen (range c)) : ∃ (P' : Manifold k) (c' : P' → X), IsSum c c' := by
  obtain ⟨L, d, hd⟩ := exists_isPiece_of_isClopen X h.compl
  exact ⟨L, d, hc, hd.isPL, hinj, hd.injective, hd.range_eq ▸ isCompl_compl⟩

namespace IsSum

variable {A B X : Manifold k} {a : A → X} {b : B → X} (h : IsSum a b)
include h

theorem isClopen_range : IsClopen (range a) := by
  refine ⟨(isCompact_range h.isPL_left.continuous).isClosed, ?_⟩
  rw [← compl_compl (range a), h.isCompl_range.compl_eq]
  exact (isCompact_range h.isPL_right.continuous).isClosed.isOpen_compl

/-- A connected manifold lies in one of two summands. -/
theorem subset_or_subset {P : Type*} [TopologicalSpace P] [PreconnectedSpace P] {c : P → X}
    (hc : Continuous c) : range c ⊆ range a ∨ range c ⊆ range b := by
  rcases isClopen_iff.1 (h.isClopen_range.preimage hc) with h' | h'
  · right
    rintro _ ⟨x, rfl⟩
    exact (PLTopology.IsSum.exists_left_or_right h (c x)).resolve_left fun hx =>
      (h' ▸ hx : x ∈ (∅ : Set P)).elim
  · left
    rintro _ ⟨x, rfl⟩
    exact (h' ▸ mem_univ x : x ∈ c ⁻¹' range a)

/-- A summand that lies in another one is a summand of it. -/
theorem exists_lift {P P' : Manifold k} {c : P → X} {c' : P' → X} (hc : IsSum c c')
    (hr : range c ⊆ range a) :
    ∃ (P'' : Manifold k) (d : P → A) (d' : P'' → A), IsSum d d' ∧ a ∘ d = c := by
  obtain ⟨d, hd, hdc⟩ := PLTopology.exists_lift h.isPL_left h.injective_left hc.isPL_left
    fun x => hr (mem_range_self x)
  have hrange : range d = a ⁻¹' range c := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (hdc y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, h.injective_left ((hdc y).trans hy)⟩
  obtain ⟨P'', d', hd'⟩ := exists_isSum hd (fun x y hxy => hc.injective_left (by
    rw [← hdc, ← hdc, hxy])) (hrange ▸ hc.isClopen_range.preimage h.isPL_left.continuous)
  exact ⟨P'', d, d', hd', funext hdc⟩

/-- A summand of a summand is a summand. -/
theorem exists_comp {P P' : Manifold k} {c : P → A} {c' : P' → A} (hc : IsSum c c') :
    ∃ (P'' : Manifold k) (d : P'' → X), IsSum (a ∘ c) d := by
  have ha : IsOpenEmbedding a := ⟨(h.isPL_left.continuous.isClosedEmbedding
    h.injective_left).isEmbedding, h.isClopen_range.isOpen⟩
  refine exists_isSum (h.isPL_left.comp hc.isPL_left) (h.injective_left.comp hc.injective_left)
    ⟨(isCompact_range (h.isPL_left.comp hc.isPL_left).continuous).isClosed, ?_⟩
  rw [range_comp]
  exact ha.isOpenMap _ hc.isClopen_range.isOpen

theorem mem_rim {x : A} (hx : a x ∈ X.rim) : x ∈ A.rim := by
  cases k with
  | zero => exact hx.elim
  | succ k =>
    exact mem_range_incl_iff.2 (mem_boundary_of_injective h.isPL_left.continuous
      h.injective_left (mem_range_incl_iff.1 hx))

end IsSum

/-- The boundary of a disjoint union is the disjoint union of the boundaries. -/
theorem IsSum.boundary {A B X : Manifold (k + 1)} {a : A → X} {b : B → X} (h : IsSum a b) :
    IsSum (IsSum.boundaryLeft h) (IsSum.boundaryLeft (IsSum.symm h)) where
  isPL_left := IsSum.isPL_boundaryLeft h
  isPL_right := IsSum.isPL_boundaryLeft _
  injective_left := IsSum.boundaryLeft_injective h
  injective_right := IsSum.boundaryLeft_injective _
  isCompl_range := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun z => ?_)⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact IsSum.left_ne_right h _ _ (congrArg X.incl hy).symm
    · rcases IsSum.exists_left_or_right h (X.incl z) with ⟨x, hx⟩ | ⟨x, hx⟩
      · obtain ⟨y, rfl⟩ := h.mem_rim (x := x) ⟨z, hx.symm⟩
        exact .inl ⟨y, X.incl_injective hx⟩
      · obtain ⟨y, rfl⟩ := (IsSum.symm h).mem_rim (x := x) ⟨z, hx.symm⟩
        exact .inr ⟨y, X.incl_injective hx⟩

end Manifold

namespace GluingSequence

variable {M W : Manifold k} (s : GluingSequence M W)

/-- Boundary points of the glued manifold come from boundary points. -/
theorem mem_rim_of_proj {x : M} (h : s.proj x ∈ W.rim) : x ∈ M.rim := by
  induction s with
  | homeo e => exact Manifold.mem_rim_of_homeo e h
  | glue g s ih => exact g.mem_rim_of_proj (ih h)

/-- The image of one summand of the first stage is the closure of the complement of the image of the
other one. -/
theorem range_comp_right {A B : Manifold k} {a : A → M} {b : B → M} (h : Manifold.IsSum a b) :
    range (s.proj ∘ b) = closure (range (s.proj ∘ a))ᶜ := by
  have hb := s.isPL_proj.continuous.comp h.isPL_right.continuous
  refine subset_antisymm ?_ (closure_minimal (fun w hw => ?_) (isCompact_range hb).isClosed)
  · rw [← image_univ, ← B.dense_compl_rim.closure_eq]
    refine (image_closure_subset_closure_image hb).trans (closure_mono ?_)
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
    exact IsSum.left_ne_right h x y (s.eq_of_proj_eq
      (fun h' => hy ((IsSum.symm h).mem_rim h')) hx.symm).symm
  · obtain ⟨m, rfl⟩ := s.proj_surjective w
    rcases IsSum.exists_left_or_right h m with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [absurd ⟨x, rfl⟩ hw, ⟨y, rfl⟩]

end GluingSequence

/-- The restrictions of a gluing to the parts over two summands. -/
theorem Gluing.exists_summands {X Z A B : Manifold (k + 1)} (g : Gluing X Z) {a : A → Z}
    {b : B → Z} (h : Manifold.IsSum a b) :
    ∃ (A' B' : Manifold (k + 1)) (a' : A' → X) (b' : B' → X) (gA : Gluing A' A) (gB : Gluing B' B),
      Manifold.IsSum a' b' ∧ (∀ x, a (gA.proj x) = g.proj (a' x)) ∧
        ∀ x, b (gB.proj x) = g.proj (b' x) := by
  have hc := h.isClopen_range
  have hc' := (IsSum.symm h).isClopen_range
  have hs : Continuous fun p => g.proj (X.incl (g.fst p)) := g.isPL_proj.continuous.comp
    (X.isPL_incl.continuous.comp g.isPL_fst.continuous)
  obtain ⟨A', a', ha'⟩ := exists_isPiece_of_isClopen X (hc.preimage g.isPL_proj.continuous)
  obtain ⟨B', b', hb'⟩ := exists_isPiece_of_isClopen X (hc'.preimage g.isPL_proj.continuous)
  obtain ⟨N, n, hn⟩ := exists_isPiece_of_isClopen g.seam (hc.preimage hs)
  obtain ⟨N', n', hn'⟩ := exists_isPiece_of_isClopen g.seam (hc'.preimage hs)
  obtain ⟨gA, hgA⟩ := exists_gluing_restrict g ⟨h.isPL_left, h.injective_left, rfl⟩ ha' hn
  obtain ⟨gB, hgB⟩ := exists_gluing_restrict g ⟨h.isPL_right, h.injective_right, rfl⟩ hb' hn'
  refine ⟨A', B', a', b', gA, gB, ⟨ha'.isPL, hb'.isPL, ha'.injective, hb'.injective, ?_⟩, hgA, hgB⟩
  rw [ha'.range_eq, hb'.range_eq, ← h.isCompl_range.compl_eq]
  exact isCompl_compl

end PLBlob
