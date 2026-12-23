/-
Uniqueness and transport of the datum of a marked surface.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum
import Canon.Lemmas.OpenClosedTFT.Data.DisjointUnion
import Canon.Lemmas.OpenClosedTFT.Data.ContractionStep
import Canon.Lemmas.Bordism.Cospan

/-!
# Uniqueness and transport of the datum of a marked surface

The datum of a marked surface is unique up to isomorphism, and depends only on the surface as a
space with its boundary and marks.

## Main results

* `OpenClosedTFT.MarkedSurface.HasDatum.nonempty_iso`: uniqueness.
* `OpenClosedTFT.MarkedSurface.HasNamedDatum.of_iso`, `OpenClosedTFT.MarkedSurface.HasDatum.of_iso`,
  `OpenClosedTFT.MarkedSurface.HasDatum.map`, `OpenClosedTFT.MarkedSurface.HasDatum.of_equiv`:
  transport.
* `OpenClosedTFT.MarkedSurface.HasDatum.sum`: a disjoint union has the disjoint union of the data.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α γ' α' : Type} {M : MarkedSurface γ α}

/-- Two arc systems with the same end points are equal. -/
theorem boundaryArcs_ext {F I : Type*} [TopologicalSpace F] {A B : BoundaryArcs F I}
    (hs : ∀ i, A.start i = B.start i) (hf : ∀ i, A.finish i = B.finish i) : A = B := by
  obtain ⟨s, f, _, _⟩ := A
  obtain ⟨s', f', _, _⟩ := B
  obtain rfl : s = s' := funext hs
  obtain rfl : f = f' := funext hf
  rfl

/-- **The datum is unique**: two data of one marked surface are isomorphic. -/
theorem HasDatum.nonempty_iso {d d' : SurfaceDatum.{0, 0, 0} γ α} (h : M.HasDatum d)
    (h' : M.HasDatum d') : Nonempty (d.Iso d') := by
  obtain ⟨e, A, hs, hf, hsucc, hc, hi, hp⟩ := h
  obtain ⟨e', A', hs', hf', hsucc', hc', hi', hp'⟩ := h'
  obtain rfl : A = A' := boundaryArcs_ext (fun a => Subtype.ext ((hs a).trans (hs' a).symm))
    fun a => Subtype.ext ((hf a).trans (hf' a).symm)
  let E := e.trans e'.symm
  have hz : Nonempty (Manifold.OverHalfSpace 1 Circle) :=
    ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩
  have hcirc : ∀ c, E (d.circ c) = d'.circ c := fun c =>
    e'.symm_apply_eq.2 ((hc c hz.some).symm.trans (hc' c hz.some))
  have hintv : ∀ a, E (d.intv a) = d'.intv a := fun a =>
    e'.symm_apply_eq.2 ((hi a 0).symm.trans (hi' a 0))
  have hwin : ∀ p, d'.windows (E p) = d.windows p := fun p => by
    rw [(hp p).1, (hp' (E p)).1]
    simp [E]
  refine ⟨⟨E, hcirc, hintv, hsucc.symm.trans hsucc', hwin, fun p => ?_⟩⟩
  have h1 := (hp p).2
  have h2 := (hp' (E p)).2
  rw [show e' (E p) = e p from e'.apply_symm_apply _, h1] at h2
  have hcs : d'.circ ⁻¹' {E p} = d.circ ⁻¹' {p} := by
    ext c
    simp [← hcirc]
  have his : d'.intv ⁻¹' {E p} = d.intv ⁻¹' {p} := by
    ext a
    simp [← hintv]
  simp only [SurfaceDatum.eulerChar, SurfaceDatum.boundaryCount, hwin, hcs, his,
    ← hsucc, ← hsucc'] at h2
  omega

/-- A marked surface has every datum isomorphic to its datum, with the same names for its
components. -/
theorem HasNamedDatum.of_iso {d d' : SurfaceDatum.{0, 0, 0} γ α}
    {e : d.Comp ≃ ConnectedComponents M.carrier} (h : M.HasNamedDatum d e) (f : d.Iso d') :
    M.HasNamedDatum d' (f.compEquiv.symm.trans e) := by
  obtain ⟨A, hs, hf, hsucc, hc, hi, hp⟩ := h
  refine ⟨A, hs, hf, hsucc.trans f.succ_eq, fun c z => ?_, fun a s => ?_, fun p => ?_⟩
  · rw [hc, ← f.circ_eq]
    simp
  · rw [hi, ← f.intv_eq]
    simp
  obtain ⟨q, rfl⟩ := f.compEquiv.surjective p
  have hcs : d'.circ ⁻¹' {f.compEquiv q} = d.circ ⁻¹' {q} := by
    ext c
    simp [← f.circ_eq]
  have his : d'.intv ⁻¹' {f.compEquiv q} = d.intv ⁻¹' {q} := by
    ext a
    simp [← f.intv_eq]
  rw [show (f.compEquiv.symm.trans e) (f.compEquiv q) = e q by simp, f.windows_eq]
  refine ⟨(hp q).1, (hp q).2.trans ?_⟩
  simp only [SurfaceDatum.eulerChar, SurfaceDatum.boundaryCount, f.windows_eq, f.genus_eq, hcs,
    his, f.succ_eq]

/-- A marked surface has every datum isomorphic to its datum. -/
theorem HasDatum.of_iso {d d' : SurfaceDatum.{0, 0, 0} γ α} (h : M.HasDatum d) (f : d.Iso d') :
    M.HasDatum d' :=
  ⟨_, h.choose_spec.of_iso f⟩

/-- **Transport of the datum.**  A homeomorphism which respects the boundary, carries the marked
circles onto marked circles and carries the marked intervals to marked intervals with their
parameters carries the datum to the relabelled datum. -/
theorem HasDatum.map [Finite α] {M' : MarkedSurface γ' α'} {d : SurfaceDatum.{0, 0, 0} γ α}
    (h : M.HasDatum d) (ψ : M.carrier ≃ₜ M'.carrier) (σ : γ ≃ γ') (τ : α ≃ α')
    (hb : ∀ x, ψ x ∈ M'.edge ↔ x ∈ M.edge)
    (hcirc : ∀ c, ψ '' range (M.circleEnd c) = range (M'.circleEnd (σ c)))
    (hint : ∀ a s, ψ (M.intervalEnd a s) = M'.intervalEnd (τ a) s) :
    M'.HasDatum (d.relabel σ τ) := by
  obtain ⟨e, A, hs, hf, hsucc, hc, hi, hp⟩ := h
  have hfree : ∀ x, x ∈ M.free ↔ ψ x ∈ M'.free := fun x => by
    rw [mem_free_iff, mem_free_iff, hb]
    refine and_congr Iff.rfl (and_congr ⟨fun h c' z' hz => ?_, fun h c z hz => ?_⟩
      ⟨fun h a' s hs' hz => ?_, fun h a s hs' hz => ?_⟩)
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      obtain ⟨_, ⟨z, rfl⟩, hzx⟩ := (Set.ext_iff.1 (hcirc c) _).2 ⟨z', hz⟩
      exact h c z (ψ.injective hzx)
    · obtain ⟨z', hz'⟩ := (Set.ext_iff.1 (hcirc c) (ψ x)).1 ⟨_, ⟨z, rfl⟩, congrArg ψ hz⟩
      exact h _ z' hz'
    · obtain ⟨a, rfl⟩ := τ.surjective a'
      exact h a s hs' (ψ.injective ((hint a s).trans hz))
    · exact h _ s hs' ((hint a s).symm.trans (congrArg ψ hz))
  let φ : M.free ≃ₜ M'.free := ψ.subtype hfree
  let E := ψ.connectedComponentsEquiv
  refine ⟨e.trans E, A.map φ τ, fun a' => ?_, fun a' => ?_, ?_, fun c' z' => ?_, fun a' s => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := τ.surjective a'
    show ψ (A.start (τ.symm (τ a))) = _
    rw [τ.symm_apply_apply, hs, hint]
  · obtain ⟨a, rfl⟩ := τ.surjective a'
    show ψ (A.finish (τ.symm (τ a))) = _
    rw [τ.symm_apply_apply, hf, hint]
  · rw [BoundaryArcs.map_succ, hsucc]
    rfl
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    obtain ⟨_, ⟨z, rfl⟩, hzx⟩ :=
      (Set.ext_iff.1 (hcirc c) (M'.circleEnd (σ c) z')).2 ⟨z', rfl⟩
    show _ = E (e (d.circ (σ.symm (σ c))))
    rw [σ.symm_apply_apply, ← hc c z, ← hzx]
    exact (ψ.connectedComponentsEquiv_mk _).symm
  · obtain ⟨a, rfl⟩ := τ.surjective a'
    show _ = E (e (d.intv (τ.symm (τ a))))
    rw [τ.symm_apply_apply, ← hi a s, ← hint]
    exact (ψ.connectedComponentsEquiv_mk _).symm
  · refine (hp p).1.trans (Nat.card_congr (Equiv.subtypeEquiv
      (A.windowCongr (A.map φ τ) φ τ fun a => by simp [BoundaryArcs.map]) fun w => ?_))
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe w.1
    rw [BoundaryArcs.windowCongr_coe, ← hx]
    exact E.injective.eq_iff.symm.trans (Iff.of_eq (congrArg (· = E (e p))
      (ψ.connectedComponentsEquiv_mk _)))
  · refine Eq.trans (Eq.trans ?_ (hp p).2) (d.eulerChar_relabel σ.symm τ.symm p).symm
    refine (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (ψ.subtype (q := fun y => y ∈ M'.component (E (e p))) fun x => ?_)).symm
    show ConnectedComponents.mk x = e p ↔ ConnectedComponents.mk (ψ x) = E (e p)
    rw [← ψ.connectedComponentsEquiv_mk]
    exact E.injective.eq_iff.symm

/-- An equivalence of marked surfaces carries the datum. -/
theorem HasDatum.of_equiv [Finite α] {M' : MarkedSurface γ α} {d : SurfaceDatum.{0, 0, 0} γ α}
    (h : M.HasDatum d) (hM : M.Equiv M') : M'.HasDatum d := by
  obtain ⟨ψ, -, hc, hi⟩ := hM
  have hb : ∀ x, ψ x ∈ M'.edge ↔ x ∈ M.edge := fun x =>
    ((ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm
  exact h.map ψ.toHomeomorph (Equiv.refl γ) (Equiv.refl α) hb
    (fun c => by
      rw [← range_comp]
      exact congrArg range (funext fun z => hc c z))
    hi

/-- **The datum of a disjoint union.**  A marked surface which is, with its boundary and marks,
the disjoint union of two others, its pieces reindexed along `σ` and `τ`, has the disjoint union
of their data, reindexed. -/
theorem HasDatum.sum [Finite α] [Finite α'] {γ'' α'' : Type} {M' : MarkedSurface γ' α'}
    {M'' : MarkedSurface γ'' α''} {d : SurfaceDatum.{0, 0, 0} γ α}
    {d' : SurfaceDatum.{0, 0, 0} γ' α'} (h : M.HasDatum d) (h' : M'.HasDatum d')
    (σ : γ ⊕ γ' ≃ γ'') (τ : α ⊕ α' ≃ α'') (ψ : M.carrier ⊕ M'.carrier ≃ₜ M''.carrier)
    (hbl : ∀ x, ψ (.inl x) ∈ M''.edge ↔ x ∈ M.edge)
    (hbr : ∀ x, ψ (.inr x) ∈ M''.edge ↔ x ∈ M'.edge)
    (hcl : ∀ c, (ψ ∘ Sum.inl) '' range (M.circleEnd c) = range (M''.circleEnd (σ (.inl c))))
    (hcr : ∀ c, (ψ ∘ Sum.inr) '' range (M'.circleEnd c) = range (M''.circleEnd (σ (.inr c))))
    (hil : ∀ a s, ψ (.inl (M.intervalEnd a s)) = M''.intervalEnd (τ (.inl a)) s)
    (hir : ∀ a s, ψ (.inr (M'.intervalEnd a s)) = M''.intervalEnd (τ (.inr a)) s) :
    M''.HasDatum ((d.disjointUnion d').relabel σ τ) := by
  obtain ⟨e, A, hs, hf, hsucc, hc, hi, hp⟩ := h
  obtain ⟨e', A', hs', hf', hsucc', hc', hi', hp'⟩ := h'
  have hinl : Injective (ψ ∘ Sum.inl) := ψ.injective.comp Sum.inl_injective
  have hinr : Injective (ψ ∘ Sum.inr) := ψ.injective.comp Sum.inr_injective
  have hfl : ∀ x, x ∈ M.free ↔ ψ (.inl x) ∈ M''.free := fun x => by
    rw [mem_free_iff, mem_free_iff, hbl]
    refine and_congr Iff.rfl (and_congr ⟨fun h c z hz => ?_, fun h c z hz => ?_⟩
      ⟨fun h a s hs' hz => ?_, fun h a s hs' hz => ?_⟩)
    · obtain ⟨c | c, rfl⟩ := σ.surjective c
      · obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (Set.ext_iff.1 (hcl c) _).2 ⟨z, hz⟩
        exact h c u (hinl hu)
      · obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (Set.ext_iff.1 (hcr c) _).2 ⟨z, hz⟩
        exact absurd (ψ.injective hu) (by simp)
    · obtain ⟨z', hz'⟩ :=
        (Set.ext_iff.1 (hcl c) (ψ (.inl x))).1 ⟨_, ⟨z, rfl⟩, congrArg (ψ ∘ Sum.inl) hz⟩
      exact h _ z' hz'
    · obtain ⟨a | a, rfl⟩ := τ.surjective a
      · exact h a s hs' (hinl ((hil a s).trans hz))
      · exact absurd (ψ.injective ((hir a s).trans hz)) (by simp)
    · exact h _ s hs' ((hil a s).symm.trans (congrArg (ψ ∘ Sum.inl) hz))
  have hfr : ∀ x, x ∈ M'.free ↔ ψ (.inr x) ∈ M''.free := fun x => by
    rw [mem_free_iff, mem_free_iff, hbr]
    refine and_congr Iff.rfl (and_congr ⟨fun h c z hz => ?_, fun h c z hz => ?_⟩
      ⟨fun h a s hs' hz => ?_, fun h a s hs' hz => ?_⟩)
    · obtain ⟨c | c, rfl⟩ := σ.surjective c
      · obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (Set.ext_iff.1 (hcl c) _).2 ⟨z, hz⟩
        exact absurd (ψ.injective hu) (by simp)
      · obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (Set.ext_iff.1 (hcr c) _).2 ⟨z, hz⟩
        exact h c u (hinr hu)
    · obtain ⟨z', hz'⟩ :=
        (Set.ext_iff.1 (hcr c) (ψ (.inr x))).1 ⟨_, ⟨z, rfl⟩, congrArg (ψ ∘ Sum.inr) hz⟩
      exact h _ z' hz'
    · obtain ⟨a | a, rfl⟩ := τ.surjective a
      · exact absurd (ψ.injective ((hil a s).trans hz)) (by simp)
      · exact h a s hs' (hinr ((hir a s).trans hz))
    · exact h _ s hs' ((hir a s).symm.trans (congrArg (ψ ∘ Sum.inr) hz))
  have hemb : IsEmbedding (ψ ∘ Sum.map (Subtype.val : M.free → M.carrier)
      (Subtype.val : M'.free → M'.carrier)) :=
    ψ.isEmbedding.comp (show IsEmbedding (Sum.elim (Sum.inl ∘ Subtype.val) (Sum.inr ∘ Subtype.val) :
        M.free ⊕ M'.free → M.carrier ⊕ M'.carrier) from
      (IsEmbedding.inl.comp IsEmbedding.subtypeVal).sumElim
        (IsEmbedding.inr.comp IsEmbedding.subtypeVal)
        (isCompl_range_inl_range_inr.disjoint.mono
          (closure_minimal (range_comp_subset_range _ _) isClosed_range_inl)
          (range_comp_subset_range _ _))
        (isCompl_range_inl_range_inr.disjoint.mono (range_comp_subset_range _ _)
          (closure_minimal (range_comp_subset_range _ _) isClosed_range_inr)))
  have hrange : range (ψ ∘ Sum.map (Subtype.val : M.free → M.carrier)
      (Subtype.val : M'.free → M'.carrier)) = M''.free := by
    ext y
    obtain ⟨x, rfl⟩ := ψ.surjective y
    rcases x with x | x <;> simp [← hfl, ← hfr]
  let φ : M.free ⊕ M'.free ≃ₜ M''.free := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let E : ConnectedComponents M.carrier ⊕ ConnectedComponents M'.carrier ≃
      ConnectedComponents M''.carrier :=
    (ConnectedComponents.equivSum _ _).symm.trans ψ.connectedComponentsEquiv
  have hEl : ∀ x, E (.inl (ConnectedComponents.mk x)) = ConnectedComponents.mk (ψ (.inl x)) :=
    fun x => by
      rw [← ConnectedComponents.equivSum_mk_inl]
      exact (congrArg ψ.connectedComponentsEquiv
        ((ConnectedComponents.equivSum M.carrier M'.carrier).symm_apply_apply
          (ConnectedComponents.mk (Sum.inl x)))).trans (ψ.connectedComponentsEquiv_mk _)
  have hEr : ∀ x, E (.inr (ConnectedComponents.mk x)) = ConnectedComponents.mk (ψ (.inr x)) :=
    fun x => by
      rw [← ConnectedComponents.equivSum_mk_inr]
      exact (congrArg ψ.connectedComponentsEquiv
        ((ConnectedComponents.equivSum M.carrier M'.carrier).symm_apply_apply
          (ConnectedComponents.mk (Sum.inr x)))).trans (ψ.connectedComponentsEquiv_mk _)
  let T := (A.sum A').map φ τ
  refine ⟨(e.sumCongr e').trans E, T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a''
    obtain ⟨a, rfl⟩ := τ.surjective a''
    show ((φ ((A.sum A').start (τ.symm (τ a)))) : M''.carrier) = _
    rw [τ.symm_apply_apply]
    rcases a with a | a
    · exact (congrArg (ψ ∘ Sum.inl) (hs a)).trans (hil a 0)
    · exact (congrArg (ψ ∘ Sum.inr) (hs' a)).trans (hir a 0)
  · intro a''
    obtain ⟨a, rfl⟩ := τ.surjective a''
    show ((φ ((A.sum A').finish (τ.symm (τ a)))) : M''.carrier) = _
    rw [τ.symm_apply_apply]
    rcases a with a | a
    · exact (congrArg (ψ ∘ Sum.inl) (hf a)).trans (hil a 1)
    · exact (congrArg (ψ ∘ Sum.inr) (hf' a)).trans (hir a 1)
  · rw [BoundaryArcs.map_succ, BoundaryArcs.sum_succ, hsucc, hsucc']
    rfl
  · intro c'' z'
    obtain ⟨c, rfl⟩ := σ.surjective c''
    show _ = E (Sum.map e e' (Sum.map d.circ d'.circ (σ.symm (σ c))))
    rw [σ.symm_apply_apply]
    rcases c with c | c
    · obtain ⟨_, ⟨z, rfl⟩, hzx⟩ := (Set.ext_iff.1 (hcl c) _).2 ⟨z', rfl⟩
      show _ = E (.inl (e (d.circ c)))
      rw [← hc c z, hEl, ← hzx]
      rfl
    · obtain ⟨_, ⟨z, rfl⟩, hzx⟩ := (Set.ext_iff.1 (hcr c) _).2 ⟨z', rfl⟩
      show _ = E (.inr (e' (d'.circ c)))
      rw [← hc' c z, hEr, ← hzx]
      rfl
  · intro a'' s
    obtain ⟨a, rfl⟩ := τ.surjective a''
    show _ = E (Sum.map e e' (Sum.map d.intv d'.intv (τ.symm (τ a))))
    rw [τ.symm_apply_apply]
    rcases a with a | a
    · show _ = E (.inl (e (d.intv a)))
      rw [← hi a s, hEl, hil]
    · show _ = E (.inr (e' (d'.intv a)))
      rw [← hi' a s, hEr, hir]
  let W : A.Window ⊕ A'.Window ≃ T.Window := (A.sumWindowEquiv A').symm.trans
    ((A.sum A').windowCongr T φ τ fun a => by simp [T, BoundaryArcs.map])
  have hW : ∀ u, M''.freeComponent (W u).1 =
      E (Sum.map (fun w : A.Window => M.freeComponent w.1)
        (fun w : A'.Window => M'.freeComponent w.1) u) := by
    rintro (⟨w, hw⟩ | ⟨w, hw⟩) <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe w
    · refine Eq.trans ?_ (hEl x.1).symm
      refine congrArg M''.freeComponent (Eq.trans ?_ (φ.connectedComponentsEquiv_mk (.inl x)))
      show φ.connectedComponentsEquiv ((A.sumWindowEquiv A').symm (.inl ⟨_, hw⟩)).1 = _
      congr 1
    · refine Eq.trans ?_ (hEr x.1).symm
      refine congrArg M''.freeComponent (Eq.trans ?_ (φ.connectedComponentsEquiv_mk (.inr x)))
      show φ.connectedComponentsEquiv ((A.sumWindowEquiv A').symm (.inr ⟨_, hw⟩)).1 = _
      congr 1
  have hcard : ∀ q, Nat.card {v : T.Window // M''.freeComponent v.1 = E q} =
      Nat.card {u : A.Window ⊕ A'.Window //
        Sum.map (fun w : A.Window => M.freeComponent w.1)
          (fun w : A'.Window => M'.freeComponent w.1) u = q} := fun q =>
    (Nat.card_congr (W.subtypeEquiv fun u => by rw [hW, E.apply_eq_iff_eq])).symm
  rintro (p | p)
  · refine ⟨(hp p).1.trans ((Nat.card_congr ?_).trans (hcard (.inl (e p))).symm), ?_⟩
    · have : IsEmpty {w : A'.Window //
          (Sum.inr (M'.freeComponent w.1) : ConnectedComponents M.carrier ⊕ _) = Sum.inl (e p)} :=
        ⟨fun w => Sum.inr_ne_inl w.2⟩
      exact (Equiv.sumEmpty _ {w : A'.Window //
          (Sum.inr (M'.freeComponent w.1) : ConnectedComponents M.carrier ⊕ _) =
            Sum.inl (e p)}).symm
        |>.trans (((Equiv.subtypeEquivRight fun _ => Sum.inl.inj_iff.symm).sumCongr
          (Equiv.refl _)).trans (Equiv.subtypeSum (p := fun u : A.Window ⊕ A'.Window =>
            Sum.map (fun w : A.Window => M.freeComponent w.1)
              (fun w : A'.Window => M'.freeComponent w.1) u = Sum.inl (e p))).symm)
    · refine Eq.trans (Eq.trans ?_ (hp p).2) ((SurfaceDatum.eulerChar_relabel
        (d := d.disjointUnion d') σ.symm τ.symm (Sum.inl p)).trans
        (d.eulerChar_disjointUnion_inl d' p)).symm
      refine (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
        (((ψ.isEmbedding.comp IsEmbedding.inl).homeomorphImage (M.component (e p))).trans
          (Homeomorph.setCongr (t := M''.component (E (.inl (e p)))) ?_))).symm
      ext y
      obtain ⟨x | x, rfl⟩ := ψ.surjective y <;>
        simp [component, ← hEl, ← hEr]
  · refine ⟨(hp' p).1.trans ((Nat.card_congr ?_).trans (hcard (.inr (e' p))).symm), ?_⟩
    · have : IsEmpty {w : A.Window //
          (Sum.inl (M.freeComponent w.1) : _ ⊕ ConnectedComponents M'.carrier) = Sum.inr (e' p)} :=
        ⟨fun w => Sum.inl_ne_inr w.2⟩
      exact (Equiv.emptySum {w : A.Window //
          (Sum.inl (M.freeComponent w.1) : _ ⊕ ConnectedComponents M'.carrier) =
            Sum.inr (e' p)} _).symm
        |>.trans (((Equiv.refl _).sumCongr
          (Equiv.subtypeEquivRight fun _ => Sum.inr.inj_iff.symm)).trans
            (Equiv.subtypeSum (p := fun u : A.Window ⊕ A'.Window =>
              Sum.map (fun w : A.Window => M.freeComponent w.1)
                (fun w : A'.Window => M'.freeComponent w.1) u = Sum.inr (e' p))).symm)
    · refine Eq.trans (Eq.trans ?_ (hp' p).2) ((SurfaceDatum.eulerChar_relabel
        (d := d.disjointUnion d') σ.symm τ.symm (Sum.inr p)).trans
        (d.eulerChar_disjointUnion_inr d' p)).symm
      refine (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
        (((ψ.isEmbedding.comp IsEmbedding.inr).homeomorphImage (M'.component (e' p))).trans
          (Homeomorph.setCongr (t := M''.component (E (.inr (e' p)))) ?_))).symm
      ext y
      obtain ⟨x | x, rfl⟩ := ψ.surjective y <;>
        simp [component, ← hEl, ← hEr]

end OpenClosedTFT.MarkedSurface
