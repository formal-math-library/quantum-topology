/-
The classification of connected surfaces with ends and without free circles.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.OrderedEnds
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# Connected surfaces with ends

Connected surfaces with ends, each part of whose boundary begins at an end, are classified by the
order of the ends along the boundary and by the Euler characteristic.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.exists_diffeomorph_opened`: diffeomorphisms rel the half
  discs restrict to the surfaces without them.
* `StatementNotions.OpenModuli.IsEnds.exists_diffeomorph_of_eulerCharacteristic`: the classification.
-/

open AlgebraicTopology Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] {ι : Type} {c : ℝ}

namespace CappedSurface

variable {M M' : CappedSurface ι} {j : S → M.carrier} {j' : S' → M'.carrier}

/-- A capped surface has the homotopy type of the surface without the half discs. -/
theorem nonempty_homotopyEquiv [Finite ι] (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hr : range j = M.opened) :
    Nonempty (ContinuousMap.HomotopyEquiv M.carrier S) := by
  obtain ⟨e⟩ := M.nonempty_homotopyEquiv_opened (W := univ) fun _ _ _ _ _ _ => mem_univ _
  have h := (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji).isEmbedding.toHomeomorph
  rw [hr, ← inter_univ M.opened] at h
  exact ⟨(Homeomorph.Set.univ _).symm.toHomotopyEquiv.trans
    (e.symm.trans h.symm.toHomotopyEquiv)⟩

variable [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S']

/-- A diffeomorphism of capped surfaces rel the half discs is one of the surfaces without them. -/
theorem exists_diffeomorph_opened {o : Manifold.Orientation (𝓡∂ 2) S}
    {o' : Manifold.Orientation (𝓡∂ 2) S'} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hjo : o.Preserves M.orientation j) (hr : range j = M.opened)
    (hj' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j') (hji' : Injective j')
    (hjo' : o'.Preserves M'.orientation j') (hr' : range j' = M'.opened)
    {Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M'.carrier} (hΦ : M.orientation.Preserves M'.orientation Φ)
    (hΦc : ∀ i z, ‖z.1‖ ≤ 1 → Φ (M.cap i z) = M'.cap i z) :
    ∃ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' φ ∧ ∀ x, j' (φ x) = Φ (j x) := by
  have hopen : ∀ y, Φ y ∈ M'.opened ↔ y ∈ M.opened := fun y => by
    refine not_congr ?_
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, Φ.injective ((hΦc i z hz).trans h)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hΦc i z hz).symm⟩
  choose φ hφ using fun x => hr'.ge ((hopen (j x)).2 (hr ▸ mem_range_self x))
  have hφj : j' ∘ φ = Φ ∘ j := funext hφ
  have hφc : Continuous φ :=
    (hj'.isLocalHomeomorph.isOpenEmbedding_of_injective hji').isInducing.continuous_iff.2
      (hφj ▸ Φ.continuous.comp hj.contMDiff.continuous)
  have hφl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ := fun x =>
    .of_comp_left hφc.continuousAt (hj' _)
      (hφj ▸ IsLocalDiffeomorphAt.comp _ _ (hj x) (Φ.isLocalDiffeomorph _))
  have hφb : Bijective φ := by
    refine ⟨fun x y hxy => hji (Φ.injective ((hφ x).symm.trans ((congrArg j' hxy).trans (hφ y)))),
      fun y => ?_⟩
    obtain ⟨x, hx⟩ := hr.ge ((hopen (Φ.symm (j' y))).1 (by
      rw [Φ.apply_symm_apply, ← hr']
      exact mem_range_self y))
    exact ⟨x, hji' ((hφ x).trans (by rw [hx, Φ.apply_symm_apply]))⟩
  refine ⟨hφl.diffeomorphOfBijective hφb, fun x => ?_, hφ⟩
  refine .of_comp_left (hjo' _) ?_ (hj'.mdifferentiable (by simp) _)
    (hφl.mdifferentiable (by simp) _)
  show o.PreservesAt M'.orientation (j' ∘ φ) x
  rw [hφj]
  exact (hΦ _).comp (hjo x) (Φ.isLocalDiffeomorph.mdifferentiable (by simp) _)
    (hj.mdifferentiable (by simp) _)

end CappedSurface

variable [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] [Finite ι] {R R' : ℝ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {e : ι → EuclideanHalfSpace 2 → S} {e' : ι → EuclideanHalfSpace 2 → S'}

namespace IsEnds

/-- If no boundary circle is free, every part of the boundary begins at an end. -/
theorem exists_mem_of_isEmpty_window (hc : 1 < c) {M : CappedSurface ι} {j : S → M.carrier}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j) (hr : range j = M.opened)
    (hje : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → j (e i z) = M.cap i z) [IsEmpty M.arcs.Window] {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ i, x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))) := by
  have hxf := M.mapsTo_free hj hr.le hx
  obtain ⟨i | w, hi⟩ := M.arcs.componentsEquiv.surjective (.mk ⟨j x, hxf⟩)
  · have h1 : ‖(edgePoint (-c)).1‖ = c := by
      rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
    have h2 : j (e i (edgePoint (-c))) = M.cap i (edgePoint (-c)) :=
      hje i _ (hc.trans_eq h1.symm) h1.le
    have h3 : j (e i (edgePoint (-c))) ∈ M.free := by
      rw [h2]
      exact M.edge_mem_free (norm_edgePoint (-c) ▸ (hc.trans_eq h1.symm).le)
    rw [BoundaryArcs.componentsEquiv_inl,
      CappedSurface.mk_arcs_finish (x := ⟨_, h3⟩) hc.le h2] at hi
    exact ⟨i, (mem_connectedComponentIn_iff (x := ⟨_, (hj.preimage_boundary (by simp)).le h3.1⟩)
      (y := ⟨x, hx⟩)).2 ((CappedSurface.mk_eq_mk_iff hj hji hr rfl rfl).1 hi)⟩
  · exact isEmptyElim w

/-- If every part of the boundary begins at an end, no boundary circle is free. -/
theorem isEmpty_window (hc : 1 < c) {M : CappedSurface ι} {j : S → M.carrier}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j) (hr : range j = M.opened)
    (hje : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → j (e i z) = M.cap i z)
    (hS : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ i,
      x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c)))) :
    IsEmpty M.arcs.Window := by
  refine ⟨fun w => ?_⟩
  obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe w.1
  obtain ⟨F, hF0, hFf, hFo, hF1⟩ := M.exists_slide_opened
  obtain ⟨x, hx⟩ := hr.ge (hF1 y)
  have hxf : j x ∈ M.free := hx ▸ hFf 1 _ y.2
  have hxb : x ∈ (𝓡∂ 2).boundary S := (hj.preimage_boundary (by simp)).le hxf.1
  have hxy : ConnectedComponents.mk y = ConnectedComponents.mk (⟨j x, hxf⟩ : M.free) := by
    refine mk_eq_mk_of_isPreconnected (A := range fun t : I => F (t, y))
      (isPreconnected_range (by fun_prop)) ?_ ⟨0, hF0 _⟩ ⟨1, hx.symm⟩
    rintro _ ⟨t, rfl⟩
    exact hFf t _ y.2
  obtain ⟨i, hi⟩ := hS x hxb
  have h1 : ‖(edgePoint (-c)).1‖ = c := by
    rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
  have h2 : j (e i (edgePoint (-c))) = M.cap i (edgePoint (-c)) :=
    hje i _ (hc.trans_eq h1.symm) h1.le
  have h3 : j (e i (edgePoint (-c))) ∈ M.free := by
    rw [h2]
    exact M.edge_mem_free (norm_edgePoint (-c) ▸ (hc.trans_eq h1.symm).le)
  have h4 := (mem_connectedComponentIn_iff (x := ⟨_, (hj.preimage_boundary (by simp)).le h3.1⟩)
    (y := ⟨x, hxb⟩)).1 hi
  refine w.2 ⟨i, ?_⟩
  rw [← hy, hxy]
  exact (CappedSurface.mk_arcs_finish (x := ⟨_, h3⟩) hc.le h2).trans
    ((CappedSurface.mk_eq_mk_iff hj hji hr rfl rfl).2 h4)

variable [T2Space S] [T2Space S']

/-- **Surfaces of genus zero without free boundary circles**: the Euler characteristic and the
number of cycles of ends along the boundary tell that every part of the boundary begins at an
end. -/
theorem exists_mem_of_le_eulerCharacteristic [PathConnectedSpace S] (h : IsEnds R o e) (hc : 1 < c)
    (hR : c < R) {τ : Equiv.Perm ι} (hτ : ∀ i k, τ i = k ↔ e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))))
    (hχ : 2 ≤ eulerCharacteristic S + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ))) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ i, x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))) := by
  obtain ⟨M, j, hj, hji, -, hr, hje⟩ := h.exists_cappedSurface hc hR
  obtain ⟨E⟩ := CappedSurface.nonempty_homotopyEquiv hj hji hr
  have : PathConnectedSpace M.carrier := E.pathConnectedSpace
  have h1 : ‖(edgePoint c).1‖ = c := by rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
  have h2 : ‖(edgePoint (-c)).1‖ = c := by
    rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
  obtain rfl : τ = M.arcs.succ := Equiv.ext fun i => (hτ i _).2
    ((CappedSurface.succ_eq_iff hj hji hr hc.le (hje i _ (hc.trans_eq h2.symm) h2.le)
      (hje _ _ (hc.trans_eq h1.symm) h1.le)).1 rfl)
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation M.orientation
  have h3 := M.card_sameCycle_add_card_window
  have h4 := hg.eulerCharacteristic_eq_of_compact.2
  rw [eulerCharacteristic_eq_of_homotopyEquiv E] at h4
  have := M.finite_connectedComponents_free
  have := M.arcs.finite_window
  have : IsEmpty M.arcs.Window := Finite.card_eq_zero_iff.1 (by omega)
  exact exists_mem_of_isEmpty_window hc hj hji hr hje hx

/-- **Connected surfaces with ends** are diffeomorphic rel their ends if every part of the boundary
begins at an end, the ends follow each other in the same order along the boundary and the Euler
characteristics agree. -/
theorem exists_diffeomorph_of_eulerCharacteristic [PathConnectedSpace S] [PathConnectedSpace S']
    (h : IsEnds R o e) (h' : IsEnds R' o' e') (hc : 1 < c) (hR : c < R) (hR' : c < R')
    (hS : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ i,
      x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))))
    (hS' : ∀ x ∈ (𝓡∂ 2).boundary S', ∃ i,
      x ∈ connectedComponentIn ((𝓡∂ 2).boundary S') (e' i (edgePoint (-c))))
    (hσ : ∀ i k, e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))) →
        e' k (edgePoint c) ∈ connectedComponentIn ((𝓡∂ 2).boundary S') (e' i (edgePoint (-c))))
    (hχ : eulerCharacteristic S = eulerCharacteristic S') :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧
      ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → Φ (e i z) = e' i z := by
  obtain ⟨M, j, hj, hji, hjo, hr, hje⟩ := h.exists_cappedSurface hc hR
  obtain ⟨M', j', hj', hji', hjo', hr', hje'⟩ := h'.exists_cappedSurface hc hR'
  have hs : M.arcs.succ = M'.arcs.succ := Equiv.ext fun i => by
    have h1 : ‖(edgePoint c).1‖ = c := by
      rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
    have h2 : ‖(edgePoint (-c)).1‖ = c := by
      rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
    refine ((CappedSurface.succ_eq_iff hj' hji' hr' hc.le (hje' i _ ?_ ?_) (hje' _ _ ?_ ?_)).2
      (hσ i _ ((CappedSurface.succ_eq_iff hj hji hr hc.le (hje i _ ?_ ?_) (hje _ _ ?_ ?_)).1
        rfl))).symm <;>
    simp only [h1, h2, hc, le_refl]
  obtain ⟨E⟩ := CappedSurface.nonempty_homotopyEquiv hj hji hr
  obtain ⟨E'⟩ := CappedSurface.nonempty_homotopyEquiv hj' hji' hr'
  have : PathConnectedSpace M.carrier := E.pathConnectedSpace
  have : PathConnectedSpace M'.carrier := E'.pathConnectedSpace
  have := isEmpty_window hc hj hji hr hje hS
  have := isEmpty_window hc hj' hji' hr' hje' hS'
  obtain ⟨Φ, hΦ, hΦc⟩ := M.exists_diffeomorph_of_norm_le M' hs
    (by rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty])
    ((eulerCharacteristic_eq_of_homotopyEquiv E).trans
      (hχ.trans (eulerCharacteristic_eq_of_homotopyEquiv E').symm)) c
  obtain ⟨φ, hφ, hφj⟩ := CappedSurface.exists_diffeomorph_opened hj hji hjo hr hj' hji' hjo' hr' hΦ
    fun i z hz => hΦc i z (hz.trans hc.le)
  exact ⟨φ, hφ, fun i z h1 h2 => hji' (by rw [hφj, hje i z h1 h2, hΦc i z h2, hje' i z h1 h2])⟩

end IsEnds

end StatementNotions.OpenModuli
