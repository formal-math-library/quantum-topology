/-
A trisection diagram recognised in a glued manifold.
-/
import Canon.Lemmas.Trisection.Proofs.Existence.Glued

/-!
# A trisection diagram recognised in a glued manifold

## Main result

* `Trisection.isDiagramOf_of_isGluing`: a manifold glued from the pieces of a diagram has this
  diagram.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

namespace CornerSystem

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  {oS : Manifold.Orientation (𝓡 2) S}

/-- The surface in the boundary of the piece `c`. -/
def core (G : CornerSystem oS) (c : Fin 3) : Set E4 := range fun x => G.E c (x, 0)

/-- The first half of the boundary of the piece `c`. -/
def face (G : CornerSystem oS) (c : Fin 3) : Set E4 := frontier (G.P c) ∩ (G.K c ∪ G.core c)

variable {G : CornerSystem oS} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    {F : Fin 3 → E4 → X.carrier} {Φ : S × E2 → X.carrier}

/-- The surface is in the boundary of the piece. -/
theorem core_subset_frontier (c : Fin 3) : G.core c ⊆ frontier (G.P c) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨subset_closure ((G.E_mem ..).2 le_rfl), fun h => (E_mem_interior.1 h).false⟩

/-- The surface is in the piece. -/
theorem core_subset (c : Fin 3) : G.core c ⊆ G.P c :=
  (core_subset_frontier c).trans (G.isCompact c).isClosed.frontier_subset

/-- The first half of the boundary is in the piece. -/
theorem face_subset (c : Fin 3) : G.face c ⊆ G.P c :=
  inter_subset_left.trans (G.isCompact c).isClosed.frontier_subset

/-- The first half of the boundary is compact. -/
theorem isCompact_face (c : Fin 3) : IsCompact (G.face c) := by
  have h1 : G.face c = frontier (G.P c) ∩ (G.K' c)ᶜ := by
    ext q
    refine and_congr_right fun hq => ⟨?_, fun h1 => ?_⟩
    · rintro (h1 | ⟨x, rfl⟩)
      · exact disjoint_left.1 (G.disjoint c) h1
      · exact notMem_K'
    · obtain (h2 | h2) | h2 := G.frontier_subset c hq
      · exact .inl h2
      · exact absurd h2 h1
      · exact .inr h2
  exact (G.isCompact c).of_isClosed_subset
    (h1 ▸ isClosed_frontier.inter (G.isOpen_K' c).isClosed_compl) (face_subset c)

namespace IsGluing

variable (h : G.IsGluing X F Φ)
include h

/-- The surfaces of the three pieces are glued. -/
theorem map_core (c : Fin 3) (x : S) : F c (G.E c (x, 0)) = Φ (x, 0) := by
  rw [h.map_E c x 0 (.inr rfl), fan_zero]

/-- No two points of a piece are glued. -/
theorem injOn (c : Fin 3) : InjOn (F c) (G.P c) := by
  intro q hq q' hq' e
  obtain e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨x, e, e'⟩ := (h.eq_iff c c q hq q' hq').1 e
  · exact (Prod.ext_iff.1 e).2
  · exact absurd (Prod.ext_iff.1 e).1 (by simp)
  · exact absurd (Prod.ext_iff.1 e).1 (by simp)
  · exact Eq.trans (b := G.E c (x, 0)) e e'.symm

/-- Where a piece meets the next one. -/
theorem mem_succ_iff {c : Fin 3} {q : E4} (hq : q ∈ G.P c) :
    F c q ∈ F (c + 1) '' G.P (c + 1) ↔ q ∈ frontier (G.P c) ∩ (G.K' c ∪ G.core c) := by
  constructor
  · rintro ⟨q', hq', e⟩
    obtain e | ⟨h1, e⟩ | ⟨-, e⟩ | ⟨x, e, e'⟩ := (h.eq_iff c (c + 1) q hq q' hq').1 e.symm
    · exact absurd (Prod.ext_iff.1 e).1 (by simp)
    · have h2 : q' = G.f c q := (Prod.ext_iff.1 e).2
      exact ⟨⟨subset_closure hq, (G.mem_iff c q h1).1 (h2 ▸ hq')⟩, .inl h1⟩
    · have h1 : c = c + 1 + 1 := (Prod.ext_iff.1 e).1
      exact absurd h1 ((by decide : ∀ c : Fin 3, c ≠ c + 1 + 1) c)
    · have h1 : q ∈ G.core c := ⟨x, e.symm⟩
      exact ⟨core_subset_frontier c h1, .inr h1⟩
  · rintro ⟨h1, h2 | ⟨x, rfl⟩⟩
    · have h3 := (G.mem_iff c q h2).2 h1.2
      exact ⟨_, h3, ((h.eq_iff _ _ _ hq _ h3).2 (.inr (.inl ⟨h2, rfl⟩))).symm⟩
    · exact ⟨_, core_subset _ ⟨x, rfl⟩, (h.map_core _ x).trans (h.map_core c x).symm⟩

/-- Where a piece meets the one before. -/
theorem mem_pred_iff {c : Fin 3} {q : E4} (hq : q ∈ G.P (c + 1)) :
    F (c + 1) q ∈ F c '' G.P c ↔ q ∈ G.face (c + 1) := by
  constructor
  · rintro ⟨q', hq', e⟩
    obtain e | ⟨h1, e⟩ | ⟨-, e⟩ | ⟨x, e, e'⟩ := (h.eq_iff c (c + 1) q' hq' q hq).1 e
    · exact absurd (Prod.ext_iff.1 e).1 (by simp)
    · have h2 : q = G.f c q' := (Prod.ext_iff.1 e).2
      exact ⟨⟨subset_closure hq, fun h3 => (G.mem_interior_iff c q' h1).1 (h2 ▸ h3) hq'⟩,
        .inl (h2 ▸ f_mem c h1)⟩
    · have h1 : c = c + 1 + 1 := (Prod.ext_iff.1 e).1
      exact absurd h1 ((by decide : ∀ c : Fin 3, c ≠ c + 1 + 1) c)
    · have h1 : q ∈ G.core (c + 1) := ⟨x, e'.symm⟩
      exact ⟨core_subset_frontier _ h1, .inr h1⟩
  · rintro ⟨h1, h2 | ⟨x, rfl⟩⟩
    · rw [← G.image_eq] at h2
      obtain ⟨z, hz, rfl⟩ := h2
      have h3 : z ∈ G.P c := by
        by_contra h3
        exact h1.2 ((G.mem_interior_iff c z hz).2 h3)
      exact ⟨z, h3, (h.eq_iff _ _ _ h3 _ hq).2 (.inr (.inl ⟨hz, rfl⟩))⟩
    · exact ⟨_, core_subset _ ⟨x, rfl⟩, (h.map_core c x).trans (h.map_core _ x).symm⟩

/-- The thickened surface meets a piece in its sector. -/
theorem preimage_eq (c : Fin 3) : Φ ⁻¹' (F c '' G.P c) = univ ×ˢ sector c := by
  ext ⟨x, w⟩
  rw [mem_prod, and_iff_right (mem_univ _), mem_preimage]
  constructor
  · rintro ⟨q, hq, e⟩
    obtain hU | ⟨y, rfl⟩ := mem_U_or hq
    · obtain ⟨c', v', hv', rfl⟩ := exists_fan_eq w
      rw [← h.map_E c' x v' (mem_slit_or_eq_zero hv'),
        h.eq_iff _ _ _ hq _ ((G.E_mem ..).2 hv'), ← name_eq,
        ← tube_fan (mem_slit_or_eq_zero hv'), name_eq_tube hU] at e
      obtain ⟨v, -, rfl, e⟩ := e
      rw [← e]
      exact (fan_mem_sector_iff c).2 ((G.E_mem ..).1 hq)
    · rw [h.map_core] at e
      have e : (0 : E2) = w := (Prod.ext_iff.1 (h.injective e)).2
      rw [← e, ← fan_zero c]
      exact (fan_mem_sector_iff c).2 le_rfl
  · intro hw
    obtain ⟨v, hv, rfl⟩ := exists_fan_eq_of_mem_sector hw
    exact ⟨G.E c (x, v), (G.E_mem ..).2 hv, h.map_E c x v (mem_slit_or_eq_zero hv)⟩

/-- Where the first half of the boundary of a piece meets the next piece. -/
theorem mem_succ_iff_of_mem_face {c : Fin 3} {q : E4} (hq : q ∈ G.face c) :
    F c q ∈ F (c + 1) '' G.P (c + 1) ↔ q ∈ G.core c := by
  rw [h.mem_succ_iff ((G.isCompact c).isClosed.frontier_subset hq.1)]
  refine ⟨fun h1 => ?_, fun h1 => ⟨hq.1, .inr h1⟩⟩
  obtain h2 | h2 := hq.2
  · exact h1.2.resolve_left (disjoint_left.1 (G.disjoint c) h2)
  · exact h2

/-- The three pieces meet in the surface. -/
theorem inter_eq : F 0 '' G.P 0 ∩ F 1 '' G.P 1 ∩ F 2 '' G.P 2 = Φ '' (univ ×ˢ {0}) := by
  ext y
  constructor
  · rintro ⟨⟨⟨q, hq, rfl⟩, h1⟩, h2⟩
    obtain ⟨x, rfl⟩ := (h.mem_succ_iff_of_mem_face ((h.mem_pred_iff (c := 2) hq).1 h2)).1 h1
    exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, (h.map_core 0 x).symm⟩
  · rintro ⟨⟨x, _⟩, ⟨-, rfl⟩, rfl⟩
    have h1 (c : Fin 3) : Φ (x, 0) ∈ F c '' G.P c := ⟨_, core_subset c ⟨x, rfl⟩, h.map_core c x⟩
    exact ⟨⟨h1 0, h1 1⟩, h1 2⟩

/-- The first half of the boundary of a piece as it lies in the glued manifold. -/
theorem exists_homeomorph (c : Fin 3) :
    ∃ H : G.face c ≃ₜ ↥(F (c + 2) '' G.P (c + 2) ∩ F c '' G.P c),
      ∀ q, (H q : X.carrier) = F c q := by
  have h1 : CompactSpace (G.face c) := isCompact_iff_compactSpace.1 (isCompact_face c)
  have h2 : IsEmbedding ((G.face c).domRestrict (F c)) :=
    (((h.continuousOn c).mono (face_subset c)).domRestrict.isClosedEmbedding
      ((h.injOn c).mono (face_subset c)).injective).isEmbedding
  have h3 : range ((G.face c).domRestrict (F c)) = F (c + 2) '' G.P (c + 2) ∩ F c '' G.P c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, (sub_add_cancel c 1).symm⟩
    rw [range_domRestrict, (by decide : ∀ d : Fin 3, d + 1 + 2 = d) d]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(h.mem_pred_iff (face_subset _ hq)).2 hq, q, face_subset _ hq, rfl⟩
    · rintro ⟨h3, q, hq, rfl⟩
      exact ⟨q, (h.mem_pred_iff hq).1 h3, rfl⟩
  exact ⟨h2.toHomeomorph.trans (.setCongr h3), fun _ => rfl⟩

end IsGluing

end CornerSystem

/-- **The diagram of a glued manifold.**  If the pieces of a corner system are the models of a
trisection diagram, the faces are handlebodies and the curves bound discs in them, the diagram is
one of the glued manifold. -/
theorem isDiagramOf_of_isGluing {T : Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    {G : CornerSystem T.surface.orientation} {F : Fin 3 → E4 → X.carrier}
    {Φ : T.surface.carrier × E2 → X.carrier} (h : G.IsGluing X F Φ)
    (hP : ∀ c, G.P c = model (T.k c))
    (hK : ∀ c, ∃ e : G.face c ≃ₜ Manifold3.handlebody T.genus, ∀ q : G.face c,
      (q : E4) ∈ G.core c ↔ (e q : ℂ × ℝ) ∈ frontier (Manifold3.handlebody T.genus))
    (hD : ∀ c i, ∃ D : Metric.closedBall (0 : ℂ) 1 → E4, IsEmbedding D ∧ range D ⊆ G.face c ∧
      (∀ z, D z ∈ G.core c ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = G.E c (T.curve c i u, 0)) : IsDiagramOf T X := by
  have hΦ : IsOpenEmbedding Φ :=
    h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective
  refine ⟨Φ, fun c => F c '' G.P c, hΦ, h.isLocalDiffeomorph, h.preserves, h.iUnion_eq,
    h.preimage_eq, h.inter_eq, fun c => ⟨⟨F c, G.E c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact hP c ▸ h.continuousOn c
  · exact hP c ▸ h.injOn c
  · exact hP c ▸ rfl
  · rintro ⟨q, hq, hq'⟩
    refine h.isLocalDiffeomorphAt c q ((CornerSystem.mem_U_or (hP c ▸ hq)).resolve_right ?_)
    rintro ⟨x, rfl⟩
    exact hq' ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  · exact fun a => G.isLocalDiffeomorph c a
  · exact (G.injective c).injOn
  · intro x w hw
    rw [← hP, (G.isCompact c).isClosed.frontier_eq, Set.mem_sdiff, CornerSystem.E_mem_interior,
      G.E_mem, and_iff_right hw.2, not_lt]
    exact ⟨fun h1 => h1.2.antisymm h1.1, fun h1 => ⟨hw.2, h1.le⟩⟩
  · intro x r θ hr _ hθ hθ'
    rw [h.map_E c x _ (mem_slit_or_eq_zero
      (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ hθ'))),
      fan_polar c hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  · obtain ⟨H, hH⟩ := h.exists_homeomorph c
    obtain ⟨e, he⟩ := hK c
    refine ⟨H.symm.trans e, fun x => ?_⟩
    obtain ⟨q, rfl⟩ := H.surjective x
    rw [hH, h.mem_succ_iff_of_mem_face q.2, he, Homeomorph.trans_apply, H.symm_apply_apply]
  · intro i
    obtain ⟨H, hH⟩ := h.exists_homeomorph c
    obtain ⟨D, h1, h2, h3, h4⟩ := hD c i
    have h5 (z) : D z ∈ G.face c := h2 (mem_range_self z)
    refine ⟨fun z => F c (D z), ?_, ?_, fun z => ?_, fun z u hz => ?_⟩
    · have h6 : IsEmbedding fun z => (H ⟨D z, h5 z⟩ : X.carrier) :=
        IsEmbedding.subtypeVal.comp (H.isEmbedding.comp (h1.codRestrict _ h5))
      simpa only [hH] using h6
    · rintro _ ⟨z, rfl⟩
      have h6 := (H ⟨D z, h5 z⟩).2
      rwa [hH] at h6
    · rw [h.mem_succ_iff_of_mem_face (h5 z), h3]
    · exact (congrArg (F c) (h4 z u hz)).trans (h.map_core c _)

end Trisection
