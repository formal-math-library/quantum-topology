import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureForm
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FillingSignature
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalCochains

/-!
# Cocycles from cochains closed on a free region

A cochain of the dotted ball of a Kirby diagram that is closed on a free region is turning in each
handle beside the piece, so its coboundary extends to a cocycle of the manifold that vanishes
outside the piece.

## Main results

* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.exists_cocycle`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology

namespace Canon

open Link

/-- A closed cochain is a cocycle. -/
theorem IsClosedOn.mem_relativeTwoCocycles {X : Type} [TopologicalSpace X]
    {a : SingularSimplex X 2 → ℝ} (ha : IsClosedOn a univ) :
    a ∈ relativeTwoCocycles (∅ : Set X) := by
  refine ⟨fun τ => ?_, fun s hs => absurd (hs ⟨simplexVertex 0, rfl⟩) (notMem_empty _)⟩
  have h := ha τ.toChain (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
  rw [singularBoundary_toChain, map_sum] at h
  simpa [zsmul_eq_mul] using h

/-- A cochain that is a cocycle on the simplices read in an embedded piece is closed on it. -/
theorem isClosedOn_of_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {β : C(X, Y)}
    (hβ : IsEmbedding β) {T : Set X} {a : SingularSimplex Y 2 → ℝ} {b : SingularSimplex X 2 → ℝ}
    (hb : b ∈ relativeTwoCocycles (∅ : Set X))
    (h : ∀ s : SingularSimplex X 2, range s ⊆ T → a (β.comp s) = b s) :
    IsClosedOn a (β '' T) := fun c hc =>
  AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf ((evalChain a).comp (singularBoundary Y 2))
    (H := ⊥) (fun t ht => by
      obtain ⟨t', rfl⟩ := exists_comp_eq hβ (ht.trans (image_subset_range β T))
      have ht' : range t' ⊆ T := by
        rintro _ ⟨u, rfl⟩
        obtain ⟨x, hx, he⟩ := ht ⟨u, rfl⟩
        exact hβ.injective he ▸ hx
      rw [AddSubgroup.mem_bot, AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum,
        ← hb.1 t']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, evalChain_toChain, zsmul_eq_mul,
        show (SingularSimplex.face (β.comp t') i) = β.comp (SingularSimplex.face t' i) from rfl,
        h (SingularSimplex.face t' i) ((range_comp_subset_range _ t').trans ht')]
      simp) hc)

namespace SpatialFramedLink.IsHandlebodyEmbedding

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {o : ManifoldOrientation (𝓡 4) W}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : EuclideanSpace ℝ (Fin 4) → W} {σ : {i // i ∉ S} → ℂ × ℂ → W}

/-- In a handle a cochain closed on the free region extends to one which is closed outside the
piece below the radius `r`. -/
private theorem exists_extension (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R : ℝ}
    (hε : 0 < ε) (hr : 1 < r) (hR : 0 ≤ R)
    (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    {G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ}
    (hG : IsClosedOn G (F.toLink.freeRegion S τ Δ ε (collarRadius r) R)) (j : {i // i ∉ S}) :
    ∃ P : SingularSimplex (ℂ × ℂ) 1 → ℝ,
      (∀ s : SingularSimplex (ℂ × ℂ) 2, range s ⊆ {p | 1 < ‖p.1‖} →
        coboundaryOne P s = coboundaryOne (boxPullback h.ballMap G) ((h.handleMap j).comp s)) ∧
      ∀ s : SingularSimplex (ℂ × ℂ) 2, range s ⊆ {p | ‖p.1‖ < r ∧ R < ‖p.2‖} →
        coboundaryOne P s = 0 := by
  classical
  have hJ : IsOpenEmbedding h.ballMap := h.isOpenEmbedding_ball
  set u : SingularSimplex (ℂ × ℂ) 1 → ℝ := fun e =>
    boxPullback h.ballMap G ((h.handleMap j).comp e)
  have hcl : IsClosedOn u {p | (1 < ‖p.1‖ ∧ ‖p.1‖ < r) ∧ R < ‖p.2‖} :=
    isClosedOn_of_coboundaryOne_eq_zero fun s hs => by
      obtain ⟨t, ht⟩ := exists_comp_eq (β := h.ballMap) (σ := (h.handleMap j).comp s) hJ.isEmbedding
        (by rintro _ ⟨t, rfl⟩; exact (h.mem_range_ballMap_iff j _).2 (hs ⟨t, rfl⟩).1.1)
      rw [coboundaryOne_comp, ← ht, coboundaryOne_boxPullback_comp hJ.injective]
      refine hG.coboundaryOne_eq_zero ?_
      rintro _ ⟨v, rfl⟩
      by_contra hv
      have hk := (h.ball_mem_keptSet_iff hε hr ha (t v)).2 hv
      rw [show ψ (t v) = σ j (s v) from DFunLike.congr_fun ht v] at hk
      exact h.handle_notMem_keptSet hε hr j (hs ⟨v, rfl⟩).1.2 (hs ⟨v, rfl⟩).2 hk
  obtain ⟨A, B, k, hk⟩ := exists_eq_turns_annulus_of_isClosedOn hr hR hcl
  refine ⟨fun e => if range e ⊆ {p | 1 < ‖p.1‖} then
      u e - A * planeTurns ContinuousMap.fst e -
        (k (e (simplexVertex 1)) - k (e (simplexVertex 0)))
    else B * planeTurns ContinuousMap.snd e, fun s hs => ?_, fun s hs => ?_⟩
  · have hf : ∀ i, range (s.face i) ⊆ {p : ℂ × ℂ | 1 < ‖p.1‖} := fun i =>
      (range_comp_subset_range _ s).trans hs
    have h0 := coboundaryOne_vertex_sub k s
    have hz : planeCocycle ContinuousMap.fst s = 0 := planeCocycle_eq_zero fun t =>
      norm_pos_iff.1 (one_pos.trans (hs ⟨t, rfl⟩ : 1 < ‖(s t).1‖))
    rw [← coboundaryOne_comp]
    simp only [coboundaryOne, planeCocycle, if_pos (hf _)] at h0 hz ⊢
    linear_combination -A * hz - h0
  · have hz : planeCocycle ContinuousMap.snd s = 0 := planeCocycle_eq_zero fun t =>
      norm_pos_iff.1 (hR.trans_lt (hs ⟨t, rfl⟩).2)
    have he : ∀ i, (if range (s.face i) ⊆ {p | 1 < ‖p.1‖} then
        u (s.face i) - A * planeTurns ContinuousMap.fst (s.face i) -
          (k (s.face i (simplexVertex 1)) - k (s.face i (simplexVertex 0)))
        else B * planeTurns ContinuousMap.snd (s.face i)) =
          B * planeTurns ContinuousMap.snd (s.face i) := fun i => by
      split_ifs with hi
      · have := hk (s.face i) (by
          rintro _ ⟨v, rfl⟩
          have hm : (s.face i) v ∈ range s := range_comp_subset_range _ s ⟨v, rfl⟩
          exact ⟨⟨hi ⟨v, rfl⟩, (hs hm).1⟩, (hs hm).2⟩)
        linarith
      · rfl
    simp only [coboundaryOne, planeCocycle, he] at hz ⊢
    linear_combination B * hz

/-- The coboundary of a cochain of the ball closed on the free region extends to a cocycle of the
manifold that vanishes outside the piece. -/
theorem exists_cocycle [T2Space W] (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R : ℝ}
    (hε : 0 < ε) (hr : 1 < r) (hR : 0 ≤ R)
    (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    {G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ}
    (hG : IsClosedOn G (F.toLink.freeRegion S τ Δ ε (collarRadius r) R)) :
    ∃ y ∈ relativeTwoCocycles (∅ : Set W),
      (∀ s : SingularSimplex W 2, range s ⊆ (F.toLink.keptSet S Δ ψ σ ε r R)ᶜ → y s = 0) ∧
        ∀ s, y (h.ballMap.comp s) = coboundaryOne G s := by
  classical
  have hJ : IsOpenEmbedding h.ballMap := h.isOpenEmbedding_ball
  choose P hP hP0 using h.exists_extension hε hr hR ha hG
  set V : Set W := (F.toLink.keptSet S Δ ψ σ ε r R)ᶜ
  let H : {i // i ∉ S} → Set W := fun j => h.handleMap j '' {p | ‖p.1‖ < r}
  let a : SingularSimplex W 2 → ℝ := fun s =>
    if range s ⊆ range h.ballMap then coboundaryOne (boxPullback h.ballMap G) s
    else ∑ j, if range s ⊆ H j then boxPullback (h.handleMap j) (coboundaryOne (P j)) s else 0
  have hH : ∀ j (s : SingularSimplex (ℂ × ℂ) 2), range s ⊆ {p | ‖p.1‖ < r} →
      a ((h.handleMap j).comp s) = coboundaryOne (P j) s := fun j s hs => by
    simp only [a]
    split_ifs with hb
    · refine (hP j s ?_).symm
      rintro _ ⟨t, rfl⟩
      exact (h.mem_range_ballMap_iff j _).1 (hb ⟨t, rfl⟩)
    · rw [Finset.sum_eq_single j (fun i _ hij => if_neg fun hi => by
          obtain ⟨p, -, he⟩ := hi ⟨simplexVertex 0, rfl⟩
          exact hij (h.handle_injective i j _ _ he).1)
        (fun hj => absurd (Finset.mem_univ j) hj), if_pos (by
          rintro _ ⟨t, rfl⟩
          exact mem_image_of_mem _ (hs ⟨t, rfl⟩)),
        boxPullback_comp (h.isOpenEmbedding_handle j).injective]
  have hV : ∀ s : SingularSimplex W 2, range s ⊆ V → a s = 0 := fun s hs => by
    by_cases hb : range s ⊆ range h.ballMap
    · obtain ⟨t, rfl⟩ := exists_comp_eq (β := h.ballMap) hJ.isEmbedding hb
      simp only [a, if_pos hb, coboundaryOne_boxPullback_comp hJ.injective]
      refine hG.coboundaryOne_eq_zero ?_
      rintro _ ⟨v, rfl⟩
      by_contra hv
      exact hs ⟨v, rfl⟩ ((h.ball_mem_keptSet_iff hε hr ha (t v)).2 hv)
    · simp only [a, if_neg hb]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · obtain ⟨t, rfl⟩ := exists_comp_eq (β := h.handleMap j)
          (h.isOpenEmbedding_handle j).isEmbedding (hj.trans (image_subset_range _ _))
        rw [boxPullback_comp (h.isOpenEmbedding_handle j).injective]
        refine hP0 j t ?_
        rintro _ ⟨v, rfl⟩
        obtain ⟨p, hp, he⟩ := hj ⟨v, rfl⟩
        refine ⟨(h.isOpenEmbedding_handle j).injective he ▸ hp, not_le.1 fun hle => ?_⟩
        exact hs ⟨v, rfl⟩ (h.handle_mem_keptSet hr ha j hle)
      · rfl
  let U : Option (Option {i // i ∉ S}) → Set W := fun i =>
    i.elim V fun i => i.elim (range h.ballMap) H
  have hU : ∀ i, IsOpen (U i)
    | none => (h.isCompact_keptSet hε hr R).isClosed.isOpen_compl
    | some none => hJ.isOpen_range
    | some (some j) => (h.isOpenEmbedding_handle j).isOpenMap _
        (isOpen_lt (continuous_fst.norm) continuous_const)
  have hcover : ∀ x ∈ (univ : Set W), ∃ i, x ∈ U i := fun x _ => by
    by_cases hx : x ∈ F.toLink.keptSet S Δ ψ σ ε r R
    · rcases Link.keptSet_subset hε hr R hx with ⟨w, hw, rfl⟩ | hx'
      · exact ⟨some none, ⟨w, hw⟩, rfl⟩
      · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx'
        by_cases hp : ‖p.1‖ < r
        · exact ⟨some (some j), p, hp, rfl⟩
        · exact ⟨some none, (h.mem_range_ballMap_iff j p).2 (hr.trans_le (not_lt.1 hp))⟩
    · exact ⟨none, hx⟩
  have hclosed : ∀ i, IsClosedOn a (U i)
    | none => fun c hc =>
        evalChain_eq_zero_of_mem_chainsWithin hV (singularBoundary_mem_chainsWithin hc)
    | some none => by
        show IsClosedOn a (range h.ballMap)
        rw [← image_univ]
        exact isClosedOn_of_comp hJ.isEmbedding (coboundaryOne_mem_relativeTwoCocycles
          fun e he => absurd (he ⟨simplexVertex 0, rfl⟩) (notMem_empty _)) fun s _ =>
          (if_pos (range_comp_subset_range s h.ballMap)).trans
            (coboundaryOne_boxPullback_comp hJ.injective G s)
    | some (some j) => isClosedOn_of_comp (h.isOpenEmbedding_handle j).isEmbedding
        (coboundaryOne_mem_relativeTwoCocycles fun e he => absurd (he ⟨simplexVertex 0, rfl⟩)
          (notMem_empty _)) (hH j)
  obtain ⟨y, hy, heq⟩ := exists_isClosedOn_eq_on_small (O := univ) hU hcover hclosed
  refine ⟨y, hy.mem_relativeTwoCocycles, fun s hs => (heq none s hs).trans (hV s hs), fun s => ?_⟩
  exact (heq (some none) _ (range_comp_subset_range s h.ballMap)).trans
    ((if_pos (range_comp_subset_range s h.ballMap)).trans
      (coboundaryOne_boxPullback_comp hJ.injective G s))

end SpatialFramedLink.IsHandlebodyEmbedding

end Canon

end
