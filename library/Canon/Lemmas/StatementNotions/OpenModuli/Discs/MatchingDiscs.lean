/-
Automorphisms of glued surfaces and the discs without open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.DiscUnions
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FreePieces
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Renumber

/-!
# Discs that move like an automorphism of the glued surface

An automorphism of a surface glued from strips and discs may renumber the seams and move the discs
without open boundaries. The discs with renumbered boundaries are isomorphic to the discs, by an
isomorphism that moves the discs without open boundaries in the same way.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.exists_isSmoothIso`.
-/

open ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u}

/-- An automorphism `χ` of a surface glued from strips and discs that renumbers the seams by `f`
comes with an isomorphism of the discs renumbered by `f` that moves the discs without open
boundaries like `χ`. -/
theorem AreStripsDiscs.exists_isSmoothIso {α β γ : OpenClosedBoundary L}
    {B : SurfaceFamily α γ 0} {D : SurfaceFamily γ β 0} {Z : SurfaceFamily α β 0} {i j}
    (hBD : AreStripsDiscs B D) (h : IsComposite B D Z i j) (hβ : β.numOpen = 0) (hD : D.IsThick)
    {s : Multiset L} (hs : D.IsDiscs D.next s) {f : BoundaryIso γ γ}
    (hf : D.next = (f.intervals.sumCongr (.refl _)).permCongr D.next) {S : SurfaceFamily γ γ 0}
    (hS : IsStrip f S) {D' : SurfaceFamily γ β 0} {i₂ j₂} (hD' : IsComposite S D D' i₂ j₂) {χ}
    (hχ : IsSmoothIso Z Z χ) (b : ExtendedSimplex 0)
    (hA : ∀ s, hχ.isEmbeddingFamily.arcs (h.right.isEmbeddingFamily.arcs
        (.mk (D.collarStrip b (.inl s)).arc)) =
      h.right.isEmbeddingFamily.arcs (.mk (D.collarStrip b (.inl (f.intervals s))).arc)) :
    ∃ ψ, IsSmoothIso D' D ψ ∧ ∀ y, D.endsAt y = ∅ →
      ∃ x, χ b (j b y) = j b x ∧ ψ b (j₂ b x) ∈ connectedComponent y := by
  have hj := hD'.right.isEmbeddingFamily.isOpenEmbedding b
  have hc : ∀ x y, j₂ b y ∈ connectedComponent (j₂ b x) ↔ y ∈ connectedComponent x := fun x y =>
    ⟨fun hy => mem_connectedComponent_of_image_subset continuous_id hj
      (fun w _ => hS.surjective_right hD' b w) hy rfl rfl,
      fun hy => hj.continuous.image_connectedComponent_subset x ⟨y, hy, rfl⟩⟩
  have hc0 : ∀ x, D.endsAt x = ∅ → D'.endsAt (j₂ b x) = ∅ := fun x hx =>
    eq_empty_of_forall_notMem fun e he => by
      rcases e with k | k
      · have h1 := (mem_endsAt_iff (e := .inl k) b (middlePoint 0)).1 he
        refine hx.le ((mem_endsAt_iff (e := .inl (f.intervals k)) b (middlePoint 0)).2 ?_)
        exact (hc _ _).1 (hS.incoming_eq hD' k b _ ▸ h1)
      · exact (hβ ▸ k).elim0
  have hπ : (f.intervals.symm.sumCongr (.refl _)).permCongr D.next = D.next :=
    (Equiv.symm_apply_eq (f.intervals.sumCongr (.refl (Fin β.numOpen))).permCongr).2 hf
  obtain ⟨n, y, -, hy, -⟩ := hs.exists_free
  choose u hu hju using fun x (hx : D.endsAt x = ∅) =>
    AreStripsDiscs.exists_endsAt_eq_empty h hBD h hβ hχ b hA hx
  have hu' : ∀ x hx x' hx', u x' hx' ∈ connectedComponent (u x hx) ↔ x' ∈ connectedComponent x :=
    fun x hx x' hx' => by
      rw [← h.mem_connectedComponent_iff b (hu x hx), ← hju, ← hju, hχ.mem_connectedComponent_iff,
        h.mem_connectedComponent_iff b hx]
  have hy0 : ∀ k, D.endsAt (y k).1 = ∅ := fun k => (hy _).2 ⟨k, mem_connectedComponent⟩
  obtain ⟨ψ, hψ, hψy⟩ := IsDiscs.exists_isSmoothIso (X := D') (Y := D) (π := D.next) (s := s)
    (x := fun k => j₂ b (u (y k) (hy0 k))) (y := fun k => (y k).1) (hS.isThick_left hD' hD) hD
    (hπ ▸ hS.isDiscs_left hD' hs) hs (fun k => hc0 _ (hu _ _)) hy0
    (fun k l => (hc _ _).trans (hu' _ _ _ _)) fun k x' y' hx' hy' => by
      obtain ⟨v, hv⟩ := hS.surjective_right hD' b x'.1
      have hv' := (hD'.right.isEmbeddingFamily.mem_boundary_iff b).1 (hv ▸ x'.2)
      have h1 := (h.right.isEmbeddingFamily.mem_boundary_iff b).2 (y k).2
      have h2 := (hχ.isEmbeddingFamily.mem_boundary_iff b).2 h1
      have h3 := (h.right.isEmbeddingFamily.mem_boundary_iff b).1 (hju _ (hy0 k) ▸ h2)
      rw [hD'.right.isSmoothEmbedding.2.2 b ⟨v, hv'⟩ x' hv,
        label_eq_of_endsAt_eq_empty (x := ⟨_, h3⟩) (hs.simplyConnectedSpace _) (hu _ _)
          ((hc _ _).1 (hv ▸ hx')),
        label_eq_of_endsAt_eq_empty (hs.simplyConnectedSpace _) (hy0 k) hy',
        ← h.right.isSmoothEmbedding.2.2 b ⟨_, h3⟩ ⟨_, h2⟩ (hju _ _).symm,
        hχ.isSmoothEmbedding.2.2 b ⟨_, h1⟩ ⟨_, h2⟩ rfl,
        h.right.isSmoothEmbedding.2.2 b (y k) ⟨_, h1⟩ rfl]
  refine ⟨ψ, hψ, fun x hx => ⟨u x hx, hju x hx, ?_⟩⟩
  obtain ⟨k, hk⟩ := (hy x).1 hx
  rw [← connectedComponent_eq hk, connectedComponent_eq (hψy b k), hψ.mem_connectedComponent_iff,
    hc, hu']
  exact hk

end StatementNotions.OpenModuli.SurfaceFamily
