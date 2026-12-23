import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic

/-!
# The index of a level under a motion of the sutures

Sutures moved by an isotopy that keeps the edge and fixes the filled sutures are crossed by the
moves of a curve as often as before, so the index of each level is unchanged.

## Main results

* `Canon.Sutured.Pattern.index_sutures_image`
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace Canon.Sutured.Pattern

variable {N : Type*} [TopologicalSpace N] {p q : Pattern N} {h h' : C(I × N, N)} {c : Set N}

/-- A move of a curve carried along by an isotopy is a move that crosses the moved sutures as
often. -/
private theorem exists_isMoved_image {γ : C(Circle, N)} (hγ : p.IsMoved c γ)
    (hedge : q.edge = p.edge) (hfilled : q.filled = p.filled) (h0 : ∀ x, h (0, x) = x)
    (hinj : ∀ t, Injective fun x => h (t, x)) (hE : ∀ t, ∀ x ∈ p.edge, h (t, x) ∈ p.edge)
    (hF : ∀ t, ∀ x ∈ p.filled, h (t, x) = x)
    (hS : q.sutures = (fun x => h (1, x)) '' p.sutures) :
    ∃ δ, q.IsMoved c δ ∧ δ ⁻¹' q.sutures = γ ⁻¹' p.sutures := by
  obtain ⟨H, hi, hr, h1, hH⟩ := hγ
  refine ⟨⟨fun θ => h (1, γ θ), by fun_prop⟩,
    ⟨⟨fun r => h (r.1, H r), by fun_prop⟩, ?_, ?_, fun θ => ?_, fun t θ => ?_⟩, ?_⟩
  · intro a b hab
    exact hi (by simpa [h0] using hab)
  · rw [← hr]
    exact congrArg range (funext fun θ => h0 _)
  · show h (1, H (1, θ)) = h (1, γ θ)
    rw [h1]
  · obtain ⟨he, hiff, hfix⟩ := hH t θ
    rw [hedge, hfilled]
    show h (t, H (t, θ)) ∈ p.edge ∧ (h (t, H (t, θ)) ∈ p.filled ↔ h (0, H (0, θ)) ∈ p.filled) ∧
      (h (0, H (0, θ)) ∈ p.filled → h (t, H (t, θ)) = h (0, H (0, θ)))
    rw [h0]
    refine ⟨hE t _ he, ⟨fun hf => hiff.1 ?_, fun hf => ?_⟩, fun hf => ?_⟩
    · rwa [← (hinj t (show h (t, h (t, H (t, θ))) = h (t, H (t, θ)) from hF t _ hf) :
        h (t, H (t, θ)) = H (t, θ))]
    · rwa [hfix hf, hF t _ hf]
    · rw [hfix hf, hF t _ hf]
  · rw [hS]
    exact Set.ext fun θ => (hinj 1).mem_set_image

/-- **The index under an isotopy of the sutures.** A level has the same index for sutures moved by
an isotopy that keeps the edge and fixes the filled sutures. -/
theorem index_sutures_image {L : Set N} (hedge : q.edge = p.edge) (hside : q.side = p.side)
    (hfilled : q.filled = p.filled) (hl : ∀ t x, h' (t, h (t, x)) = x)
    (hr : ∀ t x, h (t, h' (t, x)) = x) (h0 : ∀ x, h (0, x) = x)
    (hE : ∀ t x, h (t, x) ∈ p.edge ↔ x ∈ p.edge) (hF : ∀ t, ∀ x ∈ p.filled, h (t, x) = x)
    (hS : q.sutures = (fun x => h (1, x)) '' p.sutures) :
    q.index L = p.index L := by
  have hi : ∀ t, Injective fun x => h (t, x) := fun t =>
    LeftInverse.injective (g := fun x => h' (t, x)) (hl t)
  have hi' : ∀ t, Injective fun x => h' (t, x) := fun t =>
    LeftInverse.injective (g := fun x => h (t, x)) (hr t)
  have hmin : ∀ c, q.minCrossing c = p.minCrossing c := fun c => by
    refine congrArg sInf (Set.ext fun n => ⟨?_, ?_⟩)
    · rintro ⟨γ, hγ, hfin, hn⟩
      obtain ⟨δ, hδ, he⟩ := exists_isMoved_image (p := q) (q := p) (h := h') hγ hedge.symm
        hfilled.symm (fun x => by simpa [h0] using hl 0 x) hi'
        (fun t x hx => by
          rw [hedge] at hx ⊢
          exact (hE t _).1 (by rwa [hr]))
        (fun t x hx => by
          conv_lhs => rw [← hF t x (hfilled ▸ hx)]
          exact hl t x)
        (by rw [hS, image_image]; simp only [hl, image_id'])
      exact ⟨δ, hδ, he ▸ hfin, he ▸ hn⟩
    · rintro ⟨γ, hγ, hfin, hn⟩
      obtain ⟨δ, hδ, he⟩ := exists_isMoved_image hγ hedge hfilled h0 hi
        (fun t x hx => (hE t x).2 hx) hF hS
      exact ⟨δ, hδ, he ▸ hfin, he ▸ hn⟩
  have htriv : q.IsTrivial = p.IsTrivial := funext fun c => by
    simp only [IsTrivial, hedge, hfilled]
  simp only [index, kept, essential, curves, faces, hedge, hside, htriv, hmin]

end Canon.Sutured.Pattern

end
