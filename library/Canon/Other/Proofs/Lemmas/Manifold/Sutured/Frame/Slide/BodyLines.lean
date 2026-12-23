import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Sides

/-!
# The body of a slide holds no line

The body is made of whole open pieces, since what is taken away from the discs lies on the sheet.
The lines below the copies of the top arcs are on the far sides of the screen, which the body
misses. So where the open pieces free of lines have no pockets, the body has none.

## Main results

* `Canon.Sutured.Frame.openPiece_subset_body`
* `Canon.Sutured.Frame.Slides.IsSlid.point_notMem_openPiece_of_body`
* `Canon.Sutured.Frame.Slides.IsSlid.not_isPocket_of_body`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

/-- The body beside arcs of the sheet holds the open pieces of its points. -/
theorem Frame.openPiece_subset_body {T : Set N} (hT : T ⊆ φ ⁻¹' {1}) {z : N}
    (hz : z ∈ F.body T) : F.openPiece φ z ⊆ F.body T := fun w hw => by
  obtain ⟨-, i, hi⟩ := hz
  have hsub : F.openPiece φ z ⊆ discSet P F.core F.disc \ T := fun v hv =>
    ⟨(F.openPiece_subset φ z hv).1, fun hvT =>
      Piece.ne_one_of_mem_openCut (F.openPiece_subset φ z hv).2 (hT hvT)⟩
  have hzmem : z ∈ F.openPiece φ z :=
    Frame.mem_openPiece (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
  refine ⟨hsub hw, i, ?_⟩
  rwa [← connectedComponentIn_eq
    ((F.isPreconnected_openPiece φ z).subset_connectedComponentIn hzmem hsub hw)]

namespace Frame.Slides.IsSlid

variable {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ}
variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The open pieces of the body of the screen miss the lines below the copies of the top arcs. -/
theorem point_notMem_openPiece_of_body (h : S.IsSlid F₂ G σ ψ φ') (hret : S.NoReturn) {z : N}
    (hz : z ∈ F₂.body (S.screen F₂ φ')) {b : S.Index} {m : ℝ} (hm : m ∈ S.slopes b) {x : ℝ}
    (hx : x ∈ Ico 0 (S.top b)) : S.point b m (5 / 2, x) ∉ F₂.openPiece φ' z := fun hxz => by
  have hT : S.screen F₂ φ' ⊆ φ' ⁻¹' {1} := iUnion_subset fun b => iUnion₂_subset fun m _ =>
    (connectedComponentIn_subset _ _).trans inter_subset_right
  refine (h.disjoint_body_farSide hret hm).le_bot ⟨Frame.openPiece_subset_body hT hz hxz,
    (h.point_notMem_screen hret hm (S.mem_slidStrip ⟨hx.1, ?_⟩) ?_).2⟩
  · linarith [hx.2, (S.top_mem_Ioo b).2]
  · rw [(S.re_slidRay_of_two_le hm (by norm_num) x).2]
    exact hx.2

/-- Where the open pieces free of lines have no pockets, the points of the body have none. -/
theorem not_isPocket_of_body (h : S.IsSlid F₂ G σ ψ φ') (hret : S.NoReturn)
    (hlit : ∀ z, (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ' z) →
      ∀ (s τ : ℝ) (R : Set N), ¬ F₂.IsPocket φ' z s τ R)
    {z : N} (hz : z ∈ F₂.body (S.screen F₂ φ')) (s τ : ℝ) (R : Set N) :
    ¬ F₂.IsPocket φ' z s τ R :=
  hlit z (fun _ _ hm _ hx _ => h.point_notMem_openPiece_of_body hret hz hm
    (Ioo_subset_Ico_self hx)) s τ R

end Frame.Slides.IsSlid

end Canon.Sutured

end
