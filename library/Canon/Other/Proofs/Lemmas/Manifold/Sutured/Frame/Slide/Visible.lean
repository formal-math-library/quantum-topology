import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ExistsPosition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.IsScreen

/-!
# The screen of a slide is seen from the body

The strips beyond the copies of the top arcs reach the cores off the sheet, so each arc of the
screen borders the body all along.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.mem_closure_body_screen`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}

/-- Every point of the screen is seen from the body. -/
theorem IsSlid.mem_closure_body_screen (h : S.IsSlid F₂ G σ ψ φ) (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ S.screen F₂ φ) : x ∈ closure (F₂.body (S.screen F₂ φ)) := by
  set T := S.screen F₂ φ
  have hscreen : S.screenOn F₂ φ univ = T := by simp [screenOn, screen, T]
  have hT : T ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} :=
    iUnion_subset fun b => iUnion₂_subset fun m _ => connectedComponentIn_subset _ _
  obtain ⟨b, hb⟩ := mem_iUnion.1 hx
  obtain ⟨m, hm, hxK⟩ := mem_iUnion₂.1 hb
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  refine h.isTransversal.mem_closure_body hφ hT
    (fun y hy => hscreen ▸ h.eventually_mem_screenOn (hscreen.symm ▸ hy))
    (q := S.point b m (5 / 2, S.top b)) ?_ ?_
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxK
      (fun z hz => mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨m, hm, hz⟩⟩) (h.topArc_mem_screenArc hm hst ha)
  obtain ⟨W, hW, hWsub, -, habove, y, hy, j, -, hj⟩ := h.exists_preconnected_beyond hm
  have hWT : W ⊆ discSet P F₂.core F₂.disc \ T := fun z hz =>
    ⟨connectedComponentIn_subset _ _ (hWsub hz).1, fun hzT => (hWsub hz).2 (hT hzT).2⟩
  refine closure_mono (s := W) (fun z hz => show z ∈ F₂.body T from ⟨hWT hz, j, y,
    hW.subset_connectedComponentIn hz hWT hy, hj⟩) ?_
  have hc : ContinuousWithinAt (fun u => S.point b m (5 / 2, u)) (Ioc (S.top b) 1) (S.top b) :=
    (((S.continuousOn_point hm).comp (f := fun u : ℝ => ((5 / 2 : ℝ), u)) (by fun_prop)
      fun u (hu : u ∈ Icc (S.top b) 1) => S.mem_slidStrip ⟨(S.top_mem_Ioo b).1.le.trans hu.1, hu.2⟩)
      (S.top b) (left_mem_Icc.2 (by linarith [(S.top_mem_Ioo b).2]))).mono Ioc_subset_Icc_self
  refine closure_mono ?_ (hc.mem_closure_image ?_)
  swap
  · rw [closure_Ioc (by linarith [(S.top_mem_Ioo b).2])]
    exact left_mem_Icc.2 (by linarith [(S.top_mem_Ioo b).2])
  rintro _ ⟨u, hu, rfl⟩
  exact habove ⟨_, ⟨S.mem_slidStrip ⟨(S.top_mem_Ioo b).1.le.trans hu.1.le, hu.2⟩, by
    rw [(S.re_slidRay_of_two_le hm (by norm_num) u).2]; exact hu.1⟩, rfl⟩

end Canon.Sutured.Frame.Slides

end
