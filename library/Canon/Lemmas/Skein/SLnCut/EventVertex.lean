/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.SweepExists
import Canon.Lemmas.Skein.SLnCut.TurnCases
import Canon.Lemmas.Skein.SLnCut.TwistInvariant
import Canon.Lemmas.Skein.SLnCut.VertexBridge
import Canon.Lemmas.Skein.SLnCut.VertexWindow
import Canon.Lemmas.Skein.SLnCut.VertexZoom

/-!
# A vertex keeps the sum over lifts

At a standard vertex on a level of a sweep the levels just before and after it are joined, inside
a window at the vertex, to the two standard positions of a vertex at a wall: in front of it, and
behind it with the `n` edges crossing it.  These have one sum over lifts, so the event keeps the
sum.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_vertex_invariant`: vertices keep the sum.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein.SLnCut

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {pr : S₀ → S}

/-- **Vertices keep the sum.**  At an event of a sweep which is a vertex the sums before and after
agree. -/
theorem IsSweepWindow.exists_vertex_invariant (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hj : IsCutMap pr A) (ho : o₀.Preserves o pr) (hn : 2 ≤ n) {Rg : Type*} [CommRing Rg]
    (v : Rgˣ) (htwist : IsTwistInvariant (n := n) pr A ψ (StatedSLnSkein.mk o₀ Rg v)) :
    ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃W : FramedWeb (𝓡∂ 2) S n⦄, IsWebParam n c e → W.frames = webFrames c e →
      W.vertices = webVertices e → Sigma.fst '' W.frames ⊆ interior Kc →
      ∀ ⦃δ : ℝ⦄, IsSweepGeneric ψ U δ c e → ∀ ⦃q : Coords⦄, q ∈ sweepEvents ψ U δ c e →
      ∀ ⦃ε η₀ : ℝ⦄, 0 < η₀ → (∀ η : ℝ, |η| < η₀ → (-q 0 + η, ε) ∈ T) → |q 0| + η₀ ≤ δ →
      InjOn (levelHeight ε) (levelPoints ψ U W.frames (-q 0)) →
      (∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(-q 0 + η, ε)} c e) →
      ∀ ⦃x : Fin nE × Bool⦄, (endFrame e x).proj = ψ q →
      ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : StatedSLnSkein n o₀ Rg v⦄,
        HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (-q 0 - η, ε) W m →
        HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (-q 0 + η, ε) W m' → m = m' := by
  have hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' →
      StatedSLnSkein.mk o₀ Rg v V = StatedSLnSkein.mk o₀ Rg v V' := fun V V' hV =>
    StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hV)
  obtain ⟨r₀, hr₀, hfam⟩ := hw.exists_pos_forall_diffeomorph_family
  have hε1 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, |p.2| < 1 :=
    (continuous_snd.abs.tendsto (0 : ℝ × ℝ)).eventually (eventually_lt_nhds (by simp))
  refine ⟨_, inter_mem (inter_mem (Metric.ball_mem_nhds (0 : ℝ × ℝ) hr₀) hw.eventually_fst_mem_iff)
    hε1, ?_⟩
  intro nC nE c e W hp hf hv hK δ hg q hq ε η₀ hη₀ hT hδ hinj hgood x hx
  have hε : |ε| < 1 := (hT 0 (by simpa using hη₀)).2
  have hiff : ∀ η : ℝ, |η| < η₀ → ∀ p ∈ Kc, (wallPush ψ χ (-q 0 + η, ε) p).1 ∈ A ↔
      ∃ x ∈ U, ψ x = p ∧ x 0 + (-q 0 + η) = 0 := fun η h => (hT η h).1.2
  have hdiffeo : ∀ η : ℝ, |η| < η₀ →
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ (-q 0 + η, ε) ∧
          ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x := fun η h => by
    have hnorm : ‖((-q 0 + η, ε) : ℝ × ℝ)‖ < r₀ := by simpa using (hT η h).1.1
    obtain ⟨Φ, -, hΦ, hΦb⟩ := hfam _ hnorm
    exact ⟨Φ 1, funext fun x => by rw [hΦ, Real.smoothTransition.one, one_smul], hΦb 1⟩
  have hmem : ψ q ∈ Sigma.fst '' webFrames c e :=
    mem_fst_webFrames_iff.2 (.inr ⟨x.1, endTime x.2, endTime_mem_Icc x.2, hx⟩)
  rw [hf] at hK hinj
  obtain ⟨b, J, ρ, R, N, γ, φ, B, k, sl, t, hNo, hqN, hG, hstart⟩ :=
    hw.exists_isVertexGerms hp hg.vertex hq.1 hq.2.1 (hK hmem) hx hε
  set a : ℝ × ℝ := (-q 0, ε) with ha
  obtain ⟨d, hd, hdη, hclear⟩ :=
    hw.exists_clearLevels hp hK hg hq hmem hη₀ hiff hdiffeo hinj hgood hNo hqN
  have hiff' : ∀ v, |v| < d → ∀ p ∈ Kc,
      (wallPush ψ χ (a.1 + v, a.2) p).1 ∈ A ↔ ∃ x ∈ U, ψ x = p ∧ x 0 + (a.1 + v) = 0 :=
    fun v hv => hiff v (hv.trans_le hdη)
  have hd' : ∀ v, |v| < d →
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ (a.1 + v, a.2) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x :=
    fun v hv => hdiffeo v (hv.trans_le hdη)
  obtain ⟨st, hst⟩ := exists_states hp hf
  obtain ⟨r, P, Φ, hP, hlin⟩ := hstart.exists_linear hn hd
  -- a small shift to either side
  have hneg : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      VertexStep γ φ ρ R B (pushCoords a q) d (-μ, γ, φ) (-μ, P, Φ) :=
    (tendsto_neg_nhdsGT (a := (0 : ℝ))).eventually
      (by rw [neg_zero]; exact hlin.filter_mono (nhdsWithin_mono _ fun w (h : w < 0) => h.ne))
  obtain ⟨μ, ⟨Tp, Tm, hS, hcube, hμd, hm2, hp2⟩, hm1, hp1, hμη⟩ :=
    ((hP.exists_models hstart hd).and (hneg.and ((hlin.filter_mono (nhdsWithin_mono _
      fun w (h : 0 < w) => h.ne')).and (Ioo_mem_nhdsGT hη₀)))).exists
  refine ⟨μ, hμη, fun m m' hm hm' => ?_⟩
  have chain : ∀ {w : ℝ} {T : Fin n → ℝ → Coords} {m : StatedSLnSkein n o₀ Rg v},
      VertexStep γ φ ρ R B (pushCoords a q) d (w, γ, φ) (w, P, Φ) →
      VertexStep γ φ ρ R B (pushCoords a q) d (w, P, Φ) (0, T, Φ) →
      HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (a.1 + w, a.2) W m →
      ∃ W' : FramedWeb (𝓡∂ 2) S n, HasVertexDrawing ψ c e (ψ q) b J R a (0, T, Φ) st W' ∧
        HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) a W' m := by
    intro w T m h1 h2 hm
    have hW : HasVertexDrawing ψ c e (ψ q) b J R a (w, γ, φ) st W := by
      simp only [HasVertexDrawing, hG.spliceEnds_germs]
      exact ⟨hf, hv, hst⟩
    obtain ⟨W₁, hW₁, m₁, hm₁⟩ :=
      hG.exists_hasSweepSum hw hp hK hclear hiff' hd' hj hn hfun htwist h1.right st
    obtain rfl :=
      hG.hasSweepSum_eq_of_vertexStep hw hp hK hclear hiff' hd' hj hn hfun htwist h1 hW hW₁ hm hm₁
    obtain ⟨W₂, hW₂, m₂, hm₂⟩ :=
      hG.exists_hasSweepSum hw hp hK hclear hiff' hd' hj hn hfun htwist h2.right st
    obtain rfl :=
      hG.hasSweepSum_eq_of_vertexStep hw hp hK hclear hiff' hd' hj hn hfun htwist h2 hW₁ hW₂ hm₁ hm₂
    exact ⟨W₂, hW₂, by simpa using hm₂⟩
  obtain ⟨Wm, hWm, hmm⟩ := chain hm1 hm2 (by simpa [ha, sub_eq_add_neg] using hm)
  obtain ⟨Wp, hWp, hmp⟩ := chain hp1 hp2 (by simpa [ha] using hm')
  exact (hG.hasSweepSum_eq_of_isVertexModels hw hp hK (hclear 0 (by simpa using hd))
    (fun y hy => by simpa [ha] using hiff' 0 (by simpa using hd) y hy)
    (by simpa [ha] using hd' 0 (by simpa using hd)) hj ho (by omega) hS hμd hp2.right hm2.right
    hcube v hWp hWm hmp hmm).symm

end Skein.SLnCut
