/-
The U-turn move: a returning piece of a curve system of a triangulated surface is removed.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Innermost
import Canon.Lemmas.Surface.NormalCurve.UTurn.Far
import Canon.Lemmas.Surface.NormalCurve.UTurn.Arc
import Canon.Lemmas.Surface.NormalCurve.UTurn.Smooth
import Canon.Lemmas.Surface.NormalCurve.UTurn.ArcHomotopy
import Canon.Lemmas.Surface.NormalCurve.UTurn.Surgery

/-!
# The U-turn move

Let the closed curves of a curve system of a triangulated surface without boundary cross the
edges transversally.  If one of them has a returning piece, a piece inside a face which comes
back to the side through which it entered, then an innermost returning piece can be pushed
across its edge: the arc of the curve around the piece is replaced by an arc of the face on the
other side of the edge.  The new curves are freely homotopic to the old ones and meet the edges
in fewer points.

## Main statements

* `Surface.IdealTriangulation.IsInnermostReturn.exists_arc_replacement`: the arc which replaces
  the arc of the curve around an innermost returning piece.
* `Surface.IdealTriangulation.exists_ssubset_of_not_hasNoReturn`: the U-turn move.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **The arc of the U-turn move.**  Around an innermost returning piece `j` of an edge-transverse
curve system there are a time `s₂` of the piece before and a time `s₃` of the piece after, and a
smooth regular simple path `ν` on `[s₂, s₃]` in the open face on the other side of the edge, which
agrees with the curve just before `s₂` and just after `s₃`, meets no curve of the system in
between, and is homotopic to the arc of the curve with fixed ends within the two faces. -/
theorem IsInnermostReturn.exists_arc_replacement [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) {i' : Fin n} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} {j : ℤ}
    (hI : lam.IsInnermostReturn γ i' m t f a b y j) :
    ∃ (s₂ s₃ : ℝ) (ν : ℝ → S), s₂ ∈ Ioo (t (j - 1)) (t j) ∧
      s₃ ∈ Ioo (t (j + 1)) (t (j + 2)) ∧ s₂ < s₃ ∧ s₃ < s₂ + 1 ∧
      (∀ s ∈ Icc s₂ s₃, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ν s) ∧
      (∀ᶠ s in 𝓝[≤] s₂, ν s = γ i' s) ∧ (∀ᶠ s in 𝓝[≥] s₃, ν s = γ i' s) ∧
      (∀ s ∈ Icc s₂ s₃, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν s ≠ 0) ∧ InjOn ν (Icc s₂ s₃) ∧
      (∀ s ∈ Ioo s₂ s₃, ν s ∉ ⋃ k, range (γ k)) ∧
      (∀ s ∈ Icc s₂ s₃, ∃ x : idealTriangle,
        (∀ k, 0 < (x : Fin 3 → ℝ) k) ∧ lam.faceMap (f (j - 1)) x = ν s) ∧
      ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃) ∧
        (∀ s ∈ Icc s₂ s₃, G (0, s) = γ i' s) ∧ (∀ s ∈ Icc s₂ s₃, G (1, s) = ν s) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₂) = γ i' s₂) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₃) = γ i' s₃) ∧
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃,
          G q ∈ range (lam.faceMap (f j)) ∪ range (lam.faceMap (f (j - 1))) := by
  classical
  have hc := hI.cut
  obtain ⟨hf, -, -, -, -⟩ := hc.far_eq hI.side_eq
  obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hD⟩ := hI.exists_isUTurnData hγ
  obtain ⟨s₁, s₂, s₃, s₄, N, h1, h12, h2t, ht3, h34, h4, hN, hNP, hNQ, hNinj, hNK⟩ :=
    hD.exists_arc
  have h23 : s₂ < s₃ := h2t.trans (hD.lt.trans ht3)
  -- the new arc on the surface
  let ν : ℝ → S := fun s =>
    if hs : N s ∈ idealTriangle then lam.faceMap (f (j - 1)) ⟨N s, hs⟩ else γ i' s
  have hν : ∀ s ∈ Ioo s₁ s₄, ∃ hs : N s ∈ idealTriangle,
      ν s = lam.faceMap (f (j - 1)) ⟨N s, hs⟩ :=
    fun s hs => ⟨(hN s hs).2.1, dif_pos (hN s hs).2.1⟩
  have hsub : Icc s₂ s₃ ⊆ Ioo s₁ s₄ := fun s hs => ⟨h12.trans_le hs.1, hs.2.trans_lt h34⟩
  have hnhds : ∀ s ∈ Icc s₂ s₃, ∀ᶠ s' in 𝓝 s, ∃ hs : N s' ∈ idealTriangle,
      ν s' = lam.faceMap (f (j - 1)) ⟨N s', hs⟩ := fun s hs => by
    filter_upwards [isOpen_Ioo.mem_nhds (hsub hs)] with s' hs' using hν s' hs'
  -- the new arc follows the old curve before `s₂` and after `s₃`
  have hP : ∀ s ∈ Ioc s₁ s₂, ν s = γ i' s := by
    intro s hs
    obtain ⟨hs', hνs⟩ := hν s ⟨hs.1, hs.2.trans_lt (h23.trans h34)⟩
    have hl := hc.lift (j - 1)
    rw [sub_add_cancel] at hl
    obtain ⟨hy, hys⟩ := hl s ⟨(hc₁.trans (h1.trans hs.1)).le, (hs.2.trans_lt h2t).le⟩
    rw [hνs, ← hys]
    exact congrArg _ (Subtype.ext (hNP s hs))
  have hQ : ∀ s ∈ Ico s₃ s₄, ν s = γ i' s := by
    intro s hs
    obtain ⟨hs', hνs⟩ := hν s ⟨(h12.trans h23).trans_le hs.1, hs.2⟩
    have hl := hc.lift (j + 1)
    rw [show j + 1 + 1 = j + 2 by ring, hf] at hl
    obtain ⟨hy, hys⟩ := hl s ⟨(ht3.trans_le hs.1).le, (hs.2.trans (h4.trans hc₂)).le⟩
    rw [hνs, ← hys]
    exact congrArg _ (Subtype.ext (hNQ s hs))
  refine ⟨s₂, s₃, ν, ⟨hc₁.trans (h1.trans h12), h2t⟩, ⟨ht3, h34.trans (h4.trans hc₂)⟩, h23,
    by linarith,
    (fun s hs => (h.contMDiffAt_of_eq_faceMap (f (j - 1)) (hN s (hsub hs)).1
      (hN s (hsub hs)).2.2.1 (hnhds s hs)).1),
    (by filter_upwards [Ioc_mem_nhdsLE h12] with s hs using hP s hs),
    (by filter_upwards [Ico_mem_nhdsGE h34] with s hs using hQ s hs),
    (fun s hs => (h.contMDiffAt_of_eq_faceMap (f (j - 1)) (hN s (hsub hs)).1
      (hN s (hsub hs)).2.2.1 (hnhds s hs)).2 (hN s (hsub hs)).2.2.2), ?_, ?_,
    (fun s hs => ?_), ?_⟩
  · -- the new arc is injective
    intro s hs s' hs' hss'
    obtain ⟨h1, e1⟩ := hν s (hsub hs)
    obtain ⟨h2, e2⟩ := hν s' (hsub hs')
    rw [e1, e2] at hss'
    have := (lam.eq_of_faceMap_eq_of_pos (x := ⟨N s, h1⟩) (hN s (hsub hs)).2.2.1 hss').2
    exact hNinj hs hs' (congrArg Subtype.val this)
  · -- the new arc misses the curves
    intro s hs hmem
    obtain ⟨h1, e1⟩ := hν s (hsub (Ioo_subset_Icc_self hs))
    exact hNK s hs ⟨h1, e1 ▸ hmem⟩
  · -- the new arc runs in the open face
    obtain ⟨hs', e⟩ := hν s (hsub hs)
    exact ⟨⟨N s, hs'⟩, (hN s (hsub hs)).2.2.1, e.symm⟩
  · -- the old arc and the new arc are homotopic with fixed ends
    exact hc.exists_arc_homotopy hI.side_eq ⟨hc₁.trans (h1.trans h12), h2t⟩
      ⟨ht3, h34.trans (h4.trans hc₂)⟩
      (fun s hs => (hN s (hsub hs)).1.continuousAt.continuousWithinAt)
      (hNP s₂ ⟨h12, le_rfl⟩) (hNQ s₃ ⟨le_rfl, h34⟩) (fun s hs => hν s (hsub hs))

/-- **The U-turn move.**  If a curve of an edge-transverse curve system has a returning piece,
there is an edge-transverse curve system with the same number of curves, each freely homotopic
to the old one, which meets the edges in a strictly smaller set of points. -/
theorem exists_ssubset_of_not_hasNoReturn [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i))
    {i : Fin n} (hr : ¬ lam.HasNoReturn (γ i)) :
    ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ j, lam.IsEdgeTransverse (γ' j)) ∧
      (∀ j, LoopHomotopic (γ j) (γ' j)) ∧
      (⋃ j, range (γ' j)) ∩ ⋃ e, lam.edgeSet e ⊂ (⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e := by
  obtain ⟨i', m, t, f, a, b, y, j, hI⟩ := exists_isInnermostReturn h hγ ht hr
  obtain ⟨s₂, s₃, ν, hs₂, hs₃, h23, hlt, hν, hνa, hνb, hd, hinj, hdisj, hopen, G, hG, hG0, hG1,
    hGa, hGb, -⟩ := hI.exists_arc_replacement h hγ
  refine exists_surgery hγ ht i' h23 hlt hν hνa hνb hd
    (fun s _ => BoundarylessManifold.isInteriorPoint) hinj hdisj (fun s hs e => ?_)
    ⟨t j, ⟨hs₂.2, (hI.cut.strictMono (lt_add_one j)).trans hs₃.1⟩,
      (hI.cut.mem_edgeSet_iff (t j)).2 ⟨j, rfl⟩⟩
    ⟨G, hG, hG0, hG1, hGa, hGb⟩
  obtain ⟨x, hx, hxs⟩ := hopen s hs
  rw [← hxs]
  exact lam.faceMap_notMem_edgeSet_of_pos hx e

end IdealTriangulation

end Surface
