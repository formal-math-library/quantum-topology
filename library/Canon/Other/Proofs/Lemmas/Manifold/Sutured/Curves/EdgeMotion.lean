import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Motions of an edge extend to the manifold

A motion of a surface on which a function vanishes, supported in a compact set of regular points,
extends to a motion of the three-manifold which keeps the function and moves points in a small
compact set only: in a collar by a flow the motion is run, slowed down, on each level.

## Main results

* `Canon.Sutured.IsSurfaceIn.exists_linkMotion_extension`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]

/-- A family of maps of the level zero, run slowed down by `β` on the levels of a collar and
extended by the identity. -/
private def collarRun (h : N → ℝ) (Φ : ℝ → N → N) (Ω : Set N) (β : ℝ → ℝ) (σ : N → Z)
    (ι : Z → N) (F : ℝ → Z → Z) (s : ℝ) (x : N) : N :=
  open scoped Classical in
  if x ∈ Ω then Φ (h x) (ι (F (s * β (h x)) (σ x))) else x

/-- A motion of a surface of zeros of `h`, supported in a compact set of regular points inside an
open set in which it is all of the zeros, extends to a motion of the manifold that keeps `h` and
moves the points of a compact part of that open set only. -/
theorem IsSurfaceIn.exists_linkMotion_extension {ι : Z → N} (hι : IsSurfaceIn ι) {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hh0 : ∀ z, h (ι z) = 0)
    (T : LinkMotion (𝓡 2) Z) {K : Set Z} (hK : IsCompact K)
    (hT : ∀ s, ∀ z ∉ K, T.toFun s z = z)
    (hreg : ∀ z ∈ K, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ι z) ≠ 0)
    {W : Set N} (hW : IsOpen W) (hKW : ι '' K ⊆ W) (hWZ : W ∩ h ⁻¹' {0} ⊆ range ι) :
    ∃ (T' : LinkMotion (𝓡 3) N) (L : Set N), IsCompact L ∧ L ⊆ W ∧ L ∩ h ⁻¹' {0} ⊆ ι '' K ∧
      (∀ s x, h (T'.toFun s x) = h x) ∧ (∀ s, ∀ x ∉ L, T'.toFun s x = x) ∧
      ∀ s z, T'.toFun s (ι z) = ι (T.toFun s z) := by
  classical
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · exact ⟨LinkMotion.refl N (𝓡 3), ∅, isCompact_empty, empty_subset _, by simp, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ z => isEmptyElim z⟩
  have hC : IsCompact (ι '' K) := hK.image hι.contMDiff.continuous
  obtain ⟨Φ, X, δ, Ω, hc, hCΩ, hΩW, hδ⟩ := exists_isFlowCollar (H := h) hW hh.contMDiffOn hC hKW
    (forall_mem_image.2 hreg) (forall_mem_image.2 fun z _ => hh0 z)
  set σ : N → Z := invFun ι ∘ collarProjection h Φ
  have hπ : ∀ x ∈ Ω, collarProjection h Φ x ∈ Ω ∧ h (collarProjection h Φ x) = 0 := fun x hx => by
    have hm := hc.move x hx (-h x) (by rw [add_neg_cancel, abs_zero]; exact hδ)
    exact ⟨hm.1, hm.2.trans (add_neg_cancel _)⟩
  have hισ : ∀ x ∈ Ω, ι (σ x) = collarProjection h Φ x := fun x hx =>
    invFun_eq (hWZ ⟨hΩW (hπ x hx).1, (hπ x hx).2⟩)
  have hσ : ∀ x ∈ Ω, ContMDiffAt (𝓡 3) (𝓡 2) ∞ σ x := fun x hx =>
    hι.contMDiffAt_of_comp_o ((hc.contMDiffOn_projection.contMDiffAt
      (hc.isOpen.mem_nhds hx)).congr_of_eventuallyEq
      (eventually_of_mem (hc.isOpen.mem_nhds hx) hισ))
  let bump : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let β : ℝ → ℝ := bump
  have hβ0 : β 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  set L : Set N := (fun p : ℝ × N => Φ p.1 p.2) '' (Icc (-(δ / 2)) (δ / 2) ×ˢ (ι '' K))
  have hL : IsCompact L := (isCompact_Icc.prod hC).image hc.continuous_flow
  have hLΩ : ∀ t ∈ Icc (-(δ / 2)) (δ / 2), ∀ y ∈ ι '' K, Φ t y ∈ Ω ∧ h (Φ t y) = t := by
    rintro t ht _ ⟨z, hz, rfl⟩
    have hm := hc.move (ι z) (hCΩ (mem_image_of_mem ι hz)) t
      (by rw [hh0, zero_add, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨hm.1, by rw [hm.2, hh0, zero_add]⟩
  -- `F` runs on every level and moves nothing outside `L`
  have hrun : ∀ F : ℝ → Z → Z, (∀ z, F 0 z = z) → (∀ t, ∀ z ∉ K, F t z = z) →
      (∀ t, MapsTo (F t) K K) → ∀ s x,
      h (collarRun h Φ Ω β σ ι F s x) = h x ∧
        (x ∈ Ω → collarRun h Φ Ω β σ ι F s x ∈ Ω ∧
          σ (collarRun h Φ Ω β σ ι F s x) = F (s * β (h x)) (σ x)) ∧
        (x ∉ L → collarRun h Φ Ω β σ ι F s x = x) := by
    intro F hF0 hFK hFm s x
    by_cases hx : x ∈ Ω
    swap
    · rw [show collarRun h Φ Ω β σ ι F s x = x from if_neg hx]
      exact ⟨rfl, fun hx' => absurd hx' hx, fun _ => rfl⟩
    simp only [collarRun, if_pos hx]
    set z := F (s * β (h x)) (σ x) with hzdef
    have hz : ι z ∈ Ω := by
      by_cases hxK : σ x ∈ K
      · exact hCΩ (mem_image_of_mem ι (hFm _ hxK))
      · rw [hzdef, hFK _ _ hxK, hισ x hx]
        exact (hπ x hx).1
    have hm := hc.move (ι z) hz (h x) (by rw [hh0, zero_add]; exact hc.abs_lt x hx)
    have hh' : h (Φ (h x) (ι z)) = h x := by rw [hm.2, hh0, zero_add]
    refine ⟨hh', fun _ => ⟨hm.1, hι.isEmbedding.injective ?_⟩, fun hxL => ?_⟩
    · rw [hισ _ hm.1, collarProjection, hh', ← hc.add, neg_add_cancel, hc.zero]
    · suffices hfix : z = σ x by rw [hfix, hισ x hx, hc.flow_projection]
      by_cases hxK : σ x ∈ K
      · have hout : δ / 2 ≤ |h x| := le_of_not_gt fun hlt => hxL
          ⟨(h x, collarProjection h Φ x), ⟨abs_le.1 hlt.le, σ x, hxK, hισ x hx⟩,
            hc.flow_projection x⟩
        rw [hzdef, show β (h x) = 0 from
          bump.zero_of_le_dist (by simpa [Real.dist_eq] using hout), mul_zero, hF0]
      · exact hFK _ _ hxK
  have hsmooth : ∀ F : ℝ → Z → Z,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × Z => F p.1 p.2) →
      (∀ s x, x ∉ L → collarRun h Φ Ω β σ ι F s x = x) →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × N => collarRun h Φ Ω β σ ι F p.1 p.2 := by
    intro F hF hfix p
    by_cases hp : p.2 ∈ Ω
    swap
    · have hpL : p.2 ∉ L := fun hm => by
        obtain ⟨q, hq, he⟩ := hm
        exact hp (he ▸ (hLΩ q.1 hq.1 q.2 hq.2).1)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hL.isClosed.isOpen_compl.mem_nhds hpL)]
        with q hq
      exact hfix _ _ hq
    have hH : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => h q.2) p :=
      (hh _).comp p contMDiffAt_snd
    have hFσ : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 2) ∞
        (fun q : ℝ × N => F (q.1 * β (h q.2)) (σ q.2)) p :=
      (hF _).comp p ((contMDiffAt_fst.mul ((bump.contDiff.contMDiff _).comp p hH)).prodMk
        ((hσ _ hp).comp p contMDiffAt_snd))
    refine ((hc.contMDiff_flow _).comp p (hH.prodMk ((hι.contMDiff _).comp p hFσ))
      ).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hc.isOpen.mem_nhds hp)] with q hq
    exact if_pos hq
  have hmaps : ∀ t, MapsTo (T.toFun t) K K := fun t z hz => by_contra fun hn =>
    hn ((LeftInverse.injective (T.left_inv t) (hT t _ hn)).symm ▸ hz)
  have hinv : ∀ t, ∀ z ∉ K, T.invFun t z = z := fun t z hz => by
    conv_lhs => rw [← hT t z hz]
    exact T.left_inv t z
  have hmaps' : ∀ t, MapsTo (T.invFun t) K K := fun t z hz => by_contra fun hn =>
    hn (((T.right_inv t z).symm.trans (hT t _ hn)) ▸ hz)
  have hinv0 : ∀ z, T.invFun 0 z = z := fun z => T.symm.zero z
  have R := hrun T.toFun T.zero hT hmaps
  have R' := hrun T.invFun hinv0 hinv hmaps'
  have hcancel : ∀ F F' : ℝ → Z → Z, (∀ t z, F' t (F t z) = z) →
      (∀ s x, h (collarRun h Φ Ω β σ ι F s x) = h x ∧
        (x ∈ Ω → collarRun h Φ Ω β σ ι F s x ∈ Ω ∧
          σ (collarRun h Φ Ω β σ ι F s x) = F (s * β (h x)) (σ x)) ∧
        (x ∉ L → collarRun h Φ Ω β σ ι F s x = x)) →
      ∀ s x, collarRun h Φ Ω β σ ι F' s (collarRun h Φ Ω β σ ι F s x) = x := by
    intro F F' hFF hR s x
    by_cases hx : x ∈ Ω
    · obtain ⟨hy, hσy⟩ := (hR s x).2.1 hx
      rw [collarRun, if_pos hy, (hR s x).1, hσy, hFF, hισ x hx, hc.flow_projection]
    · simp only [collarRun, if_neg hx]
  have hzero : ∀ x, collarRun h Φ Ω β σ ι T.toFun 0 x = x := fun x => by
    by_cases hx : x ∈ Ω
    · rw [collarRun, if_pos hx, zero_mul, T.zero, hισ x hx, hc.flow_projection]
    · simp only [collarRun, if_neg hx]
  refine ⟨⟨collarRun h Φ Ω β σ ι T.toFun, collarRun h Φ Ω β σ ι T.invFun,
    hsmooth _ T.contMDiff_toFun fun s x => (R s x).2.2,
    hsmooth _ T.contMDiff_invFun fun s x => (R' s x).2.2,
    hcancel _ _ T.left_inv R, hcancel _ _ T.right_inv R', hzero,
    fun s x hx => absurd hx ((𝓡 3).isInteriorPoint_iff_not_isBoundaryPoint x |>.1
      BoundarylessManifold.isInteriorPoint)⟩, L, hL, ?_, ?_, fun s x => (R s x).1,
    fun s x => (R s x).2.2, fun s z => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hΩW (hLΩ q.1 hq.1 q.2 hq.2).1
  · rintro _ ⟨⟨q, hq, rfl⟩, h0⟩
    show Φ q.1 q.2 ∈ ι '' K
    rw [show q.1 = 0 from (hLΩ q.1 hq.1 q.2 hq.2).2.symm.trans h0, hc.zero]
    exact hq.2
  · show collarRun h Φ Ω β σ ι T.toFun s (ι z) = _
    by_cases hz : ι z ∈ Ω
    · have hσz : σ (ι z) = z := hι.isEmbedding.injective <| by
        rw [hισ _ hz, hc.projection_self (hh0 z)]
      rw [collarRun, if_pos hz, hh0, hc.zero, hσz, hβ0, mul_one]
    · have hzK : z ∉ K := fun hm => hz (hCΩ (mem_image_of_mem ι hm))
      rw [hT s z hzK]
      simp only [collarRun, if_neg hz]

end Canon.Sutured

end
