/-
Collars given on a unit interval as collars on the half line.
-/
import Canon.Manifold.CollaredBordism
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# From a smooth open embedding of `Y × [0, 1)` to a collar on the half line

A collar in the sense of `Manifold.IsCollaredBordism` is a map on `Y × [0, 1)`; a collar of a
bordism is a map on `[0, ∞) × Y`.  Squeezing the half line into `[0, 1)` by a reparametrisation
that is the identity near `0` passes from the first to the second without changing anything near
the boundary.

## Main results

* `Manifold.IsCollarEmbedding.exists_isLocalDiffeomorph`: a smooth open embedding of `Y × [0, 1)`
  agrees near `Y × {0}` with an injective local diffeomorphism of `[0, ∞) × Y`.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Manifold

variable {m n : ℕ} [NeZero n]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]

/-- A smooth open embedding of `Y × [0, 1)` agrees, where the parameter is below `1 / 4`, with an
injective local diffeomorphism of `[0, ∞) × Y`. -/
theorem IsCollarEmbedding.exists_isLocalDiffeomorph {c : Y × ℝ → X}
    (h : IsCollarEmbedding m n c (Ico 0 1)) :
    ∃ k : EuclideanHalfSpace 1 × Y → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ n) ∞ k ∧ Injective k ∧
        ∀ q : EuclideanHalfSpace 1 × Y, q.1.1 0 < 1 / 4 → k q = c (q.2, halfLineCoord q.1) := by
  obtain ⟨hopen, hsmooth, hinv⟩ := h
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, fun q => isEmptyElim q.2,
      fun q => isEmptyElim q.2⟩
  obtain ⟨g, hg, hgc⟩ := hinv hY
  have hmaps : ∀ q : EuclideanHalfSpace 1 × Y, halfLineCoord q.1 < 1 →
      (q.2, halfLineCoord q.1) ∈ (univ : Set Y) ×ˢ Ico (0 : ℝ) 1 := fun q hq =>
    ⟨mem_univ _, halfLineCoord_nonneg _, hq⟩
  have hback : ∀ z ∈ c '' (univ ×ˢ Ico 0 1), g z ∈ (univ : Set Y) ×ˢ Ico (0 : ℝ) 1 ∧
      c (g z) = z := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hgc p hp]
    exact ⟨hp, rfl⟩
  let Φ : PartialDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ n) (EuclideanHalfSpace 1 × Y) X ∞ :=
    { toFun := fun q => c (q.2, halfLineCoord q.1)
      invFun := fun z => (halfLineMk (g z).2, (g z).1)
      source := {q | halfLineCoord q.1 < 1}
      target := c '' (univ ×ˢ Ico 0 1)
      map_source' := fun q hq => ⟨_, hmaps q hq, rfl⟩
      map_target' := fun z hz => by
        have := (hback z hz).1.2
        change halfLineCoord (halfLineMk (g z).2) < 1
        rw [halfLineCoord_mk_of_nonneg this.1]
        exact this.2
      left_inv' := fun q hq => by
        rw [hgc _ (hmaps q hq), halfLineMk_coord]
      right_inv' := fun z hz => by
        change c ((g z).1, halfLineCoord (halfLineMk (g z).2)) = z
        rw [halfLineCoord_mk_of_nonneg (hback z hz).1.2.1]
        exact (hback z hz).2
      open_source := isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
      open_target := hopen
      contMDiffOn_toFun := hsmooth.comp
        ((contMDiff_snd.prodMk (contMDiff_halfLineCoord.comp contMDiff_fst)).contMDiffOn) hmaps
      contMDiffOn_invFun := by
        refine ContMDiffOn.prodMk (contMDiffOn_iff_halfLineCoord_comp.2 ?_)
          (contMDiff_fst.comp_contMDiffOn hg)
        exact (contMDiff_snd.comp_contMDiffOn hg).congr fun z hz =>
          halfLineCoord_mk_of_nonneg (hback z hz).1.2.1 }
  have hlt : ∀ q : EuclideanHalfSpace 1 × Y,
      halfLineCoord (halfLineMap (SmoothReparam.shrink 1) q.1) < 1 := fun q =>
    halfLineCoord_halfLineMap_shrink_lt one_pos q.1
  refine ⟨shrunkCollar (fun q => c (q.2, halfLineCoord q.1)) 1, fun q => ?_, ?_, fun q hq => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ n) X
      (isLocalDiffeomorph_prodMap_halfLineMap (J := 𝓡 m) (N := Y)
        (SmoothReparam.contDiff_shrink 1) (SmoothReparam.deriv_shrink_pos one_pos)
        (SmoothReparam.shrink_zero one_pos) q)
      ⟨Φ, hlt q, fun _ _ => rfl⟩
  · intro p q hpq
    have := congrArg (fun z => (halfLineMk (g z).2, (g z).1)) hpq
    simp only [shrunkCollar] at this
    rw [hgc _ (hmaps (halfLineMap (SmoothReparam.shrink 1) p.1, p.2) (hlt p)),
      hgc _ (hmaps (halfLineMap (SmoothReparam.shrink 1) q.1, q.2) (hlt q))] at this
    simp only [halfLineMk_coord, Prod.mk.injEq] at this
    exact Prod.ext (injective_halfLineMap (SmoothReparam.strictMono_shrink one_pos)
      (SmoothReparam.shrink_zero one_pos) this.1) this.2
  · exact shrunkCollar_of_lt one_pos (by simpa using hq)

end Manifold
