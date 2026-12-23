import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BigonPush
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.MeshAround
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Position
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageColour
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StagePlain
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageStrips
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold

/-!
# No infinite chain of stages

In an open set of a 3-manifold whose spheres bound balls the stages of a chain are finitely many
when the first lies inside a mesh without holes in the open set: their number is bounded by the
mesh. Among the meshed chains of one length a chain of least weight with disc pieces has normal
traces, so if it is long some stage is plain; the gaps of a plain stage all end on the next edge,
and cannot. Such meshes exist in open sets of space and in connected manifolds.

## Main results

* `Canon.Chartwise.not_forall_isStageChain_of_isMesh`
* `Canon.Chartwise.not_forall_isStageChain`: in open sets of space.
* `Canon.Chartwise.not_forall_isStageChain_univ`: in a connected manifold.
-/

open Set Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- In an open set whose spheres bound balls no sequence of sides gives chains of every length if
the first side lies inside a mesh without holes in the open set. -/
theorem not_forall_isStageChain_of_isMesh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {φ : E → N} {O : Set N} (hO : IsOpen O)
    (hB : SpheresBoundBalls O) (hK : IsMesh K φ) (hKO : φ '' K.space ⊆ O)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (s : ℕ → N → ℝ) (g : ℕ → N → Circle)
    (hzK : {x | 0 ≤ s 0 x} ⊆ interior (φ '' K.space)) :
    ¬ ∀ n, IsStageChain O s g n := by
  classical
  intro hall
  obtain ⟨L, hL⟩ := exists_forall_exists_isPlainStage (O := O) (φ := φ) hK.finite
  obtain ⟨Φ, hΦ, hΦ', hΦO, hmesh, -, -⟩ := (hall (L + 1)).exists_isMeshed hO hK hKO hzK
  let P : ℕ → Prop := fun w => ∃ (h : ℕ → N → ℝ) (g' : ℕ → N → Circle),
    IsStageChain O h g' (L + 1) ∧ IsMeshed K φ h (L + 1) ∧
      stageWeight K (fun j => h j ∘ φ) (L + 1) = w
  have hP : ∃ w, P w := ⟨_, _, _, (hall (L + 1)).comp hΦ hΦ' hΦO, hmesh, rfl⟩
  obtain ⟨h₀, g₀, hc₀, hm₀, hw₀⟩ := Nat.find_spec hP
  obtain ⟨h, g', hc, hm, hw, hD⟩ := hc₀.exists_hasDiscPieces hO hB hKO hKB hm₀
  have hnormal : HasNormalTraces K (fun j => h j ∘ φ) (L + 1) := by
    intro j hj t ht ht3 p hp q hq hpq a ha b hb hab
    by_contra hne
    obtain ⟨h₂, g₂, hc₂, hm₂, hlt⟩ := hc.exists_stageWeight_lt_of_returningArc hO hKO hm ht ht3
      hp hq hpq hj ha.2 hb (Ne.symm hne) ha.1 hab
    exact Nat.find_min hP ((hlt.trans_le hw).trans_eq hw₀) ⟨h₂, g₂, hc₂, hm₂, rfl⟩
  obtain ⟨j, hj₀, hj, hp⟩ := hL h g' (L + 1) (Nat.lt_succ_self L) hc hm hnormal
  obtain ⟨a, b, hg, ha, hb⟩ := hc.exists_gap_off_next_edge hKO hm hD hj₀ hj hp
  exact (hg.apply_succ_eq_zero hc hKO hm hD hj₀ hj hp).elim ha hb

/-- In an open set of space whose spheres bound balls no sequence of sides gives chains of every
length. -/
theorem not_forall_isStageChain {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hB : SpheresBoundBalls O) (s : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin 3) → Circle) : ¬ ∀ n, IsStageChain O s g n := fun hall => by
  obtain ⟨K, hK, hzK, hKO, hKB⟩ := exists_complex_around
    ((hall 0).isCompactSide 0 le_rfl).isCompact hO (hall 0).zero_subset
  exact not_forall_isStageChain_of_isMesh hO hB (isMesh_id hK) (by rwa [image_id])
    (by rwa [image_id]) s g (by rwa [image_id]) hall

/-- In a connected manifold whose spheres bound balls no sequence of sides gives chains of
every length. -/
theorem not_forall_isStageChain_univ [ConnectedSpace N] (hB : SpheresBoundBalls (univ : Set N))
    (s : ℕ → N → ℝ) (g : ℕ → N → Circle) : ¬ ∀ n, IsStageChain univ s g n := fun hall => by
  obtain ⟨n, K, φ, hK, hsK, hKB⟩ := exists_isMesh_around
    ((hall 0).isCompactSide 0 le_rfl).isCompact ((hall 0).isConnected 0 le_rfl).nonempty
  exact not_forall_isStageChain_of_isMesh isOpen_univ hB hK (subset_univ _)
    (fun B hB _ => hKB B hB) s g hsK hall

end Canon.Chartwise
