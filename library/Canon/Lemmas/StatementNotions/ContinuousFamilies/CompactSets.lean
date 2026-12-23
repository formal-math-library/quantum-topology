/-
Compact sets of piecewise-linear homeomorphisms in the finest topology.
-/
import Canon.Lemmas.PiecewiseLinear.FinalTopology
import Canon.Lemmas.StatementNotions.ContinuousFamilies.FineSpace
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Pieces

/-!
# Compact sets in the fine space of homeomorphisms

In the finest topology for which piecewise-linear families are continuous, the homeomorphisms of a
compact set and their inverses are made of affine maps with the same finitely many linear parts, and
of boundedly many of them.

* `PLBlob.FineHomeoSpace.exists_subset_withPieces`: **compact sets of homeomorphisms.**
-/

open Function Set Topology
open SingularSubdivision

noncomputable section

namespace PLBlob

/-- More linear parts and more pieces. -/
theorem HasPieces.mono {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {C : Set V} {Λ Λ' : Finset (V →ₗ[ℝ] W)} {n n' : ℕ} {f : C → W} (h : HasPieces Λ n f)
    (hΛ : Λ ⊆ Λ') (hn : n ≤ n') : HasPieces Λ' n' f := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨fun j => if h : j.1.1 ∈ Λ ∧ j.2.1 < n then c (⟨j.1, h.1⟩, ⟨j.2, h.2⟩) else 0, fun x => ?_⟩
  obtain ⟨⟨l, j⟩, h⟩ := hc x
  exact ⟨(⟨l, hΛ l.2⟩, ⟨j, j.2.trans_le hn⟩), h.trans (by simp)⟩

namespace FineHomeoSpace

variable {k : ℕ} {X : Manifold (k + 1)} {ι : Type*} [Finite ι] {K : Set (FineHomeoSpace X)}

/-- On a compact set of homeomorphisms all members `e g` of a continuous family of maps on a cube
are made of boundedly many affine maps with the same linear parts, if those of a piecewise-linear
family of homeomorphisms form a piecewise-linear family. -/
theorem exists_hasPieces (hK : IsCompact K) {e : HomeoSpace X → cube (k + 1) → X}
    (he : ∀ n, ∀ σ ∈ HomeoSpace.families X n, IsPLFamily fun t => e (σ t)) :
    ∃ Λ n, ∀ g ∈ K, HasPieces (V := Fin (k + 1) → ℝ) (C := cube (k + 1)) Λ n
      fun u => (e g u : Fin X.ambientDim → ℝ) := by
  have hg (g : HomeoSpace X) : ContinuousMap.const (Splx 0) g ∈ HomeoSpace.families X 0 :=
    g.isPL.isPLFamily
  refine PiecewiseLinear.exists_linearParts_of_isCompact (G := FineHomeoSpace X)
    (C := cube (k + 1)) (f := fun σ : Σ n, HomeoSpace.families X n => ⇑(family σ.2))
    (e := fun g u => (e g u : Fin X.ambientDim → ℝ)) (convex_Icc 0 1)
    (fun s hs => isClosed_iff.2 fun n σ hσ => hs ⟨n, σ, hσ⟩)
    (fun σ g => isClosed_singleton.preimage (family σ.2).continuous) (fun g => ?_) (fun σ => ?_)
    (fun g => ⟨⟨0, _, hg g⟩, default, rfl⟩) hK
  · exact continuous_subtype_val.comp ((he 0 _ (hg g)).isPL default).continuous
  · obtain ⟨B, hB⟩ := IsPL.exists_finset (he σ.1 σ.2.1 σ.2.2)
      ((isCompact_stdSimplex ℝ _).prod isCompact_Icc)
    exact ⟨B, fun t u => hB ⟨(t.1, u.1), t.2, u.2⟩⟩

/-- **Compact sets of homeomorphisms.** In the coordinates of finitely many cubes, the
homeomorphisms of a compact set and their inverses are made of affine maps with the same finitely
many linear parts, at most `n` with each of them. -/
theorem exists_subset_withPieces (A : CubeAtlas X ι) (hK : IsCompact K) :
    ∃ Λ n, K ⊆ HomeoSpace.withPieces A Λ n := by
  classical
  have := Fintype.ofFinite ι
  have hA (n i) : IsPLFamily fun _ : Splx n => A.point i := (A.isPL_point i).isPLFamily
  choose Λ₁ n₁ h₁ using fun i => exists_hasPieces hK (e := fun g u => g (A.point i u))
    fun n σ hσ => IsPLFamily.comp hσ (hA n i)
  choose Λ₂ n₂ h₂ using fun i => exists_hasPieces hK
    (e := fun g u => g.toHomeomorph.symm (A.point i u)) fun n σ hσ => IsPLFamily.comp
      (IsPLFamily.inverse (f := fun t => σ t) hσ (fun t => (σ t).symm_apply)
        fun t => (σ t).apply_symm) (hA n i)
  have hn (i) := Finset.le_sup (f := fun i => n₁ i + n₂ i) (Finset.mem_univ i)
  have hΛ (i) := Finset.subset_biUnion_of_mem (fun i => Λ₁ i ∪ Λ₂ i) (Finset.mem_univ i)
  exact ⟨Finset.univ.biUnion fun i => Λ₁ i ∪ Λ₂ i, Finset.univ.sup fun i => n₁ i + n₂ i,
    fun g hg i => ⟨(h₁ i g hg).mono (Finset.subset_union_left.trans (hΛ i))
      ((Nat.le_add_right _ _).trans (hn i)), (h₂ i g hg).mono
        (Finset.subset_union_right.trans (hΛ i)) ((Nat.le_add_left _ _).trans (hn i))⟩⟩

end FineHomeoSpace

end PLBlob

end
