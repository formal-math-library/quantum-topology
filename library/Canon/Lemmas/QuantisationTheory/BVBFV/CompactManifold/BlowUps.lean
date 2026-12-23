/-
The compactified configuration space as a closure in a product of blow-ups.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.DiagonalExistence
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Hausdorff
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Directions

/-!
# The compactified configuration space as a closure in a product of blow-ups

Fulton, MacPherson, Axelrod and Singer compactify the configurations of distinct points of a
manifold `N` by their closure in the product of `N^m` with the real blow-ups of the diagonals of the
powers `N^A` for the sets `A` with at least two elements.  The compactified configuration space of
a closed manifold of any dimension is this closure, with the smooth structure of the product.

## Main definitions

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.toBlowUps`: the map to the product.

## Main results

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.isClosedEmbedding_toBlowUps`,
  `QuantisationTheory.BVBFV.CompactifiedConfigurations.range_toBlowUps`: **it is a closed embedding
  onto the closure**.
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.contMDiff_iff_toBlowUps`: a map to the
  compactified configuration space is smooth exactly when it is so as a map to the product.
* `QuantisationTheory.BVBFV.nonempty_blowUps`: the blow-ups exist.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV _root_.Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {e : EuclideanEmbedding n N} [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]

namespace CompactifiedConfigurations

variable {E' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*} [∀ A, NormedAddCommGroup (E' A)]
  [∀ A, NormedSpace ℝ (E' A)] {H' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*}
  [∀ A, TopologicalSpace (H' A)] {I' : ∀ A, ModelWithCorners ℝ (E' A) (H' A)}
  (B : ∀ A : {A : Finset (Fin m) // 2 ≤ A.card},
    RealBlowUp (ModelWithCorners.pi fun _ : ↥A.1 => 𝓡 n) (I' A) (𝓡 n) fun (p : N) (_ : ↥A.1) => p)

/-- The points of a compactified configuration and their directions in the blow-ups of the
diagonals. -/
def toBlowUps (z : CompactifiedConfigurations e m) : (Fin m → N) × ∀ A, (B A).carrier :=
  (points z, fun A => toBlowUp (B A) A.2 z)

theorem continuous_toBlowUps : Continuous (toBlowUps (e := e) B) :=
  (continuous_pi fun i => (contMDiff_points i).continuous).prodMk
    (continuous_pi fun A => (contMDiff_toBlowUp (B A) A.2).continuous)

/-- **The compactified configuration space is closed** in the product of the power of the manifold
with the real blow-ups of the diagonals. -/
theorem isClosedEmbedding_toBlowUps : Topology.IsClosedEmbedding (toBlowUps (e := e) B) := by
  have ht := fun A => (B A).t2Space
  exact (continuous_toBlowUps B).isClosedEmbedding fun z z' h =>
    eq_of_toBlowUp_eq B (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))

/-- **The compactified configuration space is the closure** of the configurations of distinct points
in the product of the power of the manifold with the real blow-ups of the diagonals. -/
theorem range_toBlowUps : range (toBlowUps (e := e) B) = closure {q | Injective q.1 ∧
    ∀ A, (B A).blowDown (q.2 A) = fun i : ↥A.1 => q.1 i.1} := by
  refine (range_subset_iff.2 fun z => ?_).antisymm
    (closure_minimal ?_ (isClosedEmbedding_toBlowUps B).isClosed_range)
  · refine closure_mono (image_subset_iff.2 fun z hz => ?_) (image_closure_subset_closure_image
      (continuous_toBlowUps B) (mem_image_of_mem (toBlowUps B) (dense_setOf_injective_points z)))
    exact ⟨hz, fun A => blowDown_toBlowUp (B A) A.2 z⟩
  · rintro ⟨y, b⟩ ⟨hy, hb⟩
    obtain ⟨z, rfl, -⟩ := existsUnique_points_eq (e := e) hy
    have hz := fun A => blowDown_toBlowUp (B A) A.2 z
    exact ⟨z, Prod.ext rfl (funext fun A => (B A).bijOn_blowDown.injOn
      (fun h => notMem_range_diagonal A.2 hy (hz A ▸ h))
      (fun h => notMem_range_diagonal A.2 hy (hb A ▸ h)) ((hz A).trans (hb A).symm))⟩

/-- **The smooth structure of the compactified configuration space** is that of the product: a map
to this space is smooth exactly when its points and their directions in the blow-ups are. -/
theorem contMDiff_iff_toBlowUps {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {L : Type*}
    [TopologicalSpace L] {J : ModelWithCorners ℝ D L} {M : Type*} [TopologicalSpace M]
    [ChartedSpace L M] {φ : M → CompactifiedConfigurations e m} :
    ContMDiff J (modelWithCornersEuclideanQuadrant (m * n)) ∞ φ ↔
      (∀ i, ContMDiff J (𝓡 n) ∞ fun a => (toBlowUps B (φ a)).1 i) ∧
        ∀ A, ContMDiff J (I' A) ∞ fun a => (toBlowUps B (φ a)).2 A := by
  refine ⟨fun h => ⟨fun i => (contMDiff_points i).comp h, fun A =>
    (contMDiff_toBlowUp (B A) A.2).comp h⟩, fun h => contMDiff_of_val fun a => ?_⟩
  have hφ : Continuous φ := (isClosedEmbedding_toBlowUps B).isInducing.continuous_iff.2
    ((continuous_pi fun i => (h.1 i).continuous).prodMk (continuous_pi fun A => (h.2 A).continuous))
  refine ContMDiffAt.prodMk_space (contMDiffAt_pi_space.2 fun i => ?_)
    ?_
  · exact ((e.contMDiff _).comp a (h.1 i a)).congr_of_eventuallyEq
      (.of_forall fun a => (toFun_points (φ a) i).symm)
  · refine contMDiffAt_pi_space.2 fun A => ?_
    rcases le_or_gt A.card 1 with hA | hA
    · exact contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun a => snd_eq_zero hA (φ a))
    · obtain ⟨V, hV, hVz⟩ := exists_snd_eq (B ⟨A, hA⟩) hA (φ a)
      exact (hV.comp a (h.2 ⟨A, hA⟩ a)).congr_of_eventuallyEq (hφ.continuousAt.eventually hVz)

end CompactifiedConfigurations

omit [CompactSpace N] in
variable (n m N) in
/-- **The real blow-ups of the diagonals exist** for a manifold that is not discrete. -/
theorem nonempty_blowUps (hn : 0 < n) : ∃ k : {A : Finset (Fin m) // 2 ≤ A.card} → ℕ,
    Nonempty (∀ A : {A : Finset (Fin m) // 2 ≤ A.card},
      RealBlowUp.{0} (ModelWithCorners.pi fun _ : ↥A.1 => 𝓡 n)
        (ComplementaryLemmas.RealBlowUp.polarModel (𝓡 n) (k A)) (𝓡 n) fun (p : N) (_ : ↥A.1) => p) := by
  refine ⟨fun A => A.1.card * n - n - 1, ⟨fun A => ?_⟩⟩
  have : Nonempty ↥A.1 := (Finset.card_pos.1 (by have := A.2; omega)).to_subtype
  refine (RealBlowUp.nonempty_diagonal ?_).some
  have h : n + n ≤ A.1.card * n := (two_mul n).symm.trans_le (Nat.mul_le_mul_right n A.2)
  rw [Fintype.card_coe, finrank_euclideanSpace_fin]
  show A.1.card * n = n + (A.1.card * n - n - 1 + 1)
  omega

end QuantisationTheory.BVBFV

end
