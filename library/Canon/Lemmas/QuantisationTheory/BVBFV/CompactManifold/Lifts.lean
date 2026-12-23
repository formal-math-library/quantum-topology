/-
The maps from the compactified configuration space to the blow-ups of diagonals.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Diagonal
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.SmoothLift
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.CloseUp
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Transition

/-!
# The directions of a compactified configuration in the blow-ups of diagonals

For each set `A` of at least two numbers the points with numbers in `A` of a compactified
configuration are a point of the real blow-up of `N^A` along the diagonal, which depends smoothly on
the configuration.

## Main definitions

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.toBlowUp`: the map to the blow-up.

## Main results

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.CloseUp.approachesAt`: the direction of points
  that come together.
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.contMDiff_toBlowUp`: the map is smooth.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV _root_.Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CompactifiedConfigurations

variable {n m d : ℕ} {A : Finset (Fin m)}

/-- Linear coordinates of the differences of points from one of them. -/
theorem exists_offsetCoordinates (hn : 0 < n) (hA : 2 ≤ A.card) (k : ↥A) :
    ∃ d, Nonempty (EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ]
      ({i : ↥A // i ≠ k} → EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨i, hi, hik⟩ := Finset.exists_mem_ne hA k.1
  have : Nonempty {i : ↥A // i ≠ k} := ⟨⟨⟨i, hi⟩, fun e => hik (congrArg Subtype.val e)⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ)
    (M := {i : ↥A // i ≠ k} → EuclideanSpace ℝ (Fin n))).ne'
  exact ⟨d, ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hd, finrank_euclideanSpace_fin])⟩⟩

/-- The points of a set of distinct points are not on the diagonal. -/
theorem notMem_range_diagonal {N : Type*} (hA : 2 ≤ A.card) {y : Fin m → N} (hy : Injective y) :
    (fun i : ↥A => y i.1) ∉ range fun (p : N) (_ : ↥A) => p := by
  rintro ⟨p, hp⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
  exact hij (hy ((congrFun hp ⟨i, hi⟩).symm.trans (congrFun hp ⟨j, hj⟩)))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {e : EuclideanEmbedding n N} [IsManifold (𝓡 n) ∞ N] [CompactSpace N]

namespace CloseUp

variable {k : ↥A} {c : N} (K : CloseUp e A k.1 c)
  (L : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ({i : ↥A // i ≠ k} → EuclideanSpace ℝ (Fin n)))

/-- The relative positions in linear coordinates. -/
def direction (z : CompactifiedConfigurations e m) : EuclideanSpace ℝ (Fin (d + 1)) :=
  L.symm fun i => K.rel z.1 i.1.1

omit [IsManifold (𝓡 n) ∞ N] in
theorem eventually_mem_domain [IsManifold (𝓡 n) ∞ N] [T2Space N] {k : Fin m} (K : CloseUp e A k c)
    {z : CompactifiedConfigurations e m} (hz : ∀ i ∈ A, points z i = c) :
    ∀ᶠ z' : CompactifiedConfigurations e m in 𝓝 z, ∀ i ∈ A, z'.1.1 i ∈ K.domain := by
  refine (Finset.eventually_all A).2 fun i hi => ?_
  refine ((continuous_apply i).comp (continuous_fst.comp contMDiff_val.continuous)).continuousAt
    |>.preimage_mem_nhds (K.isOpen_domain.mem_nhds ?_)
  show z.1.1 i ∈ K.domain
  rw [← toFun_points, hz i hi]
  exact K.mem_domain

variable [T2Space N]

/-- **Points that come together** approach the diagonal in the direction of their relative
positions. -/
theorem approachesAt (hA : 2 ≤ A.card) {z : CompactifiedConfigurations e m}
    (hz : ∀ i ∈ A, points z i = c) :
    RealBlowUp.ApproachesAt (𝓡 n) (modelWithCornersEuclideanQuadrant (m * n))
      (diagonalCoordinates (𝓡 n) c L) (fun z (i : ↥A) => points z i.1) c (K.direction L) z := by
  have hdom := K.eventually_mem_domain hz
  have hval (f : BlowupSpace e.dim m → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContMDiffAt (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ) ∞
        (fun z : CompactifiedConfigurations e m => f z.1) z :=
    hf.contMDiff.contMDiffAt.comp z (contMDiff_val z)
  refine ⟨?_, ?_, fun z => points z k, fun z => clusterPairing z.1.1 (z.1.2 A) A,
    contMDiff_points k.1 z, hval _ (contDiff_clusterPairing contDiff_fst
      ((contDiff_apply ℝ (Fin m → EuclideanSpace ℝ (Fin e.dim)) A).comp contDiff_snd) A),
    hz k k.2, clusterPairing_eq_zero (fun i hi j hj => ?_) _, ?_⟩
  · obtain ⟨i, hi, h⟩ := K.exists_rel_ne_zero z hdom.self_of_nhds
    have hik : (⟨i, hi⟩ : ↥A) ≠ k := by
      rintro rfl
      exact h (K.rel_self z hdom.self_of_nhds)
    exact fun h0 => h (congrFun ((map_eq_zero_iff _ L.symm.injective).1 h0) ⟨⟨i, hi⟩, hik⟩)
  · exact (L.symm.contDiff.comp (contDiff_pi.2 fun i =>
      contDiff_pi.1 K.contDiff_rel i.1.1)).contMDiff.contMDiffAt.comp z (contMDiff_val z)
  · rw [← toFun_points, ← toFun_points, hz i hi, hz j hj]
  · filter_upwards [hdom] with z' hz'
    refine ⟨((isBlowupLimit z').position A hA).1, funext fun i => ?_⟩
    obtain ⟨h1, h2⟩ := K.points_eq z' hz' i i.2
    refine ((extChartAt (𝓡 n) c).left_inv h1).symm.trans
      (congrArg (extChartAt (𝓡 n) c).symm (h2.trans (congrArg (_ + ·) ?_)))
    rw [offset]
    split_ifs with hik
    · rw [hik, K.rel_self z' hz', smul_zero]
    · rw [direction, map_smul, L.apply_symm_apply]
      rfl

end CloseUp

variable [T2Space N]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The configurations whose points in a set are not on the diagonal are dense. -/
theorem dense_notMem_range_diagonal (hA : 2 ≤ A.card) :
    Dense ((fun (z : CompactifiedConfigurations e m) (i : ↥A) => points z i.1) ⁻¹'
      (range fun (p : N) (_ : ↥A) => p)ᶜ) :=
  dense_setOf_injective_points.mono fun _ hz => notMem_range_diagonal hA hz

/-- Points that come together have a direction, so that the manifold is not discrete. -/
theorem pos_dim (hA : 2 ≤ A.card) {z : CompactifiedConfigurations e m} {c : N}
    (hz : ∀ i ∈ A, points z i = c) : 0 < n := by
  obtain ⟨k, hk⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨K⟩ := nonempty_closeUp e hA hk c
  obtain ⟨i, -, h⟩ := K.exists_rel_ne_zero z (K.eventually_mem_domain hz).self_of_nhds
  refine Nat.pos_of_ne_zero fun h0 => h ?_
  subst h0
  exact Subsingleton.elim _ _

section Lift

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  (B : RealBlowUp (ModelWithCorners.pi fun _ : ↥A => 𝓡 n) I' (𝓡 n) fun (p : N) (_ : ↥A) => p)
  (hA : 2 ≤ A.card)

include hA in
/-- The points of a set in a compactified configuration lift to a smooth map to the blow-up of the
diagonal. -/
theorem exists_contMDiff_lift :
    ∃ F : CompactifiedConfigurations e m → B.carrier,
      ContMDiff (modelWithCornersEuclideanQuadrant (m * n)) I' ∞ F ∧
        ∀ z, B.blowDown (F z) = fun i : ↥A => points z i.1 := by
  refine B.exists_contMDiff_of_local (dense_notMem_range_diagonal hA) fun z => ?_
  by_cases hz : (fun i : ↥A => points z i.1) ∈ range fun (p : N) (_ : ↥A) => p
  · obtain ⟨c, hc⟩ := hz
    have hc' (i : Fin m) (hi : i ∈ A) : points z i = c := (congrFun hc ⟨i, hi⟩).symm
    obtain ⟨k, hk⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨d, ⟨L⟩⟩ := exists_offsetCoordinates (pos_dim hA hc') hA ⟨k, hk⟩
    obtain ⟨K⟩ := nonempty_closeUp e hA hk c
    obtain ⟨g, hg, -, hgb⟩ := B.exists_contMDiffAt_of_approachesAt
      (isNormalAt_diagonal (mem_extChartAt_source _) L) (K.approachesAt (k := ⟨k, hk⟩) L hA hc')
    exact ⟨g, hg, hgb⟩
  · exact B.exists_contMDiffAt_of_notMem_range (contMDiffAt_pi fun i => contMDiff_points i.1 z) hz

/-- **The points of a set in a compactified configuration with their direction**, as a point of the
blow-up of the diagonal: the continuous map over the points of the configuration. -/
def toBlowUp : CompactifiedConfigurations e m → B.carrier := (exists_contMDiff_lift B hA).choose

theorem contMDiff_toBlowUp :
    ContMDiff (modelWithCornersEuclideanQuadrant (m * n)) I' ∞ (toBlowUp (e := e) B hA) :=
  (exists_contMDiff_lift B hA).choose_spec.1

theorem blowDown_toBlowUp (z : CompactifiedConfigurations e m) :
    B.blowDown (toBlowUp B hA z) = fun i : ↥A => points z i.1 :=
  (exists_contMDiff_lift B hA).choose_spec.2 z

end Lift

end QuantisationTheory.BVBFV.CompactifiedConfigurations

end
