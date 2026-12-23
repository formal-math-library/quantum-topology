/-
Finitely many sections of a local diffeomorphism over a small open set.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Separation.Hausdorff

/-!
# Sheets of a local diffeomorphism over a compact set

Let `G : M → N` be a local diffeomorphism of Hausdorff manifolds, let `T ⊆ M` be compact and let
`y : N`.  Over a small open set about `y` the map has finitely many smooth sections with pairwise
distinct values, and they reach every point of `T` above that set.

## Main results

* `IsLocalDiffeomorph.exists_sections`: the sections.
* `IsLocalDiffeomorph.bijective_mfderiv`: the differentials are bijective.
-/

open Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : M → N}

/-- The differentials of a local diffeomorphism are bijective. -/
theorem IsLocalDiffeomorph.bijective_mfderiv [IsManifold I ∞ M] [IsManifold J ∞ N]
    (hG : IsLocalDiffeomorph I J ∞ G) (x : M) : Function.Bijective (mfderiv I J G x) := by
  rw [← hG.mfderivToContinuousLinearEquiv_coe (by simp) x]
  exact (hG.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- **The sheets over a small open set**: finitely many smooth sections with pairwise distinct
values, reaching every point of a given compact set above the open set. -/
theorem IsLocalDiffeomorph.exists_sections [T2Space M] [T2Space N]
    (hG : IsLocalDiffeomorph I J ∞ G) {T : Set M} (hT : IsCompact T) (y : N) :
    ∃ (O : Set N) (P : Finset M) (s : M → N → M), IsOpen O ∧ y ∈ O ∧
      (∀ p ∈ P, ContMDiffOn J I ∞ (s p) O) ∧ (∀ p ∈ P, ∀ z ∈ O, G (s p z) = z) ∧
      (∀ z ∈ O, ∀ p ∈ P, ∀ q ∈ P, s p z = s q z → p = q) ∧
      ∀ x ∈ T, G x ∈ O → ∃ p ∈ P, s p (G x) = x := by
  classical
  let F : Set M := T ∩ G ⁻¹' {y}
  have hF : F.Finite := by
    refine (hT.inter_right (isClosed_singleton.preimage hG.contMDiff.continuous)).finite ?_
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    obtain ⟨Φ, hxΦ, heq⟩ := hG x
    refine ⟨Φ.source, Φ.open_source, Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨hxΦ, hx⟩)⟩
    have h1 : Φ z = Φ x := by
      rw [← heq hz.1, ← heq hxΦ]
      exact hz.2.2.trans hx.2.symm
    exact Φ.toPartialEquiv.injOn hz.1 hxΦ h1
  have hG_cont : Continuous G := hG.contMDiff.continuous
  choose Φ hΦ heq using hG
  obtain ⟨W, hW, hdisj⟩ := hF.t2_separation
  let O₀ : Set N := ⋂ p ∈ hF.toFinset, (Φ p).target ∩ (Φ p).symm ⁻¹' W p
  let R : Set M := ⋃ p ∈ hF.toFinset, (Φ p).source ∩ W p
  have hy₀ : ∀ p ∈ hF.toFinset, y ∈ (Φ p).target ∧ (Φ p).symm y = p := by
    intro p hp
    have hpy : Φ p p = y := (heq p (hΦ p)).symm.trans (hF.mem_toFinset.1 hp).2
    exact ⟨hpy ▸ (Φ p).map_source (hΦ p), hpy ▸ (Φ p).left_inv (hΦ p)⟩
  have hO₀ : IsOpen O₀ := isOpen_biInter_finset fun p _ =>
    (Φ p).symm.contMDiffOn.continuousOn.isOpen_inter_preimage (Φ p).open_target (hW p).2
  have hR : IsOpen R := isOpen_biUnion fun p _ => (Φ p).open_source.inter (hW p).2
  have hK : IsCompact (G '' (T \ R)) := (hT.diff hR).image hG_cont
  refine ⟨O₀ \ G '' (T \ R), hF.toFinset, fun p => (Φ p).symm, hO₀.sdiff hK.isClosed, ⟨?_, ?_⟩,
    fun p hp => (Φ p).symm.contMDiffOn.mono fun z hz => ((mem_iInter₂.1 hz.1) p hp).1,
    fun p hp z hz => ?_, fun z hz p hp q hq he => ?_, fun x hx hxO => ?_⟩
  · refine mem_iInter₂.2 fun p hp => ⟨(hy₀ p hp).1, ?_⟩
    rw [mem_preimage, (hy₀ p hp).2]
    exact (hW p).1
  · rintro ⟨x, ⟨hxT, hxR⟩, hxy⟩
    exact hxR (mem_biUnion (hF.mem_toFinset.2 ⟨hxT, hxy⟩) ⟨hΦ x, (hW x).1⟩)
  · have h := ((mem_iInter₂.1 hz.1) p hp).1
    exact (heq p ((Φ p).map_target h)).trans ((Φ p).right_inv h)
  · by_contra hne
    have hzq : (Φ p).symm z ∈ W q := by
      rw [show (Φ p).symm z = (Φ q).symm z from he]
      exact ((mem_iInter₂.1 hz.1) q hq).2
    exact disjoint_left.1 (hdisj (hF.mem_toFinset.1 hp) (hF.mem_toFinset.1 hq) hne)
      ((mem_iInter₂.1 hz.1) p hp).2 hzq
  · have hxR : x ∈ R := by
      by_contra hxR
      exact hxO.2 ⟨x, ⟨hx, hxR⟩, rfl⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxR
    refine ⟨p, hp, ?_⟩
    rw [heq p hxp.1]
    exact (Φ p).left_inv hxp.1
