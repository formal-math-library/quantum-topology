/-
Smooth complexes cut along finitely many sets.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Covering

/-!
# Covering a compact set by a complex cut along given sets

If about each point of a compact set there is a chart in which each of finitely many sets is
missed or is an intersection of half spaces, and a homeomorphism mapping each of the sets into
itself maps each onto itself, then the compact set is covered by a smooth complex cut along all of
them.

## Main results

* `NormalSurfaces.Haken.exists_isCutAlong_covering`.
-/

open Set Metric Geometry Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Haken

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] {d : ℕ}

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- The cube of a chart, subdivided along forms, is cut along a set which is missed by the chart
or given in it by some of these forms. -/
theorem isCutAlong_symm {B : SimplicialComplex ℝ (Fin d → ℝ)}
    {φ : OpenPartialHomeomorph M (Fin d → ℝ)} (hBt : B.space ⊆ φ.target) {A : Set M}
    {Λ : Finset ((Fin d → ℝ) →L[ℝ] ℝ)}
    (hB : ∀ ℓ ∈ Λ, IsCutAlong B id {q | 0 ≤ ℓ q})
    (hA : Disjoint A φ.source ∨ ∀ q ∈ φ.source, q ∈ A ↔ ∀ ℓ ∈ Λ, 0 ≤ ℓ (φ q)) :
    IsCutAlong B φ.symm A := by
  intro x hx hxA
  rcases hA with hA | hA
  · exact absurd (φ.map_target (hBt hx)) (disjoint_left.1 hA hxA)
  have hx0 : ∀ ℓ ∈ Λ, 0 ≤ ℓ x := by
    have := (hA _ (φ.map_target (hBt hx))).1 hxA
    rwa [φ.right_inv (hBt hx)] at this
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace B hx
  refine ⟨u, hu, openFace_subset_convexHull u hxu, fun z hz => ?_⟩
  have hzt := hBt (B.convexHull_subset_space hu hz)
  refine (hA _ (φ.map_target hzt)).2 ?_
  rw [φ.right_inv hzt]
  intro ℓ hℓ
  obtain ⟨v, hv, hxv, hvℓ⟩ := hB ℓ hℓ x hx (hx0 ℓ hℓ)
  exact hvℓ (convexHull_subset_of_openFace_mem hu hv (subset_convexHull ℝ _) hxu hxv hz)

variable (I) in
/-- **A compact set is covered by a smooth complex cut along sets which are intersections of
half spaces in charts.** -/
theorem exists_isCutAlong_covering [Nonempty M] {C : Set M} (hC : IsCompact C) {ι : Type*}
    (A : ι → Set M)
    (hchart : ∀ p ∈ C, ∃ φ : OpenPartialHomeomorph M (Fin d → ℝ),
      ContMDiffOn I 𝓘(ℝ, Fin d → ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ φ.symm φ.target ∧
      closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 ∧
      ∃ L : Finset ((Fin d → ℝ) →L[ℝ] ℝ), ∀ i, Disjoint (A i) φ.source ∨
        ∃ Λ ⊆ L, ∀ q ∈ φ.source, q ∈ A i ↔ ∀ ℓ ∈ Λ, 0 ≤ ℓ (φ q))
    (hinv : ∀ Ψ : M ≃ₜ M, (∀ i, MapsTo Ψ (A i) (A i)) → ∀ i p, Ψ p ∈ A i → p ∈ A i) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (h : (Fin m → ℝ) → M),
      IsSmoothComplexIn I K h ∧ C ⊆ interior (h '' K.space) ∧ ∀ i, IsCutAlong K h (A i) := by
  classical
  choose φ hφ hφ' hball hmem hzero L hcase using fun p : C => hchart p p.2
  have hb : ∀ p, closedBall 0 (1 / 2) ⊆ (φ p).target := fun p =>
    (closedBall_subset_closedBall (by norm_num)).trans (hball p)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun p => (φ p).symm '' ball 0 (1 / 2))
    (fun p => (φ p).symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hb p)))
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, 0, mem_ball_self (by norm_num), by
      rw [← hzero ⟨p, hp⟩, (φ ⟨p, hp⟩).left_inv (hmem ⟨p, hp⟩)]⟩
  suffices H : ∀ s : Finset C, ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ))
      (h : (Fin m → ℝ) → M), IsSmoothComplexIn I K h ∧
        (⋃ p ∈ s, (φ p).symm '' closedBall 0 (1 / 2)) ⊆ interior (h '' K.space) ∧
        ∀ i, IsCutAlong K h (A i) by
    obtain ⟨m, K, h, hh, hcov, hcut⟩ := H t
    exact ⟨m, K, h, hh, (ht.trans (iUnion₂_mono fun p _ =>
      image_mono ball_subset_closedBall)).trans hcov, hcut⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, ⊥, fun _ => Classical.arbitrary M, ⟨by simp [SimplicialComplex.faces_bot],
      by simp [SimplicialComplex.space_bot],
      fun s hs => by simp [SimplicialComplex.faces_bot] at hs⟩, by simp,
      fun i x hx => by simp [SimplicialComplex.space_bot] at hx⟩
  | insert p s _ ih =>
    obtain ⟨m, K, h, hh, hcov, hcut⟩ := ih
    have hc : IsCompact (⋃ q ∈ s, (φ q).symm '' closedBall 0 (1 / 2)) :=
      s.isCompact_biUnion fun q _ => (isCompact_closedBall _ _).image_of_continuousOn
        ((φ q).continuousOn_symm.mono (hb q))
    obtain ⟨B, hB, hBs, hBc⟩ := exists_isSmoothComplexIn_cube (hφ p) (hφ' p)
      ((closedBall_subset_closedBall (by norm_num)).trans (hball p))
      ((L p).image fun ℓ => ℓ.toContinuousAffineMap)
    obtain ⟨m', K', h', Ψ, hh', hcov', hΨid, hkeep, hcut', -⟩ :=
      hh.exists_extend hc hcov (hφ p) (hφ' p) (hball p) hB hBs
    have hBt : B.space ⊆ (φ p).target :=
      hBs.trans_subset ((closedBall_subset_closedBall (by norm_num)).trans (hball p))
    have hmaps : ∀ i, MapsTo Ψ (A i) (A i) := fun i => by
      rcases hcase p i with hd | ⟨Λ, -, hΛ⟩
      · exact fun q hq => (hΨid q (disjoint_left.1 hd hq)).symm ▸ hq
      · exact hkeep (A i) Λ hΛ (hcut i)
    refine ⟨m', K', h', hh', ?_, fun i =>
      hcut' (A i) ((hcut i).comp (hmaps i) fun q hq => hinv Ψ hmaps i q hq) ?_⟩
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hcov'
    · rcases hcase p i with hd | ⟨Λ, hsub, hΛ⟩
      · exact isCutAlong_symm hBt (Λ := ∅) (by simp) (.inl hd)
      · exact isCutAlong_symm hBt (Λ := Λ) (fun ℓ hℓ =>
          hBc _ (Finset.mem_image_of_mem _ (hsub hℓ))) (.inr hΛ)

end NormalSurfaces.Haken
