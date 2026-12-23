/-
Fields that are homotopic off finitely many interior balls.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Mathlib.Topology.UrysohnsLemma

/-!
# Homotopies off balls

A homotopy of fields with the boundary condition that is only defined outside disjoint balls in
the interior shows that its two ends are homologous: slightly larger balls are left alone, and
outside them the first field is moved by the homotopy.

## Main results

* `Sutured.BalancedDiagram.exists_larger_balls`: disjoint balls have larger disjoint balls.
* `Sutured.SuturedManifold.areHomologousFields_of_homotopy_off_balls`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold

noncomputable section

namespace Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- Disjoint interior balls lie in the interiors of disjoint interior balls. -/
theorem BalancedDiagram.exists_larger_balls {ι : Type*} [Finite ι] {B : ι → Set M}
    (hB : ∀ k, BalancedDiagram.IsInteriorBall (B k))
    (hd : Pairwise fun k l => Disjoint (B k) (B l)) :
    ∃ B' : ι → Set M, (∀ k, BalancedDiagram.IsInteriorBall (B' k)) ∧
      (Pairwise fun k l => Disjoint (B' k) (B' l)) ∧ ∀ k, B k ⊆ interior (B' k) := by
  classical
  have hK : ∀ k, IsCompact (B k) := fun k => (hB k).isClosed.isCompact
  have hsep := fun k l (h : k ≠ l) =>
    SeparatedNhds.of_isCompact_isCompact (hK k) (hK l) (hd h)
  choose U V hUo hVo hU hV hUV using hsep
  let W : ι → Set M := fun k => ⋂ (l) (h : k ≠ l), U k l h ∩ V l k h.symm
  have hWo : ∀ k, IsOpen (W k) := fun k =>
    isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun h =>
      (hUo k l h).inter (hVo l k h.symm)
  have hBW : ∀ k, B k ⊆ W k := fun k =>
    subset_iInter₂ fun l h => subset_inter (hU k l h) (hV l k h.symm)
  have hWd : ∀ k l, k ≠ l → Disjoint (W k) (W l) := fun k l h => by
    refine (hUV k l h).mono ?_ ?_
    · exact fun q hq => ((mem_iInter₂.1 hq l h)).1
    · exact fun q hq => ((mem_iInter₂.1 hq k h.symm)).2
  choose Φ c r hr hsub hBeq using fun k => (hB k).exists_flat
  have hex : ∀ k, ∃ R, r k < R ∧ closedBall (c k) R ⊆ (Φ k).target ∧
      (Φ k).symm '' closedBall (c k) R ⊆ W k := fun k => by
    obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (c k) (r k)).exists_cthickening_subset_open
      ((Φ k).symm.toOpenPartialHomeomorph.isOpen_inter_preimage (hWo k))
      (show closedBall (c k) (r k) ⊆ (Φ k).target ∩ (Φ k).symm ⁻¹' W k from
        fun z hz => ⟨hsub k hz, hBW k (hBeq k ▸ ⟨z, hz, rfl⟩)⟩)
    rw [cthickening_closedBall hδ.le (hr k).le] at hδs
    exact ⟨δ + r k, lt_add_of_pos_left _ hδ, hδs.trans inter_subset_left,
      image_subset_iff.2 (hδs.trans inter_subset_right)⟩
  choose R hR hRsub hRW using hex
  refine ⟨fun k => (Φ k).symm '' closedBall (c k) (R k),
    fun k => BalancedDiagram.isInteriorBall_of_flat (Φ k) ((hr k).trans (hR k)) (hRsub k),
    fun k l h => (hWd k l h).mono (hRW k) (hRW l), fun k => ?_⟩
  rw [hBeq k]
  exact (image_mono (closedBall_subset_ball (hR k))).trans (interior_maximal
    (image_mono ball_subset_closedBall)
    ((Φ k).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hRsub k))))

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- **Homotopy off balls.**  Compatible fields that are joined, outside disjoint interior balls,
by fields without zeros with the boundary condition are homologous. -/
theorem SuturedManifold.areHomologousFields_of_homotopy_off_balls {ι : Type*} [Finite ι]
    {u v : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) {B : ι → Set M}
    (hB : ∀ k, BalancedDiagram.IsInteriorBall (B k))
    (hd : Pairwise fun k l => Disjoint (B k) (B l))
    {H : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hH : ContinuousOn (fun p : ℝ × M => (⟨p.2, H p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ (⋃ k, interior (B k))ᶜ))
    (hH0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∉ ⋃ k, interior (B k),
      H t q ≠ 0 ∧ γ.IsBoundaryVector q (H t q))
    (hH01 : ∀ q ∉ ⋃ k, interior (B k), H 0 q = u q ∧ H 1 q = v q) :
    γ.AreHomologousFields u v := by
  classical
  obtain ⟨B', hB', hd', hBB'⟩ := BalancedDiagram.exists_larger_balls hB hd
  set O : Set M := ⋃ k, interior (B k) with hOdef
  set K : Set M := ⋃ k, B k with hKdef
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun k => (hB k).isClosed
  have hOK : O ⊆ K := iUnion_mono fun k => interior_subset
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hKc
    (isOpen_iUnion fun k => isOpen_interior (s := B' k)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (iUnion_mono hBB'))
  let G : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q := fun t q =>
    if q ∈ O then u q else H (t * χ q) q
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : M, t * χ q ∈ Icc (0 : ℝ) 1 := fun t ht q =>
    ⟨mul_nonneg ht.1 (hχ q).1, mul_le_one₀ ht.2 (hχ q).1 (hχ q).2⟩
  have hGK : ∀ t : ℝ, ∀ q ∈ K, G t q = u q := fun t q hq => by
    simp only [G]
    split_ifs with hqO
    · rfl
    · rw [hχ0 hq, Pi.zero_apply, mul_zero, (hH01 q hqO).1]
  have hGc : ContinuousOn (fun p : ℝ × M => (⟨p.2, G p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ univ) := by
    have hcov : (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) = Icc 0 1 ×ˢ K ∪ Icc 0 1 ×ˢ Oᶜ := by
      rw [← prod_union]
      exact congrArg _ (eq_univ_of_forall fun q => (em (q ∈ O)).elim
        (fun h => Or.inl (hOK h)) Or.inr).symm
    have hOo : IsOpen O := isOpen_iUnion fun k => isOpen_interior
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hKc)
      (isClosed_Icc.prod hOo.isClosed_compl)
    · exact (hu.1.comp continuous_snd).continuousOn.congr fun p hp =>
        congrArg (Bundle.TotalSpace.mk p.2) (hGK p.1 p.2 hp.2)
    · refine (hH.comp (f := fun p : ℝ × M => (p.1 * χ p.2, p.2)) (by fun_prop)
        fun p hp => ⟨hmem p.1 hp.1 p.2, hp.2⟩).congr fun p hp => ?_
      exact congrArg (Bundle.TotalSpace.mk p.2) (if_neg hp.2)
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, G t q ≠ 0 ∧ γ.IsBoundaryVector q (G t q) := fun t ht q => by
    simp only [G]
    split_ifs with hqO
    exacts [⟨hu.2.1 q, hu.2.2.1 q⟩, hH0 _ (hmem t ht q) q hqO]
  have hG1 : γ.IsBoundaryCompatible (G 1) :=
    ⟨hGc.comp_continuous (continuous_const.prodMk continuous_id) fun q => ⟨by simp, trivial⟩,
      fun q => (hG 1 (by simp) q).1, fun q => (hG 1 (by simp) q).2, hu.2.2.2⟩
  have h1 : γ.AreHomologousFields u (G 1) := fun x _ =>
    ⟨G, hGc.mono (prod_mono subset_rfl (subset_univ _)), fun t ht q _ => hG t ht q,
      fun q _ => ⟨by
        simp only [G]
        split_ifs with hqO
        · rfl
        · rw [zero_mul, (hH01 q hqO).1], rfl⟩⟩
  refine h1.trans (SuturedManifold.areHomologousFields_of_agreeOutside hG1 hv hB' hd' fun q hq => ?_)
  have hq' : q ∉ ⋃ k, interior (B' k) := fun h => hq (iUnion_mono (fun k => interior_subset) h)
  have hqO : q ∉ O := fun h =>
    hq' (iUnion_mono (fun k => interior_subset.trans (hBB' k)) h)
  simp only [G, if_neg hqO, hχ1 hq', Pi.one_apply, mul_one]
  exact (hH01 q hqO).2

end Sutured
