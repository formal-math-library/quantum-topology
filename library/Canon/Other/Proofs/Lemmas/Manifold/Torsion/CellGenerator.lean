import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DifferentialUniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalBall
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator

/-!
# Lifted cells of the top dimension generate the local homology at their centres

When a CW complex has no cells above dimension `n`, an `n`-cell lifted to the maximal abelian
covering has open interior there, and modulo the chains missing its centre every cycle is a
multiple of its simplex.
-/

noncomputable section

open Set Topology Metric

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {n : ℕ}

/-- An open cell of the top dimension is open. -/
theorem isOpen_openCell_of_top
    (htop : (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) = univ) (a : Cell X n) :
    IsOpen (RelCWComplex.openCell (C := (univ : Set X)) n a) := by
  have hopen : IsOpen (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) :=
    by rw [htop]; exact isOpen_univ
  have := hopen.isOpenMap_subtype_val _ (isOpen_preimage_openCell a)
  rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe, htop]; exact subset_univ _)] at this

variable {x : X} {P : MaximalAbelianCover X x} {a : Cell X n}

/-- The interior of a lifted cell of the top dimension is embedded as an open set. -/
theorem CellLift.isOpenEmbedding
    (htop : (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) = univ)
    (L : CellLift P n a) :
    IsOpenEmbedding fun v : ball (0 : Fin n → ℝ) 1 ↦ L.map ⟨v, ball_subset_closedBall v.2⟩ := by
  let φ := RelCWComplex.map (C := (univ : Set X)) n a
  have hsrc : φ.source = ball 0 1 := RelCWComplex.source_eq n a
  have htgt : φ.target = RelCWComplex.openCell (C := (univ : Set X)) n a := by
    rw [← φ.image_source_eq_target, hsrc]; rfl
  let e : OpenPartialHomeomorph (Fin n → ℝ) X :=
    { toPartialEquiv := φ
      open_source := hsrc ▸ isOpen_ball
      open_target := htgt ▸ isOpen_openCell_of_top htop a
      continuousOn_toFun := hsrc ▸ (RelCWComplex.continuousOn n a).mono ball_subset_closedBall
      continuousOn_invFun := RelCWComplex.continuousOn_symm n a }
  let g : ball (0 : Fin n → ℝ) 1 → P.Total := fun v ↦ L.map ⟨v, ball_subset_closedBall v.2⟩
  have hg : Continuous g :=
    L.map.continuous.comp (continuous_inclusion (ball_subset_closedBall (x := (0 : Fin n → ℝ))))
  have hpg : IsOpenEmbedding (P.proj ∘ g) := by
    have h := e.isOpenEmbedding_restrict.comp
      (Homeomorph.setCongr (show ball (0 : Fin n → ℝ) 1 = e.source from hsrc.symm)).isOpenEmbedding
    refine (funext fun v ↦ ?_ : P.proj ∘ g = _) ▸ h
    exact L.proj_map _
  exact (IsLocalHomeomorph.of_comp hpg.isLocalHomeomorph
    P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph hg).isOpenEmbedding_of_injective
      fun v w h ↦ hpg.injective (congrArg P.proj h)

/-- Modulo the chains missing the centre of a lifted cell of the top dimension, every cycle is a
multiple of the simplex of the cell. -/
theorem CellLift.exists_isNullAway_sub_zsmul
    (htop : (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) = univ)
    (L : CellLift P n a) {z : singularChains P.Total n} (hz : IsCycleAway {L.center} z) :
    ∃ k : ℤ, IsNullAway {L.center} (z - k • SingularSimplex.toChain L.simplex) := by
  have := P.t1Space_total
  let o : ball (0 : Fin n → ℝ) 1 := ⟨0, mem_ball_self one_pos⟩
  let i : C(ball (0 : Fin n → ℝ) 1, closedBall (0 : Fin n → ℝ) 1) :=
    ⟨inclusion ball_subset_closedBall, continuous_inclusion _⟩
  have hemb : IsOpenEmbedding (L.map.comp i) := L.isOpenEmbedding htop
  let U : Set P.Total := range (L.map.comp i)
  let h : ball (0 : Fin n → ℝ) 1 ≃ₜ U := hemb.isEmbedding.toHomeomorph
  have hoU : L.center ∈ U := ⟨o, rfl⟩
  obtain ⟨c, hc, hzc⟩ := exists_pushChain_isNullAway_sub (U := U) isClosed_singleton
    (singleton_subset_iff.2 (by rw [hemb.isOpen_range.interior_eq]; exact hoU)) hz
  have hback : MapsTo (h.symm : C(U, ball (0 : Fin n → ℝ) 1))
      ((Subtype.val : U → P.Total) ⁻¹' {L.center})ᶜ {o}ᶜ := fun p hp hpo ↦ hp (by
    show (p : P.Total) = L.center
    rw [← h.apply_symm_apply p, show h.symm p = o from hpo]
    rfl)
  obtain ⟨k, hk⟩ := exists_isNullAway_sub_zsmul_shrunkCubeSimplex n
    (IsCycleAway.pushChain (B := {o}) (h.symm : C(U, ball (0 : Fin n → ℝ) 1)) hback hc)
  have hout : MapsTo (L.map.comp i) ({o}ᶜ : Set (ball (0 : Fin n → ℝ) 1)) {L.center}ᶜ :=
    fun v hv hvc ↦ hv (hemb.injective hvc)
  have h1 := IsNullAway.pushChain (B := {L.center}) (L.map.comp i) hout hk
  rw [map_sub, map_zsmul, ← pushChain_comp,
    show (L.map.comp i).comp (h.symm : C(U, ball (0 : Fin n → ℝ) 1)) = subtypeInclusion U from
      ContinuousMap.ext fun p ↦ congrArg Subtype.val (h.apply_symm_apply p)] at h1
  have hctr : MapsTo L.map
      ({⟨0, mem_closedBall_self zero_le_one⟩}ᶜ : Set (closedBall (0 : Fin n → ℝ) 1))
      {L.center}ᶜ := fun v hv hvc ↦ hv (by
    have hp := congrArg P.proj hvc
    rw [L.proj_map, show P.proj L.center = cellCenter n a from L.proj_map _] at hp
    exact Subtype.ext (eq_of_cellMap_eq_center hp).2)
  have h2 := IsNullAway.pushChain (B := {L.center}) L.map hctr (isNullAway_sub_shrunkCubeSimplex n)
  rw [map_sub, pushChain_toChain, ← pushChain_comp] at h2
  refine ⟨k, ?_⟩
  have := (hzc.add h1).sub (h2.zsmul k)
  rw [sub_add_sub_cancel, zsmul_sub, sub_sub_sub_cancel_right] at this
  exact this

end Canon

end
