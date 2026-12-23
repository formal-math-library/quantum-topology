import Canon.Other.Proofs.Lemmas.Manifold.BoundarylessTarget
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence of the Chern–Simons invariant

Every point of an oriented three-manifold without boundary lies in the image of a positive
parametrisation, so on a compact one every connection has an invariant, which is unique.
-/

noncomputable section

open Module Set Filter MeasureTheory
open scoped Manifold Topology ContDiff

namespace Canon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] in
/-- The inverse of a preferred chart has the change of tangent coordinates as differential. -/
theorem mfderiv_extChartAt_symm {x : M} {p : E} (hp : p ∈ (extChartAt I x).target) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm p : E →L[ℝ] E) =
      tangentCoordChange I x ((extChartAt I x).symm p) ((extChartAt I x).symm p) := by
  have hn := (isOpen_extChartAt_target_of_boundaryless x).mem_nhds hp
  have hd : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm p :=
    (mdifferentiableWithinAt_extChartAt_symm hp).mdifferentiableAt
      (mem_of_superset hn (extChartAt_target_subset_range x))
  rw [hd.mfderiv, tangentCoordChange_def, (extChartAt I x).right_inv hp,
    fderivWithin_of_mem_nhds (mem_of_superset hn (extChartAt_target_subset_range x))]
  simp [writtenInExtChartAt, fderivWithin_univ]
  rfl

/-- Each point of an oriented three-manifold is in the image of a positive parametrisation. -/
theorem exists_isPositiveParametrisation (o : ManifoldOrientation I M) (h : finrank ℝ E = 3)
    (x : M) : ∃ (U : Set (Fin 3 → ℝ)) (g : (Fin 3 → ℝ) → M),
      IsPositiveParametrisation o U g ∧ x ∈ g '' U := by
  obtain ⟨f, hf, hfo⟩ : ∃ (f : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
      rayOfNeZero ℝ f hf = o.orient x := by
    induction o.orient x using Module.Ray.ind with | h f hf => exact ⟨f, hf, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, 0 < f b := by
    let b := finBasis ℝ E
    rcases (f.map_basis_ne_zero_iff b |>.2 hf).lt_or_gt with hlt | hgt
    · have i : Fin (finrank ℝ E) := Fin.cast h.symm 0
      refine ⟨b.unitsSMul (Function.update 1 i (-1)), ?_⟩
      rw [f.eq_smul_basis_det b]
      simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_unitsSMul_self,
        ← Units.coe_prod, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simpa using mul_pos_of_neg_of_neg hlt (by norm_num : (-1 : ℝ) < 0)
    · exact ⟨b, hgt⟩
  let L : (Fin 3 → ℝ) ≃L[ℝ] E :=
    (b.equiv (Pi.basisFun ℝ (Fin 3)) (finCongr h)).symm.toContinuousLinearEquiv
  have hL : ∀ k, L (coordinateVector (Fin.cast h k)) = b k := fun k ↦ by
    simp [L, Basis.equiv_symm]
    rw [show coordinateVector (Fin.cast h k) = Pi.basisFun ℝ (Fin 3) (Fin.cast h k) by simp,
      Basis.equiv_apply]
    simp
  obtain ⟨O, hO, hxO, hpres⟩ := (eventually_nhds_iff.1 (o.eventually_preserves' x)).imp fun O hO ↦
    (⟨hO.2.1, hO.2.2, hO.1⟩ : IsOpen O ∧ x ∈ O ∧ _)
  set e := extChartAt I x
  refine ⟨L ⁻¹' (e.target ∩ e.symm ⁻¹' O), e.symm ∘ L, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ((continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target_of_boundaryless x)
      hO).preimage L.continuous
  · exact fun s hs t ht e' ↦ L.injective (e.symm.injOn hs.1 ht.1 e')
  · exact ((contMDiffOn_extChartAt_symm x).mono inter_subset_left).comp L.toContinuousLinearMap.contMDiff.contMDiffOn
      fun t ht ↦ ht
  · intro t ht
    refine ⟨h, ?_⟩
    set y := e.symm (L t) with hy
    have hd : MDifferentiableAt 𝓘(ℝ, E) I e.symm (L t) :=
      (mdifferentiableWithinAt_extChartAt_symm ht.1).mdifferentiableAt
        (mem_of_superset ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds ht.1)
          (extChartAt_target_subset_range x))
    have hm : ∀ v, (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (e.symm ∘ L) t v : E) =
        tangentCoordChange I x y y (L v) := fun v ↦ by
      rw [(hd.hasMFDerivAt.comp t L.toContinuousLinearMap.hasMFDerivAt).mfderiv]
      exact DFunLike.congr_fun (mfderiv_extChartAt_symm ht.1) (L v)
    obtain ⟨hE, hiff⟩ := hpres y ht.2
    have hpb : IsPositiveFrame (o.orient x) b :=
      hfo ▸ (isPositiveFrame_rayOfNeZero hf).2 hb
    have hp := (hiff b).1 hpb
    show IsPositiveFrame (o.orient y) _
    refine Eq.mpr (congrArg (IsPositiveFrame (o.orient y)) (funext fun k ↦ ?_)) hp
    exact (hm _).trans (by rw [hL]; rfl)
  · refine ⟨L.symm (e x), ⟨?_, ?_⟩, ?_⟩
    · rw [L.apply_symm_apply]; exact e.map_source (mem_extChartAt_source x)
    · simpa [mem_preimage, e.left_inv (mem_extChartAt_source x)] using hxO
    · simp [e.left_inv (mem_extChartAt_source x)]

/-- On a compact oriented three-manifold every connection has exactly one invariant. -/
theorem existsUnique_isChernSimonsInvariant [T2Space M] [CompactSpace M]
    (o : ManifoldOrientation I M) (h : finrank ℝ E = 3) {n : ℕ} (hn : 2 ≤ n)
    {A : MatrixOneForm I M n} (hA : IsSUConnection A) :
    ∃! S, IsChernSimonsInvariant o A S := by
  choose U g hg hx using exists_isPositiveParametrisation o h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ g x '' U x)
    (fun x ↦ (hg x).isOpen_image) fun x _ ↦ mem_iUnion.2 ⟨x, hx x⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := M) isClosed_univ
    (fun i : Fin s.card ↦ g (e i) '' U (e i)) (fun i ↦ (hg _).isOpen_image) fun x hxu ↦ by
      obtain ⟨y, hys, hy⟩ := mem_iUnion₂.1 (hs hxu)
      exact mem_iUnion.2 ⟨e.symm ⟨y, hys⟩, by simpa using hy⟩
  refine existsUnique_of_exists_of_unique ⟨_, hn, hA, s.card, fun i ↦ U (e i), fun i ↦ g (e i),
    fun i ↦ ρ i, fun i ↦ hg _, fun i ↦ ⟨HasCompactSupport.of_compactSpace _, hρ i⟩,
    fun x ↦ ?_, rfl⟩ fun _ _ ↦ IsChernSimonsInvariant.unique
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one (mem_univ x)

end Canon

end
