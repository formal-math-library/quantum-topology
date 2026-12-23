import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Stokes

/-!
# The Chern–Simons invariant under coverings of finite degree

An orientation preserving map of oriented three-manifolds which is injective near every point and
has `d` points in each fibre multiplies the invariant of a connection by `d`: a partition of unity
of the source summed over the fibres is `d` times one of the target.

## Main statements

* `Canon.IsChernSimonsInvariant.comap`
-/

noncomputable section

open Set Filter MeasureTheory Module
open scoped Manifold Topology ContDiff

namespace Canon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {o : ManifoldOrientation I M}
  {n : ℕ} {A : MatrixOneForm I M n}
  {E' H' Q : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  [IsManifold I' ∞ Q] [BoundarylessManifold I' Q] [T2Space Q] [CompactSpace Q]
  {o' : ManifoldOrientation I' Q} {p : Q → M}

omit [BoundarylessManifold I M] [T2Space M] [BoundarylessManifold I' Q] [T2Space Q]
  [CompactSpace Q] in
/-- Following a parametrisation by an orientation preserving map injective on its image. -/
theorem IsPositiveParametrisation.comp_map {U : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → Q}
    (hψ : IsPositiveParametrisation o' U ψ) (hp : ContMDiff I' I ∞ p)
    (hor : IsOrientationPreserving o' o p) (hinj : InjOn p (ψ '' U)) :
    IsPositiveParametrisation o U (p ∘ ψ) := by
  refine ⟨hψ.isOpen, hinj.comp hψ.injOn (mapsTo_image ψ U), hp.comp_contMDiffOn hψ.contMDiffOn,
    fun t ht ↦ ?_⟩
  obtain ⟨h, hf⟩ := hψ.isPositiveFrame t ht
  obtain ⟨he, hiff⟩ := hor (ψ t)
  refine ⟨he.trans h, ?_⟩
  have h1 := (hiff _).1 hf
  refine Eq.mpr (congrArg (IsPositiveFrame (o.orient (p (ψ t)))) (funext fun k ↦ ?_)) h1
  rw [mfderiv_comp t ((hp _).mdifferentiableAt (by simp))
    ((hψ.contMDiffAt ht).mdifferentiableAt (by simp))]
  rfl

/-- **The invariant of the pullback along a map with `d` points in each fibre** is `d` times the
invariant. -/
theorem IsChernSimonsInvariant.comap (h3 : finrank ℝ E' = 3) (hp : ContMDiff I' I ∞ p)
    (hor : IsOrientationPreserving o' o p) (hinj : ∀ q, ∃ W ∈ 𝓝 q, InjOn p W) {d : ℕ}
    (hd : 0 < d) (hfib : ∀ x, ∃ F : Finset Q, F.card = d ∧ ∀ q, p q = x ↔ q ∈ F) {S : ℝ}
    (hS : IsChernSimonsInvariant o A S) :
    IsChernSimonsInvariant o' (A.comap I' p) (d * S) := by
  classical
  choose F hFcard hF using hfib
  choose W hW hWinj using hinj
  have hex : ∀ q, ∃ (U : Set (Fin 3 → ℝ)) (ψ : (Fin 3 → ℝ) → Q),
      IsPositiveParametrisation o' U ψ ∧ q ∈ ψ '' U ∧ InjOn p (ψ '' U) := fun q ↦ by
    obtain ⟨U, ψ, hψ, t, ht, rfl⟩ := exists_isPositiveParametrisation o' h3 q
    refine ⟨U ∩ ψ ⁻¹' interior (W (ψ t)), ψ,
      ⟨hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen isOpen_interior,
        hψ.injOn.mono inter_subset_left, hψ.contMDiffOn.mono inter_subset_left,
        fun z hz ↦ hψ.isPositiveFrame z hz.1⟩,
      ⟨t, ⟨ht, mem_interior_iff_mem_nhds.2 (hW _)⟩, rfl⟩, (hWinj (ψ t)).mono ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact interior_subset hz.2
  choose U ψ hψ hq hψinj using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun q ↦ ψ q '' U q)
    (fun q ↦ (hψ q).isOpen_image) fun q _ ↦ mem_iUnion.2 ⟨q, hq q⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := Q) isClosed_univ
    (fun i : Fin s.card ↦ ψ (e i) '' U (e i)) (fun i ↦ (hψ _).isOpen_image) fun q hqu ↦ by
      obtain ⟨y, hys, hy⟩ := mem_iUnion₂.1 (hs hqu)
      exact mem_iUnion.2 ⟨e.symm ⟨y, hys⟩, by simpa using hy⟩
  have hρ1 : ∀ q, ∑ i, ρ i q = 1 := fun q ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ q)
  have hP : ∀ i : Fin s.card, IsPositiveParametrisation o (U (e i)) (p ∘ ψ (e i)) :=
    fun i ↦ (hψ _).comp_map hp hor (hψinj _)
  -- the partition summed over the fibres
  set r : Fin s.card → M → ℝ := fun i x ↦ ∑ q ∈ F x, ρ i q
  have hr : ∀ i, ∀ t ∈ U (e i), r i (p (ψ (e i) t)) = ρ i (ψ (e i) t) := fun i t ht ↦ by
    refine Finset.sum_eq_single_of_mem _ ((hF _ _).1 rfl) fun q hq' hne ↦ ?_
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ hne ?_
    exact hψinj (e i) (hρ i hm) (mem_image_of_mem _ ht) ((hF _ _).2 hq')
  have hr0 : ∀ i, ∀ x ∉ p '' tsupport (ρ i), r i x = 0 := fun i x hx ↦
    Finset.sum_eq_zero fun q hq' ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨q, hm, (hF _ _).2 hq'⟩
  have hKc : ∀ i, IsCompact (p '' tsupport (ρ i)) := fun i ↦
    (isClosed_tsupport _).isCompact.image hp.continuous
  have hrc : ∀ i, Continuous (r i) := fun i ↦ continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : x ∈ p '' tsupport (ρ i)
    · obtain ⟨_, hm, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hρ i hm
      have hle : 𝓝 (p (ψ (e i) t)) ≤ map (p ∘ ψ (e i)) (𝓝 t) := fun V hV ↦ by
        obtain ⟨O, hO, hOo, htO⟩ := mem_nhds_iff.1 hV
        have hPO : IsPositiveParametrisation o (U (e i) ∩ O) (p ∘ ψ (e i)) :=
          ⟨(hP i).isOpen.inter hOo, (hP i).injOn.mono inter_subset_left,
            (hP i).contMDiffOn.mono inter_subset_left, fun z hz ↦ (hP i).isPositiveFrame z hz.1⟩
        exact mem_of_superset (hPO.isOpen_image.mem_nhds ⟨t, ⟨ht, htO⟩, rfl⟩)
          (image_subset_iff.2 fun z hz ↦ hO hz.2)
      refine Tendsto.mono_left ?_ hle
      have hc : ContinuousAt (fun z ↦ r i (p (ψ (e i) z))) t :=
        ((ρ i).continuous.continuousAt.comp ((hψ _).contMDiffAt ht).continuousAt
          ).congr_of_eventuallyEq
            (eventually_of_mem ((hP i).isOpen.mem_nhds ht) fun z hz ↦ hr i z hz)
      exact tendsto_map'_iff.2 hc
    · exact continuousAt_const.congr_of_eventuallyEq
        (eventually_of_mem ((hKc i).isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ hr0 i y hy)
  let r' : Fin s.card → C(M, ℝ) := fun i ↦
    ⟨fun x ↦ r i x / d, (hrc i).div_const _⟩
  have hsupp : ∀ i, tsupport (r' i) ⊆ p '' tsupport (ρ i) := fun i ↦
    closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (by simp [r', hr0 i x h])) (hKc i).isClosed
  have hsum : ∀ x, ∑ i, r' i x = 1 := fun x ↦ by
    simp only [r', r, ContinuousMap.coe_mk, ← Finset.sum_div]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ ↦ hρ1 q, Finset.sum_const, hFcard]
    simp [hd.ne']
  refine ⟨hS.1, hS.2.1.comap hp, s.card, fun i ↦ U (e i), fun i ↦ ψ (e i), fun i ↦ ρ i,
    fun i ↦ hψ _, fun i ↦ ⟨HasCompactSupport.of_compactSpace _, hρ i⟩, hρ1, ?_⟩
  rw [hS.eq_sum hP (ρ := r') (fun i ↦ ⟨(hKc i).of_isClosed_subset (isClosed_tsupport _) (hsupp i),
    (hsupp i).trans (by rw [image_comp]; exact image_mono (hρ i))⟩) hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chernSimonsIntegral]
  rw [mul_left_comm, ← integral_const_mul]
  refine congrArg _ (setIntegral_congr_fun (hψ _).isOpen.measurableSet fun t ht ↦ ?_)
  have hdens : chernSimonsDensity ((A.comap I' p).pullback (ψ (e i))) t =
      chernSimonsDensity (A.pullback (p ∘ ψ (e i))) t :=
    chernSimonsDensity_congr (eventually_of_mem ((hψ _).isOpen.mem_nhds ht) fun z hz ↦
      funext fun v ↦ MatrixOneForm.pullback_comap ((hp _).mdifferentiableAt (by simp))
        (((hψ _).contMDiffAt hz).mdifferentiableAt (by simp)) v)
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  show (d : ℝ) * (r i (p (ψ (e i) t)) / d * _) = _
  rw [hdens, hr i t ht]
  field_simp

end Canon

end
