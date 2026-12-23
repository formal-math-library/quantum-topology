import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoverGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Equivariant partitions of unity on a core cover

The hyperbolic distance to a centre gives smooth bumps that the group permutes; divided by their
sum, changed where the sum is small, they are a partition of unity on the closed core.

## Main results

* `Canon.IsCoreCover.exists_partition`
-/

noncomputable section

open Set Topology Metric Filter
open scoped MatrixGroups ContDiff

namespace Canon

open UpperHalfSpace3 CoreCover EquivariantForm

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

open Classical in
/-- A smooth function in coordinates that is positive exactly where the distance to `p` is less
than `s`. -/
def distBump (p : UpperHalfSpace3) (s : ℝ) (v : Space) : ℝ :=
  if 0 < v 2 then
    Real.smoothTransition (Real.cosh s - (1 + ‖v - p.toEuclidean‖ ^ 2 / (2 * v 2 * p.height)))
  else 0

/-- A bump at a point of hyperbolic space. -/
theorem distBump_toEuclidean (p q : UpperHalfSpace3) (s : ℝ) :
    distBump p s q.toEuclidean = Real.smoothTransition (Real.cosh s - Real.cosh (dist q p)) := by
  rw [distBump, if_pos (show 0 < q.toEuclidean 2 from q.height_pos), cosh_dist,
    dist_eq_norm (q.toEuclidean) p.toEuclidean]
  rfl

/-- A bump is positive inside its ball. -/
theorem distBump_pos {p q : UpperHalfSpace3} {s : ℝ} (hs : 0 ≤ s) (hq : dist q p < s) :
    0 < distBump p s q.toEuclidean := by
  rw [distBump_toEuclidean]
  exact Real.smoothTransition.pos_of_pos (sub_pos.2 (Real.cosh_lt_cosh.2
    (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hs])))

/-- A bump is nonnegative. -/
theorem distBump_nonneg (p : UpperHalfSpace3) (s : ℝ) (v : Space) : 0 ≤ distBump p s v := by
  unfold distBump
  split_ifs
  exacts [Real.smoothTransition.nonneg _, le_rfl]

/-- A bump is supported in the closed ball. -/
theorem tsupport_distBump_subset (p : UpperHalfSpace3) {s : ℝ} (hs : 0 ≤ s) :
    tsupport (distBump p s) ⊆ toEuclidean '' closedBall p s := by
  refine closure_minimal (fun v hv => ?_)
    ((isCompact_closedBall p s).image continuous_toEuclidean).isClosed
  by_cases hv2 : 0 < v 2
  · obtain ⟨q, rfl⟩ : v ∈ range toEuclidean := by rwa [range_toEuclidean]
    refine ⟨q, mem_closedBall.2 (le_of_not_gt fun hlt => hv ?_), rfl⟩
    rw [distBump_toEuclidean]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (Real.cosh_le_cosh.2
      (by rw [abs_of_nonneg hs, abs_of_nonneg dist_nonneg]; exact hlt.le)))
  · exact absurd (if_neg hv2) hv

/-- A bump is smooth. -/
theorem contDiff_distBump (p : UpperHalfSpace3) {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (distBump p s) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  by_cases hv : v ∈ tsupport (distBump p s)
  · obtain ⟨q, -, rfl⟩ := tsupport_distBump_subset p hs hv
    have hev : distBump p s =ᶠ[𝓝 q.toEuclidean] fun v => Real.smoothTransition
        (Real.cosh s - (1 + ‖v - p.toEuclidean‖ ^ 2 / (2 * v 2 * p.height))) := by
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
        ).mem_nhds (show 0 < q.toEuclidean 2 from q.height_pos)] with w hw
      exact if_pos hw
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine Real.smoothTransition.contDiff.contDiffAt.comp _ (contDiffAt_const.sub
      (contDiffAt_const.add (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).div
        ((contDiffAt_const.mul
          (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt).mul
            contDiffAt_const) ?_)))
    have := q.height_pos
    have := p.height_pos
    show 2 * q.height * p.height ≠ 0
    positivity
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hv)

namespace IsCoreCover

variable (hC : IsCoreCover Γ g h c r)

include hC

/-- Slightly smaller balls still cover the closed core. -/
theorem exists_smaller_radius {m l : ι → Γ} {τ : ι → ℂ} (hD : IsCuspData Γ g h m l τ) :
    ∃ s, 0 ≤ s ∧ s < r ∧ ∀ p ∈ closedCoreRegion Γ g h, ∃ x : Γ × V, dist p (x.1 • c x.2) < s := by
  obtain ⟨K, hK, hKc, hcov⟩ := hD.exists_isCompact_closedCoreRegion
  let U : Ico 0 r → Set UpperHalfSpace3 := fun s => ⋃ x : Γ × V, ball (x.1 • c x.2) s.1
  have : Nonempty (Ico 0 r) := ⟨⟨0, le_rfl, hC.radius_pos⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_directed_cover U (fun s => isOpen_iUnion fun x => isOpen_ball)
    (fun p hp => by
      obtain ⟨x, hx⟩ := hC.exists_mem_ball p (hKc hp)
      refine mem_iUnion.2 ⟨⟨(dist p (x.1 • c x.2) + r) / 2, by
        linarith [dist_nonneg (x := p) (y := x.1 • c x.2), hC.radius_pos],
        by linarith [mem_ball.1 hx]⟩, mem_iUnion.2 ⟨x, ?_⟩⟩
      show dist p _ < _ / 2
      linarith [mem_ball.1 hx])
    (fun s t => ⟨⟨max s.1 t.1, le_max_of_le_left s.2.1, max_lt s.2.2 t.2.2⟩,
      iUnion_mono fun x => ball_subset_ball (le_max_left _ _),
      iUnion_mono fun x => ball_subset_ball (le_max_right _ _)⟩)
  refine ⟨s.1, s.2.1, s.2.2, fun p hp => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov p hp
  obtain ⟨x, hx⟩ := mem_iUnion.1 (hs hγ)
  refine ⟨(γ⁻¹ * x.1, x.2), ?_⟩
  show dist p ((γ⁻¹ * x.1) • c x.2) < _
  rw [← dist_isometry_smul γ, mul_smul, smul_inv_smul]
  exact hx

/-- A core cover has an equivariant partition of unity. -/
theorem exists_partition [Finite V] {m l : ι → Γ} {τ : ι → ℂ} (hD : IsCuspData Γ g h m l τ) :
    ∃ χ, IsPartition (Γ := Γ) g h c r χ := by
  have := hD.properlyDiscontinuous
  obtain ⟨s, hs0, hsr, hcov⟩ := hC.exists_smaller_radius hD
  let φ : Γ × V → Space → ℝ := fun x => distBump (x.1 • c x.2) s
  have hsupp : ∀ x, tsupport (φ x) ⊆ toEuclidean '' closedBall (x.1 • c x.2) s := fun x =>
    tsupport_distBump_subset _ hs0
  have hfin : ∀ K, IsCompact K → K ⊆ upperHalf → {x | (tsupport (φ x) ∩ K).Nonempty}.Finite := by
    intro K hK hKu
    have hK' : IsCompact (toEuclidean ⁻¹' K) := isInducing_toEuclidean.isCompact_iff.2 (by
      rwa [image_preimage_eq_inter_range, inter_eq_left.2 (range_toEuclidean ▸ hKu)])
    have : IsCompact (⋃ v, {c v}) := isCompact_iUnion fun v => isCompact_singleton
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) this
      (hK'.cthickening (r := s))).prod (finite_univ (α := V))).subset ?_
    rintro ⟨γ, v⟩ ⟨w, hw, hwK⟩
    obtain ⟨q, hq, rfl⟩ := hsupp _ hw
    exact ⟨⟨γ • c v, ⟨c v, mem_iUnion.2 ⟨v, rfl⟩, rfl⟩,
      mem_cthickening_of_dist_le _ q _ _ hwK (by rw [dist_comm]; exact hq)⟩, trivial⟩
  let f : Space → ℝ := fun v => ∑ᶠ x, φ x v
  have hloc : ∀ v ∈ upperHalf, ∃ T : Finset (Γ × V), ∀ᶠ w in 𝓝 v, ∀ x, φ x w ≠ 0 → x ∈ T := by
    intro v hv
    obtain ⟨K, hK, hKu, hKc⟩ := local_compact_nhds
      ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hv)
    refine ⟨(hfin K hKc hKu).toFinset, Filter.eventually_of_mem hK fun w hw x hx => ?_⟩
    exact (hfin K hKc hKu).mem_toFinset.2 ⟨w, subset_tsupport _ hx, hw⟩
  have hf : ContDiffOn ℝ ∞ f upperHalf := fun v hv => by
    obtain ⟨T, hT⟩ := hloc v hv
    have hev : f =ᶠ[𝓝 v] fun w => ∑ x ∈ T, φ x w := by
      filter_upwards [hT] with w hw
      exact finsum_eq_sum_of_support_subset _ fun x hx => hw x hx
    exact ((ContDiffAt.sum fun x _ => (contDiff_distBump _ hs0).contDiffAt).congr_of_eventuallyEq
      hev).contDiffWithinAt
  have hfnn : ∀ v, 0 ≤ f v := fun v => finsum_nonneg fun x => distBump_nonneg _ _ _
  have htr : ∀ (γ : Γ) (x : Γ × V) (p : UpperHalfSpace3),
      φ (γ * x.1, x.2) (γ • p).toEuclidean = φ x p.toEuclidean := fun γ x p => by
    simp only [φ, distBump_toEuclidean, mul_smul, dist_isometry_smul]
  have hfγ : ∀ (γ : Γ) (p : UpperHalfSpace3), f (γ • p).toEuclidean = f p.toEuclidean := by
    intro γ p
    show ∑ᶠ x, φ x (γ • p).toEuclidean = _
    rw [← finsum_comp_equiv ((Equiv.mulLeft γ).prodCongr (Equiv.refl V))]
    exact finsum_congr fun x => htr γ x p
  obtain ⟨ε, hε, hfε⟩ : ∃ ε > (0 : ℝ), ∀ p ∈ closedCoreRegion Γ g h, ε ≤ f p.toEuclidean := by
    obtain ⟨K, hK, hKc, hcovK⟩ := hD.exists_isCompact_closedCoreRegion
    rcases K.eq_empty_or_nonempty with rfl | hne
    · refine ⟨1, one_pos, fun p hp => ?_⟩
      obtain ⟨γ, hγ⟩ := hcovK p hp
      exact absurd hγ (notMem_empty _)
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne (hf.continuousOn.comp
      continuous_toEuclidean.continuousOn fun p _ => show 0 < p.toEuclidean 2 from p.height_pos)
    obtain ⟨x, hx⟩ := hcov q (hKc hq)
    refine ⟨f q.toEuclidean, ?_, fun p hp => ?_⟩
    · refine finsum_pos (fun y => distBump_nonneg _ _ _) ⟨x, distBump_pos hs0 hx⟩ ?_
      obtain ⟨T, hT⟩ := hloc q.toEuclidean q.height_pos
      exact T.finite_toSet.subset fun y hy => hT.self_of_nhds y hy
    · obtain ⟨γ, hγ⟩ := hcovK p hp
      exact (hfγ γ p) ▸ hmin hγ
  -- the sum, changed where it is below `ε`
  let F : ℝ → ℝ := fun u => u + (1 - Real.smoothTransition (u / ε))
  have hFpos : ∀ u, 0 ≤ u → 0 < F u := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · simp [F, Real.smoothTransition.zero_of_nonpos le_rfl]
    · have := Real.smoothTransition.le_one (u / ε)
      simp only [F]
      linarith
  have hF : ContDiff ℝ ∞ F :=
    contDiff_id.add (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)))
  let χ : Γ × V → Space → ℝ := fun x v => φ x v * (F (f v))⁻¹
  have hχsupp : ∀ x, tsupport (χ x) ⊆ tsupport (φ x) := fun x =>
    tsupport_mul_subset_left
  refine ⟨χ, ⟨fun x => contDiff_iff_contDiffAt.2 fun v => ?_,
    fun x v => mul_nonneg (distBump_nonneg _ _ _) (inv_nonneg.2 (hFpos _ (hfnn v)).le),
    fun x => IsCompact.of_isClosed_subset ((isCompact_closedBall _ _).image continuous_toEuclidean)
      (isClosed_tsupport _) ((hχsupp x).trans (hsupp x)),
    fun x => ((hχsupp x).trans (hsupp x)).trans (image_mono (closedBall_subset_ball hsr)),
    fun γ x p => by simp only [χ, htr, hfγ],
    fun K hK hKu => (hfin K hK hKu).subset fun x hx =>
      hx.mono (inter_subset_inter_left K (hχsupp x)),
    fun p hp => ?_⟩⟩
  · by_cases hv : v ∈ tsupport (χ x)
    · obtain ⟨q, -, rfl⟩ := hsupp x (hχsupp x hv)
      have hfat : ContDiffAt ℝ ∞ f q.toEuclidean := hf.contDiffAt
        ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds
          (show 0 < q.toEuclidean 2 from q.height_pos))
      exact (contDiff_distBump _ hs0).contDiffAt.mul
        ((hF.contDiffAt.comp _ hfat).inv (hFpos _ (hfnn _)).ne')
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hv)
  · have hFf : F (f p.toEuclidean) = f p.toEuclidean := by
      simp [F, Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (hfε p hp))]
    simp only [χ]
    rw [← finsum_mul, show ∑ᶠ x, φ x p.toEuclidean = f p.toEuclidean from rfl, hFf]
    exact mul_inv_cancel₀ (hε.trans_le (hfε p hp)).ne'

end IsCoreCover

end Canon

end
