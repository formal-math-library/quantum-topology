/-
Small smooth simplices of framed curves lift.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Atlas
import Canon.Lemmas.StableMappingClass.Recon.Framed.Trivialisation
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.CycleLift
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.LiftExistence

/-!
# Small smooth simplices lift

The space of framed curves is a manifold covered by framed charts over bases of trivialisations.
A smooth simplex inside one of them is read there by smooth parameters and scalars, so it lifts
after the squash for all small radii, and finitely many of them for one radius.

## Main results

* `StableMappingClass.Recon.hasSmallLifts`: small simplices lift.
-/

open Set Filter Topology Function HigherBord StableMappingClass.Moduli Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- The classes of a framed chart over the base of a trivialisation. -/
def FramedChart.trivialised (c : FramedChart g n d) {b₀ : BallBase d}
    (T : FibreTrivialisation c.family b₀) : Set (FramedModuli g n) :=
  (fun q => q.2 • c.framing.classMap q.1) '' {q ∈ c.domain | (q.1 : Fin d → ℂ) ∈ T.base}

/-- They form an open set. -/
theorem FramedChart.isOpen_trivialised (c : FramedChart g n d) {b₀ : BallBase d}
    (T : FibreTrivialisation c.family b₀) : IsOpen (c.trivialised T) := by
  have h : IsOpen {q : c.domain | (q.1.1 : Fin d → ℂ) ∈ T.base} :=
    T.isOpen_base.preimage (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))
  convert c.isOpenEmbedding.isOpenMap _ h using 1
  ext x
  constructor
  · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
    exact ⟨⟨q, hq⟩, hb, rfl⟩
  · rintro ⟨⟨q, hq⟩, hb, rfl⟩
    exact ⟨q, ⟨hq, hb⟩, rfl⟩

/-- Every framed curve is in one of them. -/
theorem exists_mem_trivialised (hn : 0 < n) (hg : 2 < 2 * g + n) (x : FramedModuli g n) :
    ∃ (c : FramedChart g n (3 * g + n - 3)) (b₀ : BallBase (3 * g + n - 3))
      (T : FibreTrivialisation c.family b₀), x ∈ c.trivialised T := by
  obtain ⟨c, hc⟩ := exists_mem_chart_source hn hg x
  rw [c.chart_source] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  obtain ⟨T⟩ := c.family.exists_fibreTrivialisation q.1
  exact ⟨c, q.1, T, q, ⟨hq, T.mem_base⟩, rfl⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] {o' : Manifold.Orientation (𝓡 2) X}
  {κ : QuantumRep.Capping S X n} {g₀ : MetricField X} {l : ℕ}

/-- **A smooth simplex in a trivialised chart lifts for small radii.** -/
theorem exists_isLift_of_range_subset (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hX : Surface.IsOfType X g 0 0)
    (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
      IsMetricFamilyOn (univ : Set P) fun _ => g₀)
    {K : Set (FramedModuli g n)} (μ : MarkCoordinates (3 * g + n - 3) K)
    (c : FramedChart g n (3 * g + n - 3)) {b₀ : BallBase (3 * g + n - 3)}
    (T : FibreTrivialisation c.family b₀) :
    letI := framedChartedSpace hn hg
    ∀ σ : SmoothSimplex (𝓡 (framedDim (3 * g + n - 3) n)) (FramedModuli g n) l,
      range σ.1 ⊆ c.trivialised T → range σ.1 ⊆ K →
      ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r < r₀ → ∃ γ, IsLift o' κ μ
        (fun j z => discModel o' (κ.disc j) (discSquash r z)) g₀ (squashFamily σ.1) γ := by
  let := framedChartedSpace hn hg
  have := isManifold_framedModuli hn hg
  intro σ hσ hσK
  obtain ⟨U₀, F, hU₀, hsub, hF, hFσ⟩ := σ.2
  -- the parameters and scalars of a class in the chart
  have : Nonempty (BallBase (3 * g + n - 3) × (Fin n → ℂˣ)) := ⟨(b₀, 1)⟩
  set cls := fun q : BallBase (3 * g + n - 3) × (Fin n → ℂˣ) => q.2 • c.framing.classMap q.1
  set sel := invFunOn cls c.domain
  have hsel : ∀ q ∈ c.domain, sel (cls q) = q := fun q hq => by
    have h : ∃ q' ∈ c.domain, cls q' = cls q := ⟨q, hq, rfl⟩
    exact congrArg Subtype.val (c.isOpenEmbedding.injective
      (a₁ := ⟨_, invFunOn_mem h⟩) (a₂ := ⟨q, hq⟩) (invFunOn_eq h))
  set U := U₀ ∩ F ⁻¹' c.trivialised T
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hU₀ (c.isOpen_trivialised T)
  have hUs : stdSimplex ℝ (Fin (l + 1)) ⊆ U := fun p hp =>
    ⟨hsub hp, by
      rw [mem_preimage, show F p = σ.1 ⟨p, hp⟩ from hFσ ⟨p, hp⟩]
      exact hσ (mem_range_self _)⟩
  have hq : ∀ p ∈ U, sel (F p) ∈ c.domain ∧ ((sel (F p)).1 : Fin _ → ℂ) ∈ T.base ∧
      cls (sel (F p)) = F p := fun p hp => by
    obtain ⟨q, ⟨hqd, hqb⟩, hqp⟩ := hp.2
    rw [← hqp, hsel q hqd]
    exact ⟨hqd, hqb, rfl⟩
  have hsrc : MapsTo F U c.chart.source := fun p hp => by
    rw [c.chart_source]
    exact ⟨_, (hq p hp).1, (hq p hp).2.2⟩
  have hpar : ∀ p ∈ U, framedParams (sel (F p)) =
      (framedModel (3 * g + n - 3) n).symm (c.chart (F p)) := fun p hp => by
    conv_rhs => rw [← (hq p hp).2.2, c.chart_smul_classMap (hq p hp).1]
    simp
  have hsm : ContDiffOn ℝ ∞ (fun p => framedParams (sel (F p))) U := by
    refine ((framedModel (3 * g + n - 3) n).symm.contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 ((c.contMDiffOn_chart hn hg).comp
        (hF.mono inter_subset_left) hsrc))).congr fun p hp => hpar p hp
  obtain ⟨r₀, hr₀, hlift⟩ := exists_isLift o' κ μ hX (hg₀ _) c.isHolomorphic c.isOpen_domain
    c.isOpenEmbedding T hU hUs (c := fun p => (sel (F p)).1) (t := fun p => (sel (F p)).2)
    hsm.fst hsm.snd (fun p hp => (hq p hp).2.1) (fun p hp => (hq p (hUs hp)).1)
    (fun p hp => by
      change cls (sel (F p)) ∈ K
      rw [(hq p (hUs hp)).2.2, show F p = σ.1 ⟨p, hp⟩ from hFσ ⟨p, hp⟩]
      exact hσK (mem_range_self _))
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  obtain ⟨γ, hγ⟩ := hlift r hr hrr
  refine ⟨γ, ?_⟩
  convert hγ using 1
  funext s
  exact (hFσ _).symm.trans (hq _ (hUs (simplexSquash_mem s.1))).2.2.symm

/-- **Small smooth simplices of framed curves lift**, given coordinates at the marks near compact
sets. -/
theorem hasSmallLifts (hn : 0 < n) (hg : 2 < 2 * g + n) (hX : Surface.IsOfType X g 0 0)
    (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
      IsMetricFamilyOn (univ : Set P) fun _ => g₀)
    (hμ : ∀ K : Set (FramedModuli g n), IsCompact K →
      Nonempty (MarkCoordinates (3 * g + n - 3) K)) :
    letI := framedChartedSpace hn hg
    HasSmallLifts o' κ g₀ g (3 * g + n - 3) (framedDim (3 * g + n - 3) n) := by
  let := framedChartedSpace hn hg
  have : LocallyCompactSpace (FramedModuli g n) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (framedDim (3 * g + n - 3) n))) _
  intro K' hK'
  obtain ⟨K, hK, hK'K⟩ := exists_compact_superset hK'
  obtain ⟨μ⟩ := hμ K hK
  refine ⟨K, μ, interior K, {V | ∃ (c : FramedChart g n (3 * g + n - 3))
    (b₀ : BallBase (3 * g + n - 3)) (T : FibreTrivialisation c.family b₀), c.trivialised T = V},
    isOpen_interior, hK'K, interior_subset, fun x _ => ?_, fun l s hs => ?_⟩
  · obtain ⟨c, b₀, T, hx⟩ := exists_mem_trivialised hn hg x
    exact ⟨_, ⟨c, b₀, T, rfl⟩, (c.isOpen_trivialised T).mem_nhds hx⟩
  have hr : ∀ σ : s, ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r < r₀ → ∃ γ, IsLift o' κ μ
      (fun j z => discModel o' (κ.disc j) (discSquash r z)) g₀ (squashFamily σ.1.1) γ := fun σ => by
    obtain ⟨hσK, -, ⟨c, b₀, T, rfl⟩, hσ⟩ := hs σ.1 σ.2
    exact exists_isLift_of_range_subset hn hg hX hg₀ μ c T σ.1 hσ (hσK.trans interior_subset)
  choose r₀ hr₀ hlift using hr
  obtain ⟨r, hrmin, hr⟩ : ∃ r : ℝ, (∀ σ : s, r < r₀ σ) ∧ 0 < r :=
    ((eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun σ =>
      nhdsWithin_le_nhds (Iio_mem_nhds (hr₀ σ))).and self_mem_nhdsWithin |>.exists
  exact ⟨fun j z => discModel o' (κ.disc j) (discSquash r z), fun j => by simp, fun j =>
    ⟨_, ((discModel o' (κ.disc j) : Plane →L[ℝ] ℂ).hasFDerivAt).comp (0 : Plane)
      (hasFDerivAt_discSquash_zero hr), discModel_planeBasis o' (κ.disc j)⟩, fun σ hσ =>
    hlift ⟨σ, hσ⟩ r hr (hrmin ⟨σ, hσ⟩)⟩

end StableMappingClass.Recon
