import Canon.Lemmas.CassonGordon.Pairing.CornerEnds
import Canon.Published3.Topology.IsolatedFixedPoints

/-!
# Locally linear actions with isolated fixed points

The proofs on Casson–Gordon invariants mark finitely many points of a 4-manifold, with disjoint
smooth charts around them, and consider actions that fix these points, are orthogonal in the charts
and free elsewhere. An action has this form, for a suitable atlas of the manifold, exactly when it
is locally linear with finitely many isolated fixed points.

## Main results

* `Published3.Links.IsolatedFixedPoints.isLocallyLinearWithFixedPoints_of_isCornerAction`
* `Published3.Links.IsolatedFixedPoints.isLocallyLinearWithFixedPoints_iff`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.IsolatedFixedPoints

/-- The model of the charts. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {G P : Type} [Group G] [TopologicalSpace P] [MulAction G P]

/-- Finitely many isolated fixed points of a locally linear action have disjoint invariant charts in
which the action is orthogonal and which map onto one and the same ball. -/
theorem exists_charts [T2Space P] {n : ℕ} {S : Set P} (hS : S.Finite)
    (h : IsLocallyLinearWithFixedPoints G n S) :
    ∃ (c : S → OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin n)))
      (R : S → G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (r : ℝ), 0 < r ∧
      (∀ q, (q : P) ∈ (c q).source ∧ c q q = 0 ∧ (c q).target = ball 0 r) ∧
      (Pairwise fun q q' => Disjoint (c q).source (c q').source) ∧
      ∀ g q, ∀ x ∈ (c q).source, g • x ∈ (c q).source ∧ c q (g • x) = R q g (c q x) := by
  have := hS.to_subtype
  obtain ⟨U, hU, hd⟩ := hS.t2_separation
  choose e R hp h0 hR using fun q : S => h.linear q q.2
  have hq (q : S) : (q : P) ∈ (e q).source := (hp q ▸ mem_singleton (q : P) :).1
  have hnhds : (⋂ q, (e q).target ∩ (e q).symm ⁻¹' U q) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    refine Filter.iInter_mem.2 fun q => ?_
    have ht : (0 : EuclideanSpace ℝ (Fin n)) ∈ (e q).target := h0 q ▸ (e q).map_source (hq q)
    refine ((e q).isOpen_inter_preimage_symm (hU q).2).mem_nhds ⟨ht, ?_⟩
    rw [mem_preimage, ← h0 q, (e q).left_inv (hq q)]
    exact (hU q).1
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  let c (q : S) := (e q).trans (OpenPartialHomeomorph.ofSet (ball 0 r) isOpen_ball)
  have hsource (q : S) (x : P) : x ∈ (c q).source ↔ x ∈ (e q).source ∧ e q x ∈ ball 0 r := by
    simp [c]
  refine ⟨c, R, r, hr, fun q => ⟨(hsource q q).2 ⟨hq q, h0 q ▸ mem_ball_self hr⟩, h0 q, ?_⟩, ?_, ?_⟩
  · ext y
    have : y ∈ ball 0 r → y ∈ (e q).target := fun hy => (mem_iInter.1 (hsub hy) q).1
    simpa [c] using this
  · intro q q' hne
    have hsU (q : S) : (c q).source ⊆ U q := fun x hx => by
      obtain ⟨hx, hb⟩ := (hsource q x).1 hx
      have := (mem_iInter.1 (hsub hb) q).2
      rwa [mem_preimage, (e q).left_inv hx] at this
    exact (hd q.2 q'.2 fun h => hne (Subtype.ext h)).mono (hsU q) (hsU q')
  · intro g q x hx
    obtain ⟨hx, hb⟩ := (hsource q x).1 hx
    obtain ⟨h1, h2⟩ := hR q g x hx
    refine ⟨(hsource q _).2 ⟨h1, ?_⟩, h2⟩
    rw [mem_ball_zero_iff] at hb ⊢
    rwa [h2, LinearIsometryEquiv.norm_map]

/-- Disjoint charts of a topological manifold are smooth for a suitable atlas. -/
theorem exists_chartedSpace [ChartedSpace E4 P] {ι : Type} (c : ι → OpenPartialHomeomorph P E4)
    (hc : Pairwise fun q q' => Disjoint (c q).source (c q').source) :
    ∃ _ : ChartedSpace E4 P, ∀ q, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (c q) (c q).source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (c q).symm (c q).target := by
  classical
  let f : P → OpenPartialHomeomorph P E4 := fun x =>
    if h : ∃ q, x ∈ (c q).source then c h.choose else chartAt E4 x
  have hf {q : ι} {x : P} (hx : x ∈ (c q).source) : f x = c q := by
    have h : ∃ q, x ∈ (c q).source := ⟨q, hx⟩
    have e : h.choose = q := by
      by_contra hne
      exact disjoint_left.1 (hc hne) h.choose_spec hx
    simp only [f, dif_pos h, e]
  let A : ChartedSpace E4 P :=
    { atlas := range f
      chartAt := f
      mem_chart_source := fun x => by
        by_cases h : ∃ q, x ∈ (c q).source
        · simp only [f, dif_pos h]
          exact h.choose_spec
        · simp only [f, dif_neg h]
          exact mem_chart_source E4 x
      chart_mem_atlas := mem_range_self }
  have hA {q : ι} {x : P} (hx : x ∈ (c q).source) : A.chartAt x = c q := hf hx
  have hid {q : ι} {y : E4} (hy : y ∈ (c q).target) :
      ContDiffWithinAt ℝ ∞ (c q ∘ (c q).symm) univ y :=
    (contDiffAt_id.congr_of_eventuallyEq <| Filter.eventually_of_mem
      ((c q).open_target.mem_nhds hy) fun z hz => (c q).right_inv hz).contDiffWithinAt
  refine ⟨A, fun q => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_iff.2 ⟨(c q).continuousAt hx, ?_⟩)
    simp only [mfld_simps, hA hx, chartAt_self_eq]
    exact hid ((c q).map_source hx)
  · refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_iff.2 ⟨(c q).continuousAt_symm hy, ?_⟩)
    simp only [mfld_simps, hA ((c q).map_target hy), chartAt_self_eq]
    exact hid hy

/-- A continuous action that fixes the marked points of a 4-manifold, is orthogonal in their charts
and free elsewhere is locally linear, and the marked points are its isolated fixed points. -/
theorem isLocallyLinearWithFixedPoints_of_isCornerAction {Γ G ι : Type} [CommGroup Γ]
    [MulAction Γ P] [CommGroup G] [MulAction G P] [ChartedSpace E4 P]
    {C : CassonGordon.CornerData Γ P ι} {R : ι → G →* (E4 ≃ₗᵢ[ℝ] E4)} (hC : C.IsCornerAction R)
    (h : ∀ g : G, Continuous fun x : P => g • x) :
    IsLocallyLinearWithFixedPoints G 4 (range C.centre) := by
  refine ⟨h, ?_, fun x hx g => hC.free g x hx⟩
  rintro _ ⟨q, rfl⟩
  refine ⟨C.chart q, R q, Subset.antisymm ?_ ?_, C.chart_centre q,
    fun g y hy => ⟨hC.smul_mem g q y hy, hC.chart_smul g q y hy⟩⟩
  · rintro _ ⟨hx, q', rfl⟩
    by_contra hne
    exact disjoint_left.1 (C.disjoint fun e => hne (congrArg C.centre e)) (C.centre_mem q') hx
  · exact singleton_subset_iff.2 ⟨C.centre_mem q, mem_range_self q⟩

/-- **Corner actions are the locally linear actions with finitely many isolated fixed points.** Let
the group `G` act continuously on the Hausdorff topological 4-manifold `P`. The action is locally
linear with the finite set `S` of isolated fixed points exactly when, for a suitable atlas of `P`
and disjoint charts at the points of `S`, it fixes these points, is orthogonal in the charts and is
free elsewhere. -/
theorem isLocallyLinearWithFixedPoints_iff {G : Type} [CommGroup G] [MulAction G P] [T2Space P]
    [ChartedSpace E4 P] {S : Set P} (hS : S.Finite) (hG : ∀ g : G, Continuous fun x : P => g • x) :
    IsLocallyLinearWithFixedPoints G 4 S ↔
      ∃ (ι : Type) (_ : ChartedSpace E4 P) (C : CassonGordon.CornerData (⊥ : Subgroup G) P ι)
        (R : ι → G →* (E4 ≃ₗᵢ[ℝ] E4)), range C.centre = S ∧ C.IsCornerAction R := by
  constructor
  · intro h
    obtain ⟨c, R, r, hr, hc, hd, hR⟩ := exists_charts hS h
    obtain ⟨A, hA⟩ := exists_chartedSpace c hd
    have h1 (g : (⊥ : Subgroup G)) (x : P) : g • x = x := by
      rw [Subsingleton.elim g 1, one_smul]
    refine ⟨S, A, ?_, R, ?_⟩
    · exact
      { chart := c
        contMDiffOn_chart := fun q => (hA q).1
        contMDiffOn_symm := fun q => (hA q).2
        rot := 1
        centre := Subtype.val
        centre_mem := fun q => (hc q).1
        chart_centre := fun q => (hc q).2.1
        smul_mem := fun g q x hx => (h1 g x).symm ▸ hx
        chart_smul := fun g q x _ => congrArg (c q) (h1 g x)
        disjoint := hd
        radius := r / 2
        radius_pos := half_pos hr
        closedBall_subset := fun q => (hc q).2.2 ▸ closedBall_subset_ball (half_lt_self hr)
        free := fun g _ _ _ => Subsingleton.elim g 1 }
    · exact ⟨Subtype.range_coe, fun g q x hx => (hR g q x hx).1, fun g q x hx => (hR g q x hx).2,
        fun g x hx => h.free x (by rwa [Subtype.range_coe] at hx) g⟩
  · rintro ⟨ι, A, C, R, rfl, hC⟩
    exact isLocallyLinearWithFixedPoints_of_isCornerAction hC hG

end Published3.Links.IsolatedFixedPoints
