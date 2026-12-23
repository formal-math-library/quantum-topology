import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure

/-!
# Fundamental domains of uniformizing groups

A group acting freely and properly discontinuously on hyperbolic three-space is countable and has
a measurable fundamental domain; all fundamental domains have the same measure, and this is at
most the measure of any set that meets every orbit.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped Pointwise

namespace Canon

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

instance (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    ContinuousConstSMul Γ UpperHalfSpace3 :=
  ⟨fun γ => γ.1.continuous⟩

namespace IsUniformizingGroup

variable (h : IsUniformizingGroup Γ X)

include h in
theorem countable : Countable Γ := by
  have := h.properlyDiscontinuous
  refine countable_univ_iff.1 ((countable_iUnion fun n : ℕ => Set.Finite.countable
    (finite_disjoint_inter_image (Γ := Γ) (K := {(default : UpperHalfSpace3)})
      (L := Metric.closedBall default n) isCompact_singleton
      (isCompact_closedBall _ _))).mono fun γ _ => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (dist (γ • (default : UpperHalfSpace3)) default)
  exact mem_iUnion.2 ⟨n, ⟨_, ⟨⟨default, rfl, rfl⟩, Metric.mem_closedBall.2 hn⟩⟩⟩

include h in
theorem exists_nhds_disjoint_smul (x : UpperHalfSpace3) :
    ∃ U : Set UpperHalfSpace3, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Γ, ∀ y ∈ U, γ • y ∈ U → γ = 1 := by
  have := h.properlyDiscontinuous
  obtain ⟨U, hU, hγ⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ x
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  exact ⟨V, hVo, hxV, fun γ y hy hy' => h.eq_one_of_smul_eq γ x
    (hγ γ ⟨γ • y, ⟨y, hVU hy, rfl⟩, hVU hy'⟩)⟩

include h in
/-- A uniformizing group has a measurable set that every orbit meets exactly once. -/
theorem exists_measurableSet_existsUnique :
    ∃ s : Set UpperHalfSpace3, MeasurableSet s ∧ ∀ x, ∃! γ : Γ, γ • x ∈ s := by
  classical
  have := h.countable
  choose U hUo hxU hU using h.exists_nhds_disjoint_smul
  obtain ⟨c, hc, hcover⟩ := TopologicalSpace.countable_cover_nhds
    fun x => (hUo x).mem_nhds (hxU x)
  have hne : c.Nonempty := by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · simp [eq_comm (a := (∅ : Set UpperHalfSpace3))] at hcover
    · exact hne
  obtain ⟨f, hf⟩ := hc.exists_eq_range hne
  set V : ℕ → Set UpperHalfSpace3 := fun n => U (f n) with hV
  have hcov : ∀ x, ∃ n, x ∈ V n := fun x => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover ▸ mem_univ x)
    obtain ⟨n, rfl⟩ := hf ▸ hy
    exact ⟨n, hxy⟩
  set s := ⋃ n, V n \ ⋃ m ∈ Finset.range n, ⋃ γ : Γ, (fun x => γ • x) ⁻¹' V m with hs
  have hmeas : MeasurableSet s :=
    .iUnion fun n => (hUo _).measurableSet.diff (.biUnion (Set.to_countable _) fun m _ =>
      .iUnion fun γ => ((hUo _).preimage (continuous_const_smul γ)).measurableSet)
  refine ⟨s, hmeas, fun x => ?_⟩
  have hex : ∃ n, ∃ γ : Γ, γ • x ∈ V n := by
    obtain ⟨n, hn⟩ := hcov x
    exact ⟨n, 1, by rwa [one_smul]⟩
  obtain ⟨γ, hγ⟩ := Nat.find_spec hex
  refine ⟨γ, mem_iUnion.2 ⟨Nat.find hex, hγ, ?_⟩, fun δ hδ => ?_⟩
  · simp only [mem_iUnion, mem_preimage, Finset.mem_range, not_exists]
    intro m hm δ hδ
    exact Nat.find_min hex hm ⟨δ * γ, by rwa [mul_smul]⟩
  · obtain ⟨n, hn, hmin⟩ := mem_iUnion.1 hδ
    simp only [mem_iUnion, mem_preimage, Finset.mem_range, not_exists] at hmin
    rcases lt_trichotomy n (Nat.find hex) with hlt | rfl | hgt
    · exact absurd ⟨δ, hn⟩ (Nat.find_min hex hlt)
    · have := hU (f (Nat.find hex)) (δ * γ⁻¹) (γ • x) hγ (by rwa [mul_smul, inv_smul_smul])
      rwa [mul_inv_eq_one] at this
    · exact absurd (by rwa [mul_smul, inv_smul_smul] : (γ * δ⁻¹) • (δ • x) ∈ V (Nat.find hex))
        (hmin _ hgt (γ * δ⁻¹))

include h in
/-- A uniformizing group has a measurable set of representatives of its orbits. -/
theorem exists_isFundamentalDomain :
    ∃ s : Set UpperHalfSpace3, MeasurableSet s ∧
      IsFundamentalDomain Γ s hyperbolicMeasure := by
  obtain ⟨s, hm, hs⟩ := h.exists_measurableSet_existsUnique
  exact ⟨s, hm, .mk' hm.nullMeasurableSet hs⟩

include h in
/-- All fundamental domains of a uniformizing group have the same measure. -/
theorem measure_eq {s t : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
    (ht : IsFundamentalDomain Γ t hyperbolicMeasure) :
    hyperbolicMeasure s = hyperbolicMeasure t := by
  have := h.countable
  exact hs.measure_eq ht

include h in
/-- A fundamental domain is no larger than a set that meets almost every orbit. -/
theorem measure_le {s A : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
    (hA : ∀ x, ∃ γ : Γ, γ • x ∈ A) :
    hyperbolicMeasure s ≤ hyperbolicMeasure A := by
  have := h.countable
  rw [hs.measure_eq_tsum A]
  refine le_trans (measure_mono fun x hx => ?_) (measure_iUnion_le _)
  obtain ⟨γ, hγ⟩ := hA x
  exact mem_iUnion.2 ⟨γ⁻¹, ⟨γ • x, hγ, inv_smul_smul _ _⟩, hx⟩

include h in
/-- A space with a complete hyperbolic structure has a volume, or all fundamental domains of the
uniformizing group have infinite measure. -/
theorem hasHyperbolicVolume_or_measure_eq_top :
    (∃ v, HasHyperbolicVolume X v) ∨
      ∀ s, IsFundamentalDomain Γ s hyperbolicMeasure → hyperbolicMeasure s = ⊤ := by
  obtain ⟨s, _, hs⟩ := h.exists_isFundamentalDomain
  by_cases htop : hyperbolicMeasure s = ⊤
  · exact Or.inr fun t ht => by rw [h.measure_eq ht hs, htop]
  · exact Or.inl ⟨(hyperbolicMeasure s).toReal, ENNReal.toReal_nonneg, Γ, h, s, hs,
      (ENNReal.ofReal_toReal htop).symm⟩

end IsUniformizingGroup

end Canon
