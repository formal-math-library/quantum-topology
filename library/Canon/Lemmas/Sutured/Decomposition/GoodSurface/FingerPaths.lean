/-
The regions through which fingers are pushed, and one step of a lane between walls.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneRegions
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Sides

/-!
# One step of a finger

A lane that has met the walls for the last time at `p₀` continues through a region off the walls
and the surface to a given wall of a collar, when the region is entered after `p₀`, misses the
lane so far and lies on one side of the wall.  The regions are the parts of sign `σ` without the
annuli and the open halves of the annuli, each without the surface.

## Main results

* `Sutured.GoodSurface.exists_joinedIn_between`: a path between two walls has a point between.
* `Sutured.GoodSurface.exists_lane_step`: the step.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

/-- A path inside `Ω` and its two ends passes a point of `Ω` between them. -/
theorem exists_joinedIn_between {X : Type*} [TopologicalSpace X] [T1Space X] {Ω : Set X} {a b : X}
    (hab : a ≠ b) (h : JoinedIn (Ω ∪ {a, b}) a b) :
    ∃ c ∈ Ω, JoinedIn (Ω ∪ {a}) c a ∧ JoinedIn (Ω ∪ {b}) c b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨t₁, ht₁, hmin⟩ := (isClosed_singleton.preimage c.continuous).isCompact.exists_isLeast
    (s := c ⁻¹' {b}) ⟨1, c.target⟩
  obtain ⟨t₀, ⟨ht₀, ht₀'⟩, hmax⟩ :=
    ((isClosed_singleton.preimage c.continuous).inter isClosed_Iic).isCompact.exists_isGreatest
      (s := c ⁻¹' {a} ∩ Iic t₁) ⟨0, c.source, t₁.2.1⟩
  have hlt : (t₀ : ℝ) < t₁ := lt_of_le_of_ne ht₀' fun h => hab
    ((show c t₀ = a from ht₀).symm.trans ((congrArg c (Subtype.ext h)).trans ht₁))
  have key : ∀ τ : ℝ, (t₀ : ℝ) < τ → τ < t₁ → c.extend τ ∈ Ω := by
    intro τ h1 h2
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨t₀.2.1.trans h1.le, h2.le.trans t₁.2.2⟩
    rw [Path.extend_apply _ hτ]
    rcases hc ⟨τ, hτ⟩ with h | h | h
    · exact h
    · exact absurd (hmax (a := ⟨τ, hτ⟩) ⟨h, h2.le⟩) (not_le.2 h1)
    · exact absurd (hmin (a := ⟨τ, hτ⟩) h) (not_le.2 h2)
  have hm : c.extend (((t₀ : ℝ) + t₁) / 2) ∈ Ω := key _ (by linarith) (by linarith)
  refine ⟨_, hm, JoinedIn.ofLine
    (f := fun s => c.extend ((1 - s) * (((t₀ : ℝ) + t₁) / 2) + s * t₀)) ?_ (by simp)
    (by simpa [Path.extend_apply _ t₀.2] using ht₀) ?_, JoinedIn.ofLine
    (f := fun s => c.extend ((1 - s) * (((t₀ : ℝ) + t₁) / 2) + s * t₁)) ?_ (by simp)
    (by simpa [Path.extend_apply _ t₁.2] using ht₁) ?_⟩
  · exact (c.continuous_extend.comp (by fun_prop)).continuousOn
  · rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with h | rfl
    · exact Or.inl (key _ (by nlinarith [hs.1]) (by nlinarith [hs.1]))
    · exact Or.inr (by simpa [Path.extend_apply _ t₀.2] using ht₀)
  · exact (c.continuous_extend.comp (by fun_prop)).continuousOn
  · rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with h | rfl
    · exact Or.inl (key _ (by nlinarith [hs.1]) (by nlinarith [hs.1]))
    · exact Or.inr (by simpa [Path.extend_apply _ t₁.2] using ht₁)

section Box

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A box turned upside down is a box. -/
theorem IsBox.comp_reflect [IsManifold (𝓡∂ 3) ∞ M] {B : EuclideanHalfSpace 3 → M} (hB : IsBox B) :
    IsBox (B ∘ reflect) where
  isOpenEmbedding := hB.isOpenEmbedding.comp reflect.toHomeomorph.isOpenEmbedding
  contMDiff := hB.contMDiff.comp reflect.contMDiff
  bijective x := by
    rw [mfderiv_comp x (hB.contMDiff.mdifferentiable (by simp) _)
      (reflect.contMDiff.mdifferentiable (by simp) _)]
    exact (hB.bijective _).comp
      ((reflect.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  boundary x hx := hB.boundary _ (by simp [reflect_apply, hx])

end Box

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

theorem collar_mem_annuli_iff {i : Fin γ.numAnnuli} {p : Circle × ℝ} :
    γ.collar i p ∈ γ.annuli ↔ |p.2| ≤ 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, abs_le.1 h, rfl⟩⟩
  obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (γ.collar_disjoint hne) ⟨q, he⟩ (mem_range_self p)
  exact (γ.collar_isEmbedding j).injective he ▸ abs_le.2 hq

theorem collar_mem_closedHalf_iff {i : Fin γ.numAnnuli} {σ : ℤˣ} {p : Circle × ℝ} :
    γ.collar i p ∈ closedHalf γ i σ ↔
      0 ≤ ((σ : ℤ) : ℝ) * p.2 ∧ ((σ : ℤ) : ℝ) * p.2 ≤ 1 :=
  (γ.collar_isEmbedding i).injective.mem_set_image

variable (S : DecomposingSurface γ)

/-- A part without the annuli and the surface is off the walls. -/
theorem part_sdiff_subset (σ : ℤˣ) :
    signedPart γ σ \ (γ.annuli ∪ S.carrier) ⊆ (𝓡∂ 3).boundary M \ walls S := by
  rintro q ⟨hq, hn⟩
  refine ⟨signedPart_subset_boundary σ hq, ?_⟩
  rintro (h | h)
  · exact hn (Or.inr h)
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
    refine hn (Or.inl (collar_mem_annuli_iff.2 ?_))
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with h | h | h <;> norm_num [h]

/-- An open half of an annulus without the surface is off the walls. -/
theorem openHalf_sdiff_subset (i : Fin γ.numAnnuli) (σ : ℤˣ) :
    openHalf γ i σ \ S.carrier ⊆ (𝓡∂ 3).boundary M \ walls S := by
  rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
  refine ⟨γ.collar_subset i (mem_range_self p), fun h => ?_⟩
  have h' := (mem_walls_collar_iff S hn).1 h
  simp only [mem_insert_iff, mem_singleton_iff] at h'
  rcases Int.units_eq_one_or σ with rfl | rfl <;> obtain ⟨h1, h2⟩ := hp <;>
    push_cast at h1 h2 <;> rcases h' with h | h | h <;> linarith

/-- Off the walls a connected set that meets a part stays in it. -/
theorem subset_signedPart (hT : γ.tori = ∅) (σ : ℤˣ) {P : Set M} (hP : IsPreconnected P)
    (hPb : P ⊆ (𝓡∂ 3).boundary M \ walls S) (hne : (P ∩ signedPart γ σ).Nonempty) :
    P ⊆ signedPart γ σ := by
  refine (subset_of_closed_parts S (v := signedPart γ (-σ) ∪ γ.annuli) (isClosed_signedPart σ)
    ((isClosed_signedPart (-σ)).union isClosed_annuli) ?_ ?_ hP hPb hne).1
  · rw [γ.boundary_eq, hT, union_empty]
    rintro q (h | h)
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases h with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inl (by simpa using h)
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨j, p, Ioo_subset_Icc_self hp, rfl⟩))
  · rintro q ⟨hq, h | h⟩
    · refine absurd (show q ∈ γ.rPlus ∩ γ.rMinus from ?_)
        (by rw [γ.disjoint_rPlus_rMinus.inter_eq]; exact notMem_empty q)
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact ⟨by simpa using hq, by simpa using h⟩
      · exact ⟨by simpa using h, by simpa using hq⟩
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
      refine edge_mem_walls S ?_
      rw [collar_mem_signedPart_iff] at hq
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at hq
      · exact Or.inr (Or.inr (by linarith [hp.2]))
      · exact Or.inl (by linarith [hp.1])

/-- Off the walls a connected set that meets a closed half of an annulus stays in it. -/
theorem subset_closedHalf (hT : γ.tori = ∅) (i : Fin γ.numAnnuli) (σ : ℤˣ) {P : Set M}
    (hP : IsPreconnected P) (hPb : P ⊆ (𝓡∂ 3).boundary M \ walls S)
    (hne : (P ∩ closedHalf γ i σ).Nonempty) : P ⊆ closedHalf γ i σ := by
  refine (subset_of_closed_parts S (isClosed_closedHalf i σ) (isClosed_offHalf i σ) ?_ ?_ hP hPb
    hne).1
  · rw [γ.boundary_eq, hT, union_empty]
    rintro q (h | h)
    · exact Or.inr (Or.inl (Or.inl h))
    · obtain ⟨j, ⟨w, t⟩, hp, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i with rfl | hji
      · have hp1 : -1 < t := hp.1
        have hp2 : t < 1 := hp.2
        rcases le_total 0 (((σ : ℤ) : ℝ) * t) with h | h
        · refine Or.inl (collar_mem_closedHalf_iff.2 ⟨h, ?_⟩)
          rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> linarith
        · refine Or.inr (Or.inl (Or.inr (collar_mem_closedHalf_iff.2 ?_)))
          rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h ⊢ <;>
            constructor <;> linarith
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, (w, t), Ioo_subset_Icc_self hp, rfl⟩))
  · rintro _ ⟨⟨⟨w, t⟩, ⟨ht0, ht1⟩, rfl⟩, (h | h) | h⟩ <;> simp only at ht0 ht1
    · refine edge_mem_walls S ?_
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases h with h | h
      · rw [γ.mem_rPlus_iff] at h
        rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at ht0 ht1 <;>
          exact Or.inr (Or.inr (by linarith))
      · rw [γ.mem_rMinus_iff] at h
        rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at ht0 ht1 <;>
          exact Or.inl (by linarith)
    · refine edge_mem_walls S ?_
      rw [collar_mem_closedHalf_iff] at h
      simp only [mem_insert_iff, mem_singleton_iff]
      obtain ⟨h0, -⟩ := h
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h0 ht0 <;>
        exact Or.inr (Or.inl (by linarith))
    · obtain ⟨⟨j, hji⟩, p, -, he⟩ := mem_iUnion.1 h
      exact (disjoint_left.1 (γ.collar_disjoint hji) ⟨p, he⟩ (mem_range_self _)).elim

/-- **One step:** the lane continues to the height `c` of the collar `i`, entered at speed `s`. -/
theorem exists_lane_step {L : EuclideanHalfSpace 3 → M} {A p₀ e : ℝ} (hA : A ≤ p₀) (he : 0 < e)
    (hL : IsLaneOn L A (p₀ + e))
    (hseg : ∀ v ∈ Icc A (p₀ + e), L (point 0 0 v) ∈ walls S → v ≤ p₀) {i : Fin γ.numAnnuli}
    {z : Circle} {c s : ℝ} (hc : c ∈ ({-1, 0, 1} : Set ℝ)) (hs : s = 1 ∨ s = -1)
    (hoff : γ.collar i (z, c) ∉ S.carrier) {Ω : Set M} (hΩ : Ω ⊆ (𝓡∂ 3).boundary M \ walls S)
    (hΩL : ∀ v ∈ Icc A p₀, L (point 0 0 v) ∉ Ω ∪ {γ.collar i (z, c)})
    (hside : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w, γ.collar i (w, c + s * t) ∉ S.carrier →
      (γ.collar i (w, c + s * t) ∈ Ω ↔ t < 0))
    (hjoin : ∀ᶠ v in 𝓝[>] p₀, L (point 0 0 v) ∈ Ω ∧
      JoinedIn (Ω ∪ {γ.collar i (z, c)}) (L (point 0 0 v)) (γ.collar i (z, c))) :
    ∃ (L' : EuclideanHalfSpace 3 → M) (p₁ η : ℝ) (ζ : ℝ → Circle), p₀ < p₁ ∧ 0 < η ∧ η < 1 ∧
      IsLaneOn L' A (p₁ + η) ∧ (∀ v ∈ Icc A p₀, L' =ᶠ[𝓝 (point 0 0 v)] L) ∧
      (∀ᶠ x in 𝓝 (point 0 0 p₁),
        x.1 0 = 0 → L' x = γ.collar i (ζ (x.1 1), c + s * (x.1 2 - p₁))) ∧
      γ.collar i (ζ 0, c) ∉ S.carrier ∧
      (∀ v, p₁ ≤ v → v ≤ p₁ + η → L' (point 0 0 v) = γ.collar i (ζ 0, c + s * (v - p₁))) ∧
      ∀ v ∈ Ioc p₀ (p₁ + η), L' (point 0 0 v) ∈ walls S → v = p₁ := by
  obtain ⟨B, ξ, hB, hξ, hform⟩ := exists_wallBox (γ := γ) i z c hs
  have hB0 : B (point 0 0 0) = γ.collar i (z, c) := by
    simpa [hξ] using hform (point 0 0 0) (by simp)
  have hcont : Continuous fun q : ℝ × ℝ => B (point 0 q.1 q.2) :=
    hB.contMDiff.continuous.comp (continuous_point.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have hnoff : ∀ᶠ q : ℝ × ℝ in 𝓝 0, B (point 0 q.1 q.2) ∉ S.carrier := by
    exact hcont.continuousAt.preimage_mem_nhds ((isClosed_carrier S).isOpen_compl.mem_nhds
      (x := B (point 0 (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2)) (by rw [mem_compl_iff]; exact hB0 ▸ hoff))
  have hsq : ∀ q : ℝ × ℝ, B (point 0 q.1 q.2) = γ.collar i (ξ q.1, c + s * q.2) := fun q => by
    simpa using hform (point 0 q.1 q.2) (by simp)
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 0, (B (point 0 q.1 q.2) ∈ Ω ↔ q.2 < 0) := by
    filter_upwards [hnoff, (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually hside] with q h1 h2
    rw [hsq] at h1 ⊢
    exact h2 _ h1
  obtain ⟨r, hr, hrq⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnoff
  have hne : ∀ v ∈ Icc A (p₀ + e), L (point 0 0 v) ≠ B (point 0 0 0) := fun v hv h => by
    rcases le_or_gt v p₀ with hv' | hv'
    · exact hΩL v ⟨hv.1, hv'⟩ (Or.inr (h.trans hB0))
    · exact absurd (hseg v hv (h.trans hB0 ▸ edge_mem_walls S hc)) (not_le.2 hv')
  have hpath : ∀ᶠ v in 𝓝[>] p₀, ∀ᶠ b in 𝓝[<] (0 : ℝ),
      JoinedIn ((𝓡∂ 3).boundary M \ (walls S ∪ (fun w => L (point 0 0 w)) '' Icc A p₀))
        (L (point 0 0 v)) (B (point 0 0 b)) := by
    filter_upwards [hjoin] with v ⟨hv, hvj⟩
    refine (eventually_joinedIn_box hB (hΩ.trans sdiff_subset) hnear ?_ hv).mono fun b hb =>
      hb.mono fun q hq => ⟨(hΩ hq).1, ?_⟩
    · rwa [hB0]
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact (hΩ hq).2 h
      · exact hΩL w hw (Or.inl hq)
  obtain ⟨L', p₁, η, θ, k, hp, hη, hηr, hθ, -, hL', heq, hnear', hline, honly⟩ :=
    exists_extend hL hB hA he (lt_min hr (show (0 : ℝ) < 1 / 2 by norm_num)) (isClosed_walls S)
      (eventually_mem_walls_iff S hc hs hB hform (hB0 ▸ hoff)) hseg
      hne hpath
  refine ⟨L', p₁, η, fun u => ξ (θ + k * u), hp, hη, ?_, hL', heq, ?_, ?_, fun v h1 h2 => ?_,
      honly⟩
  · linarith [hηr.trans (min_le_right r (1 / 2 : ℝ))]
  · filter_upwards [hnear'] with x hx h0
    rw [hx, h0, hsq (θ + k * x.1 1, x.1 2 - p₁)]
  · have h : B (point 0 θ 0) ∉ S.carrier := hrq (a := (θ, 0)) (by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      simpa using max_le (hθ.le.trans (hηr.trans (min_le_left _ _))) hr.le)
    simpa [hsq (θ, 0)] using h
  · simp [hline v h1 h2, hsq (θ, v - p₁)]

end Sutured.GoodSurface
