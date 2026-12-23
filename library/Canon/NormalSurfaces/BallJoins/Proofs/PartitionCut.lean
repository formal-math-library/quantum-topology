/-
Cutting a ball along one circle of a partition of its sphere.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs

/-!
# Cutting a partitioned sphere along a circle

The sphere of a ball is covered by finitely many connected closed sets which meet one another in
disjoint circles only, and are the closures of their points off the circles.  A disc on one of the
circles cuts the ball in two, each set lies on one side, and the sets on a side again make a
partition of its sphere.

## Main definitions

* `NormalSurfaces.CirclePartition`: such a covering of the sphere.
* `NormalSurfaces.CircleCut`: a ball cut along one circle.

## Main results

* `NormalSurfaces.CirclePartition.nonempty_circleCut`: a ball can be cut along any circle.
* `NormalSurfaces.CirclePartition.side`: the partition of one side.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X ι κ : Type*} [TopologicalSpace X]

/-- The sets `U i`, `i ∈ s`, partition the sphere of the ball `W` along the circles `Γ k`,
`k ∈ c`. -/
structure CirclePartition (W R : Set X) (s : Finset ι) (U : ι → Set X) (c : Finset κ)
    (Γ : κ → Set X) : Prop where
  /-- The sets are closed. -/
  isClosed : ∀ i ∈ s, IsClosed (U i)
  /-- The sets lie in the sphere. -/
  subset : ∀ i ∈ s, U i ⊆ W ∩ R
  /-- The sets are connected. -/
  isConnected : ∀ i ∈ s, IsConnected (U i)
  /-- The sets cover the sphere. -/
  cover : W ∩ R ⊆ ⋃ i ∈ s, U i
  /-- Each `Γ k` is an embedded circle. -/
  circle : ∀ k ∈ c, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = Γ k
  /-- The circles are disjoint. -/
  disjoint : (c : Set κ).PairwiseDisjoint Γ
  /-- A circle lies in two sets and meets no other. -/
  two : ∀ k ∈ c, ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Γ k ⊆ U i ∧ Γ k ⊆ U j ∧
    ∀ l ∈ s, (Γ k ∩ U l).Nonempty → l = i ∨ l = j
  /-- Two sets meet in circles only. -/
  inter : (s : Set ι).Pairwise fun i j => U i ∩ U j ⊆ ⋃ k ∈ c, Γ k
  /-- The points off the circles are dense in each set. -/
  dense : ∀ i ∈ s, U i ⊆ closure (U i \ ⋃ k ∈ c, Γ k)

variable [T2Space X]

/-- A closed set off the rim of a disc leaves free a connected band along the rim. -/
private theorem exists_band {f : Canon.planeDisc → X} (hf : IsEmbedding f) {F : Set X}
    (hF : IsClosed F) (hFd : Disjoint F (f '' {p | ‖p.1‖ = 1})) :
    ∃ A O : Set X, IsPreconnected A ∧ A ⊆ range f \ f '' {p | ‖p.1‖ = 1} ∧ Disjoint A F ∧
      IsOpen O ∧ f '' {p | ‖p.1‖ = 1} ⊆ O ∧ (O ∩ range f) \ f '' {p | ‖p.1‖ = 1} ⊆ A := by
  obtain ⟨r, hr, hr1, hrF⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ p : Canon.planeDisc, f p ∈ F → ‖p.1‖ ≤ r := by
    have : CompactSpace Canon.planeDisc :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    rcases (f ⁻¹' F).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, one_pos, fun p hp => absurd hp (eq_empty_iff_forall_notMem.1 h p)⟩
    obtain ⟨m, hm, hmax⟩ := (hF.preimage hf.continuous).isCompact.exists_isMaxOn h
      (continuous_norm.comp continuous_subtype_val).continuousOn
    exact ⟨‖m.1‖, norm_nonneg _, (mem_closedBall_zero_iff.1 m.2).lt_of_ne fun h1 =>
      disjoint_left.1 hFd hm ⟨m, h1, rfl⟩, fun p hp => hmax hp⟩
  refine ⟨f '' {p | r < ‖p.1‖ ∧ ‖p.1‖ < 1}, (f '' {p | ‖p.1‖ ≤ r})ᶜ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ hf.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have h : Subtype.val '' {p : Canon.planeDisc | r < ‖p.1‖ ∧ ‖p.1‖ < 1} =
        (fun q : (EuclideanSpace ℝ (Fin 2)) × ℝ => q.2 • q.1) '' (sphere 0 1 ×ˢ Ioo r 1) := by
      ext v
      constructor
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        have h0 : 0 < ‖p.1‖ := hr.trans_lt h1
        exact ⟨(‖p.1‖⁻¹ • p.1, ‖p.1‖), ⟨by simp [norm_smul, h0.ne'], h1, h2⟩, by simp [h0.ne']⟩
      · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        have hn : ‖t • u‖ = t := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (hr.trans ht.1.le)]
        exact ⟨⟨t • u, mem_closedBall_zero_iff.2 (hn.le.trans ht.2.le)⟩,
          by simpa only [mem_ofPred_eq, hn, mem_Ioo] using ht, rfl⟩
    rw [h]
    exact ((isConnected_sphere (by simp [← Module.finrank_eq_rank]) (0 : EuclideanSpace ℝ (Fin 2))
      zero_le_one).isPreconnected.prod isPreconnected_Ioo).image _ (by fun_prop)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_range_self p, fun ⟨q, hq, e⟩ => hp.2.ne (hf.injective e ▸ hq)⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ h
    exact (hrF p h).not_gt hp.1
  · have : CompactSpace Canon.planeDisc :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact ((isClosed_le (by fun_prop) continuous_const).isCompact.image
      hf.continuous).isClosed.isOpen_compl
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    rw [mem_ofPred_eq, hf.injective e, show ‖p.1‖ = 1 from hp] at hq
    linarith
  · rintro _ ⟨⟨hO, p, rfl⟩, hp⟩
    exact ⟨p, ⟨not_le.1 fun h => hO ⟨p, h, rfl⟩, (mem_closedBall_zero_iff.1 p.2).lt_of_ne
      fun h => hp ⟨p, h, rfl⟩⟩, rfl⟩

omit [T2Space X] in
/-- A preconnected set covered by two closed sets that are disjoint on it lies in one of them. -/
private theorem subset_or_subset {A C C' : Set X} (hA : IsPreconnected A) (hC : IsClosed C)
    (hC' : IsClosed C') (hcov : A ⊆ C ∪ C') (hd : Disjoint (A ∩ C) C') : A ⊆ C ∨ A ⊆ C' :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hA C C' hC hC' hcov
    (eq_empty_of_forall_notMem fun _ hx => disjoint_left.1 hd ⟨hx.1, hx.2.1⟩ hx.2.2)

omit [T2Space X] in
/-- A circle of a partition has a point. -/
theorem CirclePartition.circle_nonempty {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} (h : CirclePartition W R s U c Γ) {k : κ} (hk : k ∈ c) :
    (Γ k).Nonempty := by
  obtain ⟨γ, -, -, hγ⟩ := h.circle k hk
  exact hγ ▸ range_nonempty γ

omit [T2Space X] in
/-- No set is in two sets which meet in one circle only. -/
theorem CirclePartition.not_subset_and_subset {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} (h : CirclePartition W R s U c Γ) {k₀ : κ} (hk₀ : k₀ ∈ c)
    {D D' : Set X} (hDD : D ∩ D' ⊆ Γ k₀) {i : ι} (hi : i ∈ s) (hiD : U i ⊆ D) :
    ¬U i ⊆ D' := fun hiD' => by
  obtain ⟨x, hx⟩ := (h.isConnected i hi).nonempty
  obtain ⟨y, -, hy, hyc⟩ := mem_closure_iff.1 (h.dense i hi hx) univ isOpen_univ (mem_univ x)
  exact hyc (mem_iUnion₂.2 ⟨k₀, hk₀, hDD ⟨hiD hy, hiD' hy⟩⟩)

/-- A ball cut by a disc on the circle `k₀` of the partition of its sphere, with each set of the
partition on one side. -/
structure CircleCut (W R : Set X) (s : Finset ι) (U : ι → Set X) (c : Finset κ)
    (Γ : κ → Set X) (k₀ : κ) where
  /-- The disc of the sphere on the first side. -/
  D : Set X
  /-- The disc of the sphere on the second side. -/
  D' : Set X
  /-- The cutting disc. -/
  Δ : Set X
  /-- The ball on the first side. -/
  W₁ : Set X
  /-- The ball on the second side. -/
  W₂ : Set X
  /-- The set at the circle on the first side. -/
  a : ι
  /-- The set at the circle on the second side. -/
  b : ι
  /-- The circle is one of the partition. -/
  mem : k₀ ∈ c
  /-- The first set is one of the partition. -/
  a_mem : a ∈ s
  /-- The second set is one of the partition. -/
  b_mem : b ∈ s
  /-- The two sets differ. -/
  ne : a ≠ b
  /-- The first set has the circle. -/
  subset_a : Γ k₀ ⊆ U a
  /-- The second set has the circle. -/
  subset_b : Γ k₀ ⊆ U b
  /-- No other set meets the circle. -/
  meet : ∀ l ∈ s, (Γ k₀ ∩ U l).Nonempty → l = a ∨ l = b
  /-- The two discs make the sphere. -/
  union_eq : D ∪ D' = W ∩ R
  /-- They meet in the circle only. -/
  inter_subset : D ∩ D' ⊆ Γ k₀
  /-- The first set is on the first side. -/
  a_side : U a ⊆ D
  /-- The second set is on the second side. -/
  b_side : U b ⊆ D'
  /-- Each set is on one side. -/
  sides : ∀ l ∈ s, U l ⊆ D ∨ U l ⊆ D'
  /-- The two balls make the ball. -/
  balls_union : W₁ ∪ W₂ = W
  /-- They meet in the cutting disc. -/
  balls_inter : W₁ ∩ W₂ = Δ
  /-- The disc has the circle in the sphere. -/
  disc_inter : Δ ∩ R = Γ k₀
  /-- The first ball has the first disc in the sphere. -/
  first_inter : W₁ ∩ R = D
  /-- The second ball has the second disc in the sphere. -/
  second_inter : W₂ ∩ R = D'
  /-- The cutting disc is a disc on the circle. -/
  isBallPair_disc : IsBallPair (EuclideanSpace ℝ (Fin 2)) Δ (Γ k₀)
  /-- The first ball is bounded by the two discs on its side. -/
  isBallPair_first : IsBallPair (EuclideanSpace ℝ (Fin 3)) W₁ (D ∪ Δ)
  /-- The second ball is bounded by the two discs on its side. -/
  isBallPair_second : IsBallPair (EuclideanSpace ℝ (Fin 3)) W₂ (D' ∪ Δ)

/-- Near a circle, the sets at it are on different sides. -/
private theorem CirclePartition.exists_near {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} (h : CirclePartition W R s U c Γ) {k₀ : κ} (hk₀ : k₀ ∈ c)
    {f g : Canon.planeDisc → X} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfC : f '' {p | ‖p.1‖ = 1} = Γ k₀) (hgC : g '' {p | ‖p.1‖ = 1} = Γ k₀)
    (hun : range f ∪ range g = W ∩ R) :
    ∃ a b O O', a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ Γ k₀ ⊆ U a ∧ Γ k₀ ⊆ U b ∧
      (∀ l ∈ s, (Γ k₀ ∩ U l).Nonempty → l = a ∨ l = b) ∧ IsOpen O ∧ Γ k₀ ⊆ O ∧ IsOpen O' ∧
      Γ k₀ ⊆ O' ∧ (∀ y ∈ (O ∩ range f) \ Γ k₀, y ∉ U b) ∧
      ∀ y ∈ (O' ∩ range g) \ Γ k₀, y ∉ U a := by
  classical
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq, hkp, hkq, honly⟩ := h.two k₀ hk₀
  -- the bands along the circle
  set F := (⋃ k ∈ c.erase k₀, Γ k) ∪ ⋃ l ∈ s.filter (fun l => l ≠ p₀ ∧ l ≠ q₀), U l
  have hF : IsClosed F := by
    refine IsClosed.union ((c.erase k₀).finite_toSet.isClosed_biUnion fun k hk => ?_)
      ((Finset.finite_toSet _).isClosed_biUnion fun l hl =>
        h.isClosed l (Finset.mem_filter.1 hl).1)
    obtain ⟨δ, hδ, -, hδr⟩ := h.circle k (Finset.mem_of_mem_erase hk)
    exact hδr ▸ (isCompact_range hδ).isClosed
  have hFd : Disjoint F (Γ k₀) := by
    refine disjoint_union_left.2 ⟨?_, ?_⟩ <;> refine disjoint_left.2 fun y hy hy' => ?_
    · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
      exact disjoint_left.1 (h.disjoint (Finset.mem_of_mem_erase hk) hk₀
        (Finset.ne_of_mem_erase hk)) hyk hy'
    · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy
      obtain ⟨hls, h1, h2⟩ := Finset.mem_filter.1 hl
      exact (honly l hls ⟨y, hy', hyl⟩).elim h1 h2
  obtain ⟨A, O, hAp, hAf, hAF, hO, hΓO, hOA⟩ := exists_band hf hF (hfC ▸ hFd)
  obtain ⟨A', O', hAp', hAg, hAF', hO', hΓO', hOA'⟩ := exists_band hg hF (hgC ▸ hFd)
  rw [hfC] at hAf hΓO hOA
  rw [hgC] at hAg hΓO' hOA'
  have hbandcov : ∀ y ∈ W ∩ R, y ∉ F → y ∈ U p₀ ∪ U q₀ := fun y hy hyF => by
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (h.cover hy)
    by_contra hn
    exact hyF (.inr (mem_iUnion₂.2 ⟨l, Finset.mem_filter.2 ⟨hl, fun e => hn (.inl (e ▸ hyl)),
      fun e => hn (.inr (e ▸ hyl))⟩, hyl⟩))
  have hno : ∀ y, y ∉ Γ k₀ → y ∉ F → ¬(y ∈ U p₀ ∧ y ∈ U q₀) := fun y hy hyF hpq' => by
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (h.inter hp₀ hq₀ hpq hpq')
    by_cases hk0 : k = k₀
    exacts [hy (hk0 ▸ hyk), hyF (.inl (mem_iUnion₂.2 ⟨k, Finset.mem_erase.2 ⟨hk0, hk⟩, hyk⟩))]
  have hside : ∀ {B : Set X}, IsPreconnected B → B ⊆ (W ∩ R) \ Γ k₀ → Disjoint B F →
      B ⊆ U p₀ ∨ B ⊆ U q₀ := fun hB hBS hBF =>
    subset_or_subset hB (h.isClosed _ hp₀) (h.isClosed _ hq₀)
      (fun y hy => hbandcov y (hBS hy).1 (disjoint_left.1 hBF hy))
      (disjoint_left.2 fun y hy hy' => hno y (hBS hy.1).2 (disjoint_left.1 hBF hy.1) ⟨hy.2, hy'⟩)
  have hAS : A ⊆ (W ∩ R) \ Γ k₀ := fun y hy => ⟨hun.subset (.inl (hAf hy).1), (hAf hy).2⟩
  have hAS' : A' ⊆ (W ∩ R) \ Γ k₀ := fun y hy => ⟨hun.subset (.inr (hAg hy).1), (hAg hy).2⟩
  -- the two bands are in different sets
  have hdiff : ∀ {i j}, j ∈ s → i ≠ j → (i = p₀ ∧ j = q₀ ∨ i = q₀ ∧ j = p₀) → A ⊆ U i →
      ¬A' ⊆ U i := by
    intro i j hj hij hor hA hA'
    have hkj : Γ k₀ ⊆ U j := by rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    obtain ⟨x, hx⟩ := h.circle_nonempty hk₀
    obtain ⟨y, hyO, hyj, hyc⟩ := mem_closure_iff.1 (h.dense j hj (hkj hx)) (O ∩ O')
      (hO.inter hO') ⟨hΓO hx, hΓO' hx⟩
    have hyΓ : y ∉ Γ k₀ := fun hy => hyc (mem_iUnion₂.2 ⟨k₀, hk₀, hy⟩)
    obtain ⟨hyi, hyF⟩ : y ∈ U i ∧ y ∉ F := by
      rcases hun.superset (h.subset j hj hyj) with hy | hy
      · exact ⟨hA (hOA ⟨⟨hyO.1, hy⟩, hyΓ⟩), disjoint_left.1 hAF (hOA ⟨⟨hyO.1, hy⟩, hyΓ⟩)⟩
      · exact ⟨hA' (hOA' ⟨⟨hyO.2, hy⟩, hyΓ⟩), disjoint_left.1 hAF' (hOA' ⟨⟨hyO.2, hy⟩, hyΓ⟩)⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hno y hyΓ hyF ⟨hyi, hyj⟩, hno y hyΓ hyF ⟨hyj, hyi⟩]
  obtain ⟨a, b, ha, hb, hab, hΓa, hΓb, hmeet, hA, hA', hnab⟩ : ∃ a b, a ∈ s ∧ b ∈ s ∧ a ≠ b ∧
      Γ k₀ ⊆ U a ∧ Γ k₀ ⊆ U b ∧ (∀ l ∈ s, (Γ k₀ ∩ U l).Nonempty → l = a ∨ l = b) ∧
        A ⊆ U a ∧ A' ⊆ U b ∧ ∀ y, y ∉ Γ k₀ → y ∉ F → y ∈ U a → y ∉ U b := by
    rcases hside hAp hAS hAF with hA | hA
    · exact ⟨p₀, q₀, hp₀, hq₀, hpq, hkp, hkq, honly, hA, (hside hAp' hAS' hAF').resolve_left
        (hdiff hq₀ hpq (.inl ⟨rfl, rfl⟩) hA), fun y hy hyF h₁ h₂ => hno y hy hyF ⟨h₁, h₂⟩⟩
    · exact ⟨q₀, p₀, hq₀, hp₀, hpq.symm, hkq, hkp, fun l hl hx => (honly l hl hx).symm, hA,
        (hside hAp' hAS' hAF').resolve_right (hdiff hp₀ hpq.symm (.inr ⟨rfl, rfl⟩) hA),
        fun y hy hyF h₁ h₂ => hno y hy hyF ⟨h₂, h₁⟩⟩
  exact ⟨a, b, O, O', ha, hb, hab, hΓa, hΓb, hmeet, hO, hΓO, hO', hΓO',
    fun y hy => hnab y hy.2 (disjoint_left.1 hAF (hOA hy)) (hA (hOA hy)),
    fun y hy hya => hnab y hy.2 (disjoint_left.1 hAF' (hOA' hy)) hya (hA' (hOA' hy))⟩

omit [T2Space X] in
/-- A set at a circle, free of the other side near it, is on one side. -/
private theorem CirclePartition.subset_of_free {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} (h : CirclePartition W R s U c Γ) {k₀ : κ} (hk₀ : k₀ ∈ c)
    {D D' O : Set X} (hD : IsClosed D) (hD' : IsClosed D') (hcov : D ∪ D' = W ∩ R)
    (hint : D ∩ D' ⊆ Γ k₀) (hO : IsOpen O) (hΓO : Γ k₀ ⊆ O) {i : ι} (hi : i ∈ s)
    (hΓD : Γ k₀ ⊆ D) (hΓi : Γ k₀ ⊆ U i) (hfree : ∀ y ∈ (O ∩ D') \ Γ k₀, y ∉ U i) :
    U i ⊆ D := by
  obtain ⟨x, hx⟩ := h.circle_nonempty hk₀
  have hcovi : U i ⊆ D ∪ D' \ O := fun y hy => by
    rcases hcov.superset (h.subset i hi hy) with hyD | hyD
    · exact .inl hyD
    · by_cases hyO : y ∈ O
      · by_cases hyΓ : y ∈ Γ k₀
        exacts [.inl (hΓD hyΓ), absurd hy (hfree y ⟨⟨hyO, hyD⟩, hyΓ⟩)]
      · exact .inr ⟨hyD, hyO⟩
  exact (subset_or_subset (h.isConnected i hi).isPreconnected hD (hD'.sdiff hO) hcovi
    (disjoint_left.2 fun y hy hy' => hy'.2 (hΓO (hint ⟨hy.2, hy'.1⟩)))).resolve_right
    fun hsub => (hsub (hΓi hx)).2 (hΓO hx)

/-- A ball is cut along any circle of the partition of its sphere. -/
theorem CirclePartition.nonempty_circleCut {W R : Set X}
    (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) W R)
    {s : Finset ι} {U : ι → Set X} {c : Finset κ} {Γ : κ → Set X}
    (h : CirclePartition W R s U c Γ) {k₀ : κ} (hk₀ : k₀ ∈ c) :
    Nonempty (CircleCut W R s U c Γ k₀) := by
  obtain ⟨e⟩ := nonempty_rim_homeomorph hW
  obtain ⟨γ, hγ, hγi, hγr⟩ := h.circle k₀ hk₀
  obtain ⟨p₀, hp₀, -, -, -, hkp, -, -⟩ := h.two k₀ hk₀
  have hΓS : Γ k₀ ⊆ W ∩ R := hkp.trans (h.subset p₀ hp₀)
  obtain ⟨f, g, hf, hg, hfC, hgC, hfg, hun⟩ :=
    Canon.exists_discs_of_homeomorph_sphere e hγ hγi (hγr ▸ hΓS)
  rw [hγr] at hfC hgC hfg
  obtain ⟨a, b, O, O', ha, hb, hab, hΓa, hΓb, hmeet, hO, hΓO, hO', hΓO', hfree, hfree'⟩ :=
    h.exists_near hk₀ hf hg hfC hgC hun
  have hcl : IsClosed (range f) := by
    have : CompactSpace Canon.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hf.continuous).isClosed
  have hcl' : IsClosed (range g) := by
    have : CompactSpace Canon.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hg.continuous).isClosed
  have hΓf : Γ k₀ ⊆ range f := hfC ▸ image_subset_range _ _
  have hΓg : Γ k₀ ⊆ range g := hgC ▸ image_subset_range _ _
  have haD : U a ⊆ range f := h.subset_of_free hk₀ hcl hcl' hun hfg hO' hΓO' ha hΓf hΓa hfree'
  have hbD : U b ⊆ range g := h.subset_of_free hk₀ hcl' hcl (union_comm _ _ ▸ hun)
    (inter_comm _ _ ▸ hfg) hO hΓO hb hΓg hΓb hfree
  have hoffside : ∀ {B : Set X}, IsPreconnected B → B ⊆ W ∩ R → Disjoint B (Γ k₀) →
      B ⊆ range f ∨ B ⊆ range g := fun hB hBS hBΓ =>
    subset_or_subset hB hcl hcl' (hBS.trans hun.superset)
      (disjoint_left.2 fun y hy hy' => disjoint_left.1 hBΓ hy.1 (hfg ⟨hy.2, hy'⟩))
  have hsides : ∀ l ∈ s, U l ⊆ range f ∨ U l ⊆ range g := fun l hl => by
    by_cases hx : (Γ k₀ ∩ U l).Nonempty
    · rcases hmeet l hl hx with rfl | rfl
      exacts [.inl haD, .inr hbD]
    · exact hoffside (h.isConnected l hl).isPreconnected (h.subset l hl)
        (disjoint_left.2 fun y hy hy' => hx ⟨y, hy', hy⟩)
  have hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) (range f) (Γ k₀) :=
    isBallPair_of_isEmbedding hf rfl hfC
  obtain ⟨Δ, W₁, W₂, hWU, hWI, hΔR, hW₁R, hW₂R, hΔpair, hW₁, hW₂⟩ :=
    exists_cut_of_disc hW hD fun y hy => hun.subset (.inl hy)
  rw [inter_eq_right.2 hΓf] at hΔR hΔpair
  have hgeq : (W ∩ R) \ (range f \ Γ k₀) = range g := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      exact (hun.superset hy).elim (fun hyf => hΓg (by_contra fun h' => hn ⟨hyf, h'⟩)) id
    · exact fun hy => ⟨hun.subset (.inr hy), fun h' => h'.2 (hfg ⟨h'.1, hy⟩)⟩
  rw [hgeq] at hW₂R hW₂
  have hΔW₁ : Δ ⊆ W₁ := hWI ▸ inter_subset_left
  have hΔW₂ : Δ ⊆ W₂ := hWI ▸ inter_subset_right
  exact ⟨⟨range f, range g, Δ, W₁, W₂, a, b, hk₀, ha, hb, hab, hΓa, hΓb, hmeet, hun, hfg, haD, hbD,
    hsides, hWU, hWI, hΔR, hW₁R, hW₂R, hΔpair, hW₁, hW₂⟩⟩

omit [T2Space X] in
/-- No other circle is on both sides of a cut. -/
theorem CircleCut.not_both_circle {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} {k₀ k : κ} (h : CirclePartition W R s U c Γ)
    (P : CircleCut W R s U c Γ k₀) (hk : k ∈ c) (hne : k ≠ k₀) :
    ¬(Γ k ⊆ P.D ∧ Γ k ⊆ P.D') := fun hfg' => by
  obtain ⟨x, hx⟩ := h.circle_nonempty hk
  exact disjoint_left.1 (h.disjoint hk P.mem hne) hx (P.inter_subset ⟨hfg'.1 hx, hfg'.2 hx⟩)

omit [T2Space X] in
/-- The sets on one side of a circle, the one at it enlarged by the new disc. -/
theorem CirclePartition.side [DecidableEq ι] {W R : Set X} {s : Finset ι}
    {U : ι → Set X} {c : Finset κ} {Γ : κ → Set X} (h : CirclePartition W R s U c Γ)
    {k₀ : κ} (hk₀ : k₀ ∈ c) {D D' Δ W₁ : Set X} (hDD : D ∩ D' ⊆ Γ k₀) (hDS : D ⊆ W ∩ R)
    (hΔR : Δ ∩ R = Γ k₀) (hΔc : IsClosed Δ) (hΔ : IsConnected Δ) (hW₁ : Δ ⊆ W₁)
    (hD₁ : D ⊆ W₁) {a b : ι} (ha : a ∈ s) (hab : a ≠ b) (hΓa : Γ k₀ ⊆ U a)
    (hbD : U b ⊆ D') (haD : U a ⊆ D) (hmeet : ∀ l ∈ s, (Γ k₀ ∩ U l).Nonempty → l = a ∨ l = b)
    (hsides : ∀ l ∈ s, U l ⊆ D ∨ U l ⊆ D') {s₁ : Finset ι} {c₁ : Finset κ}
    (hs₁ : ∀ l, l ∈ s₁ ↔ l ∈ s ∧ U l ⊆ D) (hc₁ : ∀ k, k ∈ c₁ ↔ k ∈ c ∧ k ≠ k₀ ∧ Γ k ⊆ D) :
    CirclePartition W₁ (D ∪ Δ) s₁ (fun l => if l = a then U a ∪ Δ else U l) c₁ Γ := by
  have hc : ∀ k ∈ c₁, k ∈ c := fun k hk => ((hc₁ k).1 hk).1
  have hoff : ∀ k ∈ c₁, Disjoint (Γ k) Δ := fun k hk => disjoint_left.2 fun x hx hxΔ =>
    disjoint_left.1 (h.disjoint ((hc₁ k).1 hk).1 hk₀ ((hc₁ k).1 hk).2.1) hx
      (hΔR.subset ⟨hxΔ, (hDS (((hc₁ k).1 hk).2.2 hx)).2⟩)
  have hb₁ : b ∉ s₁ := fun hb =>
    h.not_subset_and_subset hk₀ hDD ((hs₁ b).1 hb).1 ((hs₁ b).1 hb).2 hbD
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun k hk => h.circle k (hc k hk),
    fun k hk l hl hkl => h.disjoint (hc k hk) (hc l hl) hkl, fun k hk => ?_, ?_, fun i hi => ?_⟩
  · have hi' := ((hs₁ i).1 hi).1
    split_ifs
    exacts [(h.isClosed a ha).union hΔc, h.isClosed i hi']
  · have hi' := (hs₁ i).1 hi
    split_ifs
    · exact union_subset (fun x hx => ⟨hD₁ (haD hx), .inl (haD hx)⟩)
        fun x hx => ⟨hW₁ hx, .inr hx⟩
    · exact fun x hx => ⟨hD₁ (hi'.2 hx), .inl (hi'.2 hx)⟩
  · have hi' := ((hs₁ i).1 hi).1
    split_ifs
    · obtain ⟨x, hx⟩ := h.circle_nonempty hk₀
      exact IsConnected.union ⟨x, hΓa hx, (hΔR.superset hx).1⟩ (h.isConnected a ha) hΔ
    · exact h.isConnected i hi'
  · rintro x ⟨-, hx | hx⟩
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (h.cover (hDS hx))
      rcases hsides l hl with hlD | hlD
      · refine mem_iUnion₂.2 ⟨l, (hs₁ l).2 ⟨hl, hlD⟩, ?_⟩
        split_ifs with e
        exacts [.inl (e ▸ hxl), hxl]
      · exact mem_iUnion₂.2 ⟨a, (hs₁ a).2 ⟨ha, haD⟩, by
          rw [if_pos rfl]; exact .inl (hΓa (hDD ⟨hx, hlD hxl⟩))⟩
    · exact mem_iUnion₂.2 ⟨a, (hs₁ a).2 ⟨ha, haD⟩, by rw [if_pos rfl]; exact .inr hx⟩
  · obtain ⟨hkc, hkne, hkD⟩ := (hc₁ k).1 hk
    obtain ⟨i, hi, j, hj, hij, hki, hkj, honly⟩ := h.two k hkc
    have hin : ∀ l ∈ s, Γ k ⊆ U l → l ∈ s₁ := fun l hl hkl => (hs₁ l).2 ⟨hl, by
      refine (hsides l hl).resolve_right fun hlD => ?_
      obtain ⟨x, hx⟩ := h.circle_nonempty hkc
      exact disjoint_left.1 (h.disjoint hkc hk₀ hkne) hx (hDD ⟨hkD hx, hlD (hkl hx)⟩)⟩
    refine ⟨i, hin i hi hki, j, hin j hj hkj, hij, ?_, ?_, fun l hl hx => ?_⟩
    · split_ifs with e
      exacts [(e ▸ hki).trans subset_union_left, hki]
    · split_ifs with e
      exacts [(e ▸ hkj).trans subset_union_left, hkj]
    · refine honly l ((hs₁ l).1 hl).1 ?_
      split_ifs at hx with e
      · obtain ⟨x, hxk, hxa | hxΔ⟩ := hx
        · exact ⟨x, hxk, e ▸ hxa⟩
        · exact absurd hxΔ (disjoint_left.1 (hoff k hk) hxk)
      · exact hx
  · intro i hi j hj hij x hx
    have hi' := (hs₁ i).1 hi
    have hj' := (hs₁ j).1 hj
    -- a point of two sets on this side is off the new disc
    have hΔx : ∀ l ∈ s₁, l ≠ a → x ∈ U l → x ∉ Δ := fun l hl hla hxl hxΔ => by
      have hl' := (hs₁ l).1 hl
      rcases hmeet l hl'.1 ⟨x, hΔR.subset ⟨hxΔ, (hDS (hl'.2 hxl)).2⟩, hxl⟩ with e | e
      exacts [hla e, hb₁ (e ▸ hl)]
    have hxU : x ∈ U i ∩ U j := by
      obtain ⟨hxi, hxj⟩ := hx
      by_cases ei : i = a <;> by_cases ej : j = a
      · exact absurd (ei.trans ej.symm) hij
      · rw [if_pos ei] at hxi
        rw [if_neg ej] at hxj
        exact ⟨ei ▸ hxi.resolve_right (hΔx j hj ej hxj), hxj⟩
      · rw [if_neg ei] at hxi
        rw [if_pos ej] at hxj
        exact ⟨hxi, ej ▸ hxj.resolve_right (hΔx i hi ei hxi)⟩
      · rw [if_neg ei] at hxi
        rw [if_neg ej] at hxj
        exact ⟨hxi, hxj⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (h.inter hi'.1 hj'.1 hij hxU)
    by_cases hk0 : k = k₀
    · subst hk0
      rcases hmeet i hi'.1 ⟨x, hxk, hxU.1⟩ with ei | ei
      · rcases hmeet j hj'.1 ⟨x, hxk, hxU.2⟩ with ej | ej
        exacts [absurd (ei.trans ej.symm) hij, absurd (ej ▸ hj) hb₁]
      · exact absurd (ei ▸ hi) hb₁
    refine mem_iUnion₂.2 ⟨k, (hc₁ k).2 ⟨hk, hk0, fun y hy => ?_⟩, hxk⟩
    obtain ⟨p, hp, q, hq, hpq, hkp, hkq, honly⟩ := h.two k hk
    rcases honly i hi'.1 ⟨x, hxk, hxU.1⟩ with e | e
    exacts [hi'.2 (e ▸ hkp hy), hi'.2 (e ▸ hkq hy)]
  · have hi' := (hs₁ i).1 hi
    have hsub : U i \ ⋃ k ∈ c, Γ k ⊆ U i \ ⋃ k ∈ c₁, Γ k :=
      sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun k hk => hc k hk)
    split_ifs with e
    · subst e
      refine union_subset ((h.dense i hi'.1).trans (closure_mono (hsub.trans
        (sdiff_subset_sdiff_left subset_union_left)))) fun x hx => subset_closure ⟨.inr hx, ?_⟩
      intro hxc
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxc
      exact disjoint_left.1 (hoff k hk) hxk hx
    · exact (h.dense i hi'.1).trans (closure_mono hsub)

end NormalSurfaces
