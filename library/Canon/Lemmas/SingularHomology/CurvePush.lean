/-
Singular one-chains near a union of two curves are pushed into the curves.
-/
import Canon.Lemmas.SingularHomology.NearSimplices
import Canon.Lemmas.SingularHomology.ShortSegments
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# Pushing one-chains into a union of two curves

Let `A` and `B` be closed, locally path connected subsets of a compact Euclidean neighbourhood
retract.  A one-chain near a closed part of `A ∪ B` is the sum of a chain in `A`, a chain in `B`, a
chain near the boundary of the chain and a boundary.

## Main results

* `SingularSubdivision.exists_push`: the decomposition.
* `SingularSubdivision.exists_cycle_push`: the same for a cycle that also runs through an open set.
-/

open Set Topology Metric Finsupp Manifold.DeRhamPeriods

noncomputable section

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  {i : X → EuclideanSpace ℝ (Fin n)}

/-- Disjoint closed sets have a positive distance. -/
theorem exists_le_dist (hi : IsEmbedding i) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) : ∃ η > 0, ∀ a ∈ A, ∀ b ∈ B, η ≤ dist (i a) (i b) := by
  obtain ⟨r, hr, h⟩ := exists_pos_forall_lt_edist (hA.isCompact.image hi.continuous)
    (hB.isCompact.image hi.continuous).isClosed
    ((disjoint_image_iff hi.injective).2 hAB)
  refine ⟨r, hr, fun a ha b hb => ?_⟩
  have := (h _ (mem_image_of_mem i ha) _ (mem_image_of_mem i hb)).le
  rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this

/-- A neighbourhood of a closed set contains the points at small distance. -/
theorem exists_forall_dist_lt (hi : IsEmbedding i) {K W : Set X} (hK : IsClosed K)
    (hW : IsOpen W) (hKW : K ⊆ W) : ∃ ε > 0, ∀ k ∈ K, ∀ x, dist (i x) (i k) < ε → x ∈ W := by
  obtain ⟨ε, hε, h⟩ := exists_le_dist hi hK hW.isClosed_compl (disjoint_compl_right_iff_subset.2 hKW)
  exact ⟨ε, hε, fun k hk x hx => by_contra fun hxW =>
    absurd hx (not_lt.2 ((h k hk x hxW).trans_eq (dist_comm _ _)))⟩

/-- Points near a part of `A ∪ B` are moved into `A ∪ B`, near points into the same of the two
sets. -/
theorem exists_near_point (hi : IsEmbedding i) {A B K : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hK : K ⊆ A ∪ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : X → X) (δ : ℝ), 0 < δ ∧
      (∀ x, (∃ k ∈ K, dist (i x) (i k) < δ) → dist (i (c x)) (i x) < ε) ∧
      ∀ x y, (∃ k ∈ K, dist (i x) (i k) < δ) → (∃ k ∈ K, dist (i y) (i k) < δ) →
        dist (i x) (i y) < δ → c x ∈ A ∧ c y ∈ A ∨ c x ∈ B ∧ c y ∈ B := by
  classical
  let far : Set X := {x | ∀ p ∈ A ∩ B, ε / 2 ≤ dist (i x) (i p)}
  have hfar : IsClosed far := by
    have : far = ⋂ p ∈ A ∩ B, {x | ε / 2 ≤ dist (i x) (i p)} := by
      ext x
      simp [far]
    rw [this]
    exact isClosed_biInter fun p _ =>
      isClosed_le continuous_const (hi.continuous.dist continuous_const)
  obtain ⟨η, hη, hd⟩ := exists_le_dist hi (hA.inter hfar) (hB.inter hfar) (by
    rw [Set.disjoint_left]
    rintro x ⟨hxA, hx⟩ ⟨hxB, -⟩
    have := hx x ⟨hxA, hxB⟩
    rw [dist_self] at this
    linarith)
  let δ := min (ε / 4) (η / 3)
  have hδ : 0 < δ := by positivity
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδη : δ ≤ η / 3 := min_le_right _ _
  let c : X → X := fun x =>
    if h : ∃ p ∈ A ∩ B, dist (i x) (i p) < 3 * ε / 4 then h.choose
    else if h' : ∃ k ∈ K, dist (i x) (i k) < δ then h'.choose else x
  have hc : ∀ x, (∃ k ∈ K, dist (i x) (i k) < δ) →
      c x ∈ A ∩ B ∧ dist (i (c x)) (i x) < ε ∨
        (c x ∈ A ∩ far ∨ c x ∈ B ∩ far) ∧ dist (i (c x)) (i x) < δ := by
    intro x hx
    by_cases h : ∃ p ∈ A ∩ B, dist (i x) (i p) < 3 * ε / 4
    · have hcx : c x = h.choose := dif_pos h
      refine Or.inl ⟨hcx ▸ h.choose_spec.1, ?_⟩
      rw [hcx, dist_comm]
      linarith [h.choose_spec.2]
    · have hcx : c x = hx.choose := (dif_neg h).trans (dif_pos hx)
      have hcd : dist (i x) (i (c x)) < δ := hcx ▸ hx.choose_spec.2
      have hf : c x ∈ far := fun p hp => by
        push Not at h
        have := h p hp
        linarith [dist_triangle (i x) (i (c x)) (i p)]
      refine Or.inr ⟨(hK (hcx ▸ hx.choose_spec.1 : c x ∈ K)).imp (⟨·, hf⟩) (⟨·, hf⟩), ?_⟩
      rwa [dist_comm]
  refine ⟨c, δ, hδ, fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · rcases hc x hx with h | h
    · exact h.2
    · linarith [h.2]
  · rcases hc x hx with ⟨hx', -⟩ | ⟨hx', hxd⟩ <;> rcases hc y hy with ⟨hy', -⟩ | ⟨hy', hyd⟩
    · exact Or.inl ⟨hx'.1, hy'.1⟩
    · exact hy'.imp (fun h => ⟨hx'.1, h.1⟩) fun h => ⟨hx'.2, h.1⟩
    · exact hx'.imp (fun h => ⟨h.1, hy'.1⟩) fun h => ⟨h.1, hy'.2⟩
    · have hlt : dist (i (c x)) (i (c y)) < η := by
        linarith [dist_triangle4 (i (c x)) (i x) (i y) (i (c y)), dist_comm (i y) (i (c y))]
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact Or.inl ⟨hx'.1, hy'.1⟩
      · exact absurd hlt (not_lt.2 (hd _ hx' _ hy'))
      · exact absurd hlt (not_lt.2 ((hd _ hy' _ hx').trans_eq (dist_comm _ _)))
      · exact Or.inr ⟨hx'.1, hy'.1⟩

/-- The new simplices of the push: a point goes to the chosen point, an edge to the chosen
edge. -/
def pushSimplex (c : X → X) (e : C(Splx 1, X) → C(Splx 1, X)) : ∀ m, C(Splx m, X) → C(Splx m, X)
  | 0, σ => .const _ (c (σ (stdSimplex.vertex 0)))
  | 1, σ => e σ
  | _ + 2, σ => σ

omit [CompactSpace X] in
/-- The operator of the small simplices theorem vanishes on chains of points, if the small sets
cover the space. -/
theorem hop_zero_eq_zero {𝒰 : Set (Set X)} (h : ∀ x, ∃ U ∈ 𝒰, x ∈ U) (c : SChain X 0) :
    hop 𝒰 0 c = 0 := by
  have h0 : hop 𝒰 0 = (0 : SChain X 0 →ₗ[ℤ] SChain X 1) := schain_hom_ext fun σ => by
    obtain ⟨U, hU, hσ⟩ := h (σ default)
    refine hop_single_of_isSmall ⟨U, hU, ?_⟩
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t default]
  rw [h0, LinearMap.zero_apply]

/-- **Pushing one-chains into two curves.**  A one-chain near a closed part of `A ∪ B`, with
boundary in `F`, is the sum of chains in `A` and `B`, of a chain near `F` and of a boundary. -/
theorem exists_push (hX : IsEuclideanNeighborhoodRetract X) {A B K F W G : Set X}
    (hA : IsClosed A) (hB : IsClosed B) [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B]
    (hK : IsClosed K) (hKAB : K ⊆ A ∪ B) (hW : IsOpen W) (hKW : K ⊆ W) (hF : IsClosed F)
    (hG : IsOpen G) (hFG : F ⊆ G) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ N ⊆ W ∧ ∀ u ∈ chainsIn N 1, sbdry X 0 u ∈ chainsIn F 0 →
      ∃ a ∈ chainsIn (A ∩ W) 1, ∃ b ∈ chainsIn (B ∩ W) 1, ∃ s ∈ chainsIn (G ∩ W) 1,
        ∃ f ∈ chainsIn W 2, u = a + b + s + sbdry X 1 f := by
  classical
  obtain ⟨n, i, hi, U, hU, hiU, r, hr, hrU, hri⟩ := hX
  -- the constants
  obtain ⟨ε₁, hε₁, hKε⟩ := exists_forall_dist_lt hi hK hW hKW
  obtain ⟨ε₂, hε₂, hFε⟩ := exists_forall_dist_lt hi hF hG hFG
  obtain ⟨s, δ₀, hδ₀, hs, hs₀, hs₁, hsε⟩ := exists_segment hi hU hiU hr hrU hri
  obtain ⟨δ₁, hδ₁, hδ₁₀, hsd⟩ := hsε (min ε₁ ε₂ / 2) (by positivity)
  obtain ⟨δA, hδA, hpA⟩ := exists_short_path hi hA (by positivity : 0 < δ₁ / 4)
  obtain ⟨δB, hδB, hpB⟩ := exists_short_path hi hB (by positivity : 0 < δ₁ / 4)
  obtain ⟨c, δ₃, hδ₃, hcd, hcAB⟩ := exists_near_point hi hA hB hKAB
    (by positivity : 0 < min (δ₁ / 4) (min δA δB / 3))
  have hε₀ : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hε₀₁ : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
  have hε₀₂ : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
  have hρ : 0 < min (δ₁ / 4) (min δA δB / 3) := by positivity
  have hρ₁ : min (δ₁ / 4) (min δA δB / 3) ≤ δ₁ / 4 := min_le_left _ _
  have hρA : min (δ₁ / 4) (min δA δB / 3) ≤ δA / 3 :=
    (min_le_right _ _).trans (by linarith [min_le_left δA δB])
  have hρB : min (δ₁ / 4) (min δA δB / 3) ≤ δB / 3 :=
    (min_le_right _ _).trans (by linarith [min_le_right δA δB])
  generalize min ε₁ ε₂ = ε₀ at *
  generalize min (δ₁ / 4) (min δA δB / 3) = ρ at *
  let N : Set X := {x | ∃ k ∈ K, dist (i x) (i k) < min δ₃ (ε₀ / 2)}
  have hNK : ∀ x ∈ N, ∃ k ∈ K, dist (i x) (i k) < δ₃ := fun x ⟨k, hk, h⟩ =>
    ⟨k, hk, h.trans_le (min_le_left _ _)⟩
  have hNW : ∀ x ∈ N, ∀ y, dist (i y) (i x) < ε₀ / 2 → y ∈ W := fun x ⟨k, hk, h⟩ y hy =>
    hKε k hk y (by linarith [dist_triangle (i y) (i x) (i k), h.trans_le (min_le_right _ _)])
  -- the pushed edges
  let P : C(Splx 1, X) → C(Splx 1, X) → Prop := fun σ τ =>
    τ (stdSimplex.vertex 0) = c (σ (stdSimplex.vertex 0)) ∧
      τ (stdSimplex.vertex 1) = c (σ (stdSimplex.vertex 1)) ∧ (range τ ⊆ A ∨ range τ ⊆ B) ∧
        ∀ t, dist (i (τ t)) (i (c (σ (stdSimplex.vertex 0)))) < δ₁ / 4
  let e : C(Splx 1, X) → C(Splx 1, X) := fun σ => if h : ∃ τ, P σ τ then h.choose else σ
  let 𝒰 : Set (Set X) := range fun z => i ⁻¹' ball (i z) (min δ₃ ρ / 2)
  have h𝒰 : ∀ z, ∃ U ∈ 𝒰, z ∈ U := fun z =>
    ⟨_, mem_range_self z, mem_ball_self (by positivity)⟩
  have h𝒰' : ⋃ U ∈ 𝒰, interior U = univ := eq_univ_of_forall fun z => by
    refine mem_biUnion (mem_range_self z) ?_
    rw [(isOpen_ball.preimage hi.continuous).interior_eq]
    exact mem_ball_self (by positivity)
  have hsmall : ∀ σ : C(Splx 1, X), IsSmall 𝒰 σ → ∀ t t',
      dist (i (σ t)) (i (σ t')) < min δ₃ ρ := by
    rintro σ ⟨_, ⟨z, rfl⟩, hσ⟩ t t'
    have h1 : dist (i (σ t)) (i z) < min δ₃ ρ / 2 := hσ (mem_range_self t)
    have h2 : dist (i (σ t')) (i z) < min δ₃ ρ / 2 := hσ (mem_range_self t')
    linarith [dist_triangle_right (i (σ t)) (i (σ t')) (i z)]
  have he : ∀ σ : C(Splx 1, X), IsSmall 𝒰 σ → range σ ⊆ N → P σ (e σ) := by
    intro σ hσ hσN
    have h : ∃ τ, P σ τ := by
      have k0 := hNK _ (hσN (mem_range_self (stdSimplex.vertex 0)))
      have k1 := hNK _ (hσN (mem_range_self (stdSimplex.vertex 1)))
      have h01 := hsmall σ hσ (stdSimplex.vertex 0) (stdSimplex.vertex 1)
      have d0 := hcd _ k0
      have d1 := hcd _ k1
      rw [dist_comm] at d1
      have d := dist_triangle4 (i (c (σ (stdSimplex.vertex 0)))) (i (σ (stdSimplex.vertex 0)))
        (i (σ (stdSimplex.vertex 1))) (i (c (σ (stdSimplex.vertex 1))))
      have h01' := h01.trans_le (min_le_right _ _)
      rcases hcAB _ _ k0 k1 (h01.trans_le (min_le_left _ _)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · obtain ⟨γ, g0, g1, gA, gd⟩ := hpA _ h0 _ h1 (by linarith)
        exact ⟨γ, g0, g1, Or.inl gA, gd⟩
      · obtain ⟨γ, g0, g1, gB, gd⟩ := hpB _ h0 _ h1 (by linarith)
        exact ⟨γ, g0, g1, Or.inr gB, gd⟩
    show P σ (if h : ∃ τ, P σ τ then h.choose else σ)
    rw [dif_pos h]
    exact h.choose_spec
  have hnear : ∀ σ : C(Splx 1, X), IsSmall 𝒰 σ → range σ ⊆ N → ∀ t,
      dist (i (σ t)) (i (e σ t)) < δ₁ := by
    intro σ hσ hσN t
    have k0 := hcd _ (hNK _ (hσN (mem_range_self (stdSimplex.vertex 0))))
    have h1 := (hsmall σ hσ t (stdSimplex.vertex 0)).trans_le (min_le_right _ _)
    have h2 := (he σ hσ hσN).2.2.2 t
    have := dist_triangle4 (i (σ t)) (i (σ (stdSimplex.vertex 0)))
      (i (c (σ (stdSimplex.vertex 0)))) (i (e σ t))
    rw [dist_comm] at k0 h2
    linarith
  refine ⟨N, ?_, fun k hk => ⟨k, hk, by rw [dist_self]; positivity⟩,
    fun x hx => hNW x hx x (by rw [dist_self]; positivity), fun u hu hub => ?_⟩
  · have : N = ⋃ k ∈ K, i ⁻¹' ball (i k) (min δ₃ (ε₀ / 2)) := by
      ext x
      simp only [N, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_ball, exists_prop]
    rw [this]
    exact isOpen_biUnion fun k _ => isOpen_ball.preimage hi.continuous
  -- the subdivided chain
  set u' := u - sbdry X 1 (hop 𝒰 1 u) with hu'
  have hopN : hop 𝒰 1 u ∈ chainsIn N 2 := smallSupp_iff_mem_chainsIn.1
    (smallSupp_iff_mem_chainsIn.2 hu).map_hop
  have hu'N : u' ∈ chainsIn N 1 := Submodule.sub_mem _ hu (sbdry_mem_chainsIn hopN)
  have hu's : SmallSupp 𝒰 u' := by
    have := smallSupp_sub_hop h𝒰' u
    rwa [hop_zero_eq_zero h𝒰, sub_zero] at this
  have hu'b : sbdry X 0 u' = sbdry X 0 u := by
    rw [hu', map_sub, sbdry_sbdry, sub_zero]
  have hcont : ∀ σ ∈ u'.support, Continuous (nearDouble s (pushSimplex c e) 1 σ) := fun σ hσ => by
    refine continuousOn_univ.1 (hs.comp (Continuous.continuousOn ?_) fun t _ => ?_)
    · exact (σ.continuous.comp (fold 1).continuous).prodMk
        (((e σ).continuous.comp (fold 1).continuous).prodMk
          (((continuous_apply 1).comp continuous_subtype_val).comp (height 1).continuous))
    · exact ⟨(hnear σ (hu's σ hσ) (hu'N hσ) _).trans_le hδ₁₀,
        stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩
  have hface : ∀ σ ∈ u'.support, ∀ j : Fin 2, (pushSimplex c e 1 σ).comp (face 0 j) =
      pushSimplex c e 0 (σ.comp (face 0 j)) := fun σ hσ j => ContinuousMap.ext fun t => by
    obtain ⟨h0, h1, -⟩ := he σ (hu's σ hσ) (hu'N hσ)
    have ht : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
    have hf : face 0 j (stdSimplex.vertex 0) = stdSimplex.vertex (j.succAbove 0) :=
      stdSimplex.map_vertex _ _
    show e σ (face 0 j t) = c (σ (face 0 j (stdSimplex.vertex 0)))
    rw [ht, hf]
    fin_cases j
    · exact h1
    · exact h0
  have hprism := sbdry_nearPrism (n := 0) hs₀ hs₁ fun σ hσ => ⟨hcont σ hσ, hface σ hσ⟩
  -- the pushed chain lies in the curves
  set m := u'.mapDomain (pushSimplex c e 1) with hm
  have hmAB : ∀ τ ∈ m.support, (range τ ⊆ A ∨ range τ ⊆ B) ∧ range τ ⊆ W := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    refine ⟨(he σ (hu's σ hσ) (hu'N hσ)).2.2.1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := hsd _ _ 1 ⟨zero_le_one, le_rfl⟩ (hnear σ (hu's σ hσ) (hu'N hσ) t)
    rw [hs₁] at this
    exact hNW _ (hu'N hσ (mem_range_self t)) _ this
  have hP₁ : prismChain (nearSimplex s (pushSimplex c e)) 1 u' ∈ chainsIn W 2 :=
    nearPrism_mem_chainsIn hs₀ fun σ hσ x t ht =>
      hNW _ (hu'N hσ (mem_range_self x)) _ (hsd _ _ t ht (hnear σ (hu's σ hσ) (hu'N hσ) x))
  have hP₀ : prismChain (nearSimplex s (pushSimplex c e)) 0 (sbdry X 0 u') ∈
      chainsIn (G ∩ W) 1 := by
    refine nearPrism_mem_chainsIn hs₀ fun σ hσ x t ht => ?_
    have hσN : σ x ∈ N := sbdry_mem_chainsIn hu'N hσ (mem_range_self x)
    have hσF : σ x ∈ F := (hu'b ▸ hub) hσ (mem_range_self x)
    have hd := hcd _ (hNK _ hσN)
    have hx : pushSimplex c e 0 σ x = c (σ x) := by
      rw [Subsingleton.elim x (stdSimplex.vertex 0)]
      rfl
    rw [hx]
    have h := hsd (σ x) (c (σ x)) t ht (by rw [dist_comm]; linarith)
    exact ⟨hFε _ hσF _ (by linarith), hNW _ hσN _ h⟩
  refine ⟨m.filter fun τ => range τ ⊆ A, fun τ hτ => ?_, m.filter fun τ => ¬ range τ ⊆ A,
    fun τ hτ => ?_, _, Submodule.neg_mem _ hP₀, _,
    Submodule.sub_mem _ (chainsIn_mono ?_ hopN) hP₁, ?_⟩
  · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hτ
    exact subset_inter hτ.2 (hmAB τ hτ.1).2
  · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hτ
    exact subset_inter ((hmAB τ hτ.1).1.resolve_left hτ.2) (hmAB τ hτ.1).2
  · exact fun x hx => hNW x hx x (by rw [dist_self]; positivity)
  · have h : sbdry X 1 (prismChain (nearSimplex s (pushSimplex c e)) 1 u') =
        m - u' - prismChain (nearSimplex s (pushSimplex c e)) 0 (sbdry X 0 u') :=
      eq_sub_of_add_eq hprism
    have key : ∀ a b p q : SChain X 1, b + q = a + -p + (q - (a - b - p)) := by
      intro a b p q
      abel
    rw [filter_add_filter_not, map_sub (sbdry X 1), h]
    exact (sub_add_cancel u (sbdry X 1 (hop 𝒰 1 u))).symm.trans (key _ _ _ _)

/-- **Pushing one-cycles into two curves.**  A one-cycle near `A ∪ B` and in an open set `D`, off a
closed set `S`, is homologous off `S` to the sum of a chain in `A` and near `D` and a chain in
`B`. -/
theorem exists_cycle_push (hX : IsEuclideanNeighborhoodRetract X) {A B S D D' : Set X}
    (hA : IsClosed A) (hB : IsClosed B) [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B]
    (hS : IsClosed S) (hD : IsOpen D) (hD' : IsOpen D') (hDD' : closure D ⊆ D')
    (hSAB : Disjoint S ((A ∪ B) \ D)) :
    ∃ N, IsOpen N ∧ A ∪ B ⊆ N ∪ D ∧ Disjoint N S ∧
      ∀ w ∈ chainsIn ((N ∪ D) \ S) 1, sbdry X 0 w = 0 →
        ∃ c ∈ chainsIn Sᶜ 2, ∃ a ∈ chainsIn ((A ∪ D') \ S) 1, ∃ b ∈ chainsIn (B \ S) 1,
          w = sbdry X 1 c + a + b := by
  have : T2Space X := by
    obtain ⟨n, i, hi, -⟩ := hX
    exact hi.t2Space
  obtain ⟨N, hN, hKN, hNS, hpush⟩ := exists_push hX hA hB ((hA.union hB).sdiff hD) sdiff_subset
    hS.isOpen_compl (fun x hx h => disjoint_left.1 hSAB h hx) isClosed_closure hD' hDD'
  refine ⟨N, hN, fun x hx => ?_, disjoint_left.2 fun x hx => hNS hx, fun w hw hw0 => ?_⟩
  · by_cases h : x ∈ D
    exacts [Or.inr h, Or.inl (hKN ⟨hx, h⟩)]
  have hw' : w ∈ chainsIn (N ∪ D \ S) 1 :=
    chainsIn_mono (fun x hx => hx.1.imp id fun h => ⟨h, hx.2⟩) hw
  obtain ⟨T, hT, -, u, hu, v, hv, huv, -⟩ := exists_small_decomposition hN (hD.sdiff hS) hw'
  rw [hw0, map_zero, add_zero] at huv
  have hub : sbdry X 0 u = -sbdry X 0 v := by
    have h := congrArg (sbdry X 0) huv
    rw [hw0, map_add, map_add, sbdry_sbdry, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  obtain ⟨a, ha, b, hb, s, hs, f, hf, hu'⟩ := hpush u hu (hub ▸ Submodule.neg_mem _
    (chainsIn_mono (sdiff_subset.trans subset_closure) (sbdry_mem_chainsIn hv)))
  have h₁ : A ∩ Sᶜ ⊆ (A ∪ D') \ S := fun x hx => ⟨Or.inl hx.1, hx.2⟩
  have h₂ : D' ∩ Sᶜ ⊆ (A ∪ D') \ S := fun x hx => ⟨Or.inr hx.1, hx.2⟩
  have h₃ : D \ S ⊆ (A ∪ D') \ S := fun x hx => ⟨Or.inr (hDD' (subset_closure hx.1)), hx.2⟩
  have key : ∀ a b s v f t : SChain X 1, a + b + s + f + v + t = f + t + (a + s + v) + b := by
    intro a b s v f t
    abel
  have h₄ : (N ∪ D) \ S ⊆ Sᶜ := fun x hx => hx.2
  refine ⟨f + T 1 w, Submodule.add_mem _ hf (hT 1 _ w (chainsIn_mono h₄ hw)),
    a + s + v, Submodule.add_mem _ (Submodule.add_mem _ (chainsIn_mono h₁ ha)
      (chainsIn_mono h₂ hs)) (chainsIn_mono h₃ hv), b, hb, ?_⟩
  rw [map_add, ← key, ← hu']
  exact huv

end SingularSubdivision
