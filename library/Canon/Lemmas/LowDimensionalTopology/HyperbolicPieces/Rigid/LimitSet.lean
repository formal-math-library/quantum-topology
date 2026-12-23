/-
Limit sets of subsets of a lattice of the upper half-space.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Rigid.Tiles
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Cusps
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.MovesInfinity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Limit sets of subsets of a lattice

The limits in `ℝⁿ` of the orbit points of a set of elements of a lattice.  Two complementary
sets share such a limit only where a set that absorbs their neighbouring pairs has it, so one of
two complementary sets with little such overlap has countably many limits.  A commutative set has
finitely many, and a lattice has no commutative set that is closed under conjugation but the
trivial one.

## Main definitions

* `LowDimensionalTopology.orbitLimits`.

## Main results

* `LowDimensionalTopology.orbitLimits_eq_univ`, `LowDimensionalTopology.mem_orbitLimits_of_crossing`.
* `LowDimensionalTopology.finite_orbitLimits_of_commute`, `LowDimensionalTopology.countable_orbitLimits_mul_left`.
* `LowDimensionalTopology.countable_or_countable`, `LowDimensionalTopology.eq_one_of_commute_normal`.
-/

open OnePoint Real Filter Topology Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

variable {n k : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p₀ : HalfSpaceModel n} {R : ℝ}
  {A B : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- The limits in `ℝⁿ` of the orbit points of a set of isometries. -/
def orbitLimits (p₀ : HalfSpaceModel n) (A : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u | joinCoord u 0 ∈ closure ((fun g => (g p₀).1) '' A)}

/-- Limit sets are closed. -/
theorem isClosed_orbitLimits : IsClosed (orbitLimits p₀ A) :=
  isClosed_closure.preimage (continuous_joinCoord.comp (continuous_id.prodMk continuous_const))

/-- Limit sets are monotone. -/
theorem orbitLimits_mono (h : A ⊆ B) : orbitLimits p₀ A ⊆ orbitLimits p₀ B :=
  fun _ hu => closure_mono (Set.image_mono h) hu

/-- The limit set of a union. -/
theorem orbitLimits_union (A B : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    orbitLimits p₀ (A ∪ B) = orbitLimits p₀ A ∪ orbitLimits p₀ B := by
  simp only [orbitLimits, Set.image_union, closure_union]
  rfl

/-- The limits are those of sequences. -/
theorem mem_orbitLimits {u : EuclideanSpace ℝ (Fin n)} : u ∈ orbitLimits p₀ A ↔
    ∃ g : ℕ → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n), (∀ m, g m ∈ A) ∧
      Tendsto (fun m => g m p₀) atTop (boundaryNhds (u : OnePoint _)) := by
  simp only [boundaryNhds_coe, tendsto_comap_iff]
  constructor
  · intro h
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 h
    choose g hg hgx using hx
    exact ⟨g, hg, by simpa [Function.comp_def, hgx] using hlim⟩
  · rintro ⟨g, hg, h⟩
    exact mem_closure_of_tendsto h (.of_forall fun m => ⟨g m, hg m, rfl⟩)

/-- Every point is a limit of a lattice. -/
theorem orbitLimits_eq_univ (hn : n ≠ 0) (hΓ : IsTorsionFreeLattice Γ)
    (hc : IsCuspSystem Γ a p₀ R) : orbitLimits p₀ (Γ : Set _) = Set.univ := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  refine Set.eq_univ_of_univ_subset ?_
  rw [← ((countable_cuspFeet hΓ.finite_le a).dense_compl ℝ).closure_eq]
  refine closure_minimal (fun u hu => ?_) isClosed_orbitLimits
  choose s hs hlt g hg hd using fun m : ℕ =>
    hc.exists_dist_vertical_le hu (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  have hx : Tendsto (fun m => mk' u (s m) (hs m)) atTop (boundaryNhds (u : OnePoint _)) :=
    tendsto_boundaryNhds_coe.2 ⟨by simp, by
      simpa using squeeze_zero (fun m => (hs m).le) (fun m => (hlt m).le)
        tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact mem_orbitLimits.2 ⟨g, hg, tendsto_boundaryNhds_of_dist_le hx hd⟩

/-- A union of translates of the tile is closed. -/
theorem isClosed_iUnion_tile (hΓ : IsTorsionFreeLattice Γ) (hc : IsCuspSystem Γ a p₀ R)
    (hA : A ⊆ Γ) : IsClosed (⋃ g : A, {x | (g.1)⁻¹ x ∈ tile a p₀ R}) := by
  refine LocallyFinite.isClosed_iUnion (fun x => ?_)
    fun g => isClosed_tile.preimage (g.1⁻¹).continuous
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
  refine ((finite_mem_tile hΓ hc (isCompact_closedBall x 1)).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro g ⟨y, hy, hy'⟩
  exact ⟨hA g.2, y, hy', hy⟩

/-- A common limit of two covering sets that is not a cusp is a limit of a set that absorbs, up to
finitely many factors, the neighbouring pairs of the two. -/
theorem mem_orbitLimits_of_crossing (hΓ : IsTorsionFreeLattice Γ) (hc : IsCuspSystem Γ a p₀ R)
    {S : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} (hA : A ⊆ Γ) (hB : B ⊆ Γ)
    (hAB : (Γ : Set _) ⊆ A ∪ B) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ cuspFeet Γ a)
    (huA : u ∈ orbitLimits p₀ A) (huB : u ∈ orbitLimits p₀ B)
    (hcross : ∀ f ∈ Γ, ∃ K : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n), K.Finite ∧
      ∀ g ∈ A, g * f ∈ B → ∃ t ∈ K, g * t⁻¹ ∈ S) :
    u ∈ orbitLimits p₀ S := by
  obtain ⟨c, hcA, hc'⟩ := mem_orbitLimits.1 huA
  obtain ⟨d, hdB, hd⟩ := mem_orbitLimits.1 huB
  rw [boundaryNhds_coe, tendsto_comap_iff] at hc' hd
  choose K hK hKmem using hcross
  have hseg : ∀ m, ∃ (p g h : _), g ∈ A ∧ h ∈ B ∧ g⁻¹ p ∈ tile a p₀ R ∧ h⁻¹ p ∈ tile a p₀ R ∧
      dist p.1 (joinCoord u 0) ≤
        max (dist (c m p₀).1 (joinCoord u 0)) (dist (d m p₀).1 (joinCoord u 0)) := by
    intro m
    set s := segment ℝ (c m p₀).1 (d m p₀).1
    have hsub : s ⊆
        Set.range (Subtype.val : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) := by
      rintro _ ⟨r, t, hr, ht, hrt, rfl⟩
      refine ⟨⟨_, ?_⟩, rfl⟩
      change 0 < r * (c m p₀).height + t * (d m p₀).height
      rcases hr.eq_or_lt with rfl | hr'
      · rw [zero_add] at hrt
        simp [hrt, height_pos']
      · exact add_pos_of_pos_of_nonneg (mul_pos hr' (height_pos' _))
          (mul_nonneg ht (height_pos' _).le)
    have hind : Topology.IsInducing
        (Subtype.val : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) :=
      isOpenEmbedding_val.isInducing
    have hpre : IsPreconnected (Subtype.val ⁻¹' s : Set (HalfSpaceModel n)) :=
      hind.isPreconnected_image.1 <|
        (Set.image_preimage_eq_of_subset hsub).symm ▸ (convex_segment _ _).isPreconnected
    obtain ⟨p, hp, hpA, hpB⟩ := isPreconnected_closed_iff.1 hpre _ _
      (isClosed_iUnion_tile hΓ hc hA) (isClosed_iUnion_tile hΓ hc hB)
      (fun x _ => by
        obtain ⟨g, hg, hgx⟩ := exists_mem_tile hc x
        rcases hAB hg with h | h
        · exact .inl (Set.mem_iUnion.2 ⟨⟨g, h⟩, hgx⟩)
        · exact .inr (Set.mem_iUnion.2 ⟨⟨g, h⟩, hgx⟩))
      ⟨c m p₀, left_mem_segment ℝ _ _, Set.mem_iUnion.2 ⟨⟨c m, hcA m⟩, by
        simp only [Set.mem_ofPred_eq, IsometryEquiv.inv_apply_self]; exact base_mem_tile a p₀ R⟩⟩
      ⟨d m p₀, right_mem_segment ℝ _ _, Set.mem_iUnion.2 ⟨⟨d m, hdB m⟩, by
        simp only [Set.mem_ofPred_eq, IsometryEquiv.inv_apply_self]; exact base_mem_tile a p₀ R⟩⟩
    obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hpA
    obtain ⟨h, hh⟩ := Set.mem_iUnion.1 hpB
    exact ⟨p, g, h, g.2, h.2, hg, hh, (convex_closedBall (joinCoord u 0) _).segment_subset
      (Metric.mem_closedBall.2 (le_max_left _ _)) (Metric.mem_closedBall.2 (le_max_right _ _)) hp⟩
  choose p g h hgA hhB hgp hhp hdist using hseg
  have hp : Tendsto p atTop (boundaryNhds (u : OnePoint _)) := by
    rw [boundaryNhds_coe, tendsto_comap_iff, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) hdist ?_
    simpa using (tendsto_iff_dist_tendsto_zero.1 hc').max (tendsto_iff_dist_tendsto_zero.1 hd)
  have hlab := tendsto_label hc hu hp (fun m => hA (hgA m)) hgp
  have hf : ∀ m, (g m)⁻¹ * h m ∈ {f | f ∈ Γ ∧ ∃ x ∈ tile a p₀ R, f⁻¹ x ∈ tile a p₀ R} :=
    fun m => ⟨Γ.mul_mem (Γ.inv_mem (hA (hgA m))) (hB (hhB m)), (g m)⁻¹ (p m), hgp m, by
      rw [mul_inv_rev, inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
      exact hhp m⟩
  choose t ht htS using fun m => hKmem _ (hf m).1 (g m) (hgA m)
    (by rw [mul_inv_cancel_left]; exact hhB m)
  obtain ⟨M, hM⟩ := (((finite_neighbours hΓ hc).biUnion' (t := fun f hf => K f hf.1)
    fun f hf => hK f hf.1).image
      fun t : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => dist p₀ (t⁻¹ p₀)).bddAbove
  refine mem_orbitLimits.2 ⟨_, htS, tendsto_boundaryNhds_of_dist_le hlab (D := M) fun m => ?_⟩
  rw [IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
  exact hM ⟨t m, Set.mem_iUnion₂.2 ⟨_, hf m, ht m⟩, rfl⟩

/-- A commutative set of elements of a lattice has finitely many limits. -/
theorem finite_orbitLimits_of_commute (hΓ : IsTorsionFreeLattice Γ) (hA : A ⊆ Γ)
    (hcomm : ∀ g ∈ A, ∀ h ∈ A, Commute g h) : (orbitLimits p₀ A).Finite := by
  by_cases h1 : ∀ g ∈ A, g = 1
  · refine Set.finite_empty.subset fun u hu => ?_
    obtain ⟨g, hg, hlim⟩ := mem_orbitLimits.1 hu
    simp only [h1 _ (hg _), IsometryEquiv.coe_one, id_eq] at hlim
    exact absurd (tendsto_nhds_unique tendsto_const_nhds (tendsto_boundaryNhds_coe.1 hlim).2)
      (height_pos' p₀).ne'
  push Not at h1
  obtain ⟨t, ht, ht1⟩ := h1
  have hfin : (fixedBoundary t).Finite := by
    rcases fixedBoundary_subsingleton_or_pair hΓ.free hΓ.finite_le (hA ht) ht1 with h | ⟨_, _, -, h⟩
    · exact h.finite
    · rw [h]; exact (Set.finite_singleton _).insert _
  refine (hfin.preimage OnePoint.coe_injective.injOn).subset fun u hu => ?_
  obtain ⟨g, hg, hlim⟩ := mem_orbitLimits.1 hu
  refine boundaryMap_eq_of_tendsto t hlim
    (tendsto_boundaryNhds_of_dist_le hlim (D := dist p₀ (t p₀)) fun m => le_of_eq ?_)
  rw [← IsometryEquiv.mul_apply t, (hcomm t ht (g m) (hg m)).eq, IsometryEquiv.mul_apply,
    IsometryEquiv.dist_eq]

/-- Translates of a set with countably many limits have countably many limits. -/
theorem countable_orbitLimits_mul_left (t : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (hA : (orbitLimits p₀ A).Countable) : (orbitLimits p₀ ((t * ·) '' A)).Countable := by
  refine ((((hA.image ((↑) : _ → OnePoint (EuclideanSpace ℝ (Fin n)))).insert ∞).image
    (boundaryMap t)).preimage OnePoint.coe_injective).mono fun w hw => ?_
  obtain ⟨g, hg, hlim⟩ := mem_orbitLimits.1 hw
  choose s hs hsg using hg
  refine ⟨boundaryMap t⁻¹ w, ?_, boundaryMap_apply_inv t _⟩
  have hlim' := (tendsto_boundaryMap t⁻¹ (w : OnePoint _)).comp hlim
  induction hv : boundaryMap t⁻¹ (w : OnePoint (EuclideanSpace ℝ (Fin n))) using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    rw [hv] at hlim'
    refine Set.mem_insert_of_mem _ ⟨v, mem_orbitLimits.2 ⟨s, hs, hlim'.congr fun m => ?_⟩, rfl⟩
    rw [Function.comp_apply, ← hsg m, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]

/-- Closed limit sets that cover with countable overlap: one is countable. -/
theorem countable_or_countable (hn : 2 ≤ n)
    (hu : orbitLimits p₀ A ∪ orbitLimits p₀ B = Set.univ)
    (hint : (orbitLimits p₀ A ∩ orbitLimits p₀ B).Countable) :
    (orbitLimits p₀ A).Countable ∨ (orbitLimits p₀ B).Countable := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hU := (hint.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  by_cases hne : ((orbitLimits p₀ A ∩ orbitLimits p₀ B)ᶜ ∩ orbitLimits p₀ A).Nonempty
  · refine .inr (hint.mono fun z hz => by_contra fun h => ?_)
    obtain ⟨x, hx, hx'⟩ := isPreconnected_closed_iff.1 hU _ _ isClosed_orbitLimits
      isClosed_orbitLimits (fun x _ => hu.symm ▸ Set.mem_univ x) hne ⟨z, h, hz⟩
    exact hx hx'
  · exact .inl (hint.mono fun z hz => by_contra fun h => hne ⟨z, h, hz⟩)

/-- A commutative set of a lattice that is closed under conjugation holds only the identity. -/
theorem eq_one_of_commute_normal (hn : 2 ≤ n) (hΓ : IsTorsionFreeLattice Γ) (hA : A ⊆ Γ)
    (hconj : ∀ h ∈ Γ, ∀ g ∈ A, h * g * h⁻¹ ∈ A) (hcomm : ∀ g ∈ A, ∀ h ∈ A, Commute g h)
    {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ A) : g = 1 := by
  by_contra hg1
  obtain ⟨k, a, R, hc⟩ := hΓ.exists_cuspSystem (by omega) (mk' 0 1 one_pos)
  have hperm : ∀ h ∈ Γ, ∀ ξ ∈ fixedBoundary g, boundaryMap h ξ ∈ fixedBoundary g := by
    intro h hh ξ hξ
    rw [fixedBoundary_eq_of_commute hΓ.free hΓ.finite_le (hA hg) (hA (hconj h hh g hg)) hg1
      (fun he => hg1 (conj_eq_one_iff.1 he)) (hcomm g hg _ (hconj h hh g hg)),
      fixedBoundary_conj_eq_image]
    exact Set.mem_image_of_mem _ hξ
  obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hΓ.free hΓ.finite_le (hA hg) hg1
  obtain ⟨h, hh, hhξ⟩ := hc.exists_boundaryMap_ne hn hΓ ξ
  have hh1 : h ≠ 1 := fun he => hhξ (by rw [he, boundaryMap_one])
  refine hhξ ?_
  rw [← mem_fixedBoundary, ← fixedBoundary_pow_eq hΓ.free hΓ.finite_le hh hh1 two_ne_zero,
    mem_fixedBoundary, sq, boundaryMap_mul]
  rcases fixedBoundary_subsingleton_or_pair hΓ.free hΓ.finite_le (hA hg) hg1 with
    hs | ⟨x, y, -, he⟩
  · exact hs (hperm h hh _ (hperm h hh ξ hξ)) hξ
  have h1 := hperm h hh ξ hξ
  have h2 := hperm h hh _ h1
  rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hξ h1 h2
  by_contra hne
  have h3 : boundaryMap h (boundaryMap h ξ) ≠ boundaryMap h ξ := fun e =>
    hhξ ((boundaryMap_bijective h).1 e)
  grind

end LowDimensionalTopology
