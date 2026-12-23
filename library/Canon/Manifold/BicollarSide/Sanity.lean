/-
Tests for bicollars bounding a region.
-/
import Canon.Manifold.BicollarSide
import Canon.Lemmas.WRT.EquatorFrontier
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Tests for `Manifold.IsBicollarBounding`

* Example: the collar of the equator of the 3-sphere bounds the lower hemisphere.
* Non-examples: it does not bound the upper hemisphere, nor the lower one without its pole.
* Properties: the closure of the region adds exactly the hypersurface, the reversed collar bounds
  the complement of that closure, and the collar is a two-sided collar in the topological sense.
-/

namespace Manifold

open scoped Manifold ContDiff
open Set Function

namespace BicollarSideTest

variable {EE HE EM HM : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EE HE} {I : ModelWithCorners ℝ EM HM}
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {C : E × ℝ → M} {V : Set M}

open WRT in
/-- Example. The collar of the equator of the 3-sphere bounds the lower hemisphere. -/
theorem isBicollarBounding_equator (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsBicollarBounding (𝓡 2) (𝓡 3) (Hemisphere.bicollar v) (Hemisphere.lower v) :=
  ⟨Hemisphere.isLocalDiffeomorph_bicollar v, Hemisphere.injective_bicollar v,
    (Hemisphere.lower v).2, Hemisphere.frontier_lower v,
    fun p t => Hemisphere.inner_bicollar_neg_iff v (p, t)⟩

open WRT in
/-- Non-example. The collar of the equator does not bound the upper hemisphere. -/
theorem not_isBicollarBounding_upper (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsBicollarBounding (𝓡 2) (𝓡 3) (Hemisphere.bicollar v) (Hemisphere.upper v) := by
  rintro ⟨-, -, -, -, h⟩
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact absurd ((h p 1).1 ((Hemisphere.inner_bicollar_pos_iff v (p, 1)).2 one_pos)) (by norm_num)

open WRT in
/-- Non-example. Without its pole the lower hemisphere is not bounded by the equator alone. -/
theorem not_isBicollarBounding_puncture (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsBicollarBounding (𝓡 2) (𝓡 3) (Hemisphere.bicollar v)
      ((Hemisphere.lower v : Set _) \ {-v}) := by
  rintro ⟨-, -, -, hfr, -⟩
  have hs : (-v) ∈ (Hemisphere.lower v : Set _) := by
    show inner ℝ ((-v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4)) < 0
    simp [norm_eq_of_mem_sphere]
  have : Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨v, -v, ne_neg_of_mem_unit_sphere ℝ v⟩
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere ?_ 0 1)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := { toNonempty := ⟨v⟩ }
  have hmem : -v ∈ frontier ((Hemisphere.lower v : Set _) \ {-v}) := by
    refine ⟨?_, fun h => (interior_subset h).2 rfl⟩
    rw [sdiff_eq, inter_comm]
    exact mem_closure_iff.2 fun U hU hvU => by
      obtain ⟨x, ⟨hxU, hxL⟩, hx⟩ := (dense_compl_singleton (-v)).inter_open_nonempty _
        (hU.inter (Hemisphere.lower v).2) ⟨-v, hvU, hs⟩
      exact ⟨x, hxU, hx, hxL⟩
  rw [hfr] at hmem
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, h⟩ := hmem
  obtain rfl : t = 0 := ht
  exact lt_irrefl _ ((Hemisphere.inner_bicollar_neg_iff v (p, 0)).1 (h.symm ▸ hs))

/-- Property. The closure of the region is the region with the hypersurface. -/
theorem closure_eq (h : IsBicollarBounding J I C V) : closure V = V ∪ C '' (univ ×ˢ {0}) := by
  rw [closure_eq_self_union_frontier, h.2.2.2.1]

/-- Property. The collar is open in the manifold and is a topological two-sided collar. -/
theorem nonempty_bicollar (h : IsBicollarBounding J I C V) :
    Nonempty (ContinuousMap.Bicollar
      (⟨fun p => C (p, 0), h.1.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
        C(E, M))) :=
  ⟨⟨⟨C, h.1.contMDiff.continuous⟩, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    h.1.contMDiff.continuous h.2.1 h.1.isLocalHomeomorph.isOpenMap, fun _ => rfl⟩⟩

/-- Property. The positive levels fill the other side: they miss the closure of the region. -/
theorem notMem_closure (h : IsBicollarBounding J I C V) {p : E} {t : ℝ} (ht : 0 < t) :
    C (p, t) ∉ closure V := by
  rw [closure_eq h]
  rintro (hV | ⟨⟨q, s⟩, ⟨-, hs⟩, hq⟩)
  · exact lt_asymm ht ((h.2.2.2.2 p t).1 hV)
  · exact ht.ne' ((congrArg Prod.snd (h.2.1 hq)).symm.trans hs)

/-- Property. The reversed collar bounds the other side. -/
theorem isBicollarBounding_reverse (h : IsBicollarBounding J I C V) :
    IsBicollarBounding J I (fun q : E × ℝ => C (q.1, -q.2)) (closure V)ᶜ := by
  have hneg : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : E → E) fun t : ℝ => -t) :=
    (Diffeomorph.prodCongr (Diffeomorph.refl J E ∞)
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv.toDiffeomorph).isLocalDiffeomorph
  have himage : (fun q : E × ℝ => C (q.1, -q.2)) '' (univ ×ˢ {0}) = C '' (univ ×ˢ {0}) := by
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(p, -t), ⟨mem_univ _, by simp [show t = 0 from ht]⟩, rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(p, -t), ⟨mem_univ _, by simp [show t = 0 from ht]⟩, by simp⟩
  refine ⟨fun q => (hneg q).comp I _ (h.1 (q.1, -q.2)), ?_, isClosed_closure.isOpen_compl, ?_,
    fun p t => ?_⟩
  · intro q q' hq
    have hq' : ((q.1, -q.2) : E × ℝ) = (q'.1, -q'.2) := h.2.1 hq
    exact Prod.ext (Prod.ext_iff.1 hq').1 (neg_injective (Prod.ext_iff.1 hq').2)
  · rw [himage, frontier_compl]
    refine Subset.antisymm (frontier_closure_subset.trans h.2.2.2.1.subset) ?_
    rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    obtain rfl : t = 0 := ht
    refine ⟨closure_closure.symm.subset ((closure_eq h).symm.subset
      (Or.inr (mem_image_of_mem C ⟨mem_univ _, rfl⟩))), fun hi => ?_⟩
    have hev : ∀ᶠ t : ℝ in nhds 0, C (p, t) ∈ closure V :=
      ((h.1.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0).eventually
        (mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨t, hV, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact notMem_closure h ht hV
  · constructor
    · intro hn
      by_contra ht
      refine hn ?_
      rw [closure_eq h]
      rcases (not_lt.1 ht).lt_or_eq with ht | rfl
      · exact Or.inl ((h.2.2.2.2 p _).2 (neg_neg_iff_pos.2 ht))
      · exact Or.inr ⟨(p, -0), ⟨mem_univ _, by simp⟩, rfl⟩
    · exact fun ht => notMem_closure h (neg_pos.2 ht)

end BicollarSideTest

end Manifold
