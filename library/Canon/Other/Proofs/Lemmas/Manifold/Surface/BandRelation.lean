import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree

/-!
# Relations between the dual maps of disjoint bands

For finitely many disjoint bands the bands with exactly one side in a given component of the
complement of the cores satisfy a relation: the degrees of their dual maps along any loop, each
with the sign of that side, add up to zero. So if a further band disconnects a connected
complement of cores, its degrees are combinations of those of the others.

## Main results

* `Canon.sum_degree_sides_eq_zero`: the relation of a component;
* `Canon.exists_isConnected_subfamily`: bands with connected complement of cores whose degrees
  span those of the whole family.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] {ι : Type*} {e : ι → ℝ × ℝ → M}

/-- The degrees of the dual map of a band along loops, as integers. -/
def bandDegree {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b) (x : M)
    (a : FundamentalGroup M x) : ℤ :=
  Multiplicative.toAdd (circleDegreeHom
    ⟨IsAnnularBand.dualMap b, continuous_induced_rng.2 hb.contMDiff_dualMap.continuous⟩ x a)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- The two sides of a band lie in the complement of the cores and are connected. -/
theorem side_subset_coreCompl (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (i : ι) (b : Bool) :
    e i '' {q | 0 < coreSide b * q.2} ⊆ coreCompl e ∧
      IsPreconnected (e i '' {q | 0 < coreSide b * q.2}) := by
  refine ⟨image_subset_iff.2 fun q hq => apply_mem_coreCompl he hd i
    (right_ne_zero_of_mul (ne_of_gt hq)), (IsPreconnected.image ?_ _
    (he i).contMDiff.continuous.continuousOn)⟩
  refine Convex.isPreconnected ?_
  exact convex_halfSpace_gt (LinearMap.isLinear
    (coreSide b • (LinearMap.snd ℝ ℝ ℝ))) 0

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- A side of a band that meets a component of the complement of the cores lies in it. -/
theorem side_mem_component (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) {z : M} (i : ι) (b : Bool) {q : ℝ × ℝ}
    (hq : 0 < coreSide b * q.2) :
    e i q ∈ connectedComponentIn (coreCompl e) z ↔
      e i (0, coreSide b) ∈ connectedComponentIn (coreCompl e) z := by
  obtain ⟨hsub, hpre⟩ := side_subset_coreCompl he hd i b
  have h1 : (0, coreSide b) ∈ {q : ℝ × ℝ | 0 < coreSide b * q.2} :=
    show 0 < coreSide b * coreSide b by rw [coreSide_mul_self]; exact one_pos
  have key : ∀ {p p' : ℝ × ℝ}, 0 < coreSide b * p.2 → 0 < coreSide b * p'.2 →
      e i p ∈ connectedComponentIn (coreCompl e) z →
      e i p' ∈ connectedComponentIn (coreCompl e) z := fun {p p'} hp hp' h => by
    rw [connectedComponentIn_eq h]
    exact hpre.subset_connectedComponentIn ⟨p, hp, rfl⟩ hsub ⟨p', hp', rfl⟩
  exact ⟨key hq h1, key h1 hq⟩

/-- The relation of a component of the complement of the cores. -/
theorem sum_degree_sides_eq_zero [Fintype ι] (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (z x : M) (a : FundamentalGroup M x) :
    ∑ i, ((connectedComponentIn (coreCompl e) z).indicator (fun _ => (1 : ℤ)) (e i (0, 1)) -
      (connectedComponentIn (coreCompl e) z).indicator (fun _ => (1 : ℤ)) (e i (0, -1))) *
        bandDegree (he i) x a = 0 := by
  classical
  set W := connectedComponentIn (coreCompl e) z
  set cpos : ι → ℤ := fun i => W.indicator (fun _ => (1 : ℤ)) (e i (0, 1))
  set cneg : ι → ℤ := fun i => W.indicator (fun _ => (1 : ℤ)) (e i (0, -1))
  -- a lift of the product of the dual maps
  let G : ι × (ℝ × ℝ) → ℝ := fun w => cneg w.1 + (cpos w.1 - cneg w.1) * Band.step w.2.2
  let L : M → ℝ := extend (fun w : ι × (ℝ × ℝ) => e w.1 w.2) G fun y =>
    W.indicator (fun _ => (1 : ℝ)) y
  have hfac : FactorsThrough G fun w : ι × (ℝ × ℝ) => e w.1 w.2 := fun w w' h => by
    obtain hij : w.1 = w'.1 := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_range_self w.2) ⟨w'.2, h.symm⟩
    show G w = G w'
    simp only [G, hij]
    rw [((he w'.1).injective_mod w.2 w'.2 (by simpa [hij] using h)).1]
  have hLband : ∀ i q, L (e i q) = cneg i + (cpos i - cneg i) * Band.step q.2 := fun i q =>
    hfac.extend_apply _ (i, q)
  have hLoff : ∀ y, (∀ i, y ∉ range (e i)) → L y = W.indicator (fun _ => (1 : ℝ)) y :=
    fun y hy => extend_apply' _ _ _ fun ⟨w, hw⟩ => hy w.1 ⟨w.2, hw⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have hWo : IsOpen W := (isOpen_coreCompl he).connectedComponentIn
  let K : Set M := ⋃ i, e i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_Icc).image (he i).contMDiff.continuous).isClosed
  have hKmem : ∀ i q, e i q ∉ K → q.2 ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun i q hq hs => hq <| by
    refine mem_iUnion.2 ⟨i, ((Int.fract q.1, q.2)),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hs⟩, ?_⟩
    rw [← (he i).apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]
  have hLK : ∀ y ∉ K, L y = W.indicator (fun _ => (1 : ℝ)) y := fun y hy => by
    by_cases hr : ∃ i, y ∈ range (e i)
    · obtain ⟨i, q, rfl⟩ := hr
      rw [hLband]
      rcases not_and_or.1 (hKmem i q hy) with h | h
      · have hq : 0 < coreSide false * q.2 := by simp [coreSide]; linarith [not_le.1 h]
        rw [Band.step, Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h]), mul_zero,
          add_zero]
        by_cases hm : e i (0, -1) ∈ W
        · rw [indicator_of_mem
            ((side_mem_component he hd i false hq).2 (by simpa [coreSide] using hm))]
          simp [cneg, hm]
        · rw [indicator_of_notMem fun h' => hm (by
            simpa [coreSide] using (side_mem_component he hd i false hq).1 h')]
          simp [cneg, hm]
      · have hq : 0 < coreSide true * q.2 := by simp [coreSide]; linarith [not_le.1 h]
        rw [Band.step, Real.smoothTransition.one_of_one_le (by linarith [not_le.1 h]), mul_one,
          add_sub_cancel]
        by_cases hm : e i (0, 1) ∈ W
        · rw [indicator_of_mem
            ((side_mem_component he hd i true hq).2 (by simpa [coreSide] using hm))]
          simp [cpos, hm]
        · rw [indicator_of_notMem fun h' => hm (by
            simpa [coreSide] using (side_mem_component he hd i true hq).1 h')]
          simp [cpos, hm]
    · push Not at hr
      exact hLoff y hr
  have hLc : Continuous L := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ K
    · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hy
      rw [ContinuousAt, ← (Band.isOpenMap_band (he i)).map_nhds_eq
        ((he i).contMDiff.continuous.continuousAt), tendsto_map'_iff,
        show L ∘ e i = fun q => (cneg i : ℝ) + (cpos i - cneg i) * Band.step q.2 from
          funext (hLband i), hLband]
      exact (continuous_const.add (continuous_const.mul
        (Band.contDiff_step.continuous.comp continuous_snd))).continuousAt
    · -- off the strips the lift is locally constant
      have hcl : ∀ᶠ y' in 𝓝 y, y' ∈ W ↔ y ∈ W := by
        have hyc : y ∈ coreCompl e := fun i t h => hy (mem_iUnion.2 ⟨i, by
          refine ⟨(Int.fract t, 0),
            ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by norm_num⟩, ?_⟩
          rw [← h, ← (he i).apply_add_int (Int.fract t) 0 ⌊t⌋, Int.fract_add_floor]⟩)
        filter_upwards [(isOpen_coreCompl he).connectedComponentIn.mem_nhds
          (mem_connectedComponentIn hyc)] with y' hy'
        refine ⟨fun h => ?_, fun h => ?_⟩
        · show y ∈ connectedComponentIn (coreCompl e) z
          rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy']
          exact mem_connectedComponentIn hyc
        · show y' ∈ connectedComponentIn (coreCompl e) z
          rw [connectedComponentIn_eq h]
          exact hy'
      refine (continuousAt_const (y := W.indicator (fun _ => (1 : ℝ)) y)).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hy, hcl] with y' h1 h2
      rw [hLK y' h1]
      by_cases h : y ∈ W <;> simp [h, h2]
  -- exponentiated it is the product of the dual maps with the signs
  let D : ι → C(M, Circle) := fun i =>
    ⟨IsAnnularBand.dualMap (e i), continuous_induced_rng.2 (he i).contMDiff_dualMap.continuous⟩
  let f : C(M, Circle) := ⟨fun y => ∏ i, D i y ^ (cpos i - cneg i),
    continuous_finsetProd _ fun i _ => (D i).continuous.zpow _⟩
  have hf : ∀ y, Circle.exp (2 * π * L y) = f y := fun y => by
    show _ = ∏ i, D i y ^ (cpos i - cneg i)
    have hone : ∀ i, y ∉ range (e i) → D i y ^ (cpos i - cneg i) = 1 := fun i hy => by
      rw [show D i y = 1 from (he i).dualMap_eq_one fun h => hy (image_subset_range _ _ h),
        one_zpow]
    by_cases hr : ∃ i, y ∈ range (e i)
    · obtain ⟨i, q, rfl⟩ := hr
      rw [Finset.prod_eq_single i (fun j _ hj => hone j
        (disjoint_left.1 (hd (Ne.symm hj)) (mem_range_self q))) (by simp), hLband,
        show D i (e i q) = Band.phase q.2 from (he i).dualMap_apply q, mul_add,
        Circle.exp_add, show 2 * π * (((cpos i : ℝ) - cneg i) * Band.step q.2) =
          ((cpos i - cneg i : ℤ) : ℝ) * (2 * π * Band.step q.2) by push_cast; ring,
        Circle.exp_intCast_mul, show Circle.exp (2 * π * (cneg i : ℝ)) = 1 by
          rw [Circle.exp_eq_one]; exact ⟨cneg i, by ring⟩, one_mul]
      rfl
    · push Not at hr
      rw [Finset.prod_eq_one fun i _ => hone i (hr i), hLoff y hr]
      by_cases hW : y ∈ W <;> simp [hW]
  have h := circleDegreeHom_eq_one_of_lift f ⟨fun y => 2 * π * L y, by fun_prop⟩ hf x a
  rw [show f = ∏ i, (D i) ^ (cpos i - cneg i) from ContinuousMap.ext fun y => by simp [f],
    circleDegreeHom_prod] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_prod, toAdd_one] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  let φ : C(M, Circle) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => circleDegreeHom g x a) fun g g' => circleDegreeHom_mul g g' x a
  show _ = Multiplicative.toAdd (φ (D i ^ (cpos i - cneg i)))
  rw [map_zpow, toAdd_zpow, smul_eq_mul]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  [T2Space M] in
/-- The cores of the remaining bands leave the complement of the cores of a part. -/
theorem coreCompl_finset_eq [DecidableEq ι] (s : Finset ι) (j : ι) :
    coreCompl (fun i : (insert j s : Finset ι) => e i) =
      coreCompl (fun i : s => e i) \ range fun t => e j (t, 0) := by
  ext y
  simp [coreCompl, and_comm]

/-- Some bands have connected complement of cores and degrees that span those of all bands. -/
theorem exists_isConnected_subfamily [Fintype ι] [ConnectedSpace M]
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (x : M) :
    ∃ s : Finset ι, IsConnected (coreCompl fun i : s => e i) ∧
      ∀ j, bandDegree (he j) x ∈ Submodule.span ℤ (range fun i : s => bandDegree (he i) x) := by
  classical
  have he' : ∀ (s : Finset ι) (i : s), IsAnnularBand (𝓡 2) (e i) := fun _ i => he i
  have hd' : ∀ s : Finset ι, Pairwise (Disjoint on fun i : s => range (e i)) := fun _ i j h =>
    hd (Subtype.coe_ne_coe.2 h)
  obtain ⟨s, hs, hmax⟩ := (Finset.univ.filter fun s : Finset ι =>
      IsConnected (coreCompl fun i : s => e i)).exists_max_image (fun s => s.card)
    ⟨∅, by simpa [coreCompl] using isConnected_univ (α := M)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmax
  refine ⟨s, hs, fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  set t := insert j s with ht
  have hts : coreCompl (fun i : t => e i) ⊆ coreCompl fun i : s => e i :=
    (coreCompl_finset_eq s j).le.trans sdiff_subset
  have hband : ∀ q, e j q ∈ coreCompl fun i : s => e i := fun q i u h =>
    disjoint_left.1 (hd fun hh : (i : ι) = j => hj (hh ▸ i.2)) (mem_range_self _) ⟨q, h.symm⟩
  have hband' : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e j q ∈ coreCompl fun i : t => e i := fun q hq =>
    apply_mem_coreCompl (he' t) (hd' t) ⟨j, Finset.mem_insert_self j s⟩ hq
  have hnc : ¬ IsPreconnected (coreCompl fun i : t => e i) := fun h => by
    have := hmax t ⟨⟨_, hband' (0, 1) one_ne_zero⟩, h⟩
    rw [ht, Finset.card_insert_of_notMem hj] at this
    omega
  set W := connectedComponentIn (coreCompl fun i : t => e i) (e j (0, 1))
  have hpos : e j (0, 1) ∈ W := mem_connectedComponentIn (hband' _ one_ne_zero)
  have hneg : e j (0, -1) ∉ W := fun hneg => hnc <| by
    -- otherwise the component with the core is all of the complement of the other cores
    have hside : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e j q ∈ W := fun q hq => by
      rcases hq.lt_or_gt with h | h
      · exact (side_mem_component (he' t) (hd' t) ⟨j, Finset.mem_insert_self j s⟩ false
          (by simpa [coreSide] using h)).2 (by simpa [coreSide] using hneg)
      · exact (side_mem_component (he' t) (hd' t) ⟨j, Finset.mem_insert_self j s⟩ true
          (by simpa [coreSide] using h)).2 (by simpa [coreSide] using hpos)
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
    have hopen := (isOpen_coreCompl (he' t)).connectedComponentIn (x := e j (0, 1))
    have hsub : (coreCompl fun i : s => e i) ⊆ W ∪ range (e j) := by
      refine hs.isPreconnected.subset_of_closure_inter_subset
        (hopen.union (Band.isOpenMap_band (he j)).isOpen_range)
        ⟨_, hband (0, 0), .inr (mem_range_self _)⟩ fun y ⟨hy, hys⟩ => ?_
      by_contra hn
      have hyt : y ∈ coreCompl fun i : t => e i := by
        rw [coreCompl_finset_eq]
        exact ⟨hys, fun ⟨u, hu⟩ => hn (.inr ⟨_, hu⟩)⟩
      obtain ⟨y', hy', hy'W⟩ := mem_closure_iff.1 hy _
        ((isOpen_coreCompl (he' t)).connectedComponentIn (x := y)) (mem_connectedComponentIn hyt)
      refine hn (.inl ?_)
      have hW' : y' ∈ W := hy'W.elim id fun ⟨q, hq⟩ => hq ▸ hside q fun h0 => by
        have := connectedComponentIn_subset _ _ hy'
        rw [coreCompl_finset_eq] at this
        exact this.2 ⟨q.1, by rw [← hq, ← h0]⟩
      show y ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq hW', ← connectedComponentIn_eq hy']
      exact mem_connectedComponentIn hyt
    refine (isPreconnected_connectedComponentIn (x := e j (0, 1))).subset_closure
      (connectedComponentIn_subset _ _) fun y hy => ?_
    rcases hsub (hts hy) with h | ⟨q, rfl⟩
    · exact subset_closure h
    · refine subset_closure (hside q fun h0 => ?_)
      rw [coreCompl_finset_eq] at hy
      exact hy.2 ⟨q.1, by rw [← h0]⟩
  have hrel : ∀ a, ∑ i ∈ t, (W.indicator (fun _ => (1 : ℤ)) (e i (0, 1)) -
      W.indicator (fun _ => (1 : ℤ)) (e i (0, -1))) * bandDegree (he i) x a = 0 := fun a => by
    rw [← Finset.sum_coe_sort]
    exact sum_degree_sides_eq_zero (he' t) (hd' t) _ x a
  have hfun : bandDegree (he j) x = -∑ i ∈ s, (W.indicator (fun _ => (1 : ℤ)) (e i (0, 1)) -
      W.indicator (fun _ => (1 : ℤ)) (e i (0, -1))) • bandDegree (he i) x := funext fun a => by
    have := hrel a
    rw [ht, Finset.sum_insert hj, indicator_of_mem hpos, indicator_of_notMem hneg, sub_zero,
      one_mul] at this
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  rw [hfun]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))

end Canon
