import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands.Foot
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band

/-!
# The bands of the saddles on the middle surface

In a linear chart at a saddle of index one a thin tube about a circle round the saddle in its
unstable plane lies off both graphs and meets each orbit once, so its foot is a band on the middle
surface. The bands of different saddles can be made disjoint.

## Main definitions and results

* `HeegaardFlow.MiddleSurface.SaddleBands m`: charts, radii and a thickness with these properties;
* `HeegaardFlow.MiddleSurface.exists_saddleBands_chart_eq`, `nonempty_saddleBands`: they exist.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)
  {q : M.carrier} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {r : ℝ}

omit m in
/-- The orbits through the ring come from the saddle. -/
theorem tendsto_atBot_symm_of_mem_saddleRing (hc : IsLinearChart H.field q 1 φ) (hr : 0 < r)
    (hsub : coordBox r ⊆ φ.target) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ saddleRing r) :
    Tendsto (fun t => H.flow t (φ.symm y)) atBot (𝓝 q) := by
  have hb := saddleRing_subset_coordBox hr hy
  refine (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field hr hsub).2 ⟨0, ?_⟩
  simp only [H.isFlow.map_zero, φ.right_inv (hsub hb)]
  refine ⟨φ.map_target (hsub hb), hb, fun l hl => ?_⟩
  obtain rfl : l = 0 := Fin.ext (by
    have := morseSign_eq_neg_one_iff.1 hl
    simp; omega)
  exact hy.1

/-- The ring lies off both graphs. -/
theorem saddleRing_subset_chartDomain (hq : q ∈ H.zeros 1) (hc : IsLinearChart H.field q 1 φ)
    (hr : 0 < r) (hsub : coordBox r ⊆ φ.target) : saddleRing r ⊆ m.chartDomain φ := fun y hy => by
  have hb := saddleRing_subset_coordBox hr hy
  refine ⟨hsub hb, m.mem_range_iff.2 ?_⟩
  set x := φ.symm y
  have hlim := tendsto_atBot_symm_of_mem_saddleRing hc hr hsub hy
  have hne : x ≠ q := fun e => by
    have h := congrArg φ e
    rw [φ.right_inv (hsub hb), hc.map_center] at h
    simpa [radialSq, h, hr.ne'] using hy.2.symm
  have hfix : ∀ i, x ∉ H.zeros i := fun i hi => hne <| tendsto_nhds_unique
    (tendsto_const_nhds.congr fun t => (H.toLinearZeroFlow.flow_zero_eq hi t).symm) hlim
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨q', hq', h'⟩)
    · exact hfix 0 h
    · obtain ⟨p, hp, hp'⟩ :=
        H.hasBranchesToExtrema.1 x q' hq' (fun e => hfix 1 (e.symm ▸ hq')) h'
      exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hq
        (tendsto_nhds_unique hp' hlim ▸ hp)
  · rintro (h | ⟨q', hq', h'⟩)
    · exact hfix 3 h
    · exact LinearZeroFlow.notMem_zeros_of_le_one le_rfl le_rfl hq
        (tendsto_nhds_unique h' hlim ▸ hq')

/-- Distinct points of the ring lie on distinct orbits. -/
theorem injOn_chartFoot_saddleRing (hq : q ∈ H.zeros 1) (hc : IsLinearChart H.field q 1 φ)
    (hr : 0 < r) (hsub : coordBox r ⊆ φ.target) : InjOn (m.chartFoot φ) (saddleRing r) := by
  have key : ∀ {y y'}, y ∈ saddleRing r → y' ∈ saddleRing r → ∀ t ≤ 0,
      H.flow t (φ.symm y) = φ.symm y' → y = y' := fun {y y'} hy hy' t ht he => by
    have hb := saddleRing_subset_coordBox hr hy
    have hm : linFlow 1 t y ∈ coordBox r := fun l => by
      fin_cases l
      · simp [hy.1, hr.le]
      all_goals
        simp [morseSign, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 ht)).trans (hb _)
    rw [hc.flow_symm H.isFlow H.contMDiff_field hsub hb hm] at he
    have hy'' : linFlow 1 t y = y' :=
      φ.symm.injOn (hsub hm) (hsub (saddleRing_subset_coordBox hr hy')) he
    have h2 : exp t ^ 2 * (r / 2) ^ 2 = 1 * (r / 2) ^ 2 := by
      rw [one_mul]
      conv_rhs => rw [← hy'.2, ← hy'']
      rw [← hy.2]
      simp [radialSq, morseSign]
      ring
    have ht0 : t = 0 := by
      have h3 := mul_right_cancel₀ (by positivity) h2
      rw [← exp_nat_mul, exp_eq_one_iff] at h3
      simpa using h3
    rw [← hy'', ht0, linFlow_zero]
  intro y hy y' hy' he
  obtain ⟨t, ht⟩ := (m.foot_eq_iff (m.saddleRing_subset_chartDomain hq hc hr hsub hy).2
    (m.saddleRing_subset_chartDomain hq hc hr hsub hy').2).1 he
  rcases le_total t 0 with h | h
  · exact key hy hy' t h ht
  · exact (key hy' hy (-t) (neg_nonpos.2 h) (ht ▸ H.isFlow.neg_apply _ _)).symm

/-- The differential of the foot together with the distance from the axis is bijective on the
ring. -/
theorem bijective_mfderiv_chartFoot_prod_radialSq (hc : IsLinearChart H.field q 1 φ) (hr : r ≠ 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ m.chartDomain φ) (hR : radialSq y = (r / 2) ^ 2) :
    Bijective (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) (fun z => (m.chartFoot φ z, radialSq z)) y) := by
  have hf := (m.contMDiffAt_chartFoot hc.mem_atlas hy).mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (2 * y 1) • EuclideanSpace.proj (1 : Fin 3) + (2 * y 2) • EuclideanSpace.proj (2 : Fin 3)
  have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ) radialSq y D := by
    refine hasMFDerivAt_iff_hasFDerivAt.2 ?_
    have h : ∀ l : Fin 3, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z l ^ 2)
        ((2 * y l) • EuclideanSpace.proj l) y := fun l => by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt (x := y)).pow 2
    exact (h 1).add (h 2)
  rw [(hf.hasMFDerivAt.prodMk hD).mfderiv]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (differential (𝓡 3) (𝓡 2) (m.chartFoot φ) y).prod D
  change Bijective L
  have hi : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    obtain ⟨c, rfl⟩ := m.exists_smul_of_differential_chartFoot_eq_zero hc hy h1
    have hc0 : c * (2 * (r / 2) ^ 2) = 0 := by
      rw [← hR]
      simp [L, D, rateMap, morseSign] at h2
      simp only [radialSq]
      rcases h2 with rfl | h2
      · simp
      · linear_combination c * h2
    rcases mul_eq_zero.1 hc0 with e | e
    · simp [e]
    · simp [hr] at e
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hi⟩

/-- The foot of a thin tube is an immersion. -/
theorem bijective_mfderiv_chartFoot_saddleTube {η : ℝ} (hc : IsLinearChart H.field q 1 φ)
    (hr : r ≠ 0) (hη : η ≠ 0) {p : ℝ × ℝ} (hp : saddleTube r η p ∈ m.chartDomain φ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => m.chartFoot φ (saddleTube r η p)) p) := by
  have hf := (m.contMDiffAt_chartFoot hc.mem_atlas hp).mdifferentiableAt (by simp)
  have ht := ((contDiff_saddleTube (r := r) (η := η)).differentiable (by simp) p).hasFDerivAt
  change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (m.chartFoot φ ∘ saddleTube r η) p)
  rw [(hf.hasMFDerivAt.comp p (hasMFDerivAt_iff_hasFDerivAt.2 ht)).mfderiv]
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (differential (𝓡 3) (𝓡 2) (m.chartFoot φ) (saddleTube r η p)).comp
      (fderiv ℝ (saddleTube r η) p)
  change Bijective L
  have hi : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    obtain ⟨c, hc'⟩ := m.exists_smul_of_differential_chartFoot_eq_zero hc hp hv
    exact eq_zero_of_fderiv_saddleTube_eq_smul hr hη hc'
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hi⟩

/-- A neighbourhood of the ring on which the foot and the distance from the axis separate
points. -/
theorem exists_isOpen_injOn_chartFoot (hq : q ∈ H.zeros 1) (hc : IsLinearChart H.field q 1 φ)
    (hr : 0 < r) (hsub : coordBox r ⊆ φ.target) :
    ∃ U, IsOpen U ∧ saddleRing r ⊆ U ∧ U ⊆ m.chartDomain φ ∧
      InjOn (fun y => (m.chartFoot φ y, radialSq y)) U := by
  have hd := m.saddleRing_subset_chartDomain hq hc hr hsub
  have hh : ∀ y ∈ saddleRing r, ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) 1
      (fun z => (m.chartFoot φ z, radialSq z)) y := fun y hy =>
    ((m.contMDiffAt_chartFoot hc.mem_atlas (hd hy)).of_le (by simp)).prodMk
      (((contDiff_piLp 2).1 contDiff_id 1).pow 2 |>.add
        (((contDiff_piLp 2).1 contDiff_id 2).pow 2)).contMDiff.contMDiffAt
  obtain ⟨U, hU, hKU, hinj⟩ := InjOn.exists_isOpen_superset
    (f := fun z => (m.chartFoot φ z, radialSq z))
    (fun y hy y' hy' e => m.injOn_chartFoot_saddleRing hq hc hr hsub hy hy' (Prod.ext_iff.1 e).1)
    (isCompact_saddleRing hr) (fun y hy => (hh y hy).continuousAt)
    fun y hy => exists_injOn_nhds_of_bijective_mfderiv (hh y hy)
      (m.bijective_mfderiv_chartFoot_prod_radialSq hc hr.ne' (hd hy) hy.2)
  exact ⟨U ∩ m.chartDomain φ, hU.inter m.isOpen_chartDomain, subset_inter hKU hd,
    inter_subset_right, hinj.mono inter_subset_left⟩

/-- Linear charts at the saddles of index one with tubes in them whose feet are disjoint bands. -/
structure SaddleBands where
  /-- The charts. -/
  chart : H.zeros 1 → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))
  /-- The radii of cubes in the charts. -/
  radius : H.zeros 1 → ℝ
  /-- The thickness of the tubes. -/
  thickness : ℝ
  isLinearChart : ∀ q, IsLinearChart H.field q.1 1 (chart q)
  radius_pos : ∀ q, 0 < radius q
  box_subset : ∀ q, coordBox (radius q) ⊆ (chart q).target
  thickness_pos : 0 < thickness
  two_mul_thickness_le : ∀ q, 2 * thickness ≤ radius q
  tube_mem : ∀ q p, saddleTube (radius q) thickness p ∈ m.chartDomain (chart q)
  isAnnularBand : ∀ q, IsAnnularBand (𝓡 2)
    fun p => m.chartFoot (chart q) (saddleTube (radius q) thickness p)
  disjoint : Pairwise fun q q' => Disjoint
    (range fun p => m.chartFoot (chart q) (saddleTube (radius q) thickness p))
    (range fun p => m.chartFoot (chart q') (saddleTube (radius q') thickness p))

variable {m} in
/-- The coordinates of the tubes, foot and time, are smooth. -/
theorem SaddleBands.contMDiff_coords_tube (B : m.SaddleBands) (q : H.zeros 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞
      fun p => m.coords ((B.chart q).symm (saddleTube (B.radius q) B.thickness p)) := fun p =>
  ((m.contMDiffAt_coords (B.tube_mem q p).2).comp _
    ((contMDiffOn_symm_of_mem_maximalAtlas (B.isLinearChart q).mem_atlas).contMDiffAt
      ((B.chart q).open_target.mem_nhds (B.tube_mem q p).1))).comp p
    contDiff_saddleTube.contMDiff.contMDiffAt

/-- The saddles of index one have disjoint bands on the middle surface, in any given linear
charts at them. -/
theorem exists_saddleBands_chart_eq
    (φ : H.zeros 1 → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)))
    (hc : ∀ q, IsLinearChart H.field q.1 1 (φ q)) (r : H.zeros 1 → ℝ) (hr : ∀ q, 0 < r q)
    (hsub : ∀ q, coordBox (r q) ⊆ (φ q).target) : ∃ B : m.SaddleBands, B.chart = φ := by
  choose U hU hKU hUd hinj using fun q : H.zeros 1 =>
    m.exists_isOpen_injOn_chartFoot q.2 (hc q) (hr q) (hsub q)
  -- The feet of the rings are disjoint compact sets.
  have hcont : ∀ q, ContinuousOn (m.chartFoot (φ q)) (m.chartDomain (φ q)) := fun q y hy =>
    (m.contMDiffAt_chartFoot (hc q).mem_atlas hy).continuousAt.continuousWithinAt
  set C : H.zeros 1 → Set m.surface.carrier := fun q => m.chartFoot (φ q) '' saddleRing (r q)
  have hC : ∀ q, IsCompact (C q) := fun q =>
    (isCompact_saddleRing (hr q)).image_of_continuousOn ((hcont q).mono ((hKU q).trans (hUd q)))
  have hdisj : Pairwise fun q q' => Disjoint (C q) (C q') := fun q q' hne =>
    disjoint_left.2 fun p ⟨y, hy, e⟩ ⟨y', hy', e'⟩ => by
      obtain ⟨t, ht⟩ := (m.foot_eq_iff (hUd q (hKU q hy)).2 (hUd q' (hKU q' hy')).2).1
        (e.trans e'.symm)
      have h' := tendsto_atBot_symm_of_mem_saddleRing (hc q') (hr q') (hsub q') hy'
      rw [← ht, H.toLinearZeroFlow.tendsto_atBot_flow_iff] at h'
      exact hne (Subtype.ext (tendsto_nhds_unique
        (tendsto_atBot_symm_of_mem_saddleRing (hc q) (hr q) (hsub q) hy) h'))
  choose A B hA hB hCA hCB hAB using fun q q' (h : q ≠ q') =>
    SeparatedNhds.of_isCompact_isCompact (hC q) (hC q') (hdisj h)
  set W : H.zeros 1 → Set m.surface.carrier := fun q =>
    ⋂ q', ⋂ h : q ≠ q', A q q' h ∩ B q' q (Ne.symm h)
  have hW : ∀ q, IsOpen (W q) := fun q => isOpen_iInter_of_finite fun q' =>
    isOpen_iInter_of_finite fun h => (hA q q' h).inter (hB q' q _)
  have hCW : ∀ q, C q ⊆ W q := fun q => subset_iInter fun q' => subset_iInter fun h =>
    subset_inter (hCA q q' h) (hCB q' q _)
  have hWd : Pairwise fun q q' => Disjoint (W q) (W q') := fun q q' h =>
    (hAB q q' h).mono ((iInter_subset_of_subset q' (iInter_subset _ h)).trans inter_subset_left)
      ((iInter_subset_of_subset q (iInter_subset _ (Ne.symm h))).trans inter_subset_right)
  have hδ : ∀ q, ∃ δ, 0 < δ ∧
      Metric.thickening δ (saddleRing (r q)) ⊆ U q ∩ m.chartFoot (φ q) ⁻¹' W q := fun q =>
    (isCompact_saddleRing (hr q)).exists_thickening_subset_open
      (((hcont q).mono (hUd q)).isOpen_inter_preimage (hU q) (hW q))
      (subset_inter (hKU q) fun y hy => hCW q (mem_image_of_mem _ hy))
  choose δ hδ0 hδU using hδ
  -- A common thickness.
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ q, 2 * η < min (r q) (δ q) := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q, 2 * η < min (r q) (δ q) :=
      eventually_all.2 fun q => nhdsWithin_le_nhds <| ContinuousAt.eventually_lt
        (continuous_const.mul continuous_id).continuousAt continuousAt_const
        (by simp [hr q, hδ0 q])
    obtain ⟨η, h, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨η, hpos, h⟩
  have hmem : ∀ q p, saddleTube (r q) η p ∈ U q ∩ m.chartFoot (φ q) ⁻¹' W q := fun q p =>
    hδU q (Metric.mem_thickening_iff.2 ⟨_, saddleTube_zero_mem p.1,
      (dist_saddleTube_le hη0.le p).trans_lt ((hη q).trans_le (min_le_right _ _))⟩)
  refine ⟨⟨φ, r, η, hc, hr, hsub, hη0, fun q => ((hη q).trans_le (min_le_left _ _)).le,
    fun q p => hUd q (hmem q p).1, fun q => ?_, fun q q' h => (hWd h).mono
      (range_subset_iff.2 fun p => (hmem q p).2) (range_subset_iff.2 fun p => (hmem q' p).2)⟩, rfl⟩
  refine ⟨fun p => ((m.contMDiffAt_chartFoot (hc q).mem_atlas (hUd q (hmem q p).1))).comp p
      contDiff_saddleTube.contMDiff.contMDiffAt,
    fun x s => by simp only [saddleTube_add_one], fun p p' he => ?_,
    fun p => m.bijective_mfderiv_chartFoot_saddleTube (hc q) (hr q).ne' hη0.ne'
      (hUd q (hmem q p).1)⟩
  exact saddleTube_injective_mod (hr q).ne' hη0.ne'
    (hinj q (hmem q p).1 (hmem q p').1 (Prod.ext he
      ((radialSq_saddleTube p).trans (radialSq_saddleTube p').symm)))

/-- The saddles of index one have disjoint bands on the middle surface. -/
theorem nonempty_saddleBands : Nonempty m.SaddleBands := by
  choose φ hc r hr hsub using fun q : H.zeros 1 => H.toLinearZeroFlow.exists_chart_box q.2
  obtain ⟨B, -⟩ := m.exists_saddleBands_chart_eq φ hc r hr hsub
  exact ⟨B⟩

end HeegaardFlow.MiddleSurface

end Canon
