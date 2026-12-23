/-
A region carried by a partial homeomorphism keeps its Euler characteristic and its corners.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Regions on one sheet

The decomposed surface of a surface diagram maps to the surface by a local homeomorphism that
takes each region, with its closure, into the surface by one sheet.  Let a partial homeomorphism
carry two families of sets to two others on its source, and let the closure of a region lie in
the source.  Then the image is a region, with as many corners and the same Euler characteristic,
so the term of the region in the Euler measure is kept.

## Main results

* `FloerAnalysis.Sheet.image_mem_regions`: the image is a region.
* `FloerAnalysis.Sheet.cornerCount_image`: it has as many corners.
* `FloerAnalysis.Sheet.eulerTerm_image`: it has the same weight in the Euler measure.
* `FloerAnalysis.Sheet.eulerMeasure_pushforward`: the Euler measure of a sum over sheets.
-/

noncomputable section

open Set Filter Topology Metric
open HeegaardFloer (cornerSet)

namespace FloerAnalysis.Sheet

universe u

variable {S S' : Type u} [TopologicalSpace S] [TopologicalSpace S'] {d d' : ℕ}
  {a b : Fin d → Set S} {a' b' : Fin d' → Set S'}

/-- A partial homeomorphism carries the two families on its source to the two others. -/
structure CarriesCurves (h : OpenPartialHomeomorph S' S) (a b : Fin d → Set S)
    (a' b' : Fin d' → Set S') : Prop where
  /-- The first family is carried. -/
  fst : ∀ q ∈ h.source, (q ∈ curveUnion a' ↔ h q ∈ curveUnion a)
  /-- The second family is carried. -/
  snd : ∀ q ∈ h.source, (q ∈ curveUnion b' ↔ h q ∈ curveUnion b)

variable {h : OpenPartialHomeomorph S' S}

/-- The inverse carries the families back. -/
theorem CarriesCurves.symm (hh : CarriesCurves h a b a' b') : CarriesCurves h.symm a' b' a b where
  fst q hq := by rw [hh.fst _ (h.map_target hq), h.right_inv hq]
  snd q hq := by rw [hh.snd _ (h.map_target hq), h.right_inv hq]

variable (hh : CarriesCurves h a b a' b')
include hh

/-- Off the curves goes to off the curves. -/
theorem mem_offCurves_iff {q : S'} (hq : q ∈ h.source) :
    q ∈ offCurves a' b' ↔ h q ∈ offCurves a b := by
  simp only [offCurves, mem_compl_iff, mem_union, hh.fst q hq, hh.snd q hq]

/-- A crossing chart at the image gives one at the point, which is the given one shrunk. -/
theorem exists_chart {p : S'} (hp : p ∈ h.source)
    {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) (h p) c) :
    ∃ c' : OpenPartialHomeomorph (univ : Set S') ℂ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      Manifold3.IsCrossingChart univ (curveUnion a') (curveUnion b') p c' ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (c'.symm z : S') ∈ h.source ∧ h (c'.symm z : S') = c.symm ((r : ℂ) * z) := by
  set Ψ := h.trans ((Homeomorph.Set.univ S).symm.toOpenPartialHomeomorph.trans c)
  have h0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have hsymm : ∀ z, Ψ.symm z = h.symm (c.symm z : S) := fun z => rfl
  have hmem : (0 : ℂ) ∈ Ψ.target := by
    simp only [Ψ, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
    refine ⟨⟨h0, trivial⟩, ?_⟩
    show (c.symm 0 : S) ∈ h.target
    rw [hc.2.1]
    exact h.map_source hp
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (Ψ.open_target.mem_nhds hmem)
  set r := min ε 1
  have hr : 0 < r := lt_min hε one_pos
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hball : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hz
  have hsub : ball (0 : ℂ) r ⊆ Ψ.target :=
    (ball_subset_ball (min_le_left _ _)).trans hεs
  set Φ := ((Homeomorph.Set.univ S').toOpenPartialHomeomorph.trans Ψ).trans
    (Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (inv_ne_zero hr0)).toOpenPartialHomeomorph
  set c' := Φ.restrOpen (Φ.source ∩ Φ ⁻¹' ball 0 1)
    (Φ.isOpen_inter_preimage isOpen_ball)
  have hΦ : ∀ z, (Φ.symm z : S') = Ψ.symm ((r : ℂ) * z) := fun z => by
    simp [Φ]
    try rfl
  have hΦt : ball (0 : ℂ) 1 ⊆ Φ.target := fun z hz => by
    simp only [Φ, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
    refine ⟨trivial, ?_, trivial⟩
    have hz' := hsub (hball z hz)
    simpa using hz'
  have hsrc : ∀ z ∈ ball (0 : ℂ) 1, h.symm (c.symm ((r : ℂ) * z) : S) ∈ h.source ∧
      h (h.symm (c.symm ((r : ℂ) * z) : S)) = c.symm ((r : ℂ) * z) := fun z hz => by
    have hz' := (hsub (hball z hz))
    simp only [Ψ, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hz'
    exact ⟨h.map_target hz'.2, h.right_inv hz'.2⟩
  refine ⟨c', r, hr, min_le_right _ _, ⟨?_, ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · ext z
    simp only [c', OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target,
      mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hz, -, hz'⟩
      rwa [show Φ.toPartialEquiv.symm z = Φ.symm z from rfl, Φ.right_inv hz] at hz'
    · intro hz
      refine ⟨hΦt hz, Φ.map_target (hΦt hz), ?_⟩
      rwa [show Φ.toPartialEquiv.symm z = Φ.symm z from rfl, Φ.right_inv (hΦt hz)]
  · show (Φ.symm 0 : S') = p
    rw [hΦ, mul_zero, hsymm, hc.2.1, h.left_inv hp]
  · obtain ⟨h1, h2⟩ := hsrc z hz
    show ((Φ.symm z : S') ∈ curveUnion a' ↔ _) ∧ ((Φ.symm z : S') ∈ curveUnion b' ↔ _)
    rw [hΦ, hsymm, hh.fst _ h1, hh.snd _ h1, h2]
    obtain ⟨h3, h4⟩ := hc.2.2 _ ((ball_subset_ball (min_le_right _ _)) (hball z hz))
    rw [h3, h4]
    simp [hr.ne']
  · obtain ⟨h1, h2⟩ := hsrc z hz
    show (Φ.symm z : S') ∈ h.source ∧ h (Φ.symm z : S') = _
    rw [hΦ, hsymm]
    exact ⟨h1, h2⟩

/-- The image of a crossing in the source is a crossing. -/
theorem isCrossing_apply {p : S'} (hp : p ∈ h.source) (hc : IsCrossing a' b' p) :
    IsCrossing a b (h p) := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨c', -, -, -, hc', -⟩ := exists_chart hh.symm (p := h p) (h.map_source hp)
    (c := c) (by rw [h.left_inv hp]; exact hc)
  exact ⟨c', hc'⟩

variable [CompactSpace S'] [T2Space S] {R : Set S'}

omit hh in
/-- The closure of the image of a set with closure in the source is the image of the closure. -/
theorem closure_image_subset (hcl : closure R ⊆ h.source) :
    closure (h '' R) ⊆ h '' closure R :=
  closure_minimal (image_mono subset_closure)
    ((isClosed_closure.isCompact.image_of_continuousOn (h.continuousOn.mono hcl)).isClosed)

variable (hR : R ∈ regions a' b') (hcl : closure R ⊆ h.source)
include hR hcl

/-- **The image of the region is a region.** -/
theorem image_mem_regions (hRo : IsOpen R) : h '' R ∈ regions a b := by
  obtain ⟨q, hq, rfl⟩ := hR
  set R := connectedComponentIn (offCurves a' b') q
  have hqR : q ∈ R := mem_connectedComponentIn hq
  have hsrc : R ⊆ h.source := subset_closure.trans hcl
  have hoff : R ⊆ offCurves a' b' := connectedComponentIn_subset _ _
  have hAoff : h '' R ⊆ offCurves a b := by
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_offCurves_iff hh (hsrc hz)).1 (hoff hz)
  refine ⟨h q, hAoff (mem_image_of_mem h hqR), Subset.antisymm ?_ ?_⟩
  · set C := connectedComponentIn (offCurves a b) (h q)
    have hClosed : closure (h '' R) ∩ offCurves a b ⊆ h '' R := by
      rintro z ⟨hz, hzo⟩
      obtain ⟨z', hz', rfl⟩ := closure_image_subset hcl hz
      refine mem_image_of_mem h ?_
      have hpre : IsPreconnected (insert z' R) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hz' subset_closure)
      exact hpre.subset_connectedComponentIn (mem_insert_of_mem _ hqR)
        (insert_subset ((mem_offCurves_iff hh (hcl hz')).2 hzo) hoff) (mem_insert _ _)
    rcases (isPreconnected_connectedComponentIn : IsPreconnected C).subset_or_subset
        (h.isOpen_image_of_subset_source hRo hsrc) isClosed_closure.isOpen_compl
        (Set.disjoint_left.2 fun z hz hz' => hz' (subset_closure hz))
        (fun z hz => by
          by_cases hz' : z ∈ closure (h '' R)
          · exact Or.inl (hClosed ⟨hz', connectedComponentIn_subset _ _ hz⟩)
          · exact Or.inr hz') with h1 | h1
    · exact h1
    · exact absurd (subset_closure (mem_image_of_mem h hqR))
        (h1 (mem_connectedComponentIn (hAoff (mem_image_of_mem h hqR))))
  · exact (isPreconnected_connectedComponentIn.image h
      (h.continuousOn.mono hsrc)).subset_connectedComponentIn (mem_image_of_mem h hqR) hAoff

omit hh hcl [CompactSpace S'] [T2Space S] in
/-- A crossing with a quarter in the region is in the closure of the region. -/
theorem mem_closure_of_quadrantPoint {p : S'} {c : OpenPartialHomeomorph (univ : Set S') ℂ}
    (hc : Manifold3.IsCrossingChart univ (curveUnion a') (curveUnion b') p c) {j : ZMod 4}
    (hj : quadrantPoint c j ∈ R) : p ∈ closure R := by
  obtain ⟨q, -, rfl⟩ := hR
  have hm : quadrantPoint c j ∈ cornerSet c j := ⟨_, CornerChart.middle_mem_sector j, rfl⟩
  have hsub : cornerSet c j ⊆ connectedComponentIn (offCurves a' b') q := by
    rw [connectedComponentIn_eq hj]
    refine (hc.isPreconnected_cornerSet j).subset_connectedComponentIn hm fun z hz => ?_
    simpa [offCurves] using (hc.cornerSet_subset j hz).2
  refine closure_mono hsub (mem_closure_iff.2 fun U hU hpU => ?_)
  have h0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have hcont : ContinuousAt (fun z => (c.symm z : S')) 0 :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
    (hU.mem_nhds (by rw [hc.2.1]; exact hpU)))
  obtain ⟨z, hz, hzε⟩ := Manifold3.exists_mem_sector_inter_ball j hε
  exact ⟨_, hεs hzε, z, hz, rfl⟩

/-- **The image has as many corners.** -/
theorem cornerCount_image [ChartedSpace ℂ S] [ChartedSpace ℂ S'] (hRo : IsOpen R) :
    cornerCount a b (h '' R) = cornerCount a' b' R := by
  classical
  have hA : h '' R ∈ regions a b := image_mem_regions hh hR hcl hRo
  have hRsrc : R ⊆ h.source := subset_closure.trans hcl
  have hch : ∀ p' : {p : S' // IsCrossing a' b' p}, ∃ c' : OpenPartialHomeomorph (univ : Set S') ℂ,
      Manifold3.IsCrossingChart univ (curveUnion a') (curveUnion b') p'.1 c' ∧
      ∀ hp : p'.1 ∈ h.source, ∀ j,
        (quadrantPoint c' j ∈ R ↔
          quadrantPoint (crossingChart (isCrossing_apply hh hp p'.2)) j ∈ h '' R) := by
    intro p'
    by_cases hp : p'.1 ∈ h.source
    · set c := crossingChart (isCrossing_apply hh hp p'.2)
      have hc : Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) (h p'.1) c :=
        Classical.choose_spec (isCrossing_apply hh hp p'.2)
      obtain ⟨c', r, hr, hr1, hc', hmap⟩ := exists_chart hh hp hc
      refine ⟨c', hc', fun _ j => ?_⟩
      set m : ℂ := (1 + Complex.I) / 2 * Complex.I ^ j.val
      have hm : m ∈ HeegaardFloer.sector j := CornerChart.middle_mem_sector j
      obtain ⟨hs, heq⟩ := hmap m (Manifold3.sector_subset_ball j hm)
      have hsame : (c.symm ((r : ℂ) * m) : S) ∈ h '' R ↔ quadrantPoint c j ∈ h '' R := by
        have h1 : (c.symm ((r : ℂ) * m) : S) ∈ cornerSet c j :=
          ⟨_, Manifold3.smul_mem_sector hm hr hr1, rfl⟩
        have h2 : quadrantPoint c j ∈ cornerSet c j := ⟨m, hm, rfl⟩
        obtain ⟨q, hq, hqA⟩ := hA
        have hsub : cornerSet c j ⊆ offCurves a b := fun z hz => by
          simpa [offCurves] using (hc.cornerSet_subset j hz).2
        have hcc := connectedComponentIn_eq ((hc.isPreconnected_cornerSet j
          ).subset_connectedComponentIn h1 hsub h2)
        rw [← hqA]
        constructor <;> intro hz
        · rw [connectedComponentIn_eq hz, hcc]
          exact mem_connectedComponentIn (hsub h2)
        · rw [connectedComponentIn_eq hz, ← hcc]
          exact mem_connectedComponentIn (hsub h1)
      rw [← hsame, ← heq]
      refine ⟨mem_image_of_mem h, fun ⟨z, hz, e⟩ => ?_⟩
      obtain rfl := h.injOn (hRsrc hz) hs e
      exact hz
    · exact ⟨crossingChart p'.2, Classical.choose_spec p'.2, fun h' => absurd h' hp⟩
  choose w hw hwj using hch
  rw [IND.cornerCount_eq_ncard hR w hw, FurtherNotions.cornerCount_eq_ncard_crossings]
  refine (Set.ncard_congr (fun e he => (⟨⟨h e.1.1, isCrossing_apply hh
    (hcl (mem_closure_of_quadrantPoint hR (hw e.1) he)) e.1.2⟩, e.2⟩ :
      {p : S // IsCrossing a b p} × ZMod 4)) (fun e he => ?_) (fun e e' he he' heq => ?_)
    fun e he => ?_).symm
  · exact (hwj e.1 (hcl (mem_closure_of_quadrantPoint hR (hw e.1) he)) e.2).1 he
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
    exact Prod.ext (Subtype.ext (h.injOn (hcl (mem_closure_of_quadrantPoint hR (hw e.1) he))
      (hcl (mem_closure_of_quadrantPoint hR (hw e'.1) he')) heq.1)) heq.2
  · obtain ⟨⟨p, hp⟩, j⟩ := e
    have hc := Classical.choose_spec hp
    have hpcl : p ∈ closure (h '' R) := by
      refine mem_closure_iff.2 fun U hU hpU => ?_
      have h0 : (0 : ℂ) ∈ (crossingChart hp).target := by rw [crossingChart, hc.1]; simp
      have hcont : ContinuousAt (fun z => ((crossingChart hp).symm z : S)) 0 :=
        continuous_subtype_val.continuousAt.comp ((crossingChart hp).continuousAt_symm h0)
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
        (hU.mem_nhds (by rw [crossingChart, hc.2.1]; exact hpU)))
      obtain ⟨z, hz, hzε⟩ := Manifold3.exists_mem_sector_inter_ball j hε
      refine ⟨_, hεs hzε, ?_⟩
      obtain ⟨q, -, hqA⟩ := hA
      have hjA : quadrantPoint (crossingChart hp) j ∈ h '' R := he
      rw [← hqA] at hjA ⊢
      rw [connectedComponentIn_eq hjA]
      exact (hc.isPreconnected_cornerSet j).subset_connectedComponentIn
        ⟨_, CornerChart.middle_mem_sector j, rfl⟩
        (fun w' hw' => by simpa [offCurves] using (hc.cornerSet_subset j hw').2) ⟨z, hz, rfl⟩
    obtain ⟨p', hp', rfl⟩ := closure_image_subset hcl hpcl
    have hp'c : IsCrossing a' b' p' := by
      have := isCrossing_apply hh.symm (h.map_source (hcl hp')) hp
      rwa [h.left_inv (hcl hp')] at this
    exact ⟨(⟨p', hp'c⟩, j), (hwj ⟨p', hp'c⟩ (hcl hp') j).2 he, rfl⟩

/-- **The weight of the region in the Euler measure is kept.** -/
theorem eulerTerm_image [ChartedSpace ℂ S] [ChartedSpace ℂ S'] (hRo : IsOpen R) :
    (AlgebraicTopology.eulerCharacteristic ↥(h '' R) : ℚ) - (cornerCount a b (h '' R) : ℚ) / 4 =
      (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (cornerCount a' b' R : ℚ) / 4 := by
  rw [cornerCount_image hh hR hcl hRo, AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (h.homeomorphOfImageSubsetSource (subset_closure.trans hcl) rfl)]

omit hh hR hcl [CompactSpace S'] in
/-- A local homeomorphism that is injective on a compact set restricts to a partial homeomorphism
near the set. -/
theorem exists_partialHomeomorph [Nonempty S'] {π : S' → S} {U K : Set S'} (hU : IsOpen U)
    (hπ : IsLocalHomeomorphOn π U) (hK : IsCompact K) (hKU : K ⊆ U) (hinj : InjOn π K) :
    ∃ e : OpenPartialHomeomorph S' S, K ⊆ e.source ∧ e.source ⊆ U ∧ ⇑e = π := by
  obtain ⟨O, hO, hKO, hinjO⟩ := hinj.exists_isOpen_superset hK
    (fun z hz => hπ.continuousAt (hKU hz)) fun z hz => by
      obtain ⟨e, he, hfe⟩ := hπ z (hKU hz)
      exact ⟨e.source, e.open_source.mem_nhds he, hfe ▸ e.injOn⟩
  set V := O ∩ U
  have hV : IsOpen V := hO.inter hU
  have hopen : IsOpenMap (V.domRestrict π) := fun W hW => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨z, hz⟩, hzW, rfl⟩
    rw [show V.domRestrict π ⟨z, hz⟩ = π z from rfl, ← hπ.map_nhds_eq hz.2]
    refine Filter.mem_map.2 (mem_of_superset
      ((hV.isOpenEmbedding_subtypeVal.isOpenMap W hW).mem_nhds ⟨⟨z, hz⟩, hzW, rfl⟩) ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((hinjO.mono inter_subset_left).toPartialEquiv π V)
      (hπ.continuousOn.mono inter_subset_right) hopen hV,
    fun z hz => ⟨hKO hz, hKU hz⟩, inter_subset_right, rfl⟩

omit hh hR hcl in
/-- **The Euler measure of a sum over sheets.**  Let a local homeomorphism carry two families to
two others, and let every region where `f'` is not zero have its closure in the domain and be
mapped injectively there.  If on each region the value of `f` is the sum of the values of `f'`
over the regions mapped onto it, the Euler measures agree. -/
theorem eulerMeasure_pushforward [ChartedSpace ℂ S] [ChartedSpace ℂ S'] [Nonempty S']
    {π : S' → S} {U : Set S'} (hU : IsOpen U)
    (hπ : IsLocalHomeomorphOn π U)
    (ha : ∀ q ∈ U, (q ∈ curveUnion a' ↔ π q ∈ curveUnion a))
    (hb : ∀ q ∈ U, (q ∈ curveUnion b' ↔ π q ∈ curveUnion b))
    (hopen : ∀ R ∈ regions a' b', IsOpen R) {f : S → ℤ} {f' : S' → ℤ}
    (hsheet : ∀ R ∈ regions a' b', regionValue f' R ≠ 0 →
      closure R ⊆ U ∧ InjOn π (closure R))
    (hfin : {R | R ∈ regions a' b' ∧ regionValue f' R ≠ 0}.Finite)
    (hsum : ∀ Q ∈ regions a b, regionValue f Q =
      ∑ R ∈ hfin.toFinset with π '' R = Q, regionValue f' R) :
    eulerMeasure a b f = eulerMeasure a' b' f' := by
  classical
  set s := hfin.toFinset
  have hterm : ∀ R ∈ s, π '' R ∈ regions a b ∧
      (AlgebraicTopology.eulerCharacteristic ↥(π '' R) : ℚ) -
          (cornerCount a b (π '' R) : ℚ) / 4 =
        (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (cornerCount a' b' R : ℚ) / 4 := by
    intro R hR
    obtain ⟨hR, hne⟩ := hfin.mem_toFinset.1 hR
    obtain ⟨hcl, hinj⟩ := hsheet R hR hne
    obtain ⟨e, he, heU, rfl⟩ := exists_partialHomeomorph hU hπ
      isClosed_closure.isCompact hcl hinj
    have hh : CarriesCurves e a b a' b' := ⟨fun q hq => ha q (heU hq), fun q hq => hb q (heU hq)⟩
    exact ⟨image_mem_regions hh hR he (hopen R hR), eulerTerm_image hh hR he (hopen R hR)⟩
  rw [eulerMeasure, eulerMeasure,
    finsum_mem_eq_sum_of_subset (fun R => (regionValue f' R : ℚ) * _) (t := s) ?_ ?_,
    finsum_mem_eq_sum_of_subset (fun Q => (regionValue f Q : ℚ) * _)
      (t := s.image fun R => π '' R) ?_ ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (t := s.image fun R => π '' R)
      fun R hR => Finset.mem_image_of_mem _ hR]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.1 hQ
    rw [hsum _ (hterm R₀ hR₀).1, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun R hR => ?_
    obtain ⟨hRs, hRQ⟩ := Finset.mem_filter.1 hR
    rw [← hRQ, (hterm R hRs).2]
  · rintro Q ⟨hQ, hne⟩
    rw [Finset.mem_coe, Finset.mem_image]
    by_contra hno
    refine hne (mul_eq_zero_of_left ?_ _)
    rw [hsum Q hQ, Finset.sum_eq_zero fun R hR => absurd
      ⟨R, (Finset.mem_filter.1 hR).1, (Finset.mem_filter.1 hR).2⟩ hno, Int.cast_zero]
  · intro Q hQ
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    exact (hterm R hR).1
  · rintro R ⟨hR, hne⟩
    exact hfin.mem_toFinset.2 ⟨hR, fun h0 => hne (by simp [h0])⟩
  · exact fun R hR => (hfin.mem_toFinset.1 hR).1

end FloerAnalysis.Sheet
