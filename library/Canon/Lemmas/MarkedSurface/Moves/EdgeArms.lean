/-
The arms of the vertex charts and the edge discs of a diagram cut into edges.
-/
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.Moves.EdgeDisc
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Ladder

/-!
# Arms and edge discs of a diagram cut into edges

A set `L` is cut into finitely many *edges* `Z j`, arcs between *vertices*, which meet one
another in vertices only and contain no vertex other than their ends; every vertex `v` has a
*vertex chart* with coordinate `c v` on a domain `Ω v`, planar or half-planar, in which `L` is
a star, the domains being pairwise disjoint; and every edge without its ends lies in the domain
of a line chart.  Then

* every arm of radius `2` of a vertex chart lies in exactly one edge, which ends at the vertex
  (`arm_subset_of_mem`, `exists_arm_subset`, `arm_unique`);
* the part of an edge between the points of radius `1 / 4` on its two end arms is the diameter
  of the unit disc of a line chart, these discs being pairwise disjoint and free of vertices
  (`exists_arms_edgeDiscs`).

No parametrisation of `L` enters: a punctured arm is connected and contains no vertex, and the
edges are finitely many closed sets that meet in vertices.
-/

open scoped Topology

open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A connected subset of an arc that contains two points of the arc contains the part of the
arc between them. -/
theorem image_Icc_subset_of_isPreconnected [T2Space S] {γ : ℝ → S} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) {A : Set S}
    (hA : IsPreconnected A) (hAγ : A ⊆ γ '' Icc a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hsA : γ s ∈ A) (htA : γ t ∈ A) : γ '' Icc s t ⊆ A := by
  rintro _ ⟨r, hr, rfl⟩
  by_contra hrA
  have hra : r ∈ Icc a b := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have h₁ : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hra.2
  have h₂ : Icc r b ⊆ Icc a b := Icc_subset_Icc hra.1 le_rfl
  have hc₁ : IsClosed (γ '' Icc a r) := (isCompact_Icc.image_of_continuousOn (hγ.mono h₁)).isClosed
  have hc₂ : IsClosed (γ '' Icc r b) := (isCompact_Icc.image_of_continuousOn (hγ.mono h₂)).isClosed
  have hcov : A ⊆ γ '' Icc a r ∪ γ '' Icc r b := by
    rw [← image_union, Icc_union_Icc_eq_Icc hra.1 hra.2]
    exact hAγ
  obtain ⟨y, hyA, hy⟩ := isPreconnected_closed_iff.1 hA _ _ hc₁ hc₂ hcov
    ⟨γ s, hsA, mem_image_of_mem γ ⟨hs.1, hr.1⟩⟩ ⟨γ t, htA, mem_image_of_mem γ ⟨hr.2, ht.2⟩⟩
  rw [← hinj.image_inter h₁ h₂, Icc_inter_Icc_eq_singleton hra.1 hra.2, image_singleton] at hy
  exact hrA (hy ▸ hyA)

/-- A connected set inside a finite union of closed sets, which misses the set where two of
them meet, lies in one of them. -/
theorem exists_subset_of_isPreconnected_iUnion {ι : Type*} [Finite ι] {Z : ι → Set S}
    {V C : Set S} (hcl : ∀ j, IsClosed (Z j)) (hZZ : ∀ j j', j ≠ j' → Z j ∩ Z j' ⊆ V)
    (hC : IsPreconnected C) (hCZ : C ⊆ ⋃ j, Z j) (hCV : Disjoint C V) (hne : C.Nonempty) :
    ∃ j, C ⊆ Z j := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hCZ hy)
  refine ⟨j, ?_⟩
  have hcl' : IsClosed (⋃ j' : {j' // j' ≠ j}, Z j') := isClosed_iUnion_of_finite fun j' => hcl j'
  have hcov : C ⊆ Z j ∪ ⋃ j' : {j' // j' ≠ j}, Z j' := fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCZ hz)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩)
  intro z hz
  by_contra hzj
  have hz' : z ∈ ⋃ j' : {j' // j' ≠ j}, Z j' := (hcov hz).resolve_left hzj
  obtain ⟨p, hpC, hpj, hp'⟩ := isPreconnected_closed_iff.1 hC _ _ (hcl j) hcl' hcov ⟨y, hy, hj⟩
    ⟨z, hz, hz'⟩
  obtain ⟨⟨i, hij⟩, hi⟩ := mem_iUnion.1 hp'
  exact disjoint_left.1 hCV hpC (hZZ j i (Ne.symm hij) ⟨hpj, hi⟩)

/-- Finitely many pairwise disjoint compact subsets of a Hausdorff space have pairwise disjoint
open neighbourhoods. -/
theorem exists_isOpen_pairwise_disjoint_of_isCompact [T2Space S] {ι : Type*} [Finite ι]
    {K : ι → Set S} (hK : ∀ i, IsCompact (K i)) (hd : ∀ i i', i ≠ i' → Disjoint (K i) (K i')) :
    ∃ G : ι → Set S, (∀ i, IsOpen (G i)) ∧ (∀ i, K i ⊆ G i) ∧
      ∀ i i', i ≠ i' → Disjoint (G i) (G i') := by
  have hsep : ∀ i i', ∃ U : Set S, IsOpen U ∧ K i ⊆ U ∧
      (i ≠ i' → ∃ U' : Set S, IsOpen U' ∧ K i' ⊆ U' ∧ Disjoint U U') := by
    intro i i'
    by_cases h : i = i'
    · exact ⟨univ, isOpen_univ, subset_univ _, fun h' => (h' h).elim⟩
    · obtain ⟨U, U', hU, hU', hKU, hKU', hUU'⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK i') (hd i i' h)
      exact ⟨U, hU, hKU, fun _ => ⟨U', hU', hKU', hUU'⟩⟩
  choose U hU hKU hU' using hsep
  choose U' hU'o hKU' hdis using hU'
  refine ⟨fun i => (⋂ i', U i i') ∩ ⋂ i' : {i' // i' ≠ i}, U' i'.1 i i'.2, fun i => ?_, fun i => ?_,
    fun i i' hii' => ?_⟩
  · exact (isOpen_iInter_of_finite fun i' => hU i i').inter
      (isOpen_iInter_of_finite fun i' => hU'o _ _ _)
  · exact subset_inter (subset_iInter fun i' => hKU i i')
      (subset_iInter fun i' => hKU' _ _ _)
  · refine disjoint_left.2 fun z hz hz' => ?_
    have h1 : z ∈ U i i' := mem_iInter.1 hz.1 i'
    have h2 : z ∈ U' i i' hii' := mem_iInter.1 hz'.2 ⟨i, hii'⟩
    exact disjoint_left.1 (hdis i i' hii') h1 h2

/-- The segment between two real multiples of a complex number consists of the multiples by
the numbers in between. -/
theorem mem_segment_smul_iff {w : ℂ} {r₀ r₁ : ℝ} (h : r₀ ≤ r₁) {z : ℂ} :
    z ∈ segment ℝ (r₀ • w) (r₁ • w) ↔ ∃ t ∈ Icc r₀ r₁, z = (t : ℂ) * w := by
  have h1 : segment ℝ (r₀ • w) (r₁ • w) = (fun t : ℝ => t • w) '' Icc r₀ r₁ := by
    rw [← segment_eq_Icc h]
    exact (image_segment (𝕜 := ℝ) ((LinearMap.toSpanSingleton ℝ ℂ w).toAffineMap) r₀ r₁).symm
  rw [h1]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, Complex.real_smul⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, Complex.real_smul⟩

/-- The norm of a point of the segment between two nonnegative multiples of a unit vector lies
between the two factors. -/
theorem norm_mem_Icc_of_mem_segment_smul {w : ℂ} (hw : ‖w‖ = 1) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀)
    (h : r₀ ≤ r₁) {z : ℂ} (hz : z ∈ segment ℝ (r₀ • w) (r₁ • w)) : ‖z‖ ∈ Icc r₀ r₁ := by
  obtain ⟨t, ht, rfl⟩ := (mem_segment_smul_iff h).1 hz
  rwa [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0.trans ht.1)]

/-- An arm of a vertex chart, planar or half-planar, is parametrised by the radius: a map `g`
on `[0, 3]` into the domain of the chart with coordinate `t w` at `t`, through which every point
of the domain with such a coordinate factors. -/
theorem exists_arm_of_chart {Ω : Set S} {c : S → ℂ} {dirs : Finset ℂ}
    (hch : (∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
        Metric.closedBall 0 3 ⊆ e.target) ∨
      ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
        e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))
    {w : ℂ} (hw : w ∈ dirs) (hw1 : ‖w‖ = 1) :
    ∃ g : ℝ → S, ContinuousOn g (Icc 0 3) ∧
      (∀ t ∈ Icc (0 : ℝ) 3, g t ∈ Ω ∧ c (g t) = (t : ℂ) * w) ∧
      ∀ y ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 3, c y = (t : ℂ) * w → y = g t := by
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 3, ‖(t : ℂ) * w‖ ≤ 3 := fun t ht => by
    rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  rcases hch with ⟨e, he, hec, h3⟩ | ⟨hpos, e, he, hec, h3⟩
  · have hmem : ∀ t ∈ Icc (0 : ℝ) 3, (t : ℂ) * w ∈ e.target := fun t ht =>
      h3 (mem_closedBall_zero_iff.2 (hnorm t ht))
    refine ⟨fun t => e.symm ((t : ℂ) * w), ?_, fun t ht => ?_, fun y hy t ht hyt => ?_⟩
    · exact e.continuousOn_symm.comp (by fun_prop) hmem
    · have h1 : e.symm ((t : ℂ) * w) ∈ Ω := he ▸ e.map_target (hmem t ht)
      exact ⟨h1, by rw [← hec _ h1, e.right_inv (hmem t ht)]⟩
    · show y = e.symm ((t : ℂ) * w)
      rw [← hyt, ← hec y hy, e.left_inv (he ▸ hy)]
  · have him : ∀ t : ℝ, ((|t| : ℝ) : ℂ) * w ∈ halfPlane := fun t => by
      show 0 ≤ (((|t| : ℝ) : ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg (abs_nonneg t) (hpos w hw).le
    let p : ℝ → halfPlane := fun t => ⟨((|t| : ℝ) : ℂ) * w, him t⟩
    have hp : Continuous p := Continuous.subtype_mk (by fun_prop) him
    have hpt : ∀ t ∈ Icc (0 : ℝ) 3, (p t : ℂ) = (t : ℂ) * w := fun t ht => by
      show ((|t| : ℝ) : ℂ) * w = (t : ℂ) * w
      rw [abs_of_nonneg ht.1]
    have hmem : ∀ t ∈ Icc (0 : ℝ) 3, p t ∈ e.target := fun t ht => h3 <| by
      show ‖(p t : ℂ)‖ ≤ 3
      rw [hpt t ht]
      exact hnorm t ht
    refine ⟨fun t => e.symm (p t), ?_, fun t ht => ?_, fun y hy t ht hyt => ?_⟩
    · exact e.continuousOn_symm.comp hp.continuousOn hmem
    · have h1 : e.symm (p t) ∈ Ω := he ▸ e.map_target (hmem t ht)
      exact ⟨h1, by rw [← hec _ h1, e.right_inv (hmem t ht), hpt t ht]⟩
    · show y = e.symm (p t)
      have h1 : e y = p t := Subtype.ext (by rw [hec y hy, hyt, hpt t ht])
      rw [← h1, e.left_inv (he ▸ hy)]

/-- The domain of a vertex chart, planar or half-planar, is open and its coordinate is
continuous there. -/
theorem isOpen_and_continuousOn_of_chart {Ω : Set S} {c : S → ℂ} {dirs : Finset ℂ}
    (hch : (∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
        Metric.closedBall 0 3 ⊆ e.target) ∨
      ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
        e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target)) :
    IsOpen Ω ∧ ContinuousOn c Ω := by
  rcases hch with ⟨e, he, hec, -⟩ | ⟨-, e, he, hec, -⟩
  · exact ⟨he ▸ e.open_source, (he ▸ e.continuousOn).congr fun y hy => (hec y hy).symm⟩
  · exact ⟨he ▸ e.open_source, (continuous_subtype_val.comp_continuousOn
      (he ▸ e.continuousOn)).congr fun y hy => (hec y hy).symm⟩

/-- A piece of an arm of a vertex chart, between two radii up to `3`, is connected. -/
theorem isPreconnected_arm {Ω : Set S} {c : S → ℂ} {dirs : Finset ℂ}
    (hch : (∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
        Metric.closedBall 0 3 ⊆ e.target) ∨
      ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
        e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))
    {w : ℂ} (hw : w ∈ dirs) (hw1 : ‖w‖ = 1) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h01 : r₀ ≤ r₁)
    (h1 : r₁ ≤ 3) : IsPreconnected (Ω ∩ c ⁻¹' segment ℝ (r₀ • w) (r₁ • w)) := by
  obtain ⟨g, hg, hgΩ, hguniq⟩ := exists_arm_of_chart hch hw hw1
  have hsub : Icc r₀ r₁ ⊆ Icc 0 3 := Icc_subset_Icc h0 h1
  have : Ω ∩ c ⁻¹' segment ℝ (r₀ • w) (r₁ • w) = g '' Icc r₀ r₁ := by
    ext y
    constructor
    · rintro ⟨hyΩ, hy⟩
      obtain ⟨t, ht, hyt⟩ := (mem_segment_smul_iff h01).1 hy
      exact ⟨t, ht, (hguniq y hyΩ t (hsub ht) hyt).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(hgΩ t (hsub ht)).1, (mem_segment_smul_iff h01).2 ⟨t, ht, (hgΩ t (hsub ht)).2⟩⟩
  rw [this]
  exact isPreconnected_Icc.image g (hg.mono hsub)

/-- The arm of radius `2` of a vertex chart lies in every edge that contains one of its points
other than the vertex, when the edges are finitely many closed sets covering the diagram
`L`, two of which meet in vertices only. -/
theorem arm_subset_of_mem [T2Space S] {L V Ω : Set S} {c : S → ℂ} {dirs : Finset ℂ} {v : S}
    (hvΩ : v ∈ Ω) (hcv : c v = 0) (hV : Ω ∩ V ⊆ {v})
    (hLΩ : L ∩ Ω = Ω ∩ c ⁻¹' star dirs)
    (hch : (∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
        Metric.closedBall 0 3 ⊆ e.target) ∨
      ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
        e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))
    {w : ℂ} (hw : w ∈ dirs) (hw1 : ‖w‖ = 1)
    {ι : Type*} [Finite ι] {Z : ι → Set S} (hcl : ∀ j, IsClosed (Z j)) (hZ : ⋃ j, Z j = L)
    (hZZ : ∀ j j', j ≠ j' → Z j ∩ Z j' ⊆ V) {j : ι} {y : S}
    (hy : y ∈ Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w)) (hyv : y ≠ v) (hyj : y ∈ Z j) :
    Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ Z j := by
  obtain ⟨g, hg, hgΩ, hguniq⟩ := exists_arm_of_chart hch hw hw1
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hg0 : v = g 0 := hguniq v hvΩ 0 h0 (by simp [hcv])
  have hsub : Ioc (0 : ℝ) 2 ⊆ Icc 0 3 := fun t ht => ⟨ht.1.le, ht.2.trans (by norm_num)⟩
  have hseg : ∀ z : S, z ∈ Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) →
      ∃ t ∈ Icc (0 : ℝ) 2, z = g t := by
    rintro z ⟨hzΩ, hz⟩
    rw [mem_preimage, ← zero_smul ℝ w, mem_segment_smul_iff (by norm_num)] at hz
    obtain ⟨t, ht, hzt⟩ := hz
    exact ⟨t, ht, hguniq z hzΩ t ⟨ht.1, ht.2.trans (by norm_num)⟩ hzt⟩
  -- the punctured arm
  have hC : IsPreconnected (g '' Ioc 0 2) := isPreconnected_Ioc.image g (hg.mono hsub)
  have hCL : g '' Ioc 0 2 ⊆ ⋃ j, Z j := by
    rw [hZ]
    rintro _ ⟨t, ht, rfl⟩
    have h1 : g t ∈ Ω ∩ c ⁻¹' star dirs :=
      ⟨(hgΩ t (hsub ht)).1, w, hw, t, ht.1.le, (hgΩ t (hsub ht)).2⟩
    rw [← hLΩ] at h1
    exact h1.1
  have hCV : Disjoint (g '' Ioc 0 2) V := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ htV
    have h1 : g t = v := hV ⟨(hgΩ t (hsub ht)).1, htV⟩
    have h2 := (hgΩ t (hsub ht)).2
    rw [h1, hcv] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · exact ht.1.ne' (by exact_mod_cast h3)
    · exact hw0 h3
  have hyC : y ∈ g '' Ioc 0 2 := by
    obtain ⟨t, ht, rfl⟩ := hseg y hy
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hyv ?_, ht.2⟩, rfl⟩
    rw [← h, hg0]
  obtain ⟨j', hj'⟩ := exists_subset_of_isPreconnected_iUnion hcl hZZ hC hCL hCV ⟨y, hyC⟩
  have hjj' : j' = j := by
    by_contra hne
    exact disjoint_left.1 hCV hyC (hZZ j' j hne ⟨hj' hyC, hyj⟩)
  subst hjj'
  intro z hz
  obtain ⟨t, ht, rfl⟩ := hseg z hz
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    have h1 : g 0 ∈ closure (g '' Ioc 0 2) :=
      ((hg 0 h0).mono hsub).mem_closure_image (by
        rw [closure_Ioc (by norm_num)]
        exact ⟨le_rfl, by norm_num⟩)
    exact (hcl j').closure_subset_iff.2 hj' h1
  · exact hj' ⟨t, ⟨h, ht.2⟩, rfl⟩

omit [TopologicalSpace S] in
/-- A point of the diagram in the closed disc of radius `r` of a vertex chart lies on an arm
of radius `r`. -/
theorem exists_mem_arm_of_norm_le {L Ω : Set S} {c : S → ℂ} {dirs : Finset ℂ}
    (hd : ∀ w ∈ dirs, ‖w‖ = 1) (hLΩ : L ∩ Ω = Ω ∩ c ⁻¹' star dirs) {y : S} (hyL : y ∈ L)
    (hyΩ : y ∈ Ω) {r : ℝ} (hr : ‖c y‖ ≤ r) :
    ∃ w ∈ dirs, y ∈ Ω ∩ c ⁻¹' segment ℝ 0 (r • w) := by
  have h1 : y ∈ Ω ∩ c ⁻¹' star dirs := hLΩ ▸ ⟨hyL, hyΩ⟩
  obtain ⟨w, hw, t, ht, hyt⟩ := h1.2
  have h2 : ‖c y‖ = t := by
    rw [hyt, norm_mul, hd w hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  refine ⟨w, hw, hyΩ, ?_⟩
  rw [mem_preimage, ← zero_smul ℝ w, mem_segment_smul_iff (ht.trans (h2 ▸ hr))]
  exact ⟨t, ⟨ht, h2 ▸ hr⟩, hyt⟩

/-- At an end of an edge some arm of radius `2` of the vertex chart lies in the edge. -/
theorem exists_arm_subset [T2Space S] {L V Ω : Set S} {c : S → ℂ} {dirs : Finset ℂ} {v : S}
    (hvΩ : v ∈ Ω) (hcv : c v = 0) (hV : Ω ∩ V ⊆ {v}) (hd : ∀ w ∈ dirs, ‖w‖ = 1)
    (hLΩ : L ∩ Ω = Ω ∩ c ⁻¹' star dirs)
    (hch : (∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
        Metric.closedBall 0 3 ⊆ e.target) ∨
      ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
        e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))
    {ι : Type*} [Finite ι] {Z : ι → Set S} (hcl : ∀ j, IsClosed (Z j)) (hZ : ⋃ j, Z j = L)
    (hZZ : ∀ j j', j ≠ j' → Z j ∩ Z j' ⊆ V) {j : ι} {q : S} (hj : Jordan.IsArc (Z j) v q) :
    ∃ w ∈ dirs, Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ Z j := by
  obtain ⟨hΩo, hcc⟩ := isOpen_and_continuousOn_of_chart hch
  have hN : IsOpen (Ω ∩ c ⁻¹' Metric.ball 0 2) := hcc.isOpen_inter_preimage hΩo Metric.isOpen_ball
  have hvN : v ∈ Ω ∩ c ⁻¹' Metric.ball 0 2 := ⟨hvΩ, by simp [hcv]⟩
  obtain ⟨y, ⟨hyΩ, hy2⟩, hyZ, hyv⟩ := mem_closure_iff.1 hj.left_mem_closure_diff _ hN hvN
  have hyL : y ∈ L := hZ ▸ mem_iUnion.2 ⟨j, hyZ⟩
  obtain ⟨w, hw, hyw⟩ := exists_mem_arm_of_norm_le hd hLΩ hyL hyΩ
    (mem_ball_zero_iff.1 hy2).le
  exact ⟨w, hw, arm_subset_of_mem hvΩ hcv hV hLΩ hch hw (hd w hw) hcl hZ hZZ hyw
    (fun h => hyv (Or.inl h)) hyZ⟩

/-- At an end of an arc at most one arm of radius `2` of the vertex chart lies in the arc. -/
theorem arm_unique [T2Space S] {Ω : Set S} {c : S → ℂ} {dirs : Finset ℂ} {v : S}
    (hvΩ : v ∈ Ω) (hcv : c v = 0) (hd : ∀ w ∈ dirs, ‖w‖ = 1)
    (hch : (∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
        Metric.closedBall 0 3 ⊆ e.target) ∨
      ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
        e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))
    {A : Set S} {q : S} (hA : Jordan.IsArc A v q) {w w' : ℂ} (hw : w ∈ dirs) (hw' : w' ∈ dirs)
    (h : Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ A)
    (h' : Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w') ⊆ A) : w = w' := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hA
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hsub : Icc (0 : ℝ) 2 ⊆ Icc 0 3 := Icc_subset_Icc le_rfl (by norm_num)
  -- if the end of the first arm comes first on the arc, it lies on the second arm
  have key : ∀ {w w' : ℂ}, w ∈ dirs → w' ∈ dirs →
      Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ γ '' Icc 0 1 →
      Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w') ⊆ γ '' Icc 0 1 →
      ∀ g g' : ℝ → S, ContinuousOn g' (Icc 0 3) →
      (∀ t ∈ Icc (0 : ℝ) 3, g t ∈ Ω ∧ c (g t) = (t : ℂ) * w) →
      (∀ t ∈ Icc (0 : ℝ) 3, g' t ∈ Ω ∧ c (g' t) = (t : ℂ) * w') →
      (∀ y ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 3, c y = (t : ℂ) * w' → y = g' t) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ s = g 2 → γ s' = g' 2 → s ≤ s' → w = w' := by
    intro w w' hw hw' h h' g g' hg' hgΩ hgΩ' huniq' s hs s' hs' hgs hgs' hss'
    have harm : ∀ t ∈ Icc (0 : ℝ) 2, g' t ∈ Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w') := fun t ht => by
      refine ⟨(hgΩ' t (hsub ht)).1, ?_⟩
      rw [mem_preimage, ← zero_smul ℝ w', mem_segment_smul_iff (by norm_num)]
      exact ⟨t, ht, (hgΩ' t (hsub ht)).2⟩
    have hA' : g' '' Icc 0 2 ⊆ γ '' Icc 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact h' (harm t ht)
    have hg0 : γ 0 = g' 0 := huniq' _ hvΩ 0 ⟨le_rfl, by norm_num⟩ (by simp [hcv])
    have hin := image_Icc_subset_of_isPreconnected hγ hinj
      (isPreconnected_Icc.image g' (hg'.mono hsub)) hA' h0 hs'
      (hg0 ▸ mem_image_of_mem g' ⟨le_rfl, by norm_num⟩)
      (hgs' ▸ mem_image_of_mem g' ⟨by norm_num, le_rfl⟩)
    obtain ⟨t, ht, hts⟩ := hin (mem_image_of_mem γ ⟨hs.1, hss'⟩)
    have h3 : ((2 : ℝ) : ℂ) * w = (t : ℂ) * w' := by
      rw [← (hgΩ 2 h2).2, ← hgs, ← hts, (hgΩ' t (hsub ht)).2]
    have h4 : (2 : ℝ) = t := by
      have := congrArg norm h3
      rwa [norm_mul, norm_mul, hd w hw, hd w' hw', mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
        abs_of_nonneg ht.1] at this
    rw [← h4] at h3
    exact mul_left_cancel₀ (by norm_num) h3
  obtain ⟨g, hg, hgΩ, huniq⟩ := exists_arm_of_chart hch hw (hd w hw)
  obtain ⟨g', hg', hgΩ', huniq'⟩ := exists_arm_of_chart hch hw' (hd w' hw')
  have hend : ∀ {w : ℂ} (g : ℝ → S), (∀ t ∈ Icc (0 : ℝ) 3, g t ∈ Ω ∧ c (g t) = (t : ℂ) * w) →
      g 2 ∈ Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) := fun {w} g hgΩ => by
    refine ⟨(hgΩ 2 h2).1, ?_⟩
    rw [mem_preimage, ← zero_smul ℝ w, mem_segment_smul_iff (by norm_num)]
    exact ⟨2, ⟨by norm_num, le_rfl⟩, (hgΩ 2 h2).2⟩
  obtain ⟨s, hs, hgs⟩ := h (hend g hgΩ)
  obtain ⟨s', hs', hgs'⟩ := h' (hend g' hgΩ')
  rcases le_total s s' with hss' | hss'
  · exact key hw hw' h h' g g' hg' hgΩ hgΩ' huniq' s hs s' hs' hgs hgs' hss'
  · exact (key hw' hw h' h g' g hg hgΩ' hgΩ huniq s' hs' s hs hgs' hgs hss').symm

/-- Two disjoint connected subsets of an arc that contain its two ends, and a further point
of each: the arc has a parametrisation in which the two points come in this order, strictly
between the ends, the part before the first lies in the first subset and the part after the
second in the second. -/
theorem exists_core_of_isArc [T2Space S] {A : Set S} {p q : S} (hA : Jordan.IsArc A p q)
    {A₀ A₁ : Set S} (h₀ : IsPreconnected A₀) (h₁ : IsPreconnected A₁) (hA₀ : A₀ ⊆ A)
    (hA₁ : A₁ ⊆ A) (hd : Disjoint A₀ A₁) (hp : p ∈ A₀) (hq : q ∈ A₁) {q₀ q₁ : S}
    (hq₀ : q₀ ∈ A₀) (hq₁ : q₁ ∈ A₁) (hq₀p : q₀ ≠ p) (hq₁q : q₁ ≠ q) :
    ∃ (γ : ℝ → S) (s₀ s₁ : ℝ), ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = A ∧ γ 0 = p ∧ γ 1 = q ∧ 0 < s₀ ∧ s₀ < s₁ ∧ s₁ < 1 ∧ γ s₀ = q₀ ∧
      γ s₁ = q₁ ∧ γ '' Icc 0 s₀ ⊆ A₀ ∧ γ '' Icc s₁ 1 ⊆ A₁ := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hA
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s₀, hs₀, rfl⟩ := hA₀ hq₀
  obtain ⟨s₁, hs₁, rfl⟩ := hA₁ hq₁
  have hin₀ : γ '' Icc 0 s₀ ⊆ A₀ := image_Icc_subset_of_isPreconnected hγ hinj h₀ hA₀ h0 hs₀ hp hq₀
  have hin₁ : γ '' Icc s₁ 1 ⊆ A₁ := image_Icc_subset_of_isPreconnected hγ hinj h₁ hA₁ hs₁ h1 hq₁ hq
  refine ⟨γ, s₀, s₁, hγ, hinj, rfl, rfl, rfl, lt_of_le_of_ne hs₀.1 fun h => hq₀p (h ▸ rfl), ?_,
    lt_of_le_of_ne hs₁.2 fun h => hq₁q (h ▸ rfl), rfl, rfl, hin₀, hin₁⟩
  by_contra hle
  exact disjoint_left.1 hd (hin₀ (mem_image_of_mem γ ⟨hs₁.1, not_lt.1 hle⟩)) hq₁

/-- **Arms and edge discs.**  Let the set `L` be cut into finitely many edges `Z j`, arcs
between vertices, which meet one another in vertices only and contain no vertex other than
their two ends; let every vertex `v` have a vertex chart with coordinate `c v` on `Ω v`, planar
or half-planar, whose image contains the closed (half) disc of radius `3` and in which `L` is
the star with directions `dirs v`, the domains `Ω v` being pairwise disjoint; and let every
edge without its ends lie in the domain of a line chart.  Then there are directions `u j b`
and line charts `φ j` such that: the arm of radius `2` in the direction `u j b` at the end
`x j b` lies in the edge `Z j`; the edge meets the closed disc of radius `2` of a vertex chart
in its own arms there; the real diameter of the unit disc of `φ j` lies in `Z j` and ends at
the points of radius `1 / 4` of the two arms; the open unit disc of `φ j` contains the two arms
between the radii `1 / 2` and `2` and the part of the edge outside the open vertex discs of
radius `2`; and the closed unit discs of the `φ j` contain no vertex and are pairwise
disjoint. -/
theorem exists_arms_edgeDiscs [T2Space S] {M L : Set S} {𝒱 : Finset S} {Ω : S → Set S}
    {c : S → S → ℂ} {dirs : S → Finset ℂ} {k : ℕ} {x : Fin k → Bool → S} {Z : Fin k → Set S}
    (hΩ : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → Disjoint (Ω v) (Ω v'))
    (hv : ∀ v ∈ 𝒱, v ∈ Ω v ∧ c v v = 0 ∧ (∀ w ∈ dirs v, ‖w‖ = 1) ∧
        L ∩ Ω v = Ω v ∩ c v ⁻¹' star (dirs v) ∧
        ((∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω v ∧ (∀ y ∈ Ω v, e y = c v y) ∧
            Metric.closedBall 0 3 ⊆ e.target) ∨
          ((∀ w ∈ dirs v, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
            e.source = Ω v ∧ (∀ y ∈ Ω v, (e y : ℂ) = c v y) ∧
            {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target)))
    (hZ : ⋃ j, Z j = L)
    (hx : ∀ j, x j false ∈ 𝒱 ∧ x j true ∈ 𝒱 ∧ Jordan.IsArc (Z j) (x j false) (x j true))
    (hZV : ∀ j, ∀ v ∈ 𝒱, v ∈ Z j → ∃ b, x j b = v)
    (hZZ : ∀ j j', j ≠ j' → Z j ∩ Z j' ⊆ (𝒱 : Set S))
    (hψ : ∀ j, ∃ ψ : OpenPartialHomeomorph S ℂ, IsLineChart M L ψ ∧
      Z j \ {x j false, x j true} ⊆ ψ.source) :
    ∃ (u : Fin k → Bool → ℂ) (φ : Fin k → OpenPartialHomeomorph S ℂ),
      (∀ j b, u j b ∈ dirs (x j b) ∧
        Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((2 : ℝ) • u j b) ⊆ Z j) ∧
      (∀ j, ∀ v ∈ 𝒱, Z j ∩ (Ω v ∩ c v ⁻¹' Metric.closedBall 0 2) ⊆
        {y | ∃ b, x j b = v ∧ c v y ∈ segment ℝ 0 ((2 : ℝ) • u j b)}) ∧
      (∀ j, Metric.closedBall 0 1 ⊆ (φ j).target ∧ (φ j).source ∩ M = ∅ ∧
        φ j '' (L ∩ (φ j).source) = {z | z.im = 0} ∩ (φ j).target ∧
        (φ j).symm '' (Metric.closedBall 0 1 ∩ {z | z.im = 0}) ⊆ Z j ∧
        (∀ v ∈ 𝒱, v ∉ (φ j).symm '' Metric.closedBall 0 1) ∧
        (∀ s ∈ ({1, -1} : Set ℂ), ∃ v ∈ 𝒱, (φ j).symm s ∈ Ω v ∧
          ‖c v ((φ j).symm s)‖ < 1 / 2) ∧
        (∀ b, Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ ((1 / 2 : ℝ) • u j b) ((2 : ℝ) • u j b) ⊆
          (φ j).symm '' Metric.ball 0 1) ∧
        Z j \ ⋃ v ∈ 𝒱, Ω v ∩ c v ⁻¹' Metric.ball 0 2 ⊆ (φ j).symm '' Metric.ball 0 1) ∧
      ∀ j j', j ≠ j' → Disjoint ((φ j).symm '' Metric.closedBall 0 1)
        ((φ j').symm '' Metric.closedBall 0 1) := by
  have hcl : ∀ j, IsClosed (Z j) := fun j => (hx j).2.2.isClosed
  have hΩV : ∀ v ∈ 𝒱, Ω v ∩ (𝒱 : Set S) ⊆ {v} := by
    rintro v hvV y ⟨hyΩ, hyV⟩
    by_contra hne
    exact disjoint_left.1 (hΩ v hvV y hyV (Ne.symm hne)) hyΩ (hv y hyV).1
  have hxV : ∀ j b, x j b ∈ 𝒱 := fun j b => by
    cases b
    · exact (hx j).1
    · exact (hx j).2.1
  have harc : ∀ j b, Jordan.IsArc (Z j) (x j b) (x j !b) := fun j b => by
    cases b
    · exact (hx j).2.2
    · exact (hx j).2.2.symm
  -- the arm directions
  have h1 : ∀ j b, ∃ w ∈ dirs (x j b),
      Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ Z j := fun j b => by
    obtain ⟨hvΩ, hcv, hd, hLΩ, hch⟩ := hv _ (hxV j b)
    exact exists_arm_subset hvΩ hcv (hΩV _ (hxV j b)) hd hLΩ hch hcl hZ hZZ (harc j b)
  choose u hu hu' using h1
  -- an edge meets a vertex disc in its own arms
  have h2 : ∀ j, ∀ v ∈ 𝒱, Z j ∩ (Ω v ∩ c v ⁻¹' Metric.closedBall 0 2) ⊆
      {y | ∃ b, x j b = v ∧ c v y ∈ segment ℝ 0 ((2 : ℝ) • u j b)} := by
    rintro j v hvV y ⟨hyZ, hyΩ, hy2⟩
    obtain ⟨hvΩ, hcv, hd, hLΩ, hch⟩ := hv v hvV
    have hyL : y ∈ L := hZ ▸ mem_iUnion.2 ⟨j, hyZ⟩
    obtain ⟨w, hw, hyw⟩ := exists_mem_arm_of_norm_le hd hLΩ hyL hyΩ
      (mem_closedBall_zero_iff.1 hy2)
    have harm : v ∈ Z j ∧ (y ≠ v → Ω v ∩ c v ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ Z j) := by
      by_cases hyv : y = v
      · exact ⟨hyv ▸ hyZ, fun h => (h hyv).elim⟩
      · have h3 := arm_subset_of_mem hvΩ hcv (hΩV v hvV) hLΩ hch hw (hd w hw) hcl hZ hZZ hyw
          hyv hyZ
        exact ⟨h3 ⟨hvΩ, by rw [mem_preimage, hcv]; exact left_mem_segment ℝ _ _⟩, fun _ => h3⟩
    obtain ⟨b, hb⟩ := hZV j v hvV harm.1
    refine ⟨b, hb, ?_⟩
    by_cases hyv : y = v
    · rw [hyv, hcv]
      exact left_mem_segment ℝ _ _
    · subst hb
      rw [← arm_unique hvΩ hcv hd hch (harc j b) hw (hu j b) (harm.2 hyv) (hu' j b)]
      exact hyw.2
  -- the end pieces of radius `1 / 4` and the core of every edge
  have hsmall : ∀ j b, Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j b) ⊆
      Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((2 : ℝ) • u j b) := by
    rintro j b y ⟨hyΩ, hy⟩
    refine ⟨hyΩ, ?_⟩
    rw [mem_preimage, ← zero_smul ℝ (u j b), mem_segment_smul_iff (by norm_num)] at hy ⊢
    obtain ⟨t, ht, hyt⟩ := hy
    exact ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, hyt⟩
  have h3 : ∀ j, ∃ (γ : ℝ → S) (s₀ s₁ : ℝ), ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = Z j ∧ γ 0 = x j false ∧ γ 1 = x j true ∧ 0 < s₀ ∧ s₀ < s₁ ∧ s₁ < 1 ∧
      (γ s₀ ∈ Ω (x j false) ∧ ‖c (x j false) (γ s₀)‖ = 1 / 4) ∧
      (γ s₁ ∈ Ω (x j true) ∧ ‖c (x j true) (γ s₁)‖ = 1 / 4) ∧
      γ '' Icc 0 s₀ ⊆ Ω (x j false) ∩ c (x j false) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j false) ∧
      γ '' Icc s₁ 1 ⊆ Ω (x j true) ∩ c (x j true) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j true) := by
    intro j
    -- the facts about one end piece
    have hend : ∀ b, IsPreconnected
          (Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j b)) ∧
        x j b ∈ Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j b) ∧
        ∃ q ∈ Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j b),
          ‖c (x j b) q‖ = 1 / 4 ∧ q ≠ x j b := by
      intro b
      obtain ⟨hvΩ, hcv, hd, hLΩ, hch⟩ := hv _ (hxV j b)
      have hpre := isPreconnected_arm hch (hu j b) (hd _ (hu j b)) le_rfl
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      rw [zero_smul] at hpre
      obtain ⟨g, -, hgΩ, -⟩ := exists_arm_of_chart hch (hu j b) (hd _ (hu j b))
      have hq := hgΩ (1 / 4) ⟨by norm_num, by norm_num⟩
      have hqn : ‖c (x j b) (g (1 / 4))‖ = 1 / 4 := by
        rw [hq.2, norm_mul, hd _ (hu j b), mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num)]
      refine ⟨hpre, ⟨hvΩ, by rw [mem_preimage, hcv]; exact left_mem_segment ℝ _ _⟩, g (1 / 4),
        ⟨hq.1, ?_⟩, hqn, fun h => ?_⟩
      · rw [mem_preimage, ← zero_smul ℝ (u j b), mem_segment_smul_iff (by norm_num)]
        exact ⟨1 / 4, ⟨by norm_num, le_rfl⟩, hq.2⟩
      · rw [h, hcv, norm_zero] at hqn
        norm_num at hqn
    obtain ⟨hpre₀, hx₀, q₀, hq₀, hqn₀, hne₀⟩ := hend false
    obtain ⟨hpre₁, hx₁, q₁, hq₁, hqn₁, hne₁⟩ := hend true
    have hdis : Disjoint (Ω (x j false) ∩ c (x j false) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j false))
        (Ω (x j true) ∩ c (x j true) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j true)) :=
      (hΩ _ (hxV j false) _ (hxV j true) (hx j).2.2.ne).mono inter_subset_left inter_subset_left
    obtain ⟨γ, s₀, s₁, hγ, hinj, hγZ, hγ0, hγ1, hs₀, hs, hs₁, rfl, rfl, hin₀, hin₁⟩ :=
      exists_core_of_isArc (hx j).2.2 hpre₀ hpre₁ ((hsmall j false).trans (hu' j false))
        ((hsmall j true).trans (hu' j true)) hdis hx₀ hx₁ hq₀ hq₁ hne₀ hne₁
    exact ⟨γ, s₀, s₁, hγ, hinj, hγZ, hγ0, hγ1, hs₀, hs, hs₁, ⟨hq₀.1, hqn₀⟩, ⟨hq₁.1, hqn₁⟩, hin₀,
      hin₁⟩
  choose γ s₀ s₁ hγ hinj hγZ hγ0 hγ1 hs₀ hs hs₁ hq₀ hq₁ hin₀ hin₁ using h3
  -- the cores are compact, pairwise disjoint and contain no vertex
  have hsub : ∀ j, Icc (s₀ j) (s₁ j) ⊆ Icc (0 : ℝ) 1 := fun j =>
    Icc_subset_Icc (hs₀ j).le (hs₁ j).le
  have hKZ : ∀ j, γ j '' Icc (s₀ j) (s₁ j) ⊆ Z j \ {x j false, x j true} := by
    rintro j _ ⟨t, ht, rfl⟩
    refine ⟨hγZ j ▸ mem_image_of_mem _ (hsub j ht), ?_⟩
    rintro (h | h)
    · rw [← hγ0 j] at h
      have := hinj j (hsub j ht) ⟨le_rfl, zero_le_one⟩ h
      linarith [ht.1, hs₀ j]
    · rw [mem_singleton_iff, ← hγ1 j] at h
      have := hinj j (hsub j ht) ⟨zero_le_one, le_rfl⟩ h
      linarith [ht.2, hs₁ j]
  have hKV : ∀ j, Disjoint (γ j '' Icc (s₀ j) (s₁ j)) (𝒱 : Set S) := fun j =>
    disjoint_left.2 fun y hy hyV => by
      obtain ⟨b, hb⟩ := hZV j y hyV (hKZ j hy).1
      refine (hKZ j hy).2 ?_
      cases b
      · exact Or.inl hb.symm
      · exact Or.inr hb.symm
  have hKK : ∀ j j', j ≠ j' →
      Disjoint (γ j '' Icc (s₀ j) (s₁ j)) (γ j' '' Icc (s₀ j') (s₁ j')) := fun j j' hjj' =>
    disjoint_left.2 fun y hy hy' =>
      disjoint_left.1 (hKV j) hy (hZZ j j' hjj' ⟨(hKZ j hy).1, (hKZ j' hy').1⟩)
  obtain ⟨G, hGo, hKG, hGG⟩ := exists_isOpen_pairwise_disjoint_of_isCompact
    (fun j => isCompact_Icc.image_of_continuousOn ((hγ j).mono (hsub j))) hKK
  -- the edge discs
  have h4 : ∀ j, ∃ φ : OpenPartialHomeomorph S ℂ, IsLineChart M L φ ∧
      Metric.closedBall 0 1 ⊆ φ.target ∧
      φ.symm '' Metric.closedBall 0 1 ⊆ G j \ (𝒱 : Set S) ∧
      φ.symm '' (Metric.closedBall 0 1 ∩ {z | z.im = 0}) ⊆ γ j '' Icc (s₀ j) (s₁ j) ∧
      φ.symm (-1) = γ j (s₀ j) ∧ φ.symm 1 = γ j (s₁ j) ∧
      γ j '' Ioo (s₀ j) (s₁ j) ⊆ φ.symm '' Metric.ball 0 1 := by
    intro j
    obtain ⟨ψ, hψ1, hψ2⟩ := hψ j
    exact hψ1.exists_edgeDisc (hs j) ((hγ j).mono (hsub j)) ((hinj j).mono (hsub j))
      (fun y hy => hZ ▸ mem_iUnion.2 ⟨j, (hKZ j hy).1⟩) ((hKZ j).trans hψ2)
      ((hGo j).sdiff 𝒱.finite_toSet.isClosed)
      fun y hy => ⟨hKG j hy, fun hyV => disjoint_left.1 (hKV j) hy hyV⟩
  choose φ hφ hφt hφG hφax hφm hφp hφin using h4
  -- a point of an edge outside its two end pieces lies in the open disc
  have hmid : ∀ j, ∀ y ∈ Z j,
      y ∉ Ω (x j false) ∩ c (x j false) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j false) →
      y ∉ Ω (x j true) ∩ c (x j true) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j true) →
      y ∈ (φ j).symm '' Metric.ball 0 1 := by
    intro j y hy hy₀ hy₁
    rw [← hγZ j] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    refine hφin j ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle
      exact hy₀ (hin₀ j ⟨t, ⟨ht.1, not_lt.1 hle⟩, rfl⟩)
    · by_contra hle
      exact hy₁ (hin₁ j ⟨t, ⟨not_lt.1 hle, ht.2⟩, rfl⟩)
  -- the norm of the coordinate on an end piece
  have hnorm : ∀ j b, ∀ y ∈ Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j b),
      ‖c (x j b) y‖ ≤ 1 / 4 := fun j b y hy =>
    (norm_mem_Icc_of_mem_segment_smul ((hv _ (hxV j b)).2.2.1 _ (hu j b)) le_rfl
      (by norm_num) (by rw [zero_smul]; exact hy.2)).2
  refine ⟨u, φ, fun j b => ⟨hu j b, hu' j b⟩, h2, fun j => ⟨hφt j, (hφ j).1, (hφ j).2,
    (hφax j).trans ((hKZ j).trans sdiff_subset), fun v hvV hvφ => (hφG j hvφ).2 hvV, ?_, ?_, ?_⟩,
    fun j j' hjj' => (hGG j j' hjj').mono ((hφG j).trans sdiff_subset)
      ((hφG j').trans sdiff_subset)⟩
  · -- the ends of the diameter
    rintro s (rfl | rfl)
    · exact ⟨x j true, hxV j true, by rw [hφp j]; exact (hq₁ j).1,
        by rw [hφp j, (hq₁ j).2]; norm_num⟩
    · exact ⟨x j false, hxV j false, by rw [hφm j]; exact (hq₀ j).1,
        by rw [hφm j, (hq₀ j).2]; norm_num⟩
  · -- the arms between the radii `1 / 2` and `2`
    intro b y hy
    have hd := (hv _ (hxV j b)).2.2.1 _ (hu j b)
    have hyn := norm_mem_Icc_of_mem_segment_smul hd (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) hy.2
    have hyZ : y ∈ Z j := by
      refine hu' j b ⟨hy.1, ?_⟩
      have h5 := hy.2
      rw [mem_preimage, mem_segment_smul_iff (by norm_num)] at h5
      obtain ⟨t, ht, hyt⟩ := h5
      rw [mem_preimage, ← zero_smul ℝ (u j b), mem_segment_smul_iff (by norm_num)]
      exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, hyt⟩
    have hnot : ∀ b', y ∉ Ω (x j b') ∩ c (x j b') ⁻¹' segment ℝ 0 ((1 / 4 : ℝ) • u j b') := by
      intro b' hy'
      by_cases hbb' : b' = b
      · subst hbb'
        linarith [hnorm j b' y hy', hyn.1]
      · have hne : x j b' ≠ x j b := by
          have h6 := (hx j).2.2.ne
          cases b <;> cases b'
          · exact (hbb' rfl).elim
          · exact h6.symm
          · exact h6
          · exact (hbb' rfl).elim
        exact disjoint_left.1 (hΩ _ (hxV j b') _ (hxV j b) hne) hy'.1 hy.1
    exact hmid j y hyZ (hnot false) (hnot true)
  · -- the edge outside the vertex discs
    rintro y ⟨hyZ, hyU⟩
    refine hmid j y hyZ (fun h => hyU ?_) (fun h => hyU ?_)
    · exact mem_iUnion₂.2 ⟨x j false, hxV j false, h.1, mem_ball_zero_iff.2
        ((hnorm j false y h).trans_lt (by norm_num))⟩
    · exact mem_iUnion₂.2 ⟨x j true, hxV j true, h.1, mem_ball_zero_iff.2
        ((hnorm j true y h).trans_lt (by norm_num))⟩

end MarkedSurface
