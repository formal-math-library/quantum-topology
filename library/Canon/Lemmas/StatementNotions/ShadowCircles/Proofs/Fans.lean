/-
Polyhedra in four-space near the vertices of a list of triangles.
-/
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.Topology.PiecewiseLinear.TriangleListModel
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlateCharts

/-!
# Fans of sectors in four-space

Near a point of the open star of a vertex a polyhedron made of triangles is the union of the sectors
that its triangles span at this vertex.  Five sectors in cyclic order make up a flat plane, and a
triple line together with a sixth one between two opposite half lines, if the half lines between
which the fifth one lies satisfy a linear relation with suitable signs.

## Main definitions

* `StatementNotions.ShadowCircles.sector`, `StatementNotions.ShadowCircles.fan`: sectors and fans.
* `StatementNotions.ShadowCircles.vertexSectors`: the sectors at a vertex.

## Main results

* `StatementNotions.ShadowCircles.eventually_mem_iff_mem_vertexSectors`: the polyhedron near a point.
* `StatementNotions.ShadowCircles.hasGermIn_fan`, `StatementNotions.ShadowCircles.hasGermIn_fan_union`:
  the germs of the fans.
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Ends Geometry Geometry.SimplicialComplex
  Geometry.SimplicialComplex.TriangleModel HandleCalculus.Shadow

namespace StatementNotions.ShadowCircles

section Cones

/-- Near a point that is seen from `v` without meeting `C` a union of `C` and of segments from `v`
to points of `C` is a cone. -/
theorem eventually_mem_cone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v x : E}
    {B C : Set E} (hC : IsClosed C) (hB : B ⊆ C)
    (hx : ∀ r ∈ Icc (0 : ℝ) 1, v + r • (x - v) ∉ C) :
    ∀ᶠ y in 𝓝 x, (y ∈ C ∨ ∃ b ∈ B, ∃ a ∈ Icc (0 : ℝ) 1, y = v + a • (b - v)) ↔
      ∃ b ∈ B, ∃ a : ℝ, 0 ≤ a ∧ y - v = a • (b - v) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ r ∈ Icc (0 : ℝ) 1, v + r • (y - v) ∉ C :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun r hr =>
      ((continuous_const.add (continuous_snd.smul (continuous_fst.sub
        continuous_const))).tendsto (x, r)).eventually (hC.isOpen_compl.mem_nhds (hx r hr))
  filter_upwards [h] with y hy
  constructor
  · rintro (hyC | ⟨b, hb, a, ha, rfl⟩)
    · exact absurd (by simpa using hyC) (hy 1 ⟨zero_le_one, le_rfl⟩)
    · exact ⟨b, hb, a, ha.1, by simp⟩
  · rintro ⟨b, hb, a, ha, h⟩
    rcases le_or_gt a 1 with h1 | h1
    · exact Or.inr ⟨b, hb, a, ⟨ha, h1⟩, by rw [← h]; abel⟩
    · have hab : v + a⁻¹ • (y - v) = b := by
        rw [h, smul_smul, inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel]
      exact absurd (hab ▸ hB hb) (hy a⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ h1.le⟩)

/-- The sector between two half lines from the origin. -/
def sector {E : Type*} [AddCommGroup E] [Module ℝ E] (u w : E) : Set E :=
  {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • w}

/-- A sector is the cone on a segment. -/
theorem mem_sector_sub_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {u w v z : E} :
    z ∈ sector (u - v) (w - v) ↔ ∃ b ∈ segment ℝ u w, ∃ a : ℝ, 0 ≤ a ∧ z = a • (b - v) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases (add_nonneg ha hb).eq_or_lt with h | h
    · obtain rfl : a = 0 := by linarith
      obtain rfl : b = 0 := by linarith
      exact ⟨u, left_mem_segment ℝ u w, 0, le_rfl, by simp⟩
    · refine ⟨(a / (a + b)) • u + (b / (a + b)) • w, ⟨a / (a + b), b / (a + b), by positivity,
        by positivity, by field_simp, rfl⟩, a + b, h.le, ?_⟩
      simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ h.ne']
      module
  · rintro ⟨_, ⟨α, β, hα, hβ, h1, rfl⟩, a, ha, rfl⟩
    refine ⟨a * α, a * β, by positivity, by positivity, ?_⟩
    obtain rfl : β = 1 - α := by linarith
    module

variable {n : ℕ} {Δ : Finset (Finset (Fin n))} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : Fin n → E}

/-- The cone of a polyhedron at a vertex. -/
def vertexSectors (Δ : Finset (Finset (Fin n))) (p : Fin n → E) (i : Fin n) : Set E :=
  {z | ∃ j k, ({i, j, k} : Finset (Fin n)) ∈ Δ ∧ z ∈ sector (p j - p i) (p k - p i)}

/-- Near a point whose weight at a vertex is positive the polyhedron is the cone at that vertex. -/
theorem eventually_mem_iff_mem_vertexSectors (hΔ : ∀ t ∈ Δ, t.card = 3)
    (hL : InjOn (Finsupp.linearCombination ℝ p) (TriangleModel.complex Δ).space)
    {w : Fin n →₀ ℝ} (hw : w ∈ (TriangleModel.complex Δ).space) {i : Fin n} (hi : 0 < w i) :
    ∀ᶠ y in 𝓝 (Finsupp.linearCombination ℝ p w),
      y ∈ Finsupp.linearCombination ℝ p '' (TriangleModel.complex Δ).space ↔
        y - p i ∈ vertexSectors Δ p i := by
  classical
  let L := Finsupp.linearCombination ℝ p
  have hLp : ∀ j, L (pt j) = p j := fun j => by simp [L, pt]
  have himg : ∀ t : Finset (Fin n), L '' convexHull ℝ ((t.image pt : Finset (Fin n →₀ ℝ)) :
      Set (Fin n →₀ ℝ)) = convexHull ℝ (p '' t) := fun t => by
    rw [L.image_convexHull, Finset.coe_image, image_image]
    simp only [hLp]
  have hsp : ∀ y, y ∈ L '' (TriangleModel.complex Δ).space ↔
      ∃ t ∈ Δ, y ∈ convexHull ℝ (p '' t) := by
    refine fun y => ⟨?_, fun ⟨t, ht, hy⟩ => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      obtain ⟨u, ⟨-, t, ht, hut⟩, rfl⟩ := (TriangleModel.mem_faces_iff Δ s).1 hs
      refine ⟨t, ht, convexHull_mono (image_mono hut) ?_⟩
      rw [← himg]
      exact mem_image_of_mem L hxs
    · rw [← himg] at hy
      refine image_mono ?_ hy
      exact SimplicialComplex.convexHull_subset_space ((image_mem_faces Δ t).2
        ⟨Finset.card_pos.1 (by rw [hΔ t ht]; norm_num), t, ht, subset_rfl⟩)
  let C : Set E := ⋃ t ∈ Δ, convexHull ℝ (p '' (t.erase i : Finset (Fin n)))
  let B : Set E := {b | ∃ j k, ({i, j, k} : Finset (Fin n)) ∈ Δ ∧ b ∈ segment ℝ (p j) (p k)}
  have hC : IsClosed C := isClosed_biUnion_finset fun t _ =>
    ((t.erase i).finite_toSet.image p).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  have hB : B ⊆ C := by
    rintro b ⟨j, k, ht, hb⟩
    refine mem_biUnion ht (convexHull_mono ?_ (by rwa [convexHull_pair]))
    have h3 := hΔ _ ht
    obtain ⟨hj, hk⟩ : j ≠ i ∧ k ≠ i := by
      have := Finset.card_le_two (a := j) (b := k)
      constructor <;> rintro rfl <;> simp at h3 <;> omega
    rintro _ (rfl | rfl)
    · exact mem_image_of_mem p (by simp [hj])
    · exact mem_image_of_mem p (by simp [hk])
  have hx : ∀ r ∈ Icc (0 : ℝ) 1, p i + r • (L w - p i) ∉ C := by
    intro r hr hc
    obtain ⟨t, ht, hrt⟩ := mem_iUnion₂.1 hc
    rw [← himg] at hrt
    obtain ⟨w', hw', he⟩ := hrt
    obtain ⟨s, hs, hws⟩ := mem_space_iff.1 hw
    obtain ⟨u, hu, rfl⟩ := (TriangleModel.mem_faces_iff Δ s).1 hs
    have hiu : i ∈ u := by
      by_contra h
      exact hi.ne' (((mem_convexHull_image_single u w).1 hws).2.2 i h)
    have h0 : (1 - r) • pt i + r • w ∈ (TriangleModel.complex Δ).space :=
      SimplicialComplex.convexHull_subset_space hs (convex_convexHull ℝ _ (subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_image_of_mem pt hiu))) hws (by linarith [hr.2]) hr.1
        (by ring))
    have h1 : w' ∈ (TriangleModel.complex Δ).space := by
      refine SimplicialComplex.convexHull_subset_space ((image_mem_faces Δ (t.erase i)).2
        ⟨?_, t, ht, Finset.erase_subset i t⟩) hw'
      refine Finset.card_pos.1 ?_
      have := Finset.pred_card_le_card_erase (s := t) (a := i)
      have := hΔ t ht
      omega
    have h2 : w' = (1 - r) • pt i + r • w := hL h1 h0 (by
      rw [he, map_add, map_smul, map_smul, hLp]
      module)
    have h3 := ((mem_convexHull_image_single _ w').1 hw').2.2 i (Finset.notMem_erase i t)
    rw [h2] at h3
    simp [pt] at h3
    rcases hr.1.eq_or_lt with rfl | h
    · simp at h3
    · have := mul_pos h hi
      linarith [hr.2]
  filter_upwards [eventually_mem_cone_iff hC hB hx] with y hy
  have h1 : y ∈ L '' (TriangleModel.complex Δ).space ↔
      y ∈ C ∨ ∃ b ∈ B, ∃ a ∈ Icc (0 : ℝ) 1, y = p i + a • (b - p i) := by
    rw [hsp]
    constructor
    · rintro ⟨t, ht, hyt⟩
      by_cases hi : i ∈ t
      · obtain ⟨j, k, hjk, hjk'⟩ := Finset.card_eq_two.1
          ((Finset.card_erase_of_mem hi).trans (by rw [hΔ t ht]))
        obtain rfl : {i, j, k} = t := by rw [← hjk', Finset.insert_erase hi]
        rw [Finset.coe_insert, image_insert_eq, convexHull_insert (by simp)] at hyt
        simp [image_pair, convexHull_pair] at hyt
        obtain ⟨b, hb, a, c, ha, hc, hac, rfl⟩ := hyt
        refine .inr ⟨b, ⟨j, k, ht, hb⟩, c, ⟨hc, by linarith⟩, ?_⟩
        obtain rfl : a = 1 - c := by linarith
        module
      · exact .inl (mem_biUnion ht (by rwa [Finset.erase_eq_of_notMem hi]))
    · rintro (hyC | ⟨b, ⟨j, k, ht, hb⟩, a, ha, rfl⟩)
      · obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 hyC
        exact ⟨t, ht,
          convexHull_mono (image_mono (Finset.coe_subset.2 (Finset.erase_subset i t))) h⟩
      · refine ⟨_, ht, ?_⟩
        have hb' : b ∈ convexHull ℝ (p '' ({i, j, k} : Finset (Fin n))) := by
          rw [← convexHull_pair] at hb
          refine convexHull_mono ?_ hb
          rintro _ (rfl | rfl) <;> exact mem_image_of_mem p (by simp)
        have := convex_convexHull ℝ (p '' ({i, j, k} : Finset (Fin n)))
          (subset_convexHull ℝ _ (mem_image_of_mem p (by simp : i ∈ _))) hb' (sub_nonneg.2 ha.2)
          ha.1 (by ring)
        convert this using 1
        module
  rw [h1, hy]
  simp only [vertexSectors, mem_ofPred_eq, mem_sector_sub_iff, B]
  constructor
  · rintro ⟨b, ⟨j, k, ht, hb⟩, a, ha, e⟩
    exact ⟨j, k, ht, b, hb, a, ha, e⟩
  · rintro ⟨j, k, ht, b, hb, a, ha, e⟩
    exact ⟨b, ⟨j, k, ht, hb⟩, a, ha, e⟩

end Cones

section Germs

/-- Linear bijections are PL homeomorphisms. -/
theorem isPLAut_linearEquiv (L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : IsPLAut L.toEquiv :=
  ⟨isPiecewiseAffineOn_continuousAffineMap
      (L.toContinuousLinearEquiv : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).toContinuousAffineMap univ,
    isPiecewiseAffineOn_continuousAffineMap
      (L.symm.toContinuousLinearEquiv : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).toContinuousAffineMap univ⟩

/-- The plane has the germ of a plane everywhere. -/
theorem hasGermIn_plane {s : Fin 4 → ℝ} (hs : s 2 = 0 ∧ s 3 = 0) :
    HasGermIn closedModels {y | y 2 = 0 ∧ y 3 = 0} s :=
  hasGermIn_of_disc subset_rfl (hasGerm_plane.of_translate (Eventually.of_forall fun y => by
    simp [hs.1, hs.2]))

/-- The plane with a half plane on a line. -/
theorem hasGermIn_wing {s : Fin 4 → ℝ} (hs : s 3 = 0 ∧ (s 2 = 0 ∨ (s 1 = 0 ∧ 0 ≤ s 2))) :
    HasGermIn closedModels {y | y 3 = 0 ∧ (y 2 = 0 ∨ (y 1 = 0 ∧ 0 ≤ y 2))} s := by
  obtain ⟨h3, hs⟩ := hs
  have hc := fun i : Fin 4 => (continuous_apply (A := fun _ : Fin 4 => ℝ) i).continuousAt (x := s)
  rcases eq_or_ne (s 2) 0 with h2 | h2
  · rcases eq_or_ne (s 1) 0 with h1 | h1
    · exact hasGermIn_of_tripleLine subset_rfl (hasGerm_wing.of_translate
        (Eventually.of_forall fun y => by simp [h1, h2, h3]))
    · refine hasGermIn_of_disc subset_rfl (hasGerm_plane.of_translate ?_)
      filter_upwards [(hc 1).eventually_ne h1] with y hy
      simp [h2, h3, hy, and_comm]
  · obtain ⟨h1, h2'⟩ := hs.resolve_left h2
    have hg : HasGerm {y : Fin 4 → ℝ | y 1 = 0 ∧ y 3 = 0} 0 discCone :=
      hasGerm_plane.of_aut (isPLAut_permCoord (Equiv.swap 1 2)) (by ext; simp) fun y => by
        simp [Equiv.swap_apply_def]
    refine hasGermIn_of_disc subset_rfl (hg.of_translate ?_)
    filter_upwards [(hc 2).eventually (lt_mem_nhds (h2'.lt_of_ne' h2))] with y hy
    simp [h1, h3, hy.ne', hy.le, and_comm]

/-- The height of the fan. -/
def fanHeight (m n : ℝ) (i : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  max 0 (min (m⁻¹ * y 0) (n⁻¹ * y 1)) - 2⁻¹ * max (-1 * y i) 0

theorem isPiecewiseAffineOn_fanHeight (m n : ℝ) (i : Fin 4) :
    IsPiecewiseAffineOn (fanHeight m n i) univ :=
  isPiecewiseAffineOn_sub ((isPiecewiseAffineOn_const 0 _).max
    ((isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_coord 0)).min
      (isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_coord 1))))
    (isPiecewiseAffineOn_const_mul _ ((isPiecewiseAffineOn_const_mul (-1)
      (isPiecewiseAffineOn_coord i)).max (isPiecewiseAffineOn_const 0 _)))

/-- The chart in which the fan is flat. -/
def fanChart (m n : ℝ) : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) :=
  (((shearCoord 0 (fun y => -2 * y 2) (by simp)).trans
    (shearCoord 1 (fun y => -2 * y 3) (by simp))).trans
    (shearCoord 2 (fanHeight m n 0) (by simp [fanHeight]))).trans
    (shearCoord 3 (fanHeight m n 1) (by simp [fanHeight]))

theorem isPLAut_fanChart (m n : ℝ) : IsPLAut (fanChart m n) :=
  (((isPLAut_shearCoord 0 (by simp) (isPiecewiseAffineOn_const_mul _
    (isPiecewiseAffineOn_coord 2))).trans (isPLAut_shearCoord 1 (by simp)
    (isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_coord 3)))).trans
    (isPLAut_shearCoord 2 _ (isPiecewiseAffineOn_fanHeight m n 0))).trans
    (isPLAut_shearCoord 3 _ (isPiecewiseAffineOn_fanHeight m n 1))

theorem fanChart_apply (m n : ℝ) (y : Fin 4 → ℝ) :
    fanChart m n y = ![y 0 - 2 * y 2, y 1 - 2 * y 3,
      y 2 + (max 0 (min (m⁻¹ * (y 0 - 2 * y 2)) (n⁻¹ * (y 1 - 2 * y 3))) -
        2⁻¹ * max (-(y 0 - 2 * y 2)) 0),
      y 3 + (max 0 (min (m⁻¹ * (y 0 - 2 * y 2)) (n⁻¹ * (y 1 - 2 * y 3))) -
        2⁻¹ * max (-(y 1 - 2 * y 3)) 0)] := by
  ext i
  fin_cases i <;> simp [fanChart, fanHeight, sub_eq_add_neg]

/-- The five sectors. -/
def standardFan (m n : ℝ) : Set (Fin 4 → ℝ) :=
  sector ![1, 0, 0, 0] ![m - 2, n - 2, -1, -1] ∪ sector ![m - 2, n - 2, -1, -1] ![0, 1, 0, 0] ∪
    sector ![0, 1, 0, 0] ![0, 0, 1, 0] ∪ sector ![0, 0, 1, 0] ![0, 0, 0, 1] ∪
    sector ![0, 0, 0, 1] ![1, 0, 0, 0]

theorem mem_sector_iff {u w y : Fin 4 → ℝ} :
    y ∈ sector u w ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ i, y i = a * u i + b * w i := by
  simp [sector, funext_iff]

theorem mem_standardFan_iff {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (y : Fin 4 → ℝ) :
    y ∈ standardFan m n ↔ fanChart m n y 2 = 0 ∧ fanChart m n y 3 = 0 := by
  obtain ⟨p, q, c, d, rfl⟩ : ∃ p q c d : ℝ, y = ![m * p + 2 * c, n * q + 2 * d, c, d] :=
    ⟨m⁻¹ * (y 0 - 2 * y 2), n⁻¹ * (y 1 - 2 * y 3), y 2, y 3, by
      ext i; fin_cases i <;> simp [hm.ne', hn.ne']⟩
  have hp : max (-(m * p)) 0 = m * max (-p) 0 := by
    rw [mul_max_of_nonneg _ _ hm.le, mul_neg, mul_zero]
  have hq : max (-(n * q)) 0 = n * max (-q) 0 := by
    rw [mul_max_of_nonneg _ _ hn.le, mul_neg, mul_zero]
  simp only [standardFan, mem_union, mem_sector_iff, fanChart_apply, Fin.forall_fin_succ]
  simp [hp, hq, hm.ne', hn.ne']
  constructor
  · rintro ((((⟨a, ha, t, ht, h1, h2, rfl, rfl⟩ | ⟨t, ht, a, ha, h1, h2, rfl, rfl⟩) |
      ⟨h1, h2, h3, rfl⟩) | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3, rfl⟩)
    · obtain rfl : q = t := mul_left_cancel₀ hn.ne' (by linarith)
      have h : q ≤ p := le_of_mul_le_mul_left (by linarith) hm
      simp [ht, h, ht.trans h]
    · obtain rfl : p = t := mul_left_cancel₀ hm.ne' (by linarith)
      have h : p ≤ q := le_of_mul_le_mul_left (by linarith) hn
      simp [ht, h, ht.trans h]
    · have h : p ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hm
      have h' : 0 ≤ q := nonneg_of_mul_nonneg_right (by linarith) hn
      simp [h, h', h.trans h']
      linarith
    · have h : p ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hm
      have h' : q ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hn
      simp [h, h']
      constructor <;> linarith
    · have h : 0 ≤ p := nonneg_of_mul_nonneg_right (by linarith) hm
      have h' : q ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hn
      simp [h, h', h'.trans h]
      linarith
  · rintro ⟨h1, h2⟩
    rcases le_total 0 p with h | h <;> rcases le_total 0 q with h' | h'
    · rcases le_total p q with hpq | hpq
      · simp [h, h', hpq] at h1 h2
        refine .inl (.inl (.inl (.inr
          ⟨p, h, n * (q - p), mul_nonneg hn.le (sub_nonneg.2 hpq), ?_⟩)))
        constructor
        · linarith
        · constructor
          · linarith
          · constructor <;> linarith
      · simp [h, h', hpq] at h1 h2
        refine .inl (.inl (.inl (.inl
          ⟨m * (p - q), mul_nonneg hm.le (sub_nonneg.2 hpq), q, h', ?_⟩)))
        constructor
        · linarith
        · constructor
          · linarith
          · constructor <;> linarith
    · simp [h, h', h'.trans h] at h1 h2
      have := mul_nonneg hm.le h
      have := mul_nonneg hn.le (neg_nonneg.2 h')
      refine .inr ⟨?_, ?_, ?_, h1⟩ <;> grind
    · simp [h, h', h.trans h'] at h1 h2
      have := mul_nonneg hn.le h'
      have := mul_nonneg hm.le (neg_nonneg.2 h)
      refine .inl (.inl (.inr ⟨?_, ?_, ?_, h2⟩)) <;> grind
    · simp [h, h'] at h1 h2
      have := mul_nonneg hn.le (neg_nonneg.2 h')
      have := mul_nonneg hm.le (neg_nonneg.2 h)
      refine .inl (.inr ⟨?_, ?_, ?_, ?_⟩) <;> grind

/-- The five sectors with a sixth one. -/
theorem mem_standardFan_union_iff {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (y : Fin 4 → ℝ) :
    y ∈ standardFan m n ∪ sector ![1, 0, 0, 0] ![0, 0, 1, 0] ↔ fanChart m n y 3 = 0 ∧
      (fanChart m n y 2 = 0 ∨ (fanChart m n y 1 = 0 ∧ 0 ≤ fanChart m n y 2)) := by
  have key : y ∈ sector ![1, 0, 0, 0] ![0, 0, 1, 0] ↔
      fanChart m n y 3 = 0 ∧ fanChart m n y 1 = 0 ∧ 0 ≤ fanChart m n y 2 := by
    simp only [mem_sector_iff, fanChart_apply, Fin.forall_fin_succ]
    simp
    constructor
    · rintro ⟨h0, h2, h1, h3⟩
      have h : max (2 * y 2 - y 0) 0 ≤ 2 * y 2 := max_le (by linarith) (by linarith)
      simp [h1, h3]
      linarith
    · rintro ⟨h3, h1, h2⟩
      rw [h1, mul_zero, max_eq_left (min_le_right _ _)] at h2 h3
      have h3' : y 3 = 0 := by simpa [show 2 * y 3 - y 1 = 0 by linarith] using h3
      have := le_max_left (2 * y 2 - y 0) 0
      have := le_max_right (2 * y 2 - y 0) 0
      refine ⟨?_, ?_, ?_, h3'⟩ <;> linarith
  rw [mem_union, mem_standardFan_iff hm hn, key]
  tauto

/-- Sectors go to sectors. -/
theorem mem_sector_map_iff {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (L : E ≃ₗ[ℝ] F) {u w z : E} : L z ∈ sector (L u) (L w) ↔ z ∈ sector u w := by
  simp only [sector, mem_ofPred_eq, ← map_smul, ← map_add, L.injective.eq_iff]

/-- The sectors between five vectors in cyclic order. -/
def fan {E : Type*} [AddCommGroup E] [Module ℝ E] (x d y x' y' : E) : Set E :=
  sector x d ∪ sector d y ∪ sector y x' ∪ sector x' y' ∪ sector y' x

/-- Coordinates in which the fan is standard. -/
theorem exists_fanCoordinates {x y x' y' d : Fin 4 → ℝ} (h : LinearIndependent ℝ ![x, y, x', y'])
    {m n : ℝ} (hd : d + x' + y' = (m - 2) • x + (n - 2) • y) :
    ∃ L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ), L x = ![1, 0, 0, 0] ∧ L y = ![0, 1, 0, 0] ∧
      L x' = ![0, 0, 1, 0] ∧ L y' = ![0, 0, 0, 1] ∧ L d = ![m - 2, n - 2, -1, -1] := by
  let b := basisOfLinearIndependentOfCardEqFinrank h (by simp)
  have hL : ∀ c : Fin 4 → ℝ, b.equivFun (c 0 • x + c 1 • y + c 2 • x' + c 3 • y') = c := fun c => by
    refine (b.equivFun.symm_apply_eq.1 ?_).symm
    simp [b, Module.Basis.equivFun_symm_apply, Fin.sum_univ_four]
  have hd' : d = (m - 2) • x + (n - 2) • y + -x' + -y' := by rw [← hd]; abel
  refine ⟨b.equivFun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hL ![1, 0, 0, 0]
  · simpa using hL ![0, 1, 0, 0]
  · simpa using hL ![0, 0, 1, 0]
  · simpa using hL ![0, 0, 0, 1]
  · simpa [hd'] using hL ![m - 2, n - 2, -1, -1]

variable {x y x' y' d s : Fin 4 → ℝ} {m n : ℝ}

/-- A fan of five sectors is flat. -/
theorem hasGermIn_fan (h : LinearIndependent ℝ ![x, y, x', y']) (hm : 0 < m) (hn : 0 < n)
    (hd : d + x' + y' = (m - 2) • x + (n - 2) • y) (hs : s ∈ fan x d y x' y') :
    HasGermIn closedModels (fan x d y x' y') s := by
  obtain ⟨L, hx, hy, hx', hy', hd'⟩ := exists_fanCoordinates h hd
  have key : ∀ z, z ∈ fan x d y x' y' ↔ L.toEquiv.trans (fanChart m n) z ∈
      {y : Fin 4 → ℝ | y 2 = 0 ∧ y 3 = 0} := fun z => by
    rw [mem_ofPred_eq, Equiv.trans_apply, ← mem_standardFan_iff hm hn, standardFan, ← hx, ← hy,
      ← hx', ← hy', ← hd']
    simp only [fan, mem_union]
    exact or_congr (or_congr (or_congr (or_congr (mem_sector_map_iff L).symm
      (mem_sector_map_iff L).symm) (mem_sector_map_iff L).symm) (mem_sector_map_iff L).symm)
      (mem_sector_map_iff L).symm
  exact (hasGermIn_plane ((key s).1 hs)).comap
    ((isPLAut_linearEquiv L).trans (isPLAut_fanChart m n)) (Eventually.of_forall key)

/-- A fan of five sectors with a sixth one between opposite half lines is a triple line. -/
theorem hasGermIn_fan_union (h : LinearIndependent ℝ ![x, y, x', y']) (hm : 0 < m) (hn : 0 < n)
    (hd : d + x' + y' = (m - 2) • x + (n - 2) • y) (hs : s ∈ fan x d y x' y' ∪ sector x x') :
    HasGermIn closedModels (fan x d y x' y' ∪ sector x x') s := by
  obtain ⟨L, hx, hy, hx', hy', hd'⟩ := exists_fanCoordinates h hd
  have key : ∀ z, z ∈ fan x d y x' y' ∪ sector x x' ↔ L.toEquiv.trans (fanChart m n) z ∈
      {y : Fin 4 → ℝ | y 3 = 0 ∧ (y 2 = 0 ∨ (y 1 = 0 ∧ 0 ≤ y 2))} := fun z => by
    rw [mem_ofPred_eq, Equiv.trans_apply, ← mem_standardFan_union_iff hm hn, standardFan, ← hx,
      ← hy, ← hx', ← hy', ← hd']
    simp only [fan, mem_union]
    exact or_congr (or_congr (or_congr (or_congr (or_congr (mem_sector_map_iff L).symm
      (mem_sector_map_iff L).symm) (mem_sector_map_iff L).symm) (mem_sector_map_iff L).symm)
      (mem_sector_map_iff L).symm) (mem_sector_map_iff L).symm
  exact (hasGermIn_wing ((key s).1 hs)).comap
    ((isPLAut_linearEquiv L).trans (isPLAut_fanChart m n)) (Eventually.of_forall key)

end Germs

end StatementNotions.ShadowCircles

end
