/-
The two-sphere with two great circles as a diagram with several basepoints: four bigons.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.HeegaardFloer.SphereCircles

/-!
# Two great circles on the two-sphere as a diagram

On the two-sphere of the pairs `(ζ, t)` with `‖ζ‖ ^ 2 + t ^ 2 = 1`, the great circle `Im ζ = 0`
(the lower circle) and the great circle `Re ζ = 0` (the upper circle) cross at the two poles.
Their complement consists of four regions, one over each open quarter of the `ζ`-plane, and each
region is a bigon, with one corner at each pole.

## Main results

* `Manifold3.isCrossingChart_sphereChart`: the projections around the two poles are crossing
  charts.
* `Manifold3.isPolygonRegion_sphereQuarter_iff`: each of the four regions is a polygon with `n`
  corners exactly for `n = 2`.
* `Manifold3.isNiceDiagram_sphere`: the diagram is nice, for any set of basepoints.
* `Manifold3.isAdmissibleDiagram_sphere`: the diagram is admissible when two opposite regions
  hold a basepoint.
* `Manifold3.not_isAdmissibleDiagram_sphere_of_re_neg`: the diagram is not admissible when all
  basepoints lie on one side of the upper circle.
-/

open Set Topology Metric Complex HeegaardFloer

namespace Manifold3

variable {α β : Fin 1 → Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}

/-- The two great circles exist: the lower circle `u ↦ (Re u, Im u)` and the upper circle
`u ↦ (i Re u, Im u)`. -/
theorem exists_sphere_great_circles :
    ∃ α β : Fin 1 → Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1},
      (∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im)) ∧
      ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im) := by
  have h : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    intro u
    have h1 := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h1
    linarith
  have ha : ∀ u : Circle, ((((u : ℂ).re : ℂ), (u : ℂ).im) : ℂ × ℝ) ∈
      {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} := by
    intro u
    change ‖(((u : ℂ).re : ℝ) : ℂ)‖ ^ 2 + (u : ℂ).im ^ 2 = 1
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact h u
  have hb : ∀ u : Circle, ((((u : ℂ).re : ℂ) * I, (u : ℂ).im) : ℂ × ℝ) ∈
      {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} := by
    intro u
    change ‖(((u : ℂ).re : ℝ) : ℂ) * I‖ ^ 2 + (u : ℂ).im ^ 2 = 1
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact h u
  exact ⟨fun _ u => ⟨_, ha u⟩, fun _ u => ⟨_, hb u⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The lower great circle consists of the points `(ζ, t)` with `ζ` real. -/
theorem mem_circleSet_sphere_lower
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : y ∈ circleSet α ↔ (y : ℂ × ℝ).1.im = 0 := by
  rw [circleSet_eq_range_uncurry]
  exact mem_range_sphere_lower (fun q => hα q.1 q.2) y

/-- The upper great circle consists of the points `(ζ, t)` with `ζ` imaginary. -/
theorem mem_circleSet_sphere_upper
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    (y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : y ∈ circleSet β ↔ (y : ℂ × ℝ).1.re = 0 := by
  rw [circleSet_eq_range_uncurry]
  exact mem_range_sphere_upper (fun q => hβ q.1 q.2) y

/-- The projection around the pole `(0, 1)` (for `n = 0`) or around the pole `(0, -1)` (for
`n = 1`) is a crossing chart of the two great circles at that pole. -/
theorem isCrossingChart_sphereChart
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im)) (n : ℕ) :
    IsCrossingChart univ (circleSet α) (circleSet β) (sphereFlip^[n] (polePoint 0))
      (sphereChart n) := by
  refine ⟨sphereChart_target n, sphereChart_symm_apply n 0, fun z hz => ?_⟩
  have h1 : (polePoint z : ℂ × ℝ).1 = z := by
    rw [polePoint_coe (mem_ball_zero_iff.1 hz).le]
  rw [sphereChart_symm_apply, mem_circleSet_sphere_lower hα, mem_circleSet_sphere_upper hβ,
    sphereFlip_iterate_im, sphereFlip_iterate_re_eq_zero, h1]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The two great circles meet exactly at the two poles. -/
theorem mem_circleSet_inter_circleSet_sphere
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    (y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    y ∈ circleSet α ∩ circleSet β ↔ y = polePoint 0 ∨ y = sphereFlip (polePoint 0) := by
  rw [← fst_eq_zero_iff, mem_inter_iff, mem_circleSet_sphere_lower hα,
    mem_circleSet_sphere_upper hβ, Complex.ext_iff, zero_re, zero_im, and_comm]

/-- The points of the sphere off the two great circles are the points of the four regions. -/
theorem mem_sphere_diff_iff
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    (y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    y ∈ univ \ (circleSet α ∪ circleSet β) ↔ ∃ j, y ∈ sphereQuarter j := by
  rw [mem_sdiff, mem_union, mem_circleSet_sphere_lower hα, mem_circleSet_sphere_upper hβ]
  constructor
  · rintro ⟨-, h⟩
    exact exists_mem_sphereQuarter (fun h' => h (Or.inr h')) fun h' => h (Or.inl h')
  · rintro ⟨j, hj⟩
    have h := re_ne_zero_and_im_ne_zero_of_mem_sphereQuarter hj
    exact ⟨mem_univ _, fun h' => h'.elim h.2 h.1⟩

/-- The four regions are the connected components of the complement of the two great circles. -/
theorem connectedComponentIn_sphere_diff
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    {j : ZMod 4} {y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} (hy : y ∈ sphereQuarter j) :
    connectedComponentIn (univ \ (circleSet α ∪ circleSet β)) y = sphereQuarter j := by
  rw [circleSet_eq_range_uncurry, circleSet_eq_range_uncurry]
  exact connectedComponentIn_sphereQuarter (fun q => hα q.1 q.2) (fun q => hβ q.1 q.2) hy

/-- The quarter `j` of the chart around the pole `(0, 1)` lies in the region `j`, and the quarter
`j` of the chart around the pole `(0, -1)` lies in the region `1 - j`. -/
theorem cornerSet_sphereChart_subset (p : Fin 2) (j : ZMod 4) :
    cornerSet (sphereChart p.val) j ⊆ sphereQuarter (if p = 0 then j else 1 - j) := by
  rintro _ ⟨z, hz, rfl⟩
  exact sphereFlip_iterate_mem_sphereQuarter p (polePoint_mem_sphereQuarter hz.1 hz.2.1 hz.2.2)

/-- A quarter of the chart around a pole lies in exactly one region. -/
theorem cornerSet_sphereChart_subset_iff (p : Fin 2) (j k : ZMod 4) :
    cornerSet (sphereChart p.val) j ⊆ sphereQuarter k ↔ (if p = 0 then j else 1 - j) = k := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := cornerSet_nonempty (sphereChart p.val) j
    exact sphereQuarter_unique (cornerSet_sphereChart_subset p j hx) (h hx)
  · rintro rfl
    exact cornerSet_sphereChart_subset p j

/-- The region `0` lies over the open first quadrant of the `ζ`-plane. -/
theorem mem_sphereQuarter_zero_iff (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    q ∈ sphereQuarter 0 ↔ 0 < (q : ℂ × ℝ).1.re ∧ 0 < (q : ℂ × ℝ).1.im := by
  simp [sphereQuarter]

/-- The region `2` lies over the open third quadrant of the `ζ`-plane. -/
theorem mem_sphereQuarter_two_iff (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    q ∈ sphereQuarter 2 ↔ (q : ℂ × ℝ).1.re < 0 ∧ (q : ℂ × ℝ).1.im < 0 := by
  simp [sphereQuarter, show (2 : ZMod 4).val = 2 from rfl, pow_two]

/-- Each of the four regions is a polygon with `n` corners exactly for `n = 2`: it is a bigon,
with one corner at each pole. -/
theorem isPolygonRegion_sphereQuarter_iff
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im)) (k : ZMod 4) {n : ℕ} :
    IsPolygonRegion univ (circleSet α) (circleSet β) n (sphereQuarter k) ↔ n = 2 := by
  have hN : polePoint 0 ∈ circleSet α ∩ circleSet β :=
    (mem_circleSet_inter_circleSet_sphere hα hβ _).2 (Or.inl rfl)
  have hS : sphereFlip (polePoint 0) ∈ circleSet α ∩ circleSet β :=
    (mem_circleSet_inter_circleSet_sphere hα hβ _).2 (Or.inr rfl)
  -- the number of the pole: `0` for `(0, 1)` and `1` for `(0, -1)`
  let ix : ↥(circleSet α ∩ circleSet β) → Fin 2 :=
    fun p => if (p : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) = polePoint 0 then 0 else 1
  have hix : ∀ p : ↥(circleSet α ∩ circleSet β),
      (p : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) = sphereFlip^[(ix p).val] (polePoint 0) := by
    intro p
    by_cases h : (p : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) = polePoint 0
    · rw [show ix p = 0 from if_pos h]
      exact h
    · rw [show ix p = 1 from if_neg h]
      exact ((mem_circleSet_inter_circleSet_sphere hα hβ p).1 p.2).resolve_left h
  have hinj : Function.Injective ix := fun p q h => Subtype.ext (by rw [hix p, hix q, h])
  have hixN : ix ⟨_, hN⟩ = 0 := if_pos rfl
  have hixS : ix ⟨_, hS⟩ = 1 := if_neg (Ne.symm polePoint_zero_ne_sphereFlip)
  have hchart : ∀ p : ↥(circleSet α ∩ circleSet β),
      IsCrossingChart univ (circleSet α) (circleSet β) p (sphereChart (ix p).val) := fun p => by
    have h := isCrossingChart_sphereChart hα hβ (ix p).val
    rwa [← hix p] at h
  have hcount : {d : ↥(circleSet α ∩ circleSet β) × ZMod 4 |
      cornerSet (sphereChart (ix d.1).val) d.2 ⊆ sphereQuarter k}.encard = 2 := by
    have hset : {d : ↥(circleSet α ∩ circleSet β) × ZMod 4 |
        cornerSet (sphereChart (ix d.1).val) d.2 ⊆ sphereQuarter k} =
        {(⟨_, hN⟩, k), (⟨_, hS⟩, 1 - k)} := by
      ext ⟨p, j⟩
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
      rw [cornerSet_sphereChart_subset_iff]
      constructor
      · intro h
        by_cases hp : ix p = 0
        · rw [if_pos hp] at h
          exact Or.inl ⟨hinj (hp.trans hixN.symm), h⟩
        · rw [if_neg hp] at h
          refine Or.inr ⟨hinj ((Fin.eq_one_of_ne_zero _ hp).trans hixS.symm), ?_⟩
          rw [← h]
          ring
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [hixN, if_pos rfl]
        · rw [hixS, if_neg (by decide)]
          ring
    rw [hset, encard_pair]
    intro h
    exact polePoint_zero_ne_sphereFlip (congrArg (fun d => d.1.1) h)
  constructor
  · rintro ⟨⟨y, -, hy⟩, -, c, hc, hn⟩
    rw [encard_corner_eq ⟨y, hy⟩ hc hchart, hcount] at hn
    exact_mod_cast hn.symm
  · rintro rfl
    obtain ⟨z, hz, hre, him⟩ := exists_norm_lt_one_and_quarter k.val
    have hy := polePoint_mem_sphereQuarter hz hre him
    exact ⟨⟨_, (mem_sphere_diff_iff hα hβ _).2 ⟨k, hy⟩,
        (connectedComponentIn_sphere_diff hα hβ hy).symm⟩,
      nonempty_homeomorph_sphereQuarter k, fun p => sphereChart (ix p).val, hchart, hcount⟩

/-- The two great circles form a nice diagram, for any set of basepoints: every region is a
bigon. -/
theorem isNiceDiagram_sphere
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    (b : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) : IsNiceDiagram univ α β b := by
  intro y hy _
  obtain ⟨j, hj⟩ := (mem_sphere_diff_iff hα hβ y).1 hy
  rw [connectedComponentIn_sphere_diff hα hβ hj]
  exact Or.inl ((isPolygonRegion_sphereQuarter_iff hα hβ j).2 rfl)

/-- The two great circles form an admissible diagram when two opposite regions hold a
basepoint: a periodic domain vanishes on these two regions, so its multiplicities on the other
two add up to zero. -/
theorem isAdmissibleDiagram_sphere
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    {b : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} {j : ZMod 4}
    {w w' : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hw : w ∈ sphereQuarter j) (hw' : w' ∈ sphereQuarter (j + 2)) (hb : w ∈ b) (hb' : w' ∈ b) :
    IsAdmissibleDiagram univ α β b := by
  intro φ hφ h0 y hy
  have hconst : ∀ {k : ZMod 4} {x x' : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}},
      x ∈ sphereQuarter k → x' ∈ sphereQuarter k → φ x' = φ x := by
    intro k x x' hx hx'
    refine hφ.1 x ((mem_sphere_diff_iff hα hβ x).2 ⟨k, hx⟩) x' ?_
    rw [connectedComponentIn_sphere_diff hα hβ hx]
    exact hx'
  -- one point in each quarter of the chart around the pole `(0, 1)`
  choose z hz hre him using fun k : ZMod 4 => exists_norm_lt_one_and_quarter k.val
  have hqk : ∀ k : ZMod 4, polePoint (z k) ∈ sphereQuarter k :=
    fun k => polePoint_mem_sphereQuarter (hz k) (hre k) (him k)
  have hsum := hφ.2.2 (polePoint 0) ((mem_circleSet_inter_circleSet_sphere hα hβ _).2 (Or.inl rfl))
    (sphereChart 0) (isCrossingChart_sphereChart hα hβ 0) (fun k => polePoint (z k))
    fun k => ⟨z k, ⟨hz k, hre k, him k⟩, rfl⟩
  rw [sum_neg_one_pow_mul_quarter fun k => φ (polePoint (z k))] at hsum
  have e1 : φ (polePoint (z j)) = 0 := by
    rw [hconst hw (hqk j)]
    exact hφ.2.1 w hb
  have e2 : φ (polePoint (z (j + 2))) = 0 := by
    rw [hconst hw' (hqk (j + 2))]
    exact hφ.2.1 w' hb'
  have hnn : ∀ k, 0 ≤ φ (polePoint (z k)) :=
    fun k => h0 _ ((mem_sphere_diff_iff hα hβ _).2 ⟨k, hqk k⟩)
  obtain ⟨k, hk⟩ := (mem_sphere_diff_iff hα hβ y).1 hy
  rw [hconst (hqk k) hk]
  have h0' := hnn 0
  have h1' := hnn 1
  have h2' := hnn 2
  have h3' := hnn 3
  have a0 : (0 : ZMod 4) + 2 = 2 := rfl
  have a1 : (1 : ZMod 4) + 2 = 3 := rfl
  have a2 : (2 : ZMod 4) + 2 = 0 := rfl
  have a3 : (3 : ZMod 4) + 2 = 1 := rfl
  rcases quarter_cases j with rfl | rfl | rfl | rfl
  · rw [a0] at e2
    rcases quarter_cases k with rfl | rfl | rfl | rfl <;> omega
  · rw [a1] at e2
    rcases quarter_cases k with rfl | rfl | rfl | rfl <;> omega
  · rw [a2] at e2
    rcases quarter_cases k with rfl | rfl | rfl | rfl <;> omega
  · rw [a3] at e2
    rcases quarter_cases k with rfl | rfl | rfl | rfl <;> omega

/-- The two great circles do not form an admissible diagram when all basepoints lie on one side
of the upper circle: the other side, taken once, is a periodic domain. -/
theorem not_isAdmissibleDiagram_sphere_of_re_neg
    (hα : ∀ i u, (α i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (hβ : ∀ j u, (β j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    {b : Set {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}} (hb : ∀ y ∈ b, (y : ℂ × ℝ).1.re < 0) :
    ¬ IsAdmissibleDiagram univ α β b := by
  intro h
  obtain ⟨z, hz, hre, him⟩ := exists_norm_lt_one_and_quarter (0 : ZMod 4).val
  have hy : polePoint z ∈ sphereQuarter 0 := polePoint_mem_sphereQuarter hz hre him
  have hpos : 0 < (polePoint z : ℂ × ℝ).1.re := by
    rw [polePoint_coe hz.le]
    simpa using hre
  refine h.not_disjoint_upper_component ((mem_sphere_diff_iff hα hβ _).2 ⟨0, hy⟩)
    (disjoint_left.2 fun x hx hxb => ?_)
  have hpre := isPreconnected_connectedComponentIn (F := univ \ circleSet β) (x := polePoint z)
  have hne : ∀ x' ∈ connectedComponentIn (univ \ circleSet β) (polePoint z),
      (x' : ℂ × ℝ).1.re ≠ 0 := fun x' hx' h0 =>
    (connectedComponentIn_subset _ _ hx').2 ((mem_circleSet_sphere_upper hβ x').2 h0)
  have hc : Continuous fun x : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (x : ℂ × ℝ).1.re :=
    Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
  have hyc : polePoint z ∈ connectedComponentIn (univ \ circleSet β) (polePoint z) :=
    mem_connectedComponentIn
      ⟨mem_univ _, fun h' => hpos.ne' ((mem_circleSet_sphere_upper hβ _).1 h')⟩
  exact absurd (hb x hxb)
    (not_lt.2 (pos_of_isPreconnected_of_ne_zero hpre hc.continuousOn hne hyc hx hpos).le)

end Manifold3
