/-
A curve that runs once around an annulus is ambient isotopic to the core of the annulus.
-/
import Canon.Lemmas.MarkedSurface.Bracelet.Diagram
import Canon.Lemmas.MarkedSurface.Parallel.SlideCircle
import Canon.Lemmas.MarkedSurface.Isotopy

/-!
# The curves that run once around an annulus

Let `c` be a map of `Circle × ℝ` to a Hausdorff space `S` that embeds the closed annulus
`Circle × [-1, 1]` and maps the open annulus onto an open set without marked points.  The graph
`{c (u, g u)}` of a continuous function `g` on the circle with values in `(-1, 1)` is ambient
isotopic to the core `c (Circle × {0})`, by an isotopy that pushes the fibres of the annulus.

The push is the slide of the core of a collar to the level `1/2`, applied to the collar
`(u, y) ↦ c (u, ψ y)` in which the fibre over `u` is reparametrised by the piecewise linear map
`ψ` of `[-1, 1]` with `ψ 0 = a u` and `ψ (1/2) = b u`.

* `MarkedSurface.fibreMap a b`: the piecewise linear map.
* `MarkedSurface.ambientIsotopic_graphs_annulus`: the graphs of `a < b` are ambient isotopic.
* `MarkedSurface.ambientIsotopic_core_graph_annulus`: the core and the graph of `g`.
* `MarkedSurface.exists_circle_lift`: a continuous function of period `1` on the line is a
  continuous function on the circle.
* `MarkedSurface.ambientIsotopic_core_range_annulus`: the core and the curve
  `t ↦ c (exp (2 π i t), h t)`, for `h` of period `1`.
-/

open Set Topology
open scoped Real

namespace MarkedSurface

/-! ### A piecewise linear map of the interval -/

/-- The piecewise linear map of the line that fixes `-1` and `1`, maps `0` to `a` and `1/2` to
`b`, and is linear on `(-∞, 0]`, on `[0, 1/2]` and on `[1/2, ∞)`. -/
noncomputable def fibreMap (a b y : ℝ) : ℝ :=
  -1 + (a + 1) * (min y 0 + 1) + 2 * (b - a) * max 0 (min y (1 / 2)) +
    2 * (1 - b) * (max y (1 / 2) - 1 / 2)

/-- The map `fibreMap a b` sends `0` to `a`. -/
theorem fibreMap_zero (a b : ℝ) : fibreMap a b 0 = a := by
  norm_num [fibreMap]

/-- The map `fibreMap a b` sends `1/2` to `b`. -/
theorem fibreMap_half (a b : ℝ) : fibreMap a b (1 / 2) = b := by
  norm_num [fibreMap]
  ring

/-- The map `fibreMap a b` fixes `-1`. -/
theorem fibreMap_neg_one (a b : ℝ) : fibreMap a b (-1) = -1 := by
  norm_num [fibreMap]

/-- The map `fibreMap a b` fixes `1`. -/
theorem fibreMap_one (a b : ℝ) : fibreMap a b 1 = 1 := by
  norm_num [fibreMap]
  ring

/-- For `-1 < a < b < 1` the map `fibreMap a b` is strictly increasing. -/
theorem strictMono_fibreMap {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    StrictMono (fibreMap a b) := by
  intro y y' hy
  have h1 : min y 0 ≤ min y' 0 := min_le_min_right 0 hy.le
  have h2 : max 0 (min y (1 / 2)) ≤ max 0 (min y' (1 / 2)) :=
    max_le_max_left 0 (min_le_min_right _ hy.le)
  have h3 : max y (1 / 2) ≤ max y' (1 / 2) := max_le_max_right _ hy.le
  have hsum : ∀ z : ℝ, min z 0 + max 0 (min z (1 / 2)) + max z (1 / 2) = z + 1 / 2 := by
    intro z
    rcases le_total z 0 with hz | hz
    · rw [min_eq_left hz, min_eq_left (by linarith), max_eq_left hz, max_eq_right (by linarith)]
      ring
    · rcases le_total z (1 / 2) with hz' | hz'
      · rw [min_eq_right hz, min_eq_left hz', max_eq_right hz, max_eq_right hz']
        ring
      · rw [min_eq_right hz, min_eq_right hz', max_eq_right (by norm_num), max_eq_left hz']
        ring
  have h4 := hsum y
  have h5 := hsum y'
  unfold fibreMap
  by_contra hcon
  have h6 : (a + 1) * (min y' 0 - min y 0) + 2 * (b - a) *
      (max 0 (min y' (1 / 2)) - max 0 (min y (1 / 2))) +
      2 * (1 - b) * (max y' (1 / 2) - max y (1 / 2)) ≤ 0 := by linarith
  have e1 : 0 ≤ (a + 1) * (min y' 0 - min y 0) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ 2 * (b - a) * (max 0 (min y' (1 / 2)) - max 0 (min y (1 / 2))) :=
    mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ 2 * (1 - b) * (max y' (1 / 2) - max y (1 / 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have z1 : min y' 0 - min y 0 = 0 := by
    have : (a + 1) * (min y' 0 - min y 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have z2 : max 0 (min y' (1 / 2)) - max 0 (min y (1 / 2)) = 0 := by
    have : 2 * (b - a) * (max 0 (min y' (1 / 2)) - max 0 (min y (1 / 2))) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have z3 : max y' (1 / 2) - max y (1 / 2) = 0 := by
    have : 2 * (1 - b) * (max y' (1 / 2) - max y (1 / 2)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  linarith

/-- The map `(a, b, y) ↦ fibreMap a b y` is continuous. -/
theorem continuous_fibreMap {Y : Type*} [TopologicalSpace Y] {a b y : Y → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hy : Continuous y) : Continuous fun x => fibreMap (a x) (b x) (y x) := by
  unfold fibreMap
  fun_prop

/-- For `-1 < a < b < 1` the map `fibreMap a b` maps `[-1, 1]` to itself. -/
theorem fibreMap_mem_Icc {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : fibreMap a b y ∈ Icc (-1 : ℝ) 1 := by
  have hm := (strictMono_fibreMap ha hab hb).monotone
  exact ⟨by rw [← fibreMap_neg_one a b]; exact hm hy.1,
    by rw [← fibreMap_one a b]; exact hm hy.2⟩

/-- For `-1 < a < b < 1` the map `fibreMap a b` maps `(-1, 1)` to itself. -/
theorem fibreMap_mem_Ioo {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) : fibreMap a b y ∈ Ioo (-1 : ℝ) 1 := by
  have hm := strictMono_fibreMap ha hab hb
  exact ⟨by rw [← fibreMap_neg_one a b]; exact hm hy.1,
    by rw [← fibreMap_one a b]; exact hm hy.2⟩

/-- Every point of `(-1, 1)` is the image of a point of `(-1, 1)` under the map `fibreMap a b`. -/
theorem exists_fibreMap_eq (a b : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ∃ y ∈ Ioo (-1 : ℝ) 1, fibreMap a b y = v := by
  have hcont : ContinuousOn (fibreMap a b) (Icc (-1 : ℝ) 1) :=
    (continuous_fibreMap continuous_const continuous_const continuous_id).continuousOn
  have h1 := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
  rw [fibreMap_neg_one, fibreMap_one] at h1
  obtain ⟨y, hy, rfl⟩ := h1 (Ioo_subset_Icc_self hv)
  refine ⟨y, ⟨lt_of_le_of_ne hy.1 fun h => ?_, lt_of_le_of_ne hy.2 fun h => ?_⟩, rfl⟩
  · rw [← h, fibreMap_neg_one] at hv
    exact lt_irrefl _ hv.1
  · rw [h, fibreMap_one] at hv
    exact lt_irrefl _ hv.2

/-! ### The isotopy -/

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {c : Circle × ℝ → S}

/-- In an annulus without marked points the graphs of two continuous functions `a < b` on the
circle with values in `(-1, 1)` are ambient isotopic. -/
theorem ambientIsotopic_graphs_annulus
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    {a b : Circle → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ u, -1 < a u ∧ a u < b u ∧ b u < 1) :
    AmbientIsotopic M (range fun u : Circle => c (u, a u))
      (range fun u : Circle => c (u, b u)) := by
  have hmap : ∀ q ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1,
      (q.1, fibreMap (a q.1) (b q.1) q.2) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨mem_univ _, fibreMap_mem_Icc (hab q.1).1 (hab q.1).2.1 (hab q.1).2.2 hq.2⟩
  have hcont : ContinuousOn (fun q : Circle × ℝ => c (q.1, fibreMap (a q.1) (b q.1) q.2))
      (univ ×ˢ Icc (-1 : ℝ) 1) :=
    (continuousOn_annulus hc).comp (continuous_fst.prodMk (continuous_fibreMap
      (ha.comp continuous_fst) (hb.comp continuous_fst) continuous_snd)).continuousOn hmap
  have hinj : InjOn (fun q : Circle × ℝ => c (q.1, fibreMap (a q.1) (b q.1) q.2))
      (univ ×ˢ Icc (-1 : ℝ) 1) := by
    intro q hq q' hq' h
    have h1 := injOn_annulus hc (hmap q hq) (hmap q' hq') h
    have h2 : q.1 = q'.1 := (Prod.mk.inj h1).1
    have h3 : fibreMap (a q.1) (b q.1) q.2 = fibreMap (a q'.1) (b q'.1) q'.2 :=
      (Prod.mk.inj h1).2
    rw [← h2] at h3
    exact Prod.ext h2
      ((strictMono_fibreMap (hab q.1).1 (hab q.1).2.1 (hab q.1).2.2).injective h3)
  have himg : (fun q : Circle × ℝ => c (q.1, fibreMap (a q.1) (b q.1) q.2)) ''
      univ ×ˢ Ioo (-1 : ℝ) 1 = c '' univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨mem_univ _, fibreMap_mem_Ioo (hab q.1).1 (hab q.1).2.1 (hab q.1).2.2 hq.2⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := exists_fibreMap_eq (a u) (b u) hv
      exact ⟨(u, y), ⟨mem_univ _, hy⟩, rfl⟩
  obtain ⟨Φ, hΦ, h0, hoff, hon⟩ := exists_isotopy_of_collar_circle hcont hinj (himg ▸ ho)
  refine ⟨Φ, hΦ, h0, fun t x hx => hoff t x ?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact disjoint_left.1 hM ⟨_, hmap q hq, rfl⟩ hx
  · rw [← range_comp]
    congr 1
    funext u
    have h1 := hon 1 u
    simp only [fibreMap_zero] at h1
    change Φ 1 (c (u, a u)) = c (u, b u)
    rw [h1]
    congr 2
    rw [show ((1 : unitInterval) : ℝ) / 2 = 1 / 2 from rfl, fibreMap_half]

/-- In an annulus without marked points the core is ambient isotopic to the graph of every
continuous function on the circle with values in `(-1, 1)`. -/
theorem ambientIsotopic_core_graph_annulus
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    {g : Circle → ℝ} (hg : Continuous g) (hgI : ∀ u, g u ∈ Ioo (-1 : ℝ) 1) :
    AmbientIsotopic M (c '' univ ×ˢ {0}) (range fun u : Circle => c (u, g u)) := by
  have hcore : c '' univ ×ˢ {0} = range fun u : Circle => c (u, (fun _ : Circle => (0 : ℝ)) u) := by
    ext p
    constructor
    · rintro ⟨⟨u, y⟩, ⟨-, hy⟩, rfl⟩
      obtain rfl : y = 0 := hy
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  rw [hcore]
  have h1 : AmbientIsotopic M (range fun u : Circle => c (u, (g u - 1) / 2))
      (range fun u : Circle => c (u, (fun _ : Circle => (0 : ℝ)) u)) :=
    ambientIsotopic_graphs_annulus hc ho hM (by fun_prop) continuous_const fun u =>
      ⟨by linarith [(hgI u).1], by linarith [(hgI u).2], by norm_num⟩
  have h2 : AmbientIsotopic M (range fun u : Circle => c (u, (g u - 1) / 2))
      (range fun u : Circle => c (u, g u)) :=
    ambientIsotopic_graphs_annulus hc ho hM (by fun_prop) hg fun u =>
      ⟨by linarith [(hgI u).1], by linarith [(hgI u).1], (hgI u).2⟩
  exact exists_isotopy_trans (exists_isotopy_symm h1) h2

/-! ### Functions of period one -/

/-- A continuous function of period `1` on the line is a continuous function on the circle,
read at the point `exp (2 π i t)`. -/
theorem exists_circle_lift {h : ℝ → ℝ} (hcont : Continuous h) (hper : Function.Periodic h 1) :
    ∃ g : Circle → ℝ, Continuous g ∧ ∀ t, g (Circle.exp (2 * π * t)) = h t := by
  have hsurj : Function.Surjective fun t : ℝ => Circle.exp (2 * π * t) := by
    intro u
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ / (2 * π), by
      change Circle.exp (2 * π * (θ / (2 * π))) = _
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  have hE : Continuous fun t : ℝ => Circle.exp (2 * π * t) := by fun_prop
  have hopen : IsOpenMap fun t : ℝ => Circle.exp (2 * π * t) :=
    isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').isOpenMap
  have hq : IsQuotientMap fun t : ℝ => Circle.exp (2 * π * t) := hopen.isQuotientMap hE hsurj
  have hkey : ∀ t, h (Function.surjInv hsurj (Circle.exp (2 * π * t))) = h t := by
    intro t
    have h1 : Circle.exp (2 * π * Function.surjInv hsurj (Circle.exp (2 * π * t))) =
        Circle.exp (2 * π * t) := Function.surjInv_eq hsurj (Circle.exp (2 * π * t))
    obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1 h1
    rw [hn]
    have := hper.int_mul n t
    simpa using this
  refine ⟨fun u => h (Function.surjInv hsurj u), ?_, hkey⟩
  rw [hq.continuous_iff]
  exact hcont.congr fun t => (hkey t).symm

/-- In an annulus without marked points the core is ambient isotopic to the curve
`t ↦ c (exp (2 π i t), h t)`, for every continuous function `h` of period `1` with values in
`(-1, 1)`: a curve that runs once around the annulus. -/
theorem ambientIsotopic_core_range_annulus
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    {h : ℝ → ℝ} (hcont : Continuous h) (hper : Function.Periodic h 1)
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) :
    AmbientIsotopic M (c '' univ ×ˢ {0}) (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) := by
  obtain ⟨g, hg, hgh⟩ := exists_circle_lift hcont hper
  have hgI : ∀ u, g u ∈ Ioo (-1 : ℝ) 1 := by
    intro u
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h1 := hgh (θ / (2 * π))
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
    rw [h1]
    exact hI _
  have hrange : (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) =
      range fun u : Circle => c (u, g u) := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.exp (2 * π * t), ?_⟩
      change c (_, g _) = c (_, h t)
      rw [hgh]
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      refine ⟨θ / (2 * π), ?_⟩
      have h1 := hgh (θ / (2 * π))
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
      change c (Circle.exp (2 * π * (θ / (2 * π))), h (θ / (2 * π))) = c (_, g _)
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', h1]
  rw [hrange]
  exact ambientIsotopic_core_graph_annulus hc ho hM hg hgI

end MarkedSurface
