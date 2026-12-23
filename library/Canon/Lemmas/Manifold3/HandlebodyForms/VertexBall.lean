/-
The part of a triangulated neighbourhood near a vertex is a ball.
-/
import Canon.Lemmas.RegularNeighbourhood.Join

/-!
# The neighbourhood near a vertex

Let `X` be the polyhedron of a full subcomplex of the finite complex `K`, whose polyhedron is a
neighbourhood of `X`, and let `v` be a vertex in `X`.  The points with weight at least one half over
`X` of which at least two thirds comes from `v` form a ball: they are star-shaped about `v`.

## Main results

* `Manifold3.coord_eq_mul`: the coordinates at the other vertices, seen from a simplex.
* `Manifold3.exists_vertexBall`: the ball.
-/

noncomputable section

open Filter Function Geometry Geometry.SimplicialComplex Metric Set Topology
open ComparisonTheorems.RegularNeighbourhood

namespace Manifold3

/-- A continuous vector field divided by its norm and multiplied by a function which is zero where
the field is. -/
theorem continuous_radial {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : Y → ℝ} {D : Y → F} (hG : Continuous G) (hD : Continuous D)
    (h : ∀ y, D y = 0 → G y = 0) : Continuous fun y => (G y * ‖D y‖⁻¹) • D y := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : D y = 0
  · have h0 : Tendsto (fun y => |G y|) (𝓝 y) (𝓝 0) := by
      simpa [h y hy] using (hG.abs.tendsto y)
    rw [ContinuousAt, hy, smul_zero]
    refine squeeze_zero_norm (fun z => ?_) h0
    rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))
  · exact (hG.continuousAt.mul (hD.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hy))).smul
      hD.continuousAt

/-- The length of the scaled field. -/
theorem norm_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} {d : F}
    (hr : 0 ≤ r) (h : d = 0 → r = 0) : ‖(r * ‖d‖⁻¹) • d‖ = r := by
  by_cases hd : d = 0
  · simp [hd, h hd]
  · rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hd), mul_one, Real.norm_of_nonneg hr]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {X : Set E} {m x y v : E}

/-- **Coordinates seen from a simplex.**  Let the points `x` and `y` lie in simplices which contain
that of `m`, and let `x - m` be `s` times `y - m` up to a vector along the simplex of `m`.  Then the
coordinates of `x` at the other vertices are `s` times those of `y`. -/
theorem coord_eq_mul (hm : m ∈ K.space) (hx : x ∈ K.space) (hy : y ∈ K.space)
    (hmx : (coord K m).support ⊆ (coord K x).support)
    (hmy : (coord K m).support ⊆ (coord K y).support) {s : ℝ} (hs : 0 ≤ s) {a : E →₀ ℝ}
    (ha : a.support ⊆ (coord K m).support) (ha0 : coordSum E a = 0)
    (h : x - m = s • (y - m) + weightedSum E a) {u : E} (hu : coord K m u = 0) :
    coord K x u = s * coord K y u := by
  classical
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ (coord K m).support,
      0 < (1 - ε * s) * coord K m u + ε * a u := by
    rw [eventually_all_finset]
    intro u hu
    have hc : Continuous fun ε : ℝ => (1 - ε * s) * coord K m u + ε * a u := by fun_prop
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt ?_
    simpa using (coord_nonneg K m u).lt_of_ne' (Finsupp.mem_support_iff.1 hu)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * s < 1 := by
    have hc : Continuous fun ε : ℝ => ε * s := by fun_prop
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp)
  obtain ⟨ε, ⟨hpos, hεs⟩, hε0, hε1⟩ := ((hne.and hsmall).and (Ioo_mem_nhdsGT one_pos)).exists
  -- the point `m + ε (x - m)` in terms of `x`
  have h1 : coord K ((1 - ε) • m + ε • x) = (1 - ε) • coord K m + ε • coord K x :=
    coord_combo (coord_spec hx).1 (convexHull_mono (Finset.coe_subset.2 hmx)
      (mem_convexHull_support_coord hm)) (mem_convexHull_support_coord hx) (by linarith) hε0.le
        (by ring)
  -- and in terms of `y`
  set t := (1 - ε * s) • coord K m + (ε * s) • coord K y + ε • a with ht
  have htv : ∀ w, t w = (1 - ε * s) * coord K m w + ε * a w + ε * s * coord K y w := fun w => by
    simp only [ht, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hεs0 : 0 ≤ ε * s := mul_nonneg hε0.le hs
  have h2 : coord K (weightedSum E t) = t := by
    refine (coord_weightedSum_of_subset hy (fun w hw => ?_) (fun w => ?_) ?_).2
    · by_contra hwy
      have hwm : coord K m w = 0 := Finsupp.notMem_support_iff.1 fun h => hwy (hmy h)
      have hwa : a w = 0 := Finsupp.notMem_support_iff.1 fun h => hwy (hmy (ha h))
      rw [Finsupp.mem_support_iff, htv, hwm, hwa, Finsupp.notMem_support_iff.1 hwy] at hw
      simp at hw
    · rw [htv]
      refine add_nonneg ?_ (mul_nonneg hεs0 (coord_nonneg K y w))
      by_cases hw : w ∈ (coord K m).support
      · exact (hpos w hw).le
      · simp [Finsupp.notMem_support_iff.1 hw, Finsupp.notMem_support_iff.1 fun h => hw (ha h)]
    · rw [ht, map_add, map_add, map_smul, map_smul, map_smul, (coord_spec hm).2.1,
        (coord_spec hy).2.1, ha0]
      simp
  have h3 : weightedSum E t = (1 - ε) • m + ε • x := by
    rw [ht, map_add, map_add, map_smul, map_smul, map_smul, (coord_spec hm).2.2,
      (coord_spec hy).2.2, show x = m + (s • (y - m) + weightedSum E a) by rw [← h]; abel]
    module
  have h4 := DFunLike.congr_fun (h1.symm.trans ((congrArg (coord K) h3.symm).trans h2)) u
  have hau : a u = 0 := Finsupp.notMem_support_iff.1 fun h =>
    Finsupp.mem_support_iff.1 (ha h) hu
  rw [htv, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, hu, hau, smul_zero, mul_zero,
    mul_zero, zero_add, zero_add, zero_add, smul_eq_mul, mul_assoc] at h4
  exact mul_left_cancel₀ hε0.ne' h4

/-- The coordinates of the points on a ray from a vertex. -/
theorem coord_of_sub_vertex (hv : v ∈ K.vertices) (hx : coord K x v ≠ 0) (hy : coord K y v ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (h : x - v = s • (y - v)) :
    coord K x = s • coord K y + Finsupp.single v (1 - s) := by
  classical
  have hK : ∀ {z}, coord K z v ≠ 0 → z ∈ K.space := fun {z} hz => by
    by_contra hn
    simp [coord_of_notMem hn] at hz
  have hvc := coord_vertex hv
  have hsupp : ∀ {z}, coord K z v ≠ 0 → (coord K v).support ⊆ (coord K z).support := fun hz => by
    rw [hvc, Finsupp.support_single v one_ne_zero, Finset.singleton_subset_iff,
      Finsupp.mem_support_iff]
    exact hz
  have h1 : coord K x - s • coord K y = Finsupp.single v ((coord K x - s • coord K y) v) := by
    ext u
    by_cases hu : v = u
    · rw [hu, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' hu, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        sub_eq_zero]
      exact coord_eq_mul (K.subset_space hv (Finset.mem_singleton_self v)) (hK hx) (hK hy)
        (hsupp hx) (hsupp hy) hs (a := 0) (by simp) (by simp) (by simpa using h)
        (by rw [hvc, Finsupp.single_eq_of_ne' hu])
  have h2 := congrArg (coordSum E) h1
  rw [map_sub, map_smul, (coord_spec (hK hx)).2.1, (coord_spec (hK hy)).2.1, coordSum_single,
    smul_eq_mul, mul_one] at h2
  rw [h2, ← h1, add_sub_cancel]

variable [FiniteDimensional ℝ E]

/-- The coordinate at a vertex in `X` is continuous on the whole space. -/
theorem continuous_coord (h : IsFullNeighbourhood K X) (hv : v ∈ X) :
    Continuous fun x => coord K x v := by
  classical
  refine (continuous_linearCombination_coord h.finite h.mem_nhdsSet (f := Pi.single v (1 : ℝ))
    fun w hw => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hv hw).symm _).congr fun x => ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · intro hv
    simp [Finsupp.notMem_support_iff.1 hv]

/-- Near a point of the interior the coordinates at the vertices of its simplex are positive. -/
theorem eventually_support_subset (hK : K.faces.Finite) (hm : m ∈ interior K.space) (d : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), m + ε • d ∈ K.space ∧
      (coord K m).support ⊆ (coord K (m + ε • d)).support := by
  have hc : Tendsto (fun ε : ℝ => m + ε • d) (𝓝[>] 0) (𝓝 m) := by
    have : Continuous fun ε : ℝ => m + ε • d := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hc.eventually (mem_interior_iff_mem_nhds.1 hm)).and ?_
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ (coord K m).support, 0 < coord K (m + ε • d) v := by
    rw [eventually_all_finset]
    intro v hv
    exact (((continuousOn_coord_apply hK v).continuousAt
      (mem_interior_iff_mem_nhds.1 hm)).tendsto.comp hc).eventually_const_lt
        ((coord_nonneg K m v).lt_of_ne' (Finsupp.mem_support_iff.1 hv))
  exact this.mono fun ε h v hv => Finsupp.mem_support_iff.2 (h v hv).ne'

omit [FiniteDimensional ℝ E] in
/-- Only a vertex has the coordinate one. -/
theorem eq_of_coord_eq_one (hx : coord K x v = 1) : x = v := by
  have hxK : x ∈ K.space := by
    by_contra hn
    simp [coord_of_notMem hn] at hx
  obtain ⟨-, h1, h2⟩ := coord_spec hxK
  have hv : v ∈ (coord K x).support := Finsupp.mem_support_iff.2 (by rw [hx]; exact one_ne_zero)
  have hz := fun u (hu : u ∉ (coord K x).support) => Finsupp.notMem_support_iff.1 hu
  classical
  rw [coordSum_eq_sum hz, ← Finset.add_sum_erase _ _ hv, hx, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun u _ => coord_nonneg K x u] at h1
  rw [← h2, weightedSum_eq_sum hz, ← Finset.add_sum_erase _ _ hv, hx, one_smul, add_eq_left]
  exact Finset.sum_eq_zero fun u hu => by rw [h1 u hu, zero_smul]

omit [FiniteDimensional ℝ E] in
/-- The coordinate at a vertex in `X` is at most the weight. -/
theorem coord_le_weight (hv : v ∈ X) (x : E) : coord K x v ≤ weight K X x := by
  by_cases hx : v ∈ (coord K x).support
  · rw [weight_eq_sum]
    have := Finset.single_le_sum (f := fun u => X.indicator (coord K x) u)
      (fun u _ => indicator_nonneg (fun u _ => coord_nonneg K x u) u) hx
    rwa [indicator_of_mem hv] at this
  · rw [Finsupp.notMem_support_iff.1 hx]
    exact weight_nonneg K X x

/-- **The ball at a vertex.**  The points with weight at least one half of which at least two thirds
comes from the vertex `v` form a ball.  Where it is just two thirds they lie in its sphere. -/
theorem exists_vertexBall (h : IsFullNeighbourhood K X) (hv : v ∈ K.vertices) (hvX : v ∈ X) :
    ∃ b : closedBall (0 : E) 1 → E, IsEmbedding b ∧
      (∀ x, x ∈ range b ↔ 1 / 2 ≤ weight K X x ∧ 2 * weight K X x ≤ 3 * coord K x v) ∧
      ∀ y, 3 * coord K (b y) v = 2 * weight K X (b y) → ‖(y : E)‖ = 1 := by
  classical
  have hW := h.continuous_weight
  have hl := continuous_coord h hvX
  have hvc := coord_vertex hv
  have hwv : weight K X v = 1 := h.weight_eq_one_iff.2 hvX
  have hwlin : ∀ {x y s}, coord K x = s • coord K y + Finsupp.single v (1 - s) →
      weight K X x = s * weight K X y + (1 - s) ∧ coord K x v = s * coord K y v + (1 - s) :=
    fun {x y s} hx => by
      refine ⟨?_, by rw [hx]; simp⟩
      rw [weight, hx, map_add, map_smul, Finsupp.linearCombination_single, indicator_of_mem hvX]
      simp [weight]
  let B := {x : E | 1 / 2 ≤ weight K X x ∧ 2 * weight K X x ≤ 3 * coord K x v}
  have hB : IsCompact B := by
    refine (h.finite.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset
      ((isClosed_le continuous_const hW).inter
        (isClosed_le (continuous_const.mul hW) (continuous_const.mul hl))) fun x hx => ?_
    by_contra hxK
    have := hx.1
    rw [weight_of_notMem hxK] at this
    norm_num at this
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have hpos : ∀ x : B, 0 < weight K X x := fun x => one_half_pos.trans_le x.2.1
  have hlpos : ∀ x : B, coord K x v ≠ 0 := fun x h0 => by
    have := x.2.2
    rw [h0] at this
    linarith [hpos x]
  -- the distance from the vertex, which is one on the sphere
  let G : B → ℝ := fun x => max (2 * (1 - weight K X x)) (3 * (1 - coord K x v / weight K X x))
  have hGc : Continuous G := by
    refine (continuous_const.mul (continuous_const.sub (hW.comp continuous_subtype_val))).max
      (continuous_const.mul (continuous_const.sub ((hl.comp continuous_subtype_val).div
        (hW.comp continuous_subtype_val) fun x => (hpos x).ne')))
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    (mul_nonneg zero_le_two (sub_nonneg.2 (weight_le_one K X x))).trans (le_max_left _ _)
  have hG1 : ∀ x, G x ≤ 1 := fun x => by
    have h1 := x.2.1
    have h2 : 2 / 3 ≤ coord K x v / weight K X x := by
      rw [le_div_iff₀ (hpos x)]
      linarith [x.2.2]
    exact max_le (by linarith) (by linarith)
  have hGv : ∀ x : B, (x : E) - v = 0 → G x = 0 := fun x hx => by
    rw [sub_eq_zero] at hx
    simp only [G, hx, hwv, hvc, Finsupp.single_eq_same]
    norm_num
  let Ψ : B → closedBall (0 : E) 1 := fun x => ⟨(G x * ‖(x : E) - v‖⁻¹) • ((x : E) - v), by
    rw [mem_closedBall_zero_iff, norm_radial (hG0 x) (hGv x)]
    exact hG1 x⟩
  have hΨc : Continuous Ψ := (continuous_radial hGc (by fun_prop) hGv).subtype_mk _
  have hΨn : ∀ x, ‖(Ψ x : E)‖ = G x := fun x => norm_radial (hG0 x) (hGv x)
  have hle : ∀ (x y : B) (s : ℝ), 0 ≤ s → s ≤ 1 → (x : E) - v = s • ((y : E) - v) →
      G x ≤ s * G y := fun x y s hs hs1 hxy => by
    obtain ⟨e1, e2⟩ := hwlin (coord_of_sub_vertex hv (hlpos x) (hlpos y) hs hxy)
    refine max_le (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_left _ _) hs))
      (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hs))
    · rw [e1]
      ring
    · have h1 := coord_le_weight (K := K) hvX (y : E)
      have h2 : weight K X y ≤ weight K X x := by
        rw [e1]
        nlinarith [weight_le_one K X (y : E)]
      have h3 : 1 - coord K x v / weight K X x =
          s * (weight K X y - coord K y v) / weight K X x := by
        rw [eq_div_iff (hpos x).ne', sub_mul, div_mul_cancel₀ _ (hpos x).ne', e1, e2]
        ring
      have h4 : 1 - coord K y v / weight K X y = (weight K X y - coord K y v) / weight K X y := by
        rw [eq_div_iff (hpos y).ne', sub_mul, div_mul_cancel₀ _ (hpos y).ne', one_mul]
      have h5 := div_le_div_of_nonneg_left (mul_nonneg hs (sub_nonneg.2 h1)) (hpos y) h2
      rw [h3, h4, mul_left_comm s, ← mul_div_assoc s]
      linarith
  have hinj : Injective Ψ := by
    have hGx : ∀ x : B, (x : E) - v ≠ 0 → 0 < G x := fun x hx => by
      refine (hG0 x).lt_of_ne' fun h0 => hx ?_
      have h1 := (le_max_left _ _).trans_eq h0
      have h2 := (le_max_right _ _).trans_eq h0
      have h3 : weight K X (x : E) = 1 := le_antisymm (weight_le_one K X _) (by linarith)
      rw [h3, div_one] at h2
      exact sub_eq_zero.2 (eq_of_coord_eq_one (le_antisymm
        ((coord_le_weight hvX _).trans_eq h3) (by linarith)))
    have key : ∀ x y : B, Ψ x = Ψ y → ‖(x : E) - v‖ ≤ ‖(y : E) - v‖ → x = y := fun x y hxy hn => by
      have hG : G x = G y := by rw [← hΨn, ← hΨn, hxy]
      by_cases hy : (y : E) - v = 0
      · rw [hy, norm_zero, norm_le_zero_iff] at hn
        exact Subtype.ext ((sub_eq_zero.1 hn).trans (sub_eq_zero.1 hy).symm)
      have hg := hGx y hy
      have hx : (x : E) - v ≠ 0 := fun hx => hg.ne (by rw [← hG, hGv x hx])
      have hy' := norm_pos_iff.2 hy
      have hx' := norm_pos_iff.2 hx
      have h1 : (x : E) - v = (‖(x : E) - v‖ / ‖(y : E) - v‖) • ((y : E) - v) := by
        have h2 := congrArg (fun z : closedBall (0 : E) 1 => (‖(x : E) - v‖ / G y) • (z : E)) hxy
        simp only [Ψ, smul_smul, hG] at h2
        convert h2 using 2
        · field_simp
          simp
        · field_simp
      have h2 := hle x y _ (by positivity) ((div_le_one hy').2 hn) h1
      rw [hG] at h2
      have h3 : ‖(x : E) - v‖ / ‖(y : E) - v‖ = 1 := le_antisymm ((div_le_one hy').2 hn)
        (le_of_mul_le_mul_right (by linarith) hg)
      rw [h3, one_smul, sub_left_inj] at h1
      exact Subtype.ext h1
    intro x y hxy
    rcases le_total ‖(x : E) - v‖ ‖(y : E) - v‖ with hn | hn
    exacts [key x y hxy hn, (key y x hxy.symm hn).symm]
  have hsurj : Surjective Ψ := by
    intro y
    by_cases hy : (y : E) = 0
    · refine ⟨⟨v, by simp [B, hwv, hvc]; norm_num⟩, Subtype.ext ?_⟩
      simp [Ψ, hy]
    have hvK : v ∈ interior K.space := subset_interior_iff_mem_nhdsSet.2 h.mem_nhdsSet hvX
    obtain ⟨ε, ⟨hpK, hp⟩, hε⟩ := ((eventually_support_subset h.finite hvK (y : E)).and
      self_mem_nhdsWithin).exists
    have hε : 0 < ε := hε
    set p := v + ε • (y : E) with hpdef
    have hpv : v ∈ (coord K p).support := hp (by simp [hvc])
    have hρ := norm_pos_iff.2 hy
    have hρ1 := mem_closedBall_zero_iff.1 y.2
    set ρ := ‖(y : E)‖
    have hW1 := weight_le_one K X p
    have hlW := coord_le_weight (K := K) hvX p
    set a := 2 * (1 - weight K X p) with ha
    set b := 3 * (weight K X p - coord K p v) + ρ * (1 - weight K X p) with hb
    have ha0 : 0 ≤ a := by linarith
    have hb0 : 0 ≤ b := by nlinarith
    have hD : 0 < max a b := by
      refine lt_of_le_of_ne (ha0.trans (le_max_left _ _)) fun h0 => ?_
      have h1 : a ≤ 0 := (le_max_left a b).trans_eq h0.symm
      have h2 : b ≤ 0 := (le_max_right a b).trans_eq h0.symm
      have h3 : coord K p v = 1 := by nlinarith
      have h4 := eq_of_coord_eq_one h3
      rw [hpdef, add_eq_left, smul_eq_zero] at h4
      exact h4.elim hε.ne' hy
    set r := ρ / max a b with hr
    have hr0 : 0 < r := div_pos hρ hD
    have hra : r * a ≤ ρ := by
      rw [hr, div_mul_eq_mul_div, div_le_iff₀ hD]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hρ.le
    have hrb : r * b ≤ ρ := by
      rw [hr, div_mul_eq_mul_div, div_le_iff₀ hD]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
    have hrab : r * a = ρ ∨ r * b = ρ := by
      rw [hr]
      rcases max_choice a b with hm | hm <;> rw [hm] at hD ⊢
      exacts [.inl (div_mul_cancel₀ _ hD.ne'), .inr (div_mul_cancel₀ _ hD.ne')]
    obtain ⟨A, hA⟩ : ∃ A, A = r * (1 - weight K X p) := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = r * (weight K X p - coord K p v) := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := hA ▸ mul_nonneg hr0.le (sub_nonneg.2 hW1)
    have hC0 : 0 ≤ C := hC ▸ mul_nonneg hr0.le (sub_nonneg.2 hlW)
    rw [show r * a = 2 * A by rw [hA, ha]; ring] at hra hrab
    rw [show r * b = 3 * C + ρ * A by rw [hA, hC, hb]; ring] at hrb hrab
    have hA1 : 0 < 1 - A := by linarith
    have hC1 : 3 * C ≤ 1 - A := by nlinarith
    -- the point of the ray
    have ht := coord_weightedSum_of_subset (t := r • coord K p + Finsupp.single v (1 - r)) hpK
      (fun u hu => ?_) (fun u => ?_) (by
        rw [map_add, map_smul, (coord_spec hpK).2.1, coordSum_single, smul_eq_mul]
        ring)
    · have hx : weightedSum E (r • coord K p + Finsupp.single v (1 - r)) - v =
          (r * ε) • (y : E) := by
        rw [map_add, map_smul, (coord_spec hpK).2.2, weightedSum_single, hpdef]
        module
      set x := weightedSum E (r • coord K p + Finsupp.single v (1 - r))
      obtain ⟨e1, e2⟩ := hwlin ht.2
      replace e1 : weight K X x = 1 - A := by rw [e1, hA]; ring
      replace e2 : coord K x v = 1 - A - C := by rw [e2, hA, hC]; ring
      refine ⟨⟨x, by rw [e1]; linarith, by rw [e1, e2]; linarith⟩, Subtype.ext ?_⟩
      have hG : max (2 * (1 - weight K X x)) (3 * (1 - coord K x v / weight K X x)) = ρ := by
        have h1 : 3 * (1 - coord K x v / weight K X x) = 3 * C / (1 - A) := by
          rw [e1, e2]
          field_simp
          ring
        rw [h1, e1, sub_sub_cancel]
        refine le_antisymm (max_le hra ((div_le_iff₀ hA1).2 (by linarith))) ?_
        rcases hrab with h2 | h2
        · exact h2.symm.trans_le (le_max_left _ _)
        · exact ((le_div_iff₀ hA1).2 (by linarith)).trans (le_max_right _ _)
      show (max _ _ * ‖x - v‖⁻¹) • (x - v) = _
      rw [hG, hx, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
      convert one_smul ℝ (y : E) using 2
      show ρ * (r * ε * ρ)⁻¹ * (r * ε) = 1
      field_simp
    · by_contra hn
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.notMem_support_iff.1 hn,
        Finsupp.single_eq_of_ne' fun hvu : v = u => hn (hvu ▸ hpv)] at hu
      simp at hu
    · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hu : v = u
      · subst hu
        rw [Finsupp.single_eq_same]
        nlinarith
      · rw [Finsupp.single_eq_of_ne' hu, add_zero]
        exact mul_nonneg hr0.le (coord_nonneg K p u)
  let Φ : B ≃ₜ closedBall (0 : E) 1 :=
    hΨc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)
  refine ⟨fun y => Φ.symm y, IsEmbedding.subtypeVal.comp Φ.symm.isEmbedding, fun x => ?_,
    fun y hy => ?_⟩
  · refine ⟨?_, fun hx => ⟨Φ ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨y, rfl⟩
    exact (Φ.symm y).2
  · have h1 : ‖(Φ (Φ.symm y) : E)‖ = G (Φ.symm y) := hΨn _
    have h2 : coord K (Φ.symm y : E) v / weight K X (Φ.symm y : E) = 2 / 3 := by
      rw [div_eq_div_iff (hpos _).ne' (by norm_num)]
      linarith
    rw [← Φ.apply_symm_apply y, h1]
    refine le_antisymm (hG1 _) (le_trans ?_ (le_max_right _ _))
    rw [h2]
    norm_num

end Manifold3
