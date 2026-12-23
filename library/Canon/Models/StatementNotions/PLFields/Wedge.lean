import Canon.Lemmas.StatementNotions.PLManifold.Interval
import Canon.Lemmas.StatementNotions.PLProducts.CubeFibres
import Canon.StatementNotions.PLFields

/-!
# A product over the interval with two kinds of ends

The solid of the points `(t, u, v)` with `0 ≤ t ≤ 1`, `0 ≤ u ≤ 1 - t` and `0 ≤ v ≤ min t (1 - t)` is
a pinched product over the interval of the `t`.  Its fibres are rectangles, except for a segment
over `0` and a point over `1`.

## Main results

* `PLBlob.Wedge.isProduct_proj`: the solid is a pinched product.
* `PLBlob.Wedge.exists_isProduct_segment_point`: the product with its fibres over the ends.
-/

open Set Filter Topology Function
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLBlob.Wedge

open PLProducts

/-- The points `(t, u, v)` with `0 ≤ u ≤ 1 - t` and `0 ≤ v ≤ min t (1 - t)`. -/
def region : Set (Fin 3 → ℝ) :=
  {x | (∀ r, 0 ≤ x r) ∧ x 0 + x 1 ≤ 1 ∧ x 2 ≤ x 0 ∧ x 0 + x 2 ≤ 1}

theorem isPolytope_region : IsPolytope region := by
  let p (r : Fin 3) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj r
  let c : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1
  convert (isPolytope_cube 3).inter (((isPolyhedron_halfSpace (c - p 0 - p 1)).inter
    (isPolyhedron_halfSpace (p 0 - p 2))).inter (isPolyhedron_halfSpace (c - p 0 - p 2))) using 1
  ext x
  simp only [region, p, c, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    refine ⟨⟨h, fun r => ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · fin_cases r
      · show x 0 ≤ 1
        linarith [h 1]
      · show x 1 ≤ 1
        linarith [h 0]
      · show x 2 ≤ 1
        linarith [h 0]
    · show 0 ≤ 1 - x 0 - x 1
      linarith
    · show 0 ≤ x 0 - x 2
      linarith
    · show 0 ≤ 1 - x 0 - x 2
      linarith
  · rintro ⟨⟨h, -⟩, ⟨h1, h2⟩, h3⟩
    change 0 ≤ 1 - x 0 - x 1 at h1
    change 0 ≤ x 0 - x 2 at h2
    change 0 ≤ 1 - x 0 - x 2 at h3
    exact ⟨h, by linarith, by linarith, by linarith⟩

/-- The solid as a manifold. -/
def solid : Manifold 3 := Polytope.toManifold (n := 3)
  { carrier := region
    isPolytope := isPolytope_region
    nonempty := (show region.Nonempty from ⟨0, by simp [region]⟩)
    finrank_eq := by
      have ho : IsOpen {x : Fin 3 → ℝ | (∀ r, 0 < x r) ∧ x 0 + x 1 < 1 ∧ x 2 < x 0 ∧
          x 0 + x 2 < 1} := by
        simp only [ofPred_and, ofPred_forall]
        exact .inter (isOpen_iInter_of_finite fun r => isOpen_lt continuous_const
          (continuous_apply r)) (.inter (isOpen_lt (by fun_prop) continuous_const)
            (.inter (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop)
              continuous_const)))
      have hs : {x : Fin 3 → ℝ | (∀ r, 0 < x r) ∧ x 0 + x 1 < 1 ∧ x 2 < x 0 ∧ x 0 + x 2 < 1} ⊆
          region := fun x hx => ⟨fun r => (hx.1 r).le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
      have h : (interior region).Nonempty := ⟨![1 / 2, 1 / 4, 1 / 4], interior_maximal hs ho
        ⟨fun r => by fin_cases r <;> norm_num, by norm_num, show (1 / 4 : ℝ) < 1 / 2 by norm_num,
          show (1 / 2 : ℝ) + 1 / 4 < 1 by norm_num⟩⟩
      rw [← direction_affineSpan,
        (isPolytope_region.convex.interior_nonempty_iff_affineSpan_eq_top.1 h),
        AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] }

/-- The projection to the interval. -/
def proj (x : solid) : interval :=
  interval.mk (x.1 (0 : Fin 3)) ⟨x.2.1 0, by linarith [x.2.1 1, x.2.2.1]⟩

/-- A map to the interval looks like a degeneracy map over a part of it where its region are
identified with those of the simplex. -/
theorem exists_isDegeneracyAt {E : Manifold 3} {π : E → interval} {s : Fin 4 → Fin 2}
    {j : stdSimplex ℝ (Fin 4) → E} (hj : IsPL j) {P : Set ℝ} (hP : IsClosed P)
    (h : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), t ∈ P →
      BijOn j {z | stdSimplex.map s z 1 = t} (π ⁻¹' {interval.mk t ht})) (y : interval)
    (hy : P ∈ 𝓝 (interval.coord y)) : ∃ b, IsDegeneracyAt π y s b := by
  let i (c : stdSimplex ℝ (Fin 2)) : interval :=
    interval.mk (c 1) (mem_Icc_of_mem_stdSimplex c.2 1)
  have hi : IsPL i := isPL_of_isPiecewiseAffine (f := fun c : Fin 2 → ℝ => fun _ : Fin 1 => c 1)
    (.pi fun _ => .apply .id 1) fun c hc => (i ⟨c, hc⟩).2
  have hc : Continuous fun c : stdSimplex ℝ (Fin 2) => c 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have hinj : Injective i := fun c d h => by
    have h1 : c 1 = d 1 := congrArg interval.coord h
    have h2 : c 0 + c 1 = d 0 + d 1 := by
      have h3 := c.2.2.trans d.2.2.symm
      rwa [Fin.sum_univ_two, Fin.sum_univ_two] at h3
    exact stdSimplex.ext (funext fun a => by fin_cases a; exacts [by simpa [h1] using h2, h1])
  have hsurj (x : interval) : ∃ c, i c = x := by
    refine ⟨⟨![1 - interval.coord x, interval.coord x], fun a => ?_, ?_⟩, interval.ext rfl⟩
    · fin_cases a
      exacts [sub_nonneg.2 (interval.coord_mem x).2, (interval.coord_mem x).1]
    · rw [Fin.sum_univ_two]
      exact sub_add_cancel 1 _
  obtain ⟨b, rfl⟩ := hsurj y
  refine ⟨b, i, j, hi, hj, rfl, {c | c 1 ∈ P}, hc.continuousAt hy, hP.preimage hc, hinj.injOn, ?_,
    fun c hcP => ?_⟩
  · refine mem_of_superset (interval.continuous_coord.continuousAt hy) fun x hx => ?_
    obtain ⟨c, rfl⟩ := hsurj x
    exact ⟨c, hx, rfl⟩
  · convert h (c 1) (mem_Icc_of_mem_stdSimplex c.2 1) hcP using 1
    exact ext fun z => ⟨fun hz => congrArg (fun d : stdSimplex ℝ (Fin 2) => d 1) hz,
      fun hz => hinj (interval.ext hz)⟩

theorem mem_region {a b c : ℝ} : ![a, b, c] ∈ region ↔
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∧ a + b ≤ 1 ∧ c ≤ a ∧ a + c ≤ 1 := by
  refine and_congr ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ r => ?_⟩ Iff.rfl
  fin_cases r
  exacts [h0, h1, h2]

/-- The solid is a pinched product: near `0` it looks like the map that adds two pairs of
coordinates, near `1` like the one that adds three coordinates. -/
theorem isProduct_proj : IsProduct proj := by
  have hz {z : Fin 4 → ℝ} (h : z ∈ stdSimplex ℝ (Fin 4)) :
      (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3) ∧ z 0 + z 1 + z 2 + z 3 = 1 :=
    ⟨⟨h.1 0, h.1 1, h.1 2, h.1 3⟩, by rw [← Fin.sum_univ_four]; exact h.2⟩
  have hext {z z' : stdSimplex ℝ (Fin 4)} (h1 : z.1 1 = z'.1 1) (h2 : z.1 2 = z'.1 2)
      (h3 : z.1 3 = z'.1 3) : z = z' := by
    have h0 : z.1 0 = z'.1 0 := by linarith [(hz z.2).2, (hz z'.2).2]
    refine Subtype.ext (funext fun r => ?_)
    fin_cases r
    exacts [h0, h1, h2, h3]
  have hmem {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ 1) :
      ![1 - a - b - c, a, b, c] ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun r => ?_, ?_⟩
    · fin_cases r
      exacts [show 0 ≤ 1 - a - b - c by linarith, ha, hb, hc]
    · rw [Fin.sum_univ_four]
      show 1 - a - b - c + a + b + c = 1
      ring
  have ha (a : Fin 4) : IsPiecewiseAffine fun z : Fin 4 → ℝ => z a := .apply .id a
  refine ⟨by norm_num, fun y => ?_⟩
  rcases le_or_gt (interval.coord y) (1 / 2) with hy | hy
  · let s : Fin 4 →o Fin 2 := ⟨![0, 0, 1, 1], by decide⟩
    let g (t v : ℝ) : ℝ := max 0 (min v (v * 2⁻¹ + 1 - t * (3 / 2)))
    let f (z : Fin 4 → ℝ) : Fin 3 → ℝ := ![z 2 + z 3, z 1, g (z 2 + z 3) (z 3)]
    have hf : MapsTo f (stdSimplex ℝ (Fin 4)) region := by
      intro z hz'
      obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := hz hz'
      refine mem_region.2 ⟨⟨by linarith, h1, le_max_left _ _⟩, by linarith,
        max_le (by linarith) ((min_le_left _ _).trans (by linarith)), ?_⟩
      rw [← le_sub_iff_add_le']
      exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    have hfa : IsPiecewiseAffine f := by
      refine .pi fun r => ?_
      fin_cases r
      exacts [(ha 2).add (ha 3), ha 1, (IsPiecewiseAffine.const 0).max ((ha 3).min
        ((((ha 3).mul_const _).add (.const 1)).sub (((ha 2).add (ha 3)).mul_const _)))]
    have hb : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), t ∈ Iic (5 / 8 : ℝ) → BijOn (hf.restrict f _ _)
        {z | stdSimplex.map s z 1 = t} (proj ⁻¹' {interval.mk t ht}) := by
      intro t ht htP
      have hs (z : stdSimplex ℝ (Fin 4)) : stdSimplex.map s z 1 = z.1 2 + z.1 3 := by
        rw [map_apply, show Finset.univ.filter (fun r => s r = 1) = {2, 3} by decide,
          Finset.sum_pair (by decide)]
        rfl
      have hg {v : ℝ} (hv : 0 ≤ v) : g t v = min v (v * 2⁻¹ + 1 - t * (3 / 2)) :=
        max_eq_right (le_min hv (by linarith [mem_Iic.1 htP]))
      refine ⟨fun z hz => interval.ext ((hs z).symm.trans hz), fun z h z' h' he => ?_,
        fun x hx => ?_⟩
      · obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := hz z.2
        obtain ⟨⟨h0', h1', h2', h3'⟩, h4'⟩ := hz z'.2
        replace h := (hs z).symm.trans h
        replace h' := (hs z').symm.trans h'
        have e1 : z.1 1 = z'.1 1 := congrArg (fun x : region => x.1 1) he
        have e2 : g (z.1 2 + z.1 3) (z.1 3) = g (z'.1 2 + z'.1 3) (z'.1 3) :=
          congrArg (fun x : region => x.1 2) he
        rw [h, h', hg h3, hg h3'] at e2
        have e3 : z.1 3 = z'.1 3 := by
          rcases lt_trichotomy (z.1 3) (z'.1 3) with h5 | h5 | h5
          · exact ((min_lt_min h5 (by linarith)).ne e2).elim
          · exact h5
          · exact ((min_lt_min h5 (by linarith)).ne' e2).elim
        exact hext e1 (by linarith) e3
      · obtain ⟨x, hxw⟩ := x
        obtain rfl : x 0 = t := congrArg interval.coord hx
        obtain ⟨h0, h1, h2, h3⟩ := hxw
        set m := max (x 2) (2 * x 2 - 2 + 3 * x 0)
        have h4 : 0 ≤ m := le_max_of_le_left (h0 2)
        have h5 : m ≤ x 0 := max_le h2 (by linarith)
        refine ⟨⟨_, hmem (h0 1) (sub_nonneg.2 h5) h4 (by linarith)⟩, (hs _).trans ?_,
          Subtype.ext (funext fun r => ?_)⟩
        · exact sub_add_cancel (x 0) m
        · fin_cases r
          · exact sub_add_cancel (x 0) m
          · rfl
          · show g (x 0 - m + m) m = x 2
            rw [sub_add_cancel, hg h4]
            rcases le_total (x 2) (2 * x 2 - 2 + 3 * x 0) with h6 | h6
            · rw [show m = _ from max_eq_right h6, min_eq_right (by linarith)]
              ring
            · rw [show m = _ from max_eq_left h6, min_eq_left (by linarith)]
    obtain ⟨b, hb⟩ := exists_isDegeneracyAt (E := solid) (isPL_of_isPiecewiseAffine hfa hf)
      isClosed_Iic hb y (Iic_mem_nhds (by linarith))
    exact ⟨s, b, by decide, hb⟩
  · let s : Fin 4 →o Fin 2 := ⟨![0, 0, 0, 1], by decide⟩
    let f (z : Fin 4 → ℝ) : Fin 3 → ℝ :=
      ![z 3, z 1 + min (z 1) (z 2), min (z 2 + min (z 1) (z 2)) (z 3)]
    have hf : MapsTo f (stdSimplex ℝ (Fin 4)) region := by
      intro z hz'
      obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := hz hz'
      have h4 := min_le_left (z 1) (z 2)
      have h5 := min_le_right (z 1) (z 2)
      have h6 := le_min h1 h2
      refine mem_region.2 ⟨⟨h3, by linarith, le_min (by linarith) h3⟩, by linarith,
        min_le_right _ _, ?_⟩
      rw [← le_sub_iff_add_le']
      exact (min_le_left _ _).trans (by linarith)
    have hfa : IsPiecewiseAffine f := by
      refine .pi fun r => ?_
      fin_cases r
      exacts [ha 3, (ha 1).add ((ha 1).min (ha 2)), ((ha 2).add ((ha 1).min (ha 2))).min (ha 3)]
    have hb : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), t ∈ Ici (1 / 2 : ℝ) → BijOn (hf.restrict f _ _)
        {z | stdSimplex.map s z 1 = t} (proj ⁻¹' {interval.mk t ht}) := by
      intro t ht htP
      have hs (z : stdSimplex ℝ (Fin 4)) : stdSimplex.map s z 1 = z.1 3 := by
        rw [map_apply, show Finset.univ.filter (fun r => s r = 1) = {3} by decide,
          Finset.sum_singleton]
        rfl
      have hm {z : Fin 4 → ℝ} (h : z ∈ stdSimplex ℝ (Fin 4)) (h' : z 3 = t) :
          min (z 2 + min (z 1) (z 2)) (z 3) = z 2 + min (z 1) (z 2) := by
        obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := hz h
        exact min_eq_left (by linarith [min_le_left (z 1) (z 2), mem_Ici.1 htP])
      refine ⟨fun z hz => interval.ext ((hs z).symm.trans hz), fun z h z' h' he => ?_,
        fun x hx => ?_⟩
      · replace h := (hs z).symm.trans h
        replace h' := (hs z').symm.trans h'
        have e1 : z.1 1 + min (z.1 1) (z.1 2) = z'.1 1 + min (z'.1 1) (z'.1 2) :=
          congrArg (fun x : region => x.1 1) he
        have e2 := congrArg (fun x : region => x.1 2) he
        replace e2 : z.1 2 + min (z.1 1) (z.1 2) = z'.1 2 + min (z'.1 1) (z'.1 2) :=
          (hm z.2 h).symm.trans (Eq.trans e2 (hm z'.2 h'))
        rcases le_total (z.1 1) (z.1 2) with h1 | h1 <;>
          rcases le_total (z'.1 1) (z'.1 2) with h2 | h2 <;>
          simp only [h1, h2, min_eq_left, min_eq_right] at e1 e2 <;>
          exact hext (by linarith) (by linarith) (h.trans h'.symm)
      · obtain ⟨x, hxw⟩ := x
        obtain rfl : x 0 = t := congrArg interval.coord hx
        obtain ⟨h0, h1, h2, h3⟩ := hxw
        have h4 := min_le_left (x 1) (x 2)
        have h5 := min_le_right (x 1) (x 2)
        have h6 := le_min (h0 1) (h0 2)
        have h7 := hmem (a := x 1 - min (x 1) (x 2) / 2) (b := x 2 - min (x 1) (x 2) / 2)
          (by linarith) (by linarith) (h0 0) (by
            rcases le_total (x 1) (x 2) with h7 | h7
            · rw [min_eq_left h7]
              linarith
            · rw [min_eq_right h7]
              linarith)
        have h8 : min (x 1 - min (x 1) (x 2) / 2) (x 2 - min (x 1) (x 2) / 2) =
            min (x 1) (x 2) / 2 := by
          rw [min_sub_sub_right]
          ring
        refine ⟨⟨_, h7⟩, hs _, Subtype.ext (funext fun r => ?_)⟩
        fin_cases r
        · rfl
        · exact (congrArg (_ + ·) h8).trans (sub_add_cancel _ _)
        · exact (hm h7 rfl).trans ((congrArg (_ + ·) h8).trans (sub_add_cancel _ _))
    obtain ⟨b, hb⟩ := exists_isDegeneracyAt (E := solid) (isPL_of_isPiecewiseAffine hfa hf)
      isClosed_Ici hb y (Ici_mem_nhds hy)
    exact ⟨s, b, by decide, hb⟩

/-- **Two kinds of ends**: there is a product over the interval whose fibres are a segment at one
end and a point at the other. -/
theorem exists_isProduct_segment_point : ∃ (E : Manifold 3) (π : E → interval), IsProduct π ∧
    (∃ f : interval → E, IsPL f ∧ Injective f ∧
      range f = π ⁻¹' {interval.mk 0 ⟨le_rfl, zero_le_one⟩}) ∧
    ∃ p, π ⁻¹' {interval.mk 1 ⟨zero_le_one, le_rfl⟩} = {p} := by
  have h (u : Fin 1 → ℝ) (hu : u ∈ cube 1) : ![0, u 0, 0] ∈ region :=
    mem_region.2 ⟨⟨le_rfl, hu.1 0, le_rfl⟩, (zero_add _).trans_le (hu.2 0), le_rfl, by norm_num⟩
  refine ⟨solid, proj, isProduct_proj, ⟨fun u => ⟨_, h u.1 u.2⟩,
    isPL_of_isPiecewiseAffine (f := fun u : Fin 1 → ℝ => ![0, u 0, 0]) (.pi fun r => ?_) h,
    fun u v h => interval.ext (congrArg (fun x : region => x.1 1) h), ext fun x => ?_⟩,
    ⟨![1, 0, 0], mem_region.2 (by norm_num)⟩, ext fun x => ?_⟩
  · fin_cases r
    exacts [.const 0, .apply .id 0, .const 0]
  · refine ⟨fun ⟨u, hu⟩ => hu ▸ interval.ext rfl, fun hx => ?_⟩
    obtain ⟨x : Fin 3 → ℝ, h1, h2, h3, h4⟩ := x
    have h0 : x 0 = 0 := congrArg interval.coord hx
    refine ⟨interval.mk (x 1) ⟨h1 1, by linarith⟩, Subtype.ext (funext fun r => ?_)⟩
    fin_cases r
    exacts [h0.symm, rfl, (h1 2).antisymm (h3.trans_eq h0)]
  · refine ⟨fun hx => ?_, fun hx => hx ▸ interval.ext rfl⟩
    obtain ⟨x : Fin 3 → ℝ, h1, h2, h3, h4⟩ := x
    have h0 : x 0 = 1 := congrArg interval.coord hx
    refine Subtype.ext (funext fun r => ?_)
    fin_cases r
    exacts [h0, (h1 1).antisymm' (by linarith), (h1 2).antisymm' (by linarith)]

end PLBlob.Wedge

end
