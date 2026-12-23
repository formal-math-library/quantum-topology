/-
The sides of the circles in a capped surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Sutured.Slides.Capping
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Sides of the circles of a capped surface

The side `(i, b)` of the circle `i` in a capped surface is the half of the band that becomes the
punctured disc of that side.  Sides are open and disjoint, a point near a circle lies on it or on
one of its sides, and a local cocycle of the capped surface has a potential on each disc.

## Main definitions

* `Sutured.Slides.Capping.side`: the sides.

## Main results

* `Sutured.Slides.Capping.eventually_mem_side`: the neighbourhood of a circle.
* `Sutured.Slides.Capping.killed_range_cap`: potentials on the discs.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

/-- The polar coordinates of a point other than zero. -/
theorem capPolar_arg {z : ℂ} :
    capPolar (Complex.arg z / (2 * Real.pi), ‖z‖) = z := by
  rw [capPolar, mul_div_cancel₀ _ (by positivity)]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The distance from zero in polar coordinates. -/
theorem norm_capPolar (q : ℝ × ℝ) : ‖capPolar q‖ = |q.2| := by
  rw [capPolar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

namespace Capping

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} {γ : Fin n → Circle → X}
  (C : Capping γ)

/-- The bands are open maps. -/
theorem isOpenMap_band (i : Fin n) : IsOpenMap (C.band i) :=
  Manifold.isOpenMap_of_bijective_mfderiv ((C.contMDiff_band i).of_le (by simp)) fun q =>
    ⟨C.injective_mfderiv_band i q,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℝ × ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (C.band i) q).toLinearMap)
        (by simp [Complex.finrank_real_complex])).1 (C.injective_mfderiv_band i q)⟩

/-- The discs are open embeddings. -/
theorem isOpenEmbedding_cap (p : Fin n × Bool) : IsOpenEmbedding (C.cap p) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (C.contMDiff_cap p).continuous
    (C.injective_cap p) (Manifold.isOpenMap_of_bijective_mfderiv
      ((C.contMDiff_cap p).of_le (by simp)) fun z => ⟨C.injective_mfderiv_cap p z,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.cap p) z).toLinearMap)
        rfl).1 (C.injective_mfderiv_cap p z)⟩)

/-- Each band is periodic along the integers. -/
theorem band_add_int (i : Fin n) (t s : ℝ) (m : ℤ) : C.band i (t + m, s) = C.band i (t, s) :=
  Periodic.int_mul (f := fun t => C.band i (t, s)) (c := 1) (fun u => C.periodic_band i u s) m t
    |> fun h => by simpa using h

/-- The middle of a band is its circle. -/
theorem band_mem_circle_iff (i : Fin n) {q : ℝ × ℝ} : C.band i q ∈ range (γ i) ↔ q.2 = 0 := by
  refine ⟨fun h => by_contra fun hq => C.band_notMem i hq (mem_iUnion.2 ⟨i, h⟩), fun h => ?_⟩
  rw [← C.range_core i]
  exact ⟨q.1, by rw [← h]⟩

include C in
/-- The circles are compact. -/
theorem isCompact_circle (i : Fin n) : IsCompact (range (γ i)) := by
  rw [← C.range_core i]
  have hc : Continuous fun t => C.band i (t, 0) :=
    (C.contMDiff_band i).continuous.comp (by fun_prop)
  convert isCompact_Icc.image hc using 1
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
    show C.band i (Int.fract t, 0) = C.band i (t, 0)
    rw [← C.band_add_int i (Int.fract t) 0 ⌊t⌋, Int.fract_add_floor]⟩

include C in
/-- The union of the circles is closed. -/
theorem isClosed_circles [T2Space X] : IsClosed (⋃ i, range (γ i)) :=
  isClosed_iUnion_of_finite fun i => (C.isCompact_circle i).isClosed

/-- The half of a band that becomes the disc `p`. -/
def side (p : Fin n × Bool) : Set X :=
  {x | x ∈ (⋃ l, range (γ l))ᶜ ∧ C.incl x ∈ range (C.cap p)}

/-- The points of a band on the side of `b` lie in that side. -/
theorem band_mem_side (i : Fin n) (b : Bool) {q : ℝ × ℝ}
    (hq : 0 < bif b then q.2 else -q.2) : C.band i q ∈ C.side (i, b) := by
  have h0 : q.2 ≠ 0 := fun h => by simp [h] at hq
  refine ⟨C.band_notMem i h0, capPolar (q.1, bif b then q.2 else -q.2), ?_⟩
  rw [← C.incl_band i b q.1 _ hq]
  cases b <;> simp

/-- A point of a side is a point of its band on that side. -/
theorem exists_of_mem_side {p : Fin n × Bool} {x : X} (hx : x ∈ C.side p) :
    ∃ t r, 0 < r ∧ C.band p.1 (t, bif p.2 then r else -r) = x := by
  obtain ⟨hxγ, z, hz⟩ := hx
  have hz0 : z ≠ 0 := fun h => by
    have := C.image_incl.subset (mem_image_of_mem C.incl hxγ)
    exact this ⟨p, by rw [← hz, h]⟩
  refine ⟨Complex.arg z / (2 * Real.pi), ‖z‖, norm_pos_iff.2 hz0, ?_⟩
  refine C.injOn_incl (C.band_notMem _ ?_) hxγ ?_
  · cases p.2 <;> simp [hz0]
  · rw [C.incl_band p.1 p.2 _ _ (norm_pos_iff.2 hz0), capPolar_arg, hz]

/-- Different sides are disjoint. -/
theorem disjoint_side {p p' : Fin n × Bool} (h : p ≠ p') : Disjoint (C.side p) (C.side p') :=
  disjoint_left.2 fun _ hx hx' => disjoint_left.1 (C.disjoint_cap h) hx.2 hx'.2

/-- Sides are open. -/
theorem isOpen_side [T2Space X] (p : Fin n × Bool) : IsOpen (C.side p) :=
  C.contMDiffOn_incl.continuousOn.isOpen_inter_preimage C.isClosed_circles.isOpen_compl
    (C.isOpenEmbedding_cap p).isOpen_range

/-- Near a point of a circle there are only points of it and of its sides. -/
theorem eventually_mem_side {i : Fin n} {x : X} (hx : x ∈ range (γ i)) :
    ∀ᶠ y in 𝓝 x, y ∈ range (γ i) ∨ ∃ b, y ∈ C.side (i, b) := by
  rw [← C.range_core i] at hx
  obtain ⟨t, rfl⟩ := hx
  filter_upwards [(C.isOpenMap_band i).isOpen_range.mem_nhds (mem_range_self (t, (0 : ℝ)))]
  rintro _ ⟨q, rfl⟩
  rcases lt_trichotomy q.2 0 with h | h | h
  · exact Or.inr ⟨false, C.band_mem_side i false (by simpa using h)⟩
  · exact Or.inl ((C.band_mem_circle_iff i).2 h)
  · exact Or.inr ⟨true, C.band_mem_side i true (by simpa using h)⟩

/-- A circle lies in its band. -/
theorem circle_subset_band (i : Fin n) : range (γ i) ⊆ range (C.band i) := by
  rw [← C.range_core i]
  rintro _ ⟨t, rfl⟩
  exact mem_range_self _

/-- A side lies in its band. -/
theorem side_subset_band (p : Fin n × Bool) : C.side p ⊆ range (C.band p.1) := fun _ hx =>
  let ⟨_, _, _, h⟩ := C.exists_of_mem_side hx
  ⟨_, h⟩

/-- A local cocycle of the capped surface has a potential on each disc. -/
theorem killed_range_cap {G : Type*} [Group G] {ψ : C.Surface → C.Surface → G}
    (hψ : IsLocalCocycle ψ) (p : Fin n × Bool) : FloerAnalysis.Killed ψ (range (C.cap p)) := by
  obtain ⟨ν, hν⟩ := FloerAnalysis.exists_follows_starConvex hψ (S := (univ : Set ℂ)) (c := 0)
    (starConvex_univ 0) (f := fun z => C.cap p z)
    ((C.contMDiff_cap p).continuous.comp continuous_subtype_val)
  have he : IsEmbedding fun z : (univ : Set ℂ) => C.cap p z :=
    (C.isOpenEmbedding_cap p).isEmbedding.comp IsEmbedding.subtypeVal
  exact (FloerAnalysis.killed_range he hν).mono fun _ ⟨z, hz⟩ => ⟨⟨z, trivial⟩, hz⟩

/-- The inclusion maps neighbourhoods onto neighbourhoods. -/
theorem map_incl_nhds [T2Space X] {x : X} (hx : x ∉ ⋃ i, range (γ i)) :
    map C.incl (𝓝 x) = 𝓝 (C.incl x) :=
  Manifold.map_nhds_eq_of_bijective_mfderiv
    ((C.contMDiffOn_incl.contMDiffAt (C.isClosed_circles.isOpen_compl.mem_nhds hx)).of_le (by simp))
    ⟨C.injective_mfderiv_incl x hx, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl x).toLinearMap) rfl).1
      (C.injective_mfderiv_incl x hx)⟩

/-- A compact set of the capped surface comes from a compact set of the surface that holds the
circles. -/
theorem exists_isCompact_preimage [T2Space X] {K : Set C.Surface} (hK : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ (⋃ i, range (γ i)) ⊆ L ∧
      (⋃ i, range (γ i))ᶜ ∩ C.incl ⁻¹' K ⊆ L := by
  have hγc := C.isClosed_circles
  set K' : Set C.Surface := K \ ⋃ p, C.cap p '' Metric.ball 0 1
  have hKc : IsCompact K' := hK.diff (isOpen_iUnion fun p =>
    (C.isOpenEmbedding_cap p).isOpenMap _ Metric.isOpen_ball)
  have hKr : K' ⊆ C.incl '' (⋃ i, range (γ i))ᶜ := by
    rw [C.image_incl]
    rintro z hz ⟨p, rfl⟩
    exact hz.2 (mem_iUnion.2 ⟨p, 0, Metric.mem_ball_self one_pos, rfl⟩)
  have hKp : IsCompact ((⋃ i, range (γ i))ᶜ ∩ C.incl ⁻¹' K') := by
    refine isCompact_iff_ultrafilter_le_nhds.2 fun f hf => ?_
    have hfK : K' ∈ f.map C.incl :=
      Ultrafilter.mem_map.2 (mem_of_superset (le_principal_iff.1 hf) fun y hy => hy.2)
    obtain ⟨z, hz, hfz⟩ := isCompact_iff_ultrafilter_le_nhds.1 hKc _ (le_principal_iff.2 hfK)
    obtain ⟨y, hy, rfl⟩ := hKr hz
    refine ⟨y, ⟨hy, hz⟩, fun U hU => ?_⟩
    obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.1 (inter_mem hU (hγc.isOpen_compl.mem_nhds hy))
    have hopen : C.incl '' V ∈ 𝓝 (C.incl y) := by
      rw [← C.map_incl_nhds hy]
      exact image_mem_map (hVo.mem_nhds hyV)
    refine mem_of_superset (inter_mem (Ultrafilter.mem_map.1 (hfz hopen)) (le_principal_iff.1 hf)) ?_
    rintro w ⟨⟨v, hv, hve⟩, hwγ, -⟩
    exact C.injOn_incl (hVU hv).2 hwγ hve ▸ (hVU hv).1
  have hstrip : ∀ i t s, |s| ≤ 1 →
      C.band i (t, s) ∈ ⋃ i, C.band i '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun i t s hs =>
    mem_iUnion.2 ⟨i, (Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      abs_le.1 hs⟩, by rw [← C.band_add_int i (Int.fract t) s ⌊t⌋, Int.fract_add_floor]⟩
  refine ⟨((⋃ i, range (γ i))ᶜ ∩ C.incl ⁻¹' K') ∪ ⋃ i, C.band i '' (Icc 0 1 ×ˢ Icc (-1) 1),
    hKp.union (isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_Icc).image (C.contMDiff_band i).continuous),
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [← C.range_core i] at hi
    obtain ⟨t, rfl⟩ := hi
    exact Or.inr (hstrip i t 0 (by simp))
  · by_cases hxK : C.incl x ∈ K'
    · exact Or.inl ⟨hx.1, hxK⟩
    · obtain ⟨p, z, hz, hze⟩ := mem_iUnion.1 (not_not.1 fun h => hxK ⟨hx.2, h⟩)
      obtain ⟨t, r, hr, hb⟩ := C.exists_of_mem_side (p := p) ⟨hx.1, z, hze⟩
      have hzr : z = capPolar (t, r) := C.injective_cap p (by
        rw [hze, ← hb, C.incl_band p.1 p.2 t r hr])
      rw [← hb]
      refine Or.inr (hstrip _ _ _ ?_)
      rw [hzr, mem_ball_zero_iff, norm_capPolar, abs_of_pos hr] at hz
      cases p.2 <;> simp [abs_of_pos hr, hz.le]

end Capping

end Sutured.Slides

end
