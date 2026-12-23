/-
Tests for smooth `I`-bundles with a zero section.
-/
import Canon.Manifold.IBundle
import Canon.Topology.IBundle
import Canon.Lemmas.Manifold.IntervalBundle
import Canon.Lemmas.Manifold.MobiusBand

/-!
# Tests for `Manifold.IsIBundleWithZeroSection`

* Properties: the projection is an `I`-bundle in the topological sense and is smooth; the zero
  section is a smooth section; it meets every fibre in an interior point, in whatever local
  trivialisation the fibre is read; the level `1/2` of the definition may be replaced by any
  other interior level; the product with a manifold is again an `I`-bundle with zero section.
* The boundary: the boundary of the total space consists of the part over the boundary of the
  base and of the end points of the fibres; so the projection maps interior points to interior
  points, and the zero section meets the boundary of the total space exactly over the boundary
  of the base.
* Examples: the product `F × [0, 1]` with its middle level, with any other interior level, and with
  the graph of a smooth function;
  the Möbius band over the circle with its core circle, a twisted bundle, and its product with
  the line, a twisted bundle of dimension three.
* Non-examples: the bottom and the top of the product; a continuous section with a corner; a
  map that is no section; the map `(x, t) ↦ x ^ 3`, which is an `I`-bundle topologically but
  not smoothly.
-/

namespace Manifold

open Bundle Set
open scoped Manifold ContDiff

section Properties

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F} {s : F → M}

/-- The projection of a smooth `I`-bundle with zero section is an `I`-bundle in the topological
sense. -/
theorem isIBundle_of_isIBundleWithZeroSection (h : IsIBundleWithZeroSection I J p s) :
    IsIBundle p := fun b =>
  let ⟨e, hb, _⟩ := h b
  ⟨e, hb⟩

/-- The zero section is a section of the projection. -/
theorem proj_section_of_isIBundleWithZeroSection (h : IsIBundleWithZeroSection I J p s)
    (y : F) : p (s y) = y := by
  obtain ⟨e, hb, -, -, hs⟩ := h y
  exact (hs y hb).1

/-- The zero section is injective, and the projection is surjective. -/
theorem section_injective_of_isIBundleWithZeroSection (h : IsIBundleWithZeroSection I J p s) :
    Function.Injective s ∧ Function.Surjective p :=
  ⟨Function.LeftInverse.injective (proj_section_of_isIBundleWithZeroSection h),
    Function.LeftInverse.surjective (proj_section_of_isIBundleWithZeroSection h)⟩

/-- The projection of a smooth `I`-bundle with zero section is smooth. -/
theorem contMDiff_proj_of_isIBundleWithZeroSection (h : IsIBundleWithZeroSection I J p s) :
    ContMDiff I J ∞ p := by
  intro x
  obtain ⟨e, hb, he, -, -⟩ := h (p x)
  have hx : x ∈ e.source := by rw [e.source_eq]; exact hb
  have h1 : ContMDiffAt I (J.prod (𝓡∂ 1)) ∞ e x := (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
  have h2 : ContMDiffAt I J ∞ (fun y => (e y).1) x := contMDiffAt_fst.comp x h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact (e.coe_fst hy).symm

/-- The zero section of a smooth `I`-bundle with zero section is smooth. -/
theorem contMDiff_section_of_isIBundleWithZeroSection (h : IsIBundleWithZeroSection I J p s) :
    ContMDiff J I ∞ s := by
  intro y
  obtain ⟨e, hb, -, he, hs⟩ := h y
  have := e.contMDiffOn_section_of_level (J := J) he unitInterval.half (s := s)
    fun z hz => ⟨(hs z hz).1, Subtype.ext (hs z hz).2⟩
  exact (this y hb).contMDiffAt (e.open_baseSet.mem_nhds hb)

/-- The zero section meets each fibre in an interior point, whatever local trivialisation of
the bundle is used to identify the fibre with `[0, 1]`. -/
theorem section_mem_interior_fibre (h : IsIBundleWithZeroSection I J p s)
    (e' : Trivialization unitInterval p) {y : F} (hy : y ∈ e'.baseSet) :
    0 < ((e' (s y)).2 : ℝ) ∧ ((e' (s y)).2 : ℝ) < 1 := by
  obtain ⟨e, hb, -, -, hs⟩ := h y
  obtain ⟨h1, h2⟩ := hs y hb
  refine e.snd_mem_Ioo_of_snd_mem_Ioo e' (by rw [h1]; exact hb) (by rw [h1]; exact hy) ?_ ?_
  · rw [h2]; norm_num
  · rw [h2]; norm_num

/-- The interior points of the unit interval, as a manifold with boundary, are the levels
strictly between `0` and `1`. -/
theorem isInteriorPoint_unitInterval_iff (t : unitInterval) :
    (𝓡∂ 1).IsInteriorPoint t ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  refine ⟨fun h => ?_, fun h => Icc_isInteriorPoint_interior h⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h
  have hb : t ∉ (𝓡∂ 1).boundary unitInterval := h
  rw [boundary_Icc] at hb
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc t.2 with h0 | h1 | h2
  · exact absurd (Or.inl (Subtype.ext h0)) hb
  · exact absurd (Or.inr (Subtype.ext h1)) hb
  · exact h2

/-- **The boundary of the total space.**  A point of a smooth `I`-bundle is an interior point of
the total space exactly when it lies over an interior point of the base and is not an end point
of its fibre, in whatever local trivialisation the fibre is read: the boundary of the total space
consists of the part over the boundary of the base and of the end points of the fibres. -/
theorem isInteriorPoint_iff_of_isIBundleWithZeroSection (h : IsIBundleWithZeroSection I J p s)
    (x : M) :
    I.IsInteriorPoint x ↔ J.IsInteriorPoint (p x) ∧
      ∀ e : Trivialization unitInterval p, p x ∈ e.baseSet →
        0 < ((e x).2 : ℝ) ∧ ((e x).2 : ℝ) < 1 := by
  obtain ⟨T, hb, hT, hTs, -⟩ := h (p x)
  have hx : x ∈ T.source := T.mem_source.2 hb
  have hloc : IsLocalDiffeomorphAt I (J.prod (𝓡∂ 1)) ∞ T x :=
    ⟨{ toPartialEquiv := T.toPartialEquiv
       open_source := T.open_source
       open_target := T.open_target
       contMDiffOn_toFun := hT
       contMDiffOn_invFun := hTs }, hx, fun _ _ => rfl⟩
  have hprod : (J.prod (𝓡∂ 1)).IsInteriorPoint (T x) ↔
      T x ∈ (J.interior F) ×ˢ ((𝓡∂ 1).interior unitInterval) := by
    rw [← ModelWithCorners.interior_prod]
    rfl
  rw [hloc.isInteriorPoint_iff (by simp), hprod, mem_prod, T.coe_fst hx]
  refine and_congr Iff.rfl ⟨fun ht e he => ?_, fun ht => ?_⟩
  · have ht' := (isInteriorPoint_unitInterval_iff _).1 ht
    exact T.snd_mem_Ioo_of_snd_mem_Ioo e hb he ht'.1 ht'.2
  · exact (isInteriorPoint_unitInterval_iff _).2 (ht T hb)

/-- The projection of a smooth `I`-bundle maps interior points of the total space to interior
points of the base: the part of the total space over the boundary of the base lies in its
boundary. -/
theorem isInteriorPoint_proj_of_isIBundleWithZeroSection (h : IsIBundleWithZeroSection I J p s)
    {x : M} (hx : I.IsInteriorPoint x) : J.IsInteriorPoint (p x) :=
  ((isInteriorPoint_iff_of_isIBundleWithZeroSection h x).1 hx).1

/-- The zero section meets the boundary of the total space exactly over the boundary of the base:
the point of the zero section over `y` is an interior point of the total space if and only if
`y` is an interior point of the base.  So the zero section of an `I`-bundle over a surface with
boundary is a properly embedded copy of the surface, and over a surface without boundary it lies
in the interior of the total space. -/
theorem isInteriorPoint_section_iff_of_isIBundleWithZeroSection
    (h : IsIBundleWithZeroSection I J p s) (y : F) :
    I.IsInteriorPoint (s y) ↔ J.IsInteriorPoint y := by
  rw [isInteriorPoint_iff_of_isIBundleWithZeroSection h (s y),
    proj_section_of_isIBundleWithZeroSection h y]
  exact and_iff_left fun e he => section_mem_interior_fibre h e he

/-- The level `1/2` in the definition is a normalisation: around every point of the base there
is a smooth local trivialisation in which the zero section is any prescribed interior level
`c` of the fibre. -/
theorem exists_trivialization_level (h : IsIBundleWithZeroSection I J p s) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (b : F) :
    ∃ e : Trivialization unitInterval p, b ∈ e.baseSet ∧
      ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source ∧
      ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target ∧
      ∀ y ∈ e.baseSet, p (s y) = y ∧ ((e (s y)).2 : ℝ) = c := by
  obtain ⟨e, hb, he, he', hs⟩ := h b
  obtain ⟨e', hbase, h1, h2, h3⟩ := e.exists_level_of_level he he'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hc0 hc1 hs
  exact ⟨e', hbase ▸ hb, h1, h2, h3⟩

/-- The product of a smooth `I`-bundle with zero section and a manifold `N` is a smooth
`I`-bundle with zero section over the product of the base with `N`. -/
theorem isIBundleWithZeroSection_prodMap (h : IsIBundleWithZeroSection I J p s)
    {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    (K : ModelWithCorners ℝ E'' H'') (N : Type*) [TopologicalSpace N] [ChartedSpace H'' N] :
    IsIBundleWithZeroSection (I.prod K) (J.prod K) (Prod.map p (id : N → N))
      (Prod.map s id) := by
  rintro ⟨b, n⟩
  obtain ⟨e, hb, he, he', hs⟩ := h b
  refine ⟨e.prodRight N, ⟨hb, mem_univ n⟩, e.contMDiffOn_prodRight K N he,
    e.contMDiffOn_prodRight_symm K N he', ?_⟩
  rintro ⟨y, m⟩ ⟨hy, -⟩
  exact ⟨Prod.ext (hs y hy).1 rfl, (hs y hy).2⟩

end Properties

section Examples

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') (F : Type*) [TopologicalSpace F] [ChartedSpace H' F]

/-- Example: the product `F × [0, 1]` over any manifold `F`, with the middle level
`F × {1/2}` as zero section. -/
theorem isIBundleWithZeroSection_prod :
    IsIBundleWithZeroSection (J.prod (𝓡∂ 1)) J (Prod.fst : F × unitInterval → F)
      (fun y => (y, unitInterval.half)) := fun b =>
  ⟨Trivialization.prodFst F unitInterval, mem_univ b, contMDiffOn_id, contMDiffOn_id,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- Example: in the product `F × [0, 1]` the graph of every smooth function with values strictly
between `0` and `1` is a zero section. -/
theorem isIBundleWithZeroSection_prod_graph {f : F → unitInterval} (hf : ContMDiff J (𝓡∂ 1) ∞ f)
    (h0 : ∀ y, 0 < (f y : ℝ)) (h1 : ∀ y, (f y : ℝ) < 1) :
    IsIBundleWithZeroSection (J.prod (𝓡∂ 1)) J (Prod.fst : F × unitInterval → F)
      (fun y => (y, f y)) := by
  have key (a : F → ℝ) (ha : ContMDiff J 𝓘(ℝ) ∞ a) (h : ∀ y, 0 < a y) :
      ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ fun q : F × unitInterval =>
        (q.1, unitInterval.fracHomeomorph (a q.1) (h q.1) q.2) := by
    have hv : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ fun q : F × unitInterval => (q.2 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_snd
    have hn := (ha.comp contMDiff_fst).mul hv
    have hs := hn.div₀ (hn.add (contMDiff_const.sub hv)) fun q =>
      (unitInterval.fracMap_den_pos (h q.1) q.2.2).ne'
    exact contMDiff_fst.prodMk (contMDiff_iff_comp_subtypeVal_Icc.2 ⟨hs.continuous.subtype_mk _, hs⟩)
  have hf' : ContMDiff J 𝓘(ℝ) ∞ fun y => (f y : ℝ) := contMDiff_subtypeVal_Icc.comp hf
  let a (y : F) : ℝ := (1 - f y) / f y
  have ha : ContMDiff J 𝓘(ℝ) ∞ a := (contMDiff_const.sub hf').div₀ hf' fun y => (h0 y).ne'
  have h (y : F) : 0 < a y := div_pos (sub_pos.2 (h1 y)) (h0 y)
  have hk := key a ha h
  have hk' := key (fun y => (a y)⁻¹) (ha.inv₀ fun y => (h y).ne') fun y => inv_pos.2 (h y)
  let e : F × unitInterval ≃ₜ F × unitInterval :=
    { toFun := fun q => (q.1, unitInterval.fracHomeomorph (a q.1) (h q.1) q.2)
      invFun := fun q => (q.1, (unitInterval.fracHomeomorph (a q.1) (h q.1)).symm q.2)
      left_inv := fun q => Prod.ext rfl (Homeomorph.symm_apply_apply _ _)
      right_inv := fun q => Prod.ext rfl (Homeomorph.apply_symm_apply _ _)
      continuous_toFun := hk.continuous
      continuous_invFun := hk'.continuous }
  exact fun b => ⟨⟨e.toOpenPartialHomeomorph, univ, isOpen_univ, rfl, by simp, fun _ _ => rfl⟩,
    mem_univ b, hk.contMDiffOn, hk'.contMDiffOn,
    fun y _ => ⟨rfl, unitInterval.fracMap_level (h0 y) (h1 y)⟩⟩

/-- Example: in the product `F × [0, 1]` every level `F × {c}` with `0 < c < 1` is a zero
section. -/
theorem isIBundleWithZeroSection_prod_level (c : unitInterval) (hc0 : 0 < (c : ℝ))
    (hc1 : (c : ℝ) < 1) :
    IsIBundleWithZeroSection (J.prod (𝓡∂ 1)) J (Prod.fst : F × unitInterval → F)
      (fun y => (y, c)) :=
  isIBundleWithZeroSection_prod_graph J F contMDiff_const (fun _ => hc0) fun _ => hc1

/-- Non-example: the bottom `F × {0}` of the product is not a zero section. -/
theorem not_isIBundleWithZeroSection_prod_bottom [Nonempty F] :
    ¬ IsIBundleWithZeroSection (J.prod (𝓡∂ 1)) J (Prod.fst : F × unitInterval → F)
      (fun y => (y, 0)) := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty F›
  have := (section_mem_interior_fibre h (Trivialization.prodFst F unitInterval)
    (mem_univ y)).1
  simp at this

/-- Non-example: the top `F × {1}` of the product is not a zero section. -/
theorem not_isIBundleWithZeroSection_prod_top [Nonempty F] :
    ¬ IsIBundleWithZeroSection (J.prod (𝓡∂ 1)) J (Prod.fst : F × unitInterval → F)
      (fun y => (y, 1)) := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty F›
  have := (section_mem_interior_fibre h (Trivialization.prodFst F unitInterval)
    (mem_univ y)).2
  simp at this

/-- Non-example: a map which is not a section of the projection is no zero section. -/
theorem not_isIBundleWithZeroSection_const (x₀ : F × unitInterval) {y : F} (hy : y ≠ x₀.1) :
    ¬ IsIBundleWithZeroSection (J.prod (𝓡∂ 1)) J (Prod.fst : F × unitInterval → F)
      (fun _ => x₀) := fun h =>
  hy (proj_section_of_isIBundleWithZeroSection h y).symm

end Examples

section Concrete

/-- Example: the strip `ℝ × [0, 1]` over the line, with its middle line. -/
theorem isIBundleWithZeroSection_strip :
    IsIBundleWithZeroSection (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (Prod.fst : ℝ × unitInterval → ℝ) (fun y => (y, unitInterval.half)) :=
  isIBundleWithZeroSection_prod 𝓘(ℝ, ℝ) ℝ

/-- Non-example: the bottom edge of the strip `ℝ × [0, 1]` is not a zero section. -/
theorem not_isIBundleWithZeroSection_strip_bottom :
    ¬ IsIBundleWithZeroSection (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (Prod.fst : ℝ × unitInterval → ℝ) (fun y => (y, 0)) :=
  not_isIBundleWithZeroSection_prod_bottom 𝓘(ℝ, ℝ) ℝ

/-- Non-example: a constant map of the line into the strip `ℝ × [0, 1]` is not a zero section,
although it takes its value on the middle line. -/
theorem not_isIBundleWithZeroSection_strip_const :
    ¬ IsIBundleWithZeroSection (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (Prod.fst : ℝ × unitInterval → ℝ) (fun _ => (0, unitInterval.half)) :=
  not_isIBundleWithZeroSection_const 𝓘(ℝ, ℝ) ℝ (0, unitInterval.half) (y := 1) one_ne_zero

/-- Example: the Möbius band, a smooth manifold with boundary, projected to the circle, with its
core circle as zero section.  The bundle is twisted: no trivialisation of it, smooth or merely
continuous, is defined over the whole circle. -/
theorem isIBundleWithZeroSection_mobius :
    IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ MobiusBand ∧
      IsIBundleWithZeroSection ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) mobiusCore.proj MobiusBand.core ∧
      ¬ ∃ e : Trivialization unitInterval mobiusCore.proj, e.baseSet = univ :=
  ⟨inferInstance, fun b =>
    ⟨mobiusCore.localTriv (mobiusCore.indexAt b), mobiusCore.mem_baseSet_at b,
      MobiusBand.contMDiffOn_localTriv _, MobiusBand.contMDiffOn_localTriv_symm _,
      fun y _ => ⟨rfl, MobiusBand.localTriv_core _ y⟩⟩,
    MobiusBand.not_exists_trivialization_univ⟩

/-- Example: a twisted bundle of dimension three.  The product of the Möbius band with the
line, projected to the open cylinder `S¹ × ℝ`, with the product of the core circle and the line
as zero section; no trivialisation of it is defined over the whole cylinder. -/
theorem isIBundleWithZeroSection_mobius_prod :
    IsIBundleWithZeroSection (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
        (Prod.map mobiusCore.proj (id : ℝ → ℝ)) (Prod.map MobiusBand.core id) ∧
      ¬ ∃ e : Trivialization unitInterval (Prod.map mobiusCore.proj (id : ℝ → ℝ)),
        e.baseSet = univ :=
  ⟨isIBundleWithZeroSection_prodMap isIBundleWithZeroSection_mobius.2.1 𝓘(ℝ, ℝ) ℝ,
    MobiusBand.not_exists_trivialization_prod_univ ℝ⟩

/-- The map `(x, t) ↦ x ^ 3` of the strip `ℝ × [0, 1]` onto the line is an `I`-bundle in the
topological sense. -/
theorem isIBundle_cube : IsIBundle (fun q : ℝ × unitInterval => q.1 ^ 3) := fun b =>
  ⟨Real.cubeTrivialization, mem_univ b⟩

/-- Non-example: the smooth map `(x, t) ↦ x ^ 3`, a topological `I`-bundle, is not a smooth
one, whatever the section: its trivialisations have no smooth inverse. -/
theorem not_isIBundleWithZeroSection_cube (s : ℝ → ℝ × unitInterval) :
    ¬ IsIBundleWithZeroSection (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × unitInterval => q.1 ^ 3) s := by
  intro h
  obtain ⟨e, hb, -, he, -⟩ := h 0
  exact Real.not_contMDiffOn_symm_of_cube e hb he

/-- Non-example: the map `(x, t) ↦ ∛x`, a topological `I`-bundle whose trivialisation
`(x, t) ↦ (∛x, t)` has a smooth inverse, is not a smooth `I`-bundle, whatever the section: the
projection is not smooth. -/
theorem not_isIBundleWithZeroSection_cbrt (s : ℝ → ℝ × unitInterval) :
    ¬ IsIBundleWithZeroSection (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × unitInterval => Real.cubeHomeomorph.symm q.1) s := fun h =>
  Real.not_contMDiff_cbrt_fst (contMDiff_proj_of_isIBundleWithZeroSection h)

end Concrete

end Manifold
