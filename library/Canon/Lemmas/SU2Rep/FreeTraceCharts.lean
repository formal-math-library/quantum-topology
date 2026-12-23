/-
The irreducible locus of the representation space of a free group is a smooth manifold in trace
coordinates.
-/
import Canon.Lemmas.SU2Rep.SurfaceTraceCharts
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Trace charts of the irreducible locus of a free group

Let `ρ` be a representation in `SU(2)` of the free group on a finite set `ι` of letters, with
`m` elements, that sends two letters to matrices that do not commute, and let `A` be the tuple
of the images of the letters.  The tangent space of `SU(2)^m` at `A` is `(ℝ³)^m`.  The orbit
directions (`SU2Rep.orbitDiff`) form a subspace of dimension `3`, the common kernel of the
differentials of the trace functions (`SU2Rep.traceDiff`).  So for every left inverse `L` of the
orbit map there are `3m - 3` words `w j` whose trace functions, together with `L`, have
bijective differential at `A`: `SU2Rep.exists_freeTraceFrame`.  The inverse function theorem,
used twice as for a surface group (`SU2Rep.exists_sliceChart`), gives a smooth family of tuples
near `A`, parametrised by the traces of the `w j`, that meets every orbit of conjugation near
`A`: `SU2Rep.exists_freeSliceChart`.

## Main results

* `SU2Rep.exists_traceChart_of_freeGroupBasis`: a chart by `3m - 3` trace functions through
  every irreducible representation of a group with a free basis of `m` elements.
* `SU2Rep.hasTraceCharts_of_freeGroupBasis`, `SU2Rep.hasTraceCharts_of_freeGroupBasis_fin`: the
  irreducible locus of the representation space of such a group is a smooth manifold of
  dimension `3m - 3` in trace coordinates.
-/

open Matrix Topology
open scoped ContDiff

namespace SU2Rep

/-! ### The frame of the tangent space -/

section Frame

variable {ι : Type*} [Fintype ι] (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)

/-- **The frame of the tangent space.**  Let `ρ` send two letters to matrices that do not
commute, and let `L` be a left inverse of the orbit map.  Then there are `3m - 3` words `w j`,
where `m` is the number of letters, such that `L` and the differentials of the trace functions
of the `w j` together form a bijection of `(ℝ³)^m` onto `ℝ³ × ℝ^(3m-3)`. -/
theorem exists_freeTraceFrame {k l : ι}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k))
    (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (hL : ∀ x, L (orbitDiff ρ x) = x) :
    ∃ w : Fin (3 * Fintype.card ι - 3) → FreeGroup ι,
      Function.Bijective fun ξ : ι × Fin 3 → ℝ => (L ξ, fun j => traceDiff ρ (w j) ξ) := by
  classical
  have hsurj : Function.Surjective L := fun x => ⟨orbitDiff ρ x, hL x⟩
  have hE : Module.finrank ℝ (ι × Fin 3 → ℝ) = 3 * Fintype.card ι := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
    ring
  have hker : Module.finrank ℝ (LinearMap.ker L) + 3 = 3 * Fintype.card ι := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hE] at h1
    simp at h1
    omega
  have hfin : Module.finrank ℝ (LinearMap.ker L) = 3 * Fintype.card ι - 3 := by omega
  obtain ⟨w', hw'⟩ := exists_fin_forall_eq_zero
    (fun w : FreeGroup ι => (traceDiff ρ w).comp (LinearMap.ker L).subtype) (by
      intro v hv
      obtain ⟨x, hx⟩ := exists_orbitDiff_eq_of_traceDiff_eq_zero ρ hkl v.1 fun w => hv w
      have h1 : L v.1 = 0 := v.2
      rw [hx, hL] at h1
      apply Subtype.ext
      rw [hx, h1, map_zero]
      rfl)
  refine ⟨fun j => w' (Fin.cast hfin.symm j), ?_⟩
  set M : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) × (Fin (3 * Fintype.card ι - 3) → ℝ) :=
    L.prod (LinearMap.pi fun j => traceDiff ρ (w' (Fin.cast hfin.symm j))) with hM
  have hMa : ∀ ξ, M ξ = (L ξ, fun j => traceDiff ρ (w' (Fin.cast hfin.symm j)) ξ) :=
    fun ξ => rfl
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    rw [hMa, Prod.mk_eq_zero] at hξ
    obtain ⟨h2, h3⟩ := hξ
    have h4 := hw' ⟨ξ, h2⟩ (by
      intro j
      have h5 := congrFun h3 (Fin.cast hfin j)
      simpa using h5)
    exact congrArg Subtype.val h4
  have hfr : Module.finrank ℝ (ι × Fin 3 → ℝ) =
      Module.finrank ℝ ((Fin 3 → ℝ) × (Fin (3 * Fintype.card ι - 3) → ℝ)) := by
    rw [hE, Module.finrank_prod]
    simp
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj⟩

end Frame

/-! ### The slice map -/

section Slice

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The coordinates of the `su(2)`-parts of the points of the chart of `SU(2)^m` with parameter
`x`, one letter after the other. -/
noncomputable def curveCoord (x : ι × Fin 3 → ℝ) : ι × Fin 3 → ℝ :=
  fun p => su2Coord (su2Curve (fun t => x (p.1, t)) 1).1 p.2

/-- The coordinates of the `su(2)`-parts are smooth functions of the parameter. -/
theorem contDiff_curveCoord : ContDiff ℝ ∞ (curveCoord : (ι × Fin 3 → ℝ) → ι × Fin 3 → ℝ) := by
  refine contDiff_pi.2 fun p => ?_
  have hv : ContDiff ℝ ∞ (fun x : ι × Fin 3 → ℝ => fun t : Fin 3 => x (p.1, t)) :=
    contDiff_pi.2 fun t => contDiff_apply ℝ ℝ (p.1, t)
  exact contDiff_pi.1 (contDiff_su2Coord_comp fun i j => contDiff_su2Curve_one_comp hv i j) p.2

omit [Fintype ι] in
/-- At the parameter `0` the coordinates of the `su(2)`-parts vanish. -/
theorem curveCoord_zero : curveCoord (0 : ι × Fin 3 → ℝ) = 0 := by
  funext p
  have h2 : (fun t : Fin 3 => (0 : ι × Fin 3 → ℝ) (p.1, t)) = 0 := rfl
  rw [curveCoord, h2, su2Curve_zero_left]
  obtain ⟨k, s⟩ := p
  fin_cases s <;> simp [su2Coord]

omit [Fintype ι] in
/-- Along a line through `0` the coordinates of the `su(2)`-parts have the direction of the
line as derivative at `0`. -/
theorem hasDerivAt_curveCoord_smul (ξ : ι × Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => curveCoord (t • ξ)) ξ 0 := by
  refine hasDerivAt_pi.2 fun p => ?_
  have h1 : (fun t : ℝ => curveCoord (t • ξ) p) =
      fun t : ℝ => su2Coord (su2Curve (fun s => ξ (p.1, s)) t).1 p.2 := by
    funext t
    have h2 : (fun s : Fin 3 => (t • ξ) (p.1, s)) = t • fun s : Fin 3 => ξ (p.1, s) := rfl
    rw [curveCoord, h2, su2Curve_smul]
  rw [h1]
  have h3 := hasDerivAt_pi.1 (hasDerivAt_su2Coord
    (hasDerivAt_su2Curve (fun s => ξ (p.1, s)))) p.2
  refine h3.congr_deriv ?_
  rw [su2Coord_su2Mat]
  obtain ⟨k, s⟩ := p
  fin_cases s <;> rfl

/-- The slice map at the tuple `A` of a free group, for a linear map `L` and words `w j`: the
parameter `x` of the family around `A` is sent to the image under `L` of the coordinates of the
`su(2)`-parts of the points of the chart, and to the traces of the images of the words `w j`. -/
noncomputable def freeSliceMap (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (w : Fin n → FreeGroup ι) (x : ι × Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin n → ℝ) :=
  (L (curveCoord x), fun j => ((wordFamily A x (w j)).1.trace).re)

/-- The slice map is smooth. -/
theorem contDiff_freeSliceMap (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (w : Fin n → FreeGroup ι) :
    ContDiff ℝ ∞ (freeSliceMap A L w) := by
  refine ContDiff.prodMk ?_ ?_
  · exact L.toContinuousLinearMap.contDiff.comp contDiff_curveCoord
  · exact contDiff_pi.2 fun j => contDiff_re_trace_comp fun p q => contDiff_wordFamily A _ p q

variable (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)

/-- The derivative of the slice map at `0`, at the tuple of a representation `ρ`: `L` and the
differentials of the trace functions. -/
theorem fderiv_freeSliceMap_zero (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (w : Fin n → FreeGroup ι) (ξ : ι × Fin 3 → ℝ) :
    fderiv ℝ (freeSliceMap (fun k => ρ (FreeGroup.of k)) L w) 0 ξ =
      (L ξ, fun j => traceDiff ρ (w j) ξ) := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    ((contDiff_freeSliceMap _ L w).differentiable (by simp)).differentiableAt ?_
  have h : HasDerivAt (fun t : ℝ => freeSliceMap (fun k => ρ (FreeGroup.of k)) L w (t • ξ))
      (L ξ, fun j => traceDiff ρ (w j) ξ) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_curveCoord_smul ξ)
    · refine hasDerivAt_pi.2 fun j => ?_
      simp only [wordFamily_smul]
      exact hasDerivAt_re_trace_deform (freeCocycle_mem_cocycles ρ (su2Family_mem ξ)) (w j)
  simpa using h

omit [Fintype ι] in
/-- The value of the slice map at `0`: the first component vanishes and the second lists the
traces of the images of the words. -/
theorem freeSliceMap_zero (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (w : Fin n → FreeGroup ι) :
    freeSliceMap (fun k => ρ (FreeGroup.of k)) L w 0 = (0, fun j => ((ρ (w j)).1.trace).re) := by
  rw [freeSliceMap, wordFamily_zero, curveCoord_zero, map_zero]

/-- **The slice map is a local diffeomorphism.**  Let `ρ` send two letters to matrices that do
not commute.  Then there are a left inverse `L` of the orbit map, `3m - 3` words `w j` and a
partial homeomorphism that agrees with the slice map of `L` and the `w j`, whose source contains
`0` and whose inverse is smooth. -/
theorem exists_freeSliceMap_openPartialHomeomorph {k l : ι}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k)) :
    ∃ (L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      (w : Fin (3 * Fintype.card ι - 3) → FreeGroup ι)
      (e : OpenPartialHomeomorph (ι × Fin 3 → ℝ)
        ((Fin 3 → ℝ) × (Fin (3 * Fintype.card ι - 3) → ℝ))),
      (∀ x, L (orbitDiff ρ x) = x) ∧ (0 : ι × Fin 3 → ℝ) ∈ e.source ∧
        (∀ x, e x = freeSliceMap (fun k => ρ (FreeGroup.of k)) L w x) ∧
        ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (orbitDiff ρ)
    (LinearMap.ker_eq_bot.2 (orbitDiff_injective ρ hkl))
  have hL' : ∀ x, L (orbitDiff ρ x) = x := fun x => LinearMap.congr_fun hL x
  obtain ⟨w, hw⟩ := exists_freeTraceFrame ρ hkl L hL'
  have hbij : Function.Bijective
      (fderiv ℝ (freeSliceMap (fun k => ρ (FreeGroup.of k)) L w) 0) := by
    have e : ⇑(fderiv ℝ (freeSliceMap (fun k => ρ (FreeGroup.of k)) L w) 0) =
        fun ξ => (L ξ, fun j => traceDiff ρ (w j) ξ) :=
      funext fun ξ => fderiv_freeSliceMap_zero ρ L w ξ
    rw [e]
    exact hw
  obtain ⟨e, h0, -, he, hsymm⟩ := exists_openPartialHomeomorph_of_bijective_fderiv isOpen_univ
    (contDiff_freeSliceMap (fun k => ρ (FreeGroup.of k)) L w).contDiffOn (Set.mem_univ 0) hbij
  exact ⟨L, w, e, hL', h0, he, hsymm⟩

end Slice

/-! ### The slice chart -/

section Chart

variable {ι : Type*} [Fintype ι]

/-- The slice chart defined by a local inverse of the slice map: let `ρ` send two letters to
matrices that do not commute, let `L` be a left inverse of the orbit map and `w j` words such
that the slice map of `L` and the `w j` at the tuple `A` of `ρ` is a partial homeomorphism `e`
with smooth inverse around `0`.  Then there are an open set `V` of parameters containing the
point `y⁰` of the traces of the `w j` at `ρ`, a smooth family `z` on `V` that vanishes at `y⁰`,
and an open set `O` of tuples, such that for `y` in `V` the tuple `genFamily A (z y)` has the
traces `y` on the words `w j`, sends the two letters to matrices that do not commute and lies
in `O`, and such that every tuple of `O` is conjugate to `genFamily A (z y)` for some `y` in
`V`. -/
theorem exists_freeSliceChart_of_openPartialHomeomorph {n : ℕ}
    (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ) {k l : ι}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k))
    {L : (ι × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} (hL : ∀ x, L (orbitDiff ρ x) = x)
    (w : Fin n → FreeGroup ι)
    (e : OpenPartialHomeomorph (ι × Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin n → ℝ)))
    (h0 : (0 : ι × Fin 3 → ℝ) ∈ e.source)
    (he : ∀ x, e x = freeSliceMap (fun k => ρ (FreeGroup.of k)) L w x)
    (hsymm : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ (V : Set (Fin n → ℝ)) (z : (Fin n → ℝ) → ι × Fin 3 → ℝ)
      (O : Set (ι → specialUnitaryGroup (Fin 2) ℂ)),
      IsOpen V ∧ (fun j => ((ρ (w j)).1.trace).re) ∈ V ∧
      z (fun j => ((ρ (w j)).1.trace).re) = 0 ∧ ContDiffOn ℝ ∞ z V ∧
      (∀ y ∈ V, ∀ j,
        ((wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (w j)).1.trace).re = y j) ∧
      (∀ y ∈ V, wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of k) *
          wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of l) ≠
        wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of l) *
          wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of k)) ∧
      IsOpen O ∧ (∀ y ∈ V, genFamily (fun k => ρ (FreeGroup.of k)) (z y) ∈ O) ∧
      ∀ B ∈ O, ∃ y ∈ V, ∃ h : specialUnitaryGroup (Fin 2) ℂ,
        ∀ j, B j = h * genFamily (fun k => ρ (FreeGroup.of k)) (z y) j * h⁻¹ := by
  set A : ι → specialUnitaryGroup (Fin 2) ℂ := fun k => ρ (FreeGroup.of k) with hA
  set y₀ : Fin n → ℝ := fun j => ((ρ (w j)).1.trace).re with hy₀def
  have he0 : e 0 = (0, y₀) := by rw [he, freeSliceMap_zero ρ L w]
  -- the family of parameters
  have hinc : ContDiff ℝ ∞ (fun y : Fin n → ℝ => ((0 : Fin 3 → ℝ), y)) :=
    contDiff_const.prodMk contDiff_id
  set V₀ : Set (Fin n → ℝ) := (fun y : Fin n → ℝ => ((0 : Fin 3 → ℝ), y)) ⁻¹' e.target
    with hV₀def
  have hV₀ : IsOpen V₀ := e.open_target.preimage hinc.continuous
  set z : (Fin n → ℝ) → ι × Fin 3 → ℝ := fun y => e.symm ((0 : Fin 3 → ℝ), y) with hzdef
  have hz : ContDiffOn ℝ ∞ z V₀ := hsymm.comp hinc.contDiffOn fun y hy => hy
  have hy₀ : y₀ ∈ V₀ := by
    change ((0 : Fin 3 → ℝ), y₀) ∈ e.target
    have h := e.map_source h0
    rwa [he0] at h
  have hz0 : z y₀ = 0 := by
    change e.symm ((0 : Fin 3 → ℝ), y₀) = 0
    have h := e.left_inv h0
    rwa [he0] at h
  have hzsrc : ∀ y ∈ V₀, z y ∈ e.source := fun y hy => e.map_target hy
  have hez : ∀ y ∈ V₀, freeSliceMap A L w (z y) = (0, y) := fun y hy => by
    rw [← he]
    exact e.right_inv hy
  have hslice : ∀ y ∈ V₀,
      L (fun q => su2Coord (su2Curve (fun t => z y (q.1, t)) 1).1 q.2) = 0 :=
    fun y hy => congrArg Prod.fst (hez y hy)
  have htr : ∀ y ∈ V₀, ∀ j, ((wordFamily A (z y) (w j)).1.trace).re = y j :=
    fun y hy j => congrFun (congrArg Prod.snd (hez y hy)) j
  -- the gauge map is a local homeomorphism at `(0, y₀)`
  have hopen₂ : IsOpen (Set.univ ×ˢ V₀ : Set ((Fin 3 → ℝ) × (Fin n → ℝ))) :=
    isOpen_univ.prod hV₀
  have hbij : Function.Bijective (fderiv ℝ (gaugeMap A L z) (0, y₀)) := by
    have hid : ⇑(fderiv ℝ (gaugeMap A L z) (0, y₀)) = id :=
      funext fun v => fderiv_gaugeMap ρ hL hV₀ hz hy₀ hz0 hslice v
    rw [hid]
    exact Function.bijective_id
  obtain ⟨e₂, h0₂, hsrc₂, he₂, -⟩ := exists_openPartialHomeomorph_of_bijective_fderiv hopen₂
    (contDiffOn_gaugeMap A L hz) (a := ((0 : Fin 3 → ℝ), y₀)) ⟨trivial, hy₀⟩ hbij
  -- the tuples near `A`
  set P : Set (ι → specialUnitaryGroup (Fin 2) ℂ) :=
    {B | ∀ j, 0 < ((B j * (A j)⁻¹).1 0 0).re} with hPdef
  have hP : IsOpen P := isOpen_setOf_forall_re_pos A
  set S₁ : Set (ι → specialUnitaryGroup (Fin 2) ℂ) := P ∩ tupleChart A ⁻¹' e.source
    with hS₁def
  have hS₁ : IsOpen S₁ := (continuousOn_tupleChart A).isOpen_inter_preimage hP e.open_source
  have hcw : ∀ v : FreeGroup ι, ContinuousOn (fun y => wordFamily A (z y) v) V₀ :=
    fun v => (continuous_wordFamily_apply A v).comp_continuousOn hz.continuousOn
  -- the domain of the chart
  set V : Set (Fin n → ℝ) :=
    (V₀ ∩ (fun y : Fin n → ℝ => ((0 : Fin 3 → ℝ), y)) ⁻¹' e₂.source) ∩
      (V₀ ∩ (fun y => (wordFamily A (z y) (FreeGroup.of k) * wordFamily A (z y) (FreeGroup.of l),
        wordFamily A (z y) (FreeGroup.of l) * wordFamily A (z y) (FreeGroup.of k))) ⁻¹'
        {p : specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ | p.1 ≠ p.2})
    with hVdef
  have hV : IsOpen V := by
    refine (hV₀.inter (e₂.open_source.preimage (by fun_prop))).inter ?_
    refine (((hcw _).mul (hcw _)).prodMk ((hcw _).mul (hcw _))).isOpen_inter_preimage hV₀ ?_
    exact isOpen_ne_fun continuous_fst continuous_snd
  have hVV₀ : ∀ y ∈ V, y ∈ V₀ := fun y hy => hy.1.1
  have hVsrc : ∀ y ∈ V, ((0 : Fin 3 → ℝ), y) ∈ e₂.source := fun y hy => hy.1.2
  have hVnc : ∀ y ∈ V, wordFamily A (z y) (FreeGroup.of k) * wordFamily A (z y) (FreeGroup.of l) ≠
      wordFamily A (z y) (FreeGroup.of l) * wordFamily A (z y) (FreeGroup.of k) :=
    fun y hy => hy.2.2
  have hw0 : wordFamily A (z y₀) = ρ := by
    rw [hz0]
    exact wordFamily_zero ρ
  have hy₀V : y₀ ∈ V := by
    refine ⟨⟨hy₀, h0₂⟩, hy₀, ?_⟩
    change wordFamily A (z y₀) (FreeGroup.of k) * wordFamily A (z y₀) (FreeGroup.of l) ≠
      wordFamily A (z y₀) (FreeGroup.of l) * wordFamily A (z y₀) (FreeGroup.of k)
    rw [hw0]
    exact hkl
  -- the parameters of the conjugates
  set Q : Set ((Fin 3 → ℝ) × (Fin n → ℝ)) :=
    (e₂.source ∩ conjTuple A z ⁻¹' S₁) ∩ Prod.snd ⁻¹' V with hQdef
  have hQ : IsOpen Q :=
    (((continuousOn_conjTuple A hz.continuousOn).mono hsrc₂).isOpen_inter_preimage
      e₂.open_source hS₁).inter (hV.preimage continuous_snd)
  have hQimg : IsOpen (e₂ '' Q) :=
    e₂.isOpen_image_of_subset_source hQ fun p hp => hp.1.1
  set O : Set (ι → specialUnitaryGroup (Fin 2) ℂ) :=
    S₁ ∩ (fun B => e (tupleChart A B)) ⁻¹' (e₂ '' Q) with hOdef
  have hO : IsOpen O := by
    have hc : ContinuousOn (fun B => e (tupleChart A B)) S₁ :=
      e.continuousOn.comp ((continuousOn_tupleChart A).mono Set.inter_subset_left)
        fun B hB => hB.2
    exact hc.isOpen_inter_preimage hS₁ hQimg
  have hPgen : ∀ x, genFamily A x ∈ P := fun x j => by
    rw [genFamily, mul_inv_cancel_right, su2Curve_one_apply_zero_zero_re]
    exact curveFactor_pos (by positivity) 1
  have hgenO : ∀ y ∈ V, genFamily A (z y) ∈ O := by
    intro y hy
    have hyV₀ := hVV₀ y hy
    have hS : genFamily A (z y) ∈ S₁ := by
      refine ⟨hPgen _, ?_⟩
      change tupleChart A (genFamily A (z y)) ∈ e.source
      rw [tupleChart_genFamily]
      exact hzsrc y hyV₀
    refine ⟨hS, ?_⟩
    change e (tupleChart A (genFamily A (z y))) ∈ e₂ '' Q
    rw [tupleChart_genFamily, he, hez y hyV₀]
    refine ⟨(0, y), ⟨⟨hVsrc y hy, ?_⟩, hy⟩, ?_⟩
    · change conjTuple A z (0, y) ∈ S₁
      rw [conjTuple_zero_left]
      exact hS
    · rw [he₂, gaugeMap_zero_left A L z y (hslice y hyV₀)]
  refine ⟨V, z, O, hV, hy₀V, hz0, hz.mono fun y hy => hVV₀ y hy,
    fun y hy => htr y (hVV₀ y hy), hVnc, hO, hgenO, ?_⟩
  -- a tuple of `O` is conjugate to a tuple of the slice
  intro B hB
  obtain ⟨⟨hBP, hBsrc⟩, p, ⟨⟨hpsrc, hpS⟩, hpV⟩, hpe⟩ := hB
  have hBsrc' : tupleChart A B ∈ e.source := hBsrc
  have hBgen : genFamily A (tupleChart A B) = B := genFamily_tupleChart A hBP
  have hpV' : p.2 ∈ V := hpV
  obtain ⟨hB'P, hB'src⟩ := hpS
  have hB'src' : tupleChart A (conjTuple A z p) ∈ e.source := hB'src
  have hB'gen : genFamily A (tupleChart A (conjTuple A z p)) = conjTuple A z p :=
    genFamily_tupleChart A hB'P
  have hconj : conjTuple A z p = fun j =>
      (su2Curve p.1 1)⁻¹ * genFamily A (z p.2) j * ((su2Curve p.1 1)⁻¹)⁻¹ := by
    funext j
    rw [inv_inv]
    rfl
  have hlift : ∀ v, FreeGroup.lift (conjTuple A z p) v =
      (su2Curve p.1 1)⁻¹ * wordFamily A (z p.2) v * ((su2Curve p.1 1)⁻¹)⁻¹ := by
    intro v
    rw [hconj, lift_conj]
    rfl
  have e2 : e (tupleChart A (conjTuple A z p)) = e₂ p := by
    rw [he, he₂]
    refine Prod.ext ?_ ?_
    · change L (curveCoord (tupleChart A (conjTuple A z p))) =
        L (fun q => su2Coord (conjTuple A z p q.1 * (A q.1)⁻¹).1 q.2)
      refine congrArg L (funext fun q => ?_)
      have h : (fun t : Fin 3 => tupleChart A (conjTuple A z p) (q.1, t)) =
          su2Chart (conjTuple A z p q.1 * (A q.1)⁻¹) := rfl
      rw [curveCoord, h, su2Curve_su2Chart (hB'P q.1)]
    · funext j
      change ((wordFamily A (tupleChart A (conjTuple A z p)) (w j)).1.trace).re = p.2 j
      rw [wordFamily, hB'gen, hlift, trace_conj, htr p.2 (hVV₀ p.2 hpV')]
  have hx : tupleChart A B = tupleChart A (conjTuple A z p) :=
    e.injOn hBsrc' hB'src' (hpe.symm.trans e2.symm)
  have hBeq : B = conjTuple A z p := by rw [← hBgen, hx, hB'gen]
  refine ⟨p.2, hpV', (su2Curve p.1 1)⁻¹, fun j => ?_⟩
  rw [hBeq, hconj]

/-- **The slice chart of a free group.**  Let `ρ` send two letters to matrices that do not
commute, and let `A` be the tuple of the images of the letters, `m` in number.  There are
`3m - 3` words `w j`, an open set `V` of `ℝ^(3m-3)` containing the point `y⁰` of the traces of
the `w j` at `ρ`, a smooth family `z` of parameters on `V` that vanishes at `y⁰`, and an open
set `O` of tuples, such that for `y` in `V` the tuple `genFamily A (z y)` has the traces `y` on
the words `w j`, sends the two letters to matrices that do not commute and lies in `O`, and such
that every tuple of `O` is conjugate to `genFamily A (z y)` for some `y` in `V`. -/
theorem exists_freeSliceChart (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ) {k l : ι}
    (hkl : ρ (FreeGroup.of k) * ρ (FreeGroup.of l) ≠ ρ (FreeGroup.of l) * ρ (FreeGroup.of k)) :
    ∃ (w : Fin (3 * Fintype.card ι - 3) → FreeGroup ι)
      (V : Set (Fin (3 * Fintype.card ι - 3) → ℝ))
      (z : (Fin (3 * Fintype.card ι - 3) → ℝ) → ι × Fin 3 → ℝ)
      (O : Set (ι → specialUnitaryGroup (Fin 2) ℂ)),
      IsOpen V ∧ (fun j => ((ρ (w j)).1.trace).re) ∈ V ∧
      z (fun j => ((ρ (w j)).1.trace).re) = 0 ∧ ContDiffOn ℝ ∞ z V ∧
      (∀ y ∈ V, ∀ j,
        ((wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (w j)).1.trace).re = y j) ∧
      (∀ y ∈ V, wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of k) *
          wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of l) ≠
        wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of l) *
          wordFamily (fun k => ρ (FreeGroup.of k)) (z y) (FreeGroup.of k)) ∧
      IsOpen O ∧ (∀ y ∈ V, genFamily (fun k => ρ (FreeGroup.of k)) (z y) ∈ O) ∧
      ∀ B ∈ O, ∃ y ∈ V, ∃ h : specialUnitaryGroup (Fin 2) ℂ,
        ∀ j, B j = h * genFamily (fun k => ρ (FreeGroup.of k)) (z y) j * h⁻¹ := by
  obtain ⟨L, w, e, hL, h0, he, hsymm⟩ := exists_freeSliceMap_openPartialHomeomorph ρ hkl
  exact ⟨w, exists_freeSliceChart_of_openPartialHomeomorph ρ hkl hL w e h0 he hsymm⟩

end Chart

/-! ### Groups with a free basis -/

section Basis

variable {ι : Type*} {G : Type*} [Group G]

/-- An irreducible representation of a group with a free basis sends two elements of the basis
to matrices that do not commute. -/
theorem exists_not_commute_of_freeGroupBasis (x : FreeGroupBasis ι G)
    {ρ : G →* specialUnitaryGroup (Fin 2) ℂ} (h : IsIrreducible ρ) :
    ∃ k l : ι, ρ (x k) * ρ (x l) ≠ ρ (x l) * ρ (x k) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 h
  set φ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ := ρ.comp x.repr.symm.toMonoidHom
    with hφ
  have hφof : ∀ k, φ (FreeGroup.of k) = ρ (x k) := fun k => rfl
  have hφr : ∀ γ : G, φ (x.repr γ) = ρ γ := fun γ => by simp [hφ]
  have h1 : ∀ (u : FreeGroup ι) (k : ι), φ (FreeGroup.of k) * φ u = φ u * φ (FreeGroup.of k) := by
    intro u k
    refine commute_map_freeGroup φ _ (fun l => ?_) u
    rw [hφof, hφof]
    exact hcon k l
  apply hne
  rw [← hφr γ, ← hφr δ]
  exact commute_map_freeGroup φ _ (fun k => (h1 (x.repr γ) k).symm) (x.repr δ)

variable [Fintype ι]

attribute [local instance] homTopology

/-- **Charts by trace functions for a free group.**  Let `G` have a free basis with `m`
elements and let `ρ₀` be an irreducible representation of `G` in `SU(2)`.  There is a chart by
`3m - 3` trace functions whose image contains the class of `ρ₀`: a smooth family of irreducible
representations, with parameter in an open subset of `ℝ^(3m-3)`, on which `3m - 3` trace
functions are the coordinates of the parameter and whose classes form an open subset of the
representation space. -/
theorem exists_traceChart_of_freeGroupBasis (x : FreeGroupBasis ι G)
    {ρ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (h₀ : IsIrreducible ρ₀) :
    ∃ c : TraceChart G (3 * Fintype.card ι - 3), RepSpace.mk ρ₀ ∈ c.image := by
  set π : FreeGroup ι →* G := x.repr.symm.toMonoidHom with hπ
  set ρF : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ := ρ₀.comp π with hρF
  have hπof : ∀ k, π (FreeGroup.of k) = x k := fun k => rfl
  have hπr : ∀ δ : G, π (x.repr δ) = δ := fun δ => by simp [hπ]
  obtain ⟨k, l, hkl⟩ := exists_not_commute_of_freeGroupBasis x h₀
  have hkl' : ρF (FreeGroup.of k) * ρF (FreeGroup.of l) ≠
      ρF (FreeGroup.of l) * ρF (FreeGroup.of k) := hkl
  obtain ⟨w, V', z, O, hV', hy₀, hz0, hz, htr, hnc, hO, hgenO, hconj⟩ :=
    exists_freeSliceChart ρF hkl'
  set A : ι → specialUnitaryGroup (Fin 2) ℂ := fun k => ρF (FreeGroup.of k) with hA
  have hAρ : ∀ k, A k = ρ₀ (x k) := fun k => rfl
  set e := EuclideanSpace.equiv (Fin (3 * Fintype.card ι - 3)) ℝ with he
  set σ : EuclideanSpace ℝ (Fin (3 * Fintype.card ι - 3)) →
      G →* specialUnitaryGroup (Fin 2) ℂ :=
    fun y => (wordFamily A (z (e y))).comp x.repr.toMonoidHom with hσ
  have hσπ : ∀ y v, σ y (π v) = wordFamily A (z (e y)) v := fun y v => by simp [hσ, hπ]
  have hσgen : ∀ y k, σ y (x k) = genFamily A (z (e y)) k := by
    intro y k
    have h := hσπ y (FreeGroup.of k)
    simpa [hπof, wordFamily] using h
  refine ⟨⟨e ⁻¹' V', σ, fun j => π (w j), hV'.preimage e.continuous, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro δ p q
    have h1 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (3 * Fintype.card ι - 3)) =>
        (wordFamily A (z (e y)) (x.repr δ)).1 p q) (e ⁻¹' V') :=
      (contDiff_wordFamily A (x.repr δ) p q).comp_contDiffOn
        (hz.comp e.contDiff.contDiffOn fun y hy => hy)
    refine h1.congr fun y _ => ?_
    rw [← hσπ y, hπr]
  · intro y hy
    refine (forall_invariant_iff_exists_not_commute _).2
      ⟨π (FreeGroup.of k), π (FreeGroup.of l), ?_⟩
    rw [hσπ, hσπ]
    exact hnc (e y) hy
  · intro y hy j
    rw [hσπ, htr (e y) hy]
    rfl
  · set U : Set (G →* specialUnitaryGroup (Fin 2) ℂ) :=
      (fun ρ : G →* specialUnitaryGroup (Fin 2) ℂ => fun k => ρ (x k)) ⁻¹' O with hU
    have hUo : IsOpen U := hO.preimage (continuous_pi fun k => continuous_hom_apply _)
    have hN : {c : RepSpace G | ∃ y ∈ e ⁻¹' V', c = RepSpace.mk (σ y)} = RepSpace.mk '' U := by
      ext c
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨σ y, ?_, rfl⟩
        change (fun k => σ y (x k)) ∈ O
        have h : (fun k => σ y (x k)) = genFamily A (z (e y)) := funext (hσgen y)
        rw [h]
        exact hgenO (e y) hy
      · rintro ⟨ρ, hρ, rfl⟩
        have hρO : (fun k => ρ (x k)) ∈ O := hρ
        obtain ⟨y', hy', h, hh⟩ := hconj _ hρO
        have hy'' : e (e.symm y') ∈ V' := by simpa using hy'
        refine ⟨e.symm y', hy'', ?_⟩
        refine (Quotient.sound (s := conjSetoid G) ⟨h, ?_⟩).symm
        refine x.ext_hom _ _ fun k => ?_
        change h * σ (e.symm y') (x k) * h⁻¹ = ρ (x k)
        rw [hσgen, hh k]
        simp
    rw [hN]
    exact isOpenMap_repSpaceMk U hUo
  · have hy₀' : e (e.symm (fun j => ((ρF (w j)).1.trace).re)) ∈ V' := by simpa using hy₀
    refine ⟨e.symm (fun j => ((ρF (w j)).1.trace).re), hy₀', congrArg RepSpace.mk ?_⟩
    refine x.ext_hom _ _ fun k => ?_
    change ρ₀ (x k) = σ _ (x k)
    rw [hσgen, ContinuousLinearEquiv.apply_symm_apply, hz0, genFamily_zero, hAρ]

/-- **The irreducible locus of a free group is a smooth manifold.**  For a group `G` with a
free basis of `m` elements, the irreducible locus of the representation space of `G` is a smooth
manifold of dimension `3m - 3` on which the trace functions are smooth and serve as local
coordinates. -/
theorem hasTraceCharts_of_freeGroupBasis (x : FreeGroupBasis ι G) :
    HasTraceCharts G (3 * Fintype.card ι - 3) := by
  refine hasTraceCharts_of_forall_exists_traceChart fun c hc => ?_
  obtain ⟨ρ₀, rfl, h₀⟩ := hc
  exact exists_traceChart_of_freeGroupBasis x h₀

/-- For a group `G` with a free basis `x 0, …, x (g - 1)`, the group of a handlebody of genus
`g`, the irreducible locus of the representation space of `G` is a smooth manifold of dimension
`3 g - 3` in trace coordinates. -/
theorem hasTraceCharts_of_freeGroupBasis_fin {g : ℕ} (x : FreeGroupBasis (Fin g) G) :
    HasTraceCharts G (3 * g - 3) := by
  have h := hasTraceCharts_of_freeGroupBasis x
  rwa [Fintype.card_fin] at h

end Basis

end SU2Rep
