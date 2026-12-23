import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Edges
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Walls
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.RegularIdealTetrahedron
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The covolume of the figure-eight group

The figure-eight group acts freely and properly discontinuously. The open cells of the two regular
ideal tetrahedra form a fundamental domain, so its covolume is twice the volume of the regular
ideal tetrahedron.
-/

noncomputable section

open MeasureTheory Set
open scoped Pointwise MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The image of a matrix under the action on hyperbolic space. -/
theorem toIsometry_apply (g : SL(2, EisensteinInt)) (p : UpperHalfSpace3) :
    toIsometry g p = toSL g • p := rfl

/-- The figure-eight group acts properly discontinuously. -/
theorem properlyDiscontinuous_figureEightGroup :
    ProperlyDiscontinuousSMul figureEightGroup UpperHalfSpace3 := by
  refine properlyDiscontinuous_of_finite_balls (φ := toComplex)
    (fun B => by simpa [normSq_toComplex] using finite_norm_le B) ?_
  rw [← map_riley]
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g, rfl⟩

/-- Each element of the figure-eight group comes from Riley's group. -/
theorem exists_riley_of_mem {γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hγ : γ ∈ figureEightGroup) :
    ∃ g ∈ riley, toIsometry g = γ := by
  rw [← map_riley] at hγ
  exact Subgroup.mem_map.1 hγ

/-- The figure-eight group acts freely. -/
theorem figureEightGroup_free (γ : figureEightGroup) (p : UpperHalfSpace3) (h : γ • p = p) :
    γ = 1 := by
  obtain ⟨g, hg, hgγ⟩ := exists_riley_of_mem γ.2
  refine Subtype.ext ?_
  change (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) = 1
  have hfix : toSL g • p = p := by
    rw [← toIsometry_apply, hgγ]
    exact h
  rw [← hgγ]
  rcases eq_one_or_neg_one_of_smul_eq hg hfix with rfl | rfl
  · exact map_one _
  · exact toIsometry_neg_one

/-- The figure-eight group uniformizes its orbit space. -/
theorem isUniformizingGroup_figureEightGroup :
    IsUniformizingGroup figureEightGroup
      (MulAction.orbitRel.Quotient figureEightGroup UpperHalfSpace3) :=
  ⟨properlyDiscontinuous_figureEightGroup, figureEightGroup_free, ⟨Homeomorph.refl _⟩⟩

/-- The square root of the rotation and stretch that makes a tetrahedron's base the triangle
with vertices `-1`, `1/2 ± i √3/2`. -/
theorem exists_frameRoot (i : Fin 2) : ∃ a : ℂ,
    a ^ 2 = (![1 - omegaComplex, -1 - 2 * omegaComplex] : Fin 2 → ℂ) i :=
  IsAlgClosed.exists_pow_nat_eq _ two_pos

/-- The isometry that puts a tetrahedron in standard position. -/
def frame (i : Fin 2) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (dilationMatrix (Units.mk0 (exists_frameRoot i).choose (by
    intro h
    have hs := (exists_frameRoot i).choose_spec
    rw [h] at hs
    have := congrArg Complex.re hs
    have := congrArg Complex.im hs
    fin_cases i <;> simp [omegaComplex] at *)) *
    translationMatrix (-((![2 + omegaComplex, 1 + 2 * omegaComplex] : Fin 2 → ℂ) i / 3)))

/-- The horizontal coordinate of the frame. -/
theorem frame_base (i : Fin 2) (p : UpperHalfSpace3) :
    (frame i p).base = (![1 - omegaComplex, -1 - 2 * omegaComplex] : Fin 2 → ℂ) i *
      (p.base - (![2 + omegaComplex, 1 + 2 * omegaComplex] : Fin 2 → ℂ) i / 3) := by
  simp only [frame, toIsometryEquiv_apply, mul_smul, dilationMatrix_smul_base, Units.val_mk0,
    (exists_frameRoot i).choose_spec, translationMatrix_smul_base]
  ring

/-- The height of the frame. -/
theorem frame_height (i : Fin 2) (p : UpperHalfSpace3) : (frame i p).height = √3 * p.height := by
  simp only [frame, toIsometryEquiv_apply, mul_smul, dilationMatrix_smul_height,
    translationMatrix_smul_height, Units.val_mk0]
  congr 1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := congrArg Complex.normSq (exists_frameRoot i).choose_spec
  rw [map_pow] at h
  have h3' : Complex.normSq ((![1 - omegaComplex, -1 - 2 * omegaComplex] : Fin 2 → ℂ) i) = 3 := by
    fin_cases i <;> simp [omegaComplex, Complex.normSq_apply] <;> linarith
  rw [h3'] at h
  rw [← Real.sqrt_sq (Complex.normSq_nonneg (exists_frameRoot i).choose), h]

/-- In standard position both tetrahedra are given by the same formulas in the weights. -/
theorem frame_develop (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u) :
    (frame i (develop i u)).base.re = (u 2 + u 3 - 2 * u 1) / (2 * (u 1 + u 2 + u 3)) ∧
      (frame i (develop i u)).base.im = √3 * (u 3 - u 2) / (2 * (u 1 + u 2 + u 3)) ∧
      (frame i (develop i u)).height = √3 * (√(pairSum u) / (u 1 + u 2 + u 3)) := by
  obtain ⟨hd, hc⟩ := hu.pos
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hC : (u 1 + u 2 + u 3 : ℝ) ≠ 0 := hc.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [frame_base, develop, dif_pos ⟨hd, hc⟩]
    fin_cases i <;>
      simp [Fin.sum_univ_four, vertex, omegaComplex, toComplex_re, toComplex_im,
        -Complex.ofReal_add, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
      field_simp <;> grind
  · rw [frame_base, develop, dif_pos ⟨hd, hc⟩]
    fin_cases i <;>
      simp [Fin.sum_univ_four, vertex, omegaComplex, toComplex_re, toComplex_im,
        -Complex.ofReal_add, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
      field_simp <;> grind
  · rw [frame_height, develop, dif_pos ⟨hd, hc⟩]

/-- The distance to the origin in standard position exceeds one by the weight at infinity. -/
theorem frame_develop_sphere (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u) :
    (frame i (develop i u)).base.re ^ 2 + (frame i (develop i u)).base.im ^ 2 +
      (frame i (develop i u)).height ^ 2 = 1 + 3 * u 0 / (u 1 + u 2 + u 3) := by
  obtain ⟨hd, hc⟩ := hu.pos
  obtain ⟨e1, e2, e3⟩ := frame_develop i hu
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hC : (u 1 + u 2 + u 3 : ℝ) ≠ 0 := hc.ne'
  rw [e1, e2, e3]
  simp only [div_pow, mul_pow, h3, Real.sq_sqrt hd.le]
  simp only [pairSum]
  field_simp
  ring

/-- The open cell of a tetrahedron. -/
def openCell (i : Fin 2) : Set UpperHalfSpace3 := frame i ⁻¹' regularIdealTetrahedron

/-- The open cell consists of the points with positive weights. -/
theorem mem_openCell_iff (i : Fin 2) (p : UpperHalfSpace3) :
    p ∈ openCell i ↔ ∃ u, IsWeight u ∧ (∀ k, 0 < u k) ∧ develop i u = p := by
  constructor
  · intro hp
    set q := frame i p with hq
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩ :
        (q.base.re ∈ Ioo (-1) (1 / 2) ∧ q.base.im ∈ Ioo (-((q.base.re + 1) / √3))
          ((q.base.re + 1) / √3) ∧ 1 < q.base.re ^ 2 + q.base.im ^ 2 + q.height ^ 2) := hp
    set x := q.base.re
    set y := q.base.im
    have h3p : 0 < √3 := by positivity
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    set w : Fin 4 → ℝ := ![(x ^ 2 + y ^ 2 + q.height ^ 2 - 1) / 3, 2 / 3 * (1 / 2 - x),
      ((x + 1) / √3 - y) / √3, ((x + 1) / √3 + y) / √3] with hw
    have hC : w 1 + w 2 + w 3 = 1 := by
      simp [hw]
      field_simp
      linear_combination (-2 - 2 * x) * h3
    have hw0 : ∀ k, 0 < w k := by
      intro k
      fin_cases k <;> simp [hw]
      · linarith
      · linarith
      · exact hy2
      · linarith
    have hsum : ∑ k, w k = 1 + w 0 := by
      rw [Fin.sum_univ_four]; linarith
    have hpos : (0 : ℝ) < 1 + w 0 := by linarith [hw0 0]
    have hu : IsWeight fun k => w k / (1 + w 0) := by
      refine ⟨fun k => (div_pos (hw0 k) hpos).le, ?_, fun k hk => ?_⟩
      · rw [← Finset.sum_div, hsum, div_self hpos.ne']
      · rw [div_eq_one_iff_eq hpos.ne'] at hk
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk <;>
          linarith [hw0 0, hw0 1, hw0 2, hw0 3]
    refine ⟨fun k => w k / (1 + w 0), hu, fun k => div_pos (hw0 k) hpos, ?_⟩
    obtain ⟨e1, e2, e3⟩ := frame_develop i hu
    have e4 := frame_develop_sphere i hu
    have hC' : w 1 / (1 + w 0) + w 2 / (1 + w 0) + w 3 / (1 + w 0) = 1 / (1 + w 0) := by
      rw [← add_div, ← add_div, hC]
    rw [hC'] at e1 e2 e4
    have ex : (frame i (develop i fun k => w k / (1 + w 0))).base.re = x := by
      rw [e1]
      field_simp
      simp [hw]
      field_simp
      grind
    have ey : (frame i (develop i fun k => w k / (1 + w 0))).base.im = y := by
      rw [e2]
      field_simp
      simp [hw]
      field_simp
      grind
    refine (frame i).injective ?_
    rw [← hq]
    ext1
    · exact Complex.ext ex ey
    · rw [ex, ey] at e4
      refine (pow_left_inj₀ (frame i _).height_pos.le q.height_pos.le two_ne_zero).1 ?_
      have : 3 * (w 0 / (1 + w 0)) / (1 / (1 + w 0)) = x ^ 2 + y ^ 2 + q.height ^ 2 - 1 := by
        simp [hw]
        field_simp
        rw [mul_div_assoc, div_self (by nlinarith), mul_one]
      linarith
  · rintro ⟨u, hu, hpos, rfl⟩
    obtain ⟨e1, e2, -⟩ := frame_develop i hu
    have e4 := frame_develop_sphere i hu
    obtain ⟨-, hc⟩ := hu.pos
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3p : 0 < √3 := by positivity
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [e1, lt_div_iff₀ (by positivity)]; linarith [hpos 1, hpos 2, hpos 3]
    · rw [e1, div_lt_iff₀ (by positivity)]; linarith [hpos 1]
    · rw [e1, e2, neg_lt, ← sub_pos]
      field_simp
      nlinarith [hpos 2, hpos 3, mul_pos hc h3p]
    · rw [e1, e2, ← sub_pos]
      field_simp
      nlinarith [hpos 2, hpos 3, mul_pos hc h3p]
    · rw [e4]
      linarith [div_pos (mul_pos three_pos (hpos 0)) hc]

/-- The coordinate `x` of Euclidean three-space. -/
def coordX : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The coordinate `y` of Euclidean three-space. -/
def coordY : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1

/-- Walls of the standard tetrahedron: three vertical planes and the unit sphere. -/
def walls : Set UpperHalfSpace3 :=
  toEuclidean ⁻¹' ({v | coordX v = 1 / 2} ∪ {v | (√3 • coordY - coordX) v = 1} ∪
    {v | (√3 • coordY + coordX) v = -1} ∪ Metric.sphere 0 1)

/-- The walls are closed. -/
theorem measurableSet_walls : MeasurableSet walls := by
  refine (measurableEmbedding_toEuclidean.measurable ?_)
  refine (((IsClosed.union ?_ ?_).union ?_).union Metric.isClosed_sphere).measurableSet <;>
    exact isClosed_eq (ContinuousLinearMap.continuous _) continuous_const

/-- The walls have measure zero. -/
theorem hyperbolicMeasure_walls : hyperbolicMeasure walls = 0 := by
  rw [hyperbolicMeasure_apply measurableSet_walls]
  refine setLIntegral_measure_zero _ _ (measure_mono_null (image_preimage_subset _ _) ?_)
  refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_)
    (Measure.addHaar_sphere volume 0 1)
  · exact IdealTetrahedron.volume_level_eq_zero _ (w := EuclideanSpace.single 0 1)
      (by simp [coordX]) _
  · exact IdealTetrahedron.volume_level_eq_zero _ (w := EuclideanSpace.single 0 1)
      (by simp [coordX, coordY]) _
  · exact IdealTetrahedron.volume_level_eq_zero _ (w := EuclideanSpace.single 0 1)
      (by simp [coordX, coordY]) _

/-- A point with a weight zero lies on a wall. -/
theorem frame_develop_mem_walls (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u) {k : Fin 4}
    (hk : u k = 0) : frame i (develop i u) ∈ walls := by
  obtain ⟨e1, e2, -⟩ := frame_develop i hu
  have e4 := frame_develop_sphere i hu
  obtain ⟨-, hc⟩ := hu.pos
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  set q := frame i (develop i u)
  have h0 : q.toEuclidean 0 = q.base.re := rfl
  have h1 : q.toEuclidean 1 = q.base.im := rfl
  fin_cases k <;> simp at hk
  · refine Or.inr (mem_sphere_zero_iff_norm.2 ?_)
    rw [← pow_left_inj₀ (_root_.norm_nonneg _) zero_le_one two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    rw [hk] at e4
    simpa [h0, h1, show q.toEuclidean 2 = q.height from rfl] using e4
  · refine Or.inl (Or.inl (Or.inl ?_))
    show q.toEuclidean 0 = 1 / 2
    rw [h0, e1, hk]
    rw [hk, zero_add] at hc
    field_simp
    ring_nf
    rw [← add_mul, mul_inv_cancel₀ hc.ne']
  · refine Or.inl (Or.inl (Or.inr ?_))
    show √3 * q.toEuclidean 1 - q.toEuclidean 0 = 1
    rw [h0, h1, e1, e2, hk]
    field_simp
    grind
  · refine Or.inl (Or.inr ?_)
    show √3 * q.toEuclidean 1 + q.toEuclidean 0 = -1
    rw [h0, h1, e1, e2, hk]
    field_simp
    grind

/-- The two open cells form a fundamental domain. -/
theorem isFundamentalDomain_openCells :
    IsFundamentalDomain figureEightGroup (openCell 0 ∪ openCell 1) hyperbolicMeasure := by
  have := isUniformizingGroup_figureEightGroup.countable
  have hm : ∀ i, MeasurableSet (openCell i) := fun i =>
    (isOpen_regularIdealTetrahedron.preimage (frame i).continuous).measurableSet
  refine IsFundamentalDomain.mk'' ((hm 0).union (hm 1)).nullMeasurableSet ?_ ?_ fun γ =>
    (measurePreserving_isometryEquiv γ.1).quasiMeasurePreserving
  · have hnull : hyperbolicMeasure
        (⋃ γ : figureEightGroup, ⋃ i : Fin 2, (fun x => frame i (γ • x)) ⁻¹' walls) = 0 := by
      refine measure_iUnion_null fun γ => measure_iUnion_null fun i => ?_
      change hyperbolicMeasure ((frame i ∘ γ.1) ⁻¹' walls) = 0
      rw [((measurePreserving_isometryEquiv (frame i)).comp
        (measurePreserving_isometryEquiv γ.1)).measure_preimage
            measurableSet_walls.nullMeasurableSet,
        hyperbolicMeasure_walls]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    obtain ⟨g, hg, i, u, hu, hx'⟩ := exists_mem_develop x
    have hmem : toIsometry g⁻¹ ∈ figureEightGroup :=
      map_riley ▸ Subgroup.mem_map_of_mem _ (inv_mem hg)
    have hback : (⟨_, hmem⟩ : figureEightGroup) • x = develop i u := by
      change toSL g⁻¹ • x = _
      rw [← hx', map_inv, inv_smul_smul]
    by_cases hall : ∀ k, 0 < u k
    · refine ⟨⟨_, hmem⟩, ?_⟩
      rw [hback]
      have := (mem_openCell_iff i (develop i u)).2 ⟨u, hu, hall, rfl⟩
      fin_cases i
      exacts [Or.inl this, Or.inr this]
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      refine absurd (mem_iUnion.2 ⟨⟨_, hmem⟩, mem_iUnion.2 ⟨i, ?_⟩⟩) hx
      rw [mem_preimage, hback]
      exact frame_develop_mem_walls i hu (le_antisymm hk (hu.nonneg k))
  · intro γ hγ
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun x hx hx₂ => hγ ?_)
    obtain ⟨y, hy, rfl⟩ := hx
    have cell : ∀ z ∈ openCell 0 ∪ openCell 1, ∃ i u, IsWeight u ∧ (∀ k, u k ≠ 0) ∧
        develop i u = z := by
      rintro z (hz | hz) <;> obtain ⟨u, hu, hpos, rfl⟩ := (mem_openCell_iff _ z).1 hz
      exacts [⟨0, u, hu, fun k => (hpos k).ne', rfl⟩, ⟨1, u, hu, fun k => (hpos k).ne', rfl⟩]
    obtain ⟨i, u, hu, hpos, rfl⟩ := cell y hy
    obtain ⟨j, u', hu', -, hj⟩ := cell _ hx₂
    obtain ⟨g, hg, hgγ⟩ := exists_riley_of_mem γ.2
    have hmove : toSL g • develop i u = develop j u' := by
      rw [hj, ← toIsometry_apply, hgγ]
      rfl
    refine Subtype.ext ?_
    change (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) = 1
    rw [← hgγ]
    rcases (eq_of_smul_develop_of_pos hg hu hu' hpos hmove).2.1 with rfl | rfl
    exacts [map_one _, toIsometry_neg_one]

/-- The volume of the regular ideal tetrahedron is not negative. -/
theorem tetrahedronVolume_nonneg : 0 ≤ regularIdealTetrahedronVolume := by
  have := lobachevsky_pos (θ := Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
  unfold regularIdealTetrahedronVolume
  linarith

/-- The two cells have measure twice the volume of the regular ideal tetrahedron. -/
theorem hyperbolicMeasure_openCells :
    hyperbolicMeasure (openCell 0 ∪ openCell 1) =
      ENNReal.ofReal (2 * regularIdealTetrahedronVolume) := by
  have hone : ∀ i, hyperbolicMeasure (openCell i) = ENNReal.ofReal regularIdealTetrahedronVolume :=
    fun i => by
      rw [openCell, (measurePreserving_isometryEquiv (frame i)).measure_preimage
        isOpen_regularIdealTetrahedron.measurableSet.nullMeasurableSet,
        hyperbolicMeasure_regularIdealTetrahedron]
  have hdisj : Disjoint (openCell 0) (openCell 1) := by
    refine Set.disjoint_left.2 fun x h0 h1 => ?_
    obtain ⟨u, hu, hpos, rfl⟩ := (mem_openCell_iff 0 x).1 h0
    obtain ⟨u', hu', -, h'⟩ := (mem_openCell_iff 1 _).1 h1
    exact absurd (eq_of_smul_develop_of_pos (one_mem riley) hu hu' (fun k => (hpos k).ne')
      (by rw [map_one, one_smul, h'])).1 (by decide)
  rw [measure_union hdisj
    (isOpen_regularIdealTetrahedron.preimage (frame 1).continuous).measurableSet, hone, hone,
    two_mul, ENNReal.ofReal_add] <;>
    exact tetrahedronVolume_nonneg

/-- The quotient by the figure-eight group has volume twice that of the regular ideal
tetrahedron, that is `6 Λ(π/3)`. -/
theorem hasHyperbolicVolume_quotient :
    HasHyperbolicVolume (MulAction.orbitRel.Quotient figureEightGroup UpperHalfSpace3)
      (2 * regularIdealTetrahedronVolume) :=
  ⟨mul_nonneg zero_le_two tetrahedronVolume_nonneg, figureEightGroup,
    isUniformizingGroup_figureEightGroup, _, isFundamentalDomain_openCells,
    hyperbolicMeasure_openCells⟩

end Canon.UpperHalfSpace3.FigureEight
