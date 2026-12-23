import Canon.Other.Proofs.Lemmas.Analysis.RadialTail
import Canon.Other.Proofs.Lemmas.Manifold.ArcEndStraightening
import Canon.Other.Proofs.Lemmas.Manifold.EuclideanPlane
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Straightening the ends of disjoint arcs at the boundary

Finitely many arcs of a surface, without common points and smooth in the interior, that tend to
points of the boundary at the time one, are changed near that time to arcs that are smooth up to
the end, still without common points, transversal to the boundary and with different directions,
and homotopic to the given ones with ends fixed. They meet a given compact set of interior points
only where the given arcs did.

## Main result

* `Canon.exists_straightenedEnds`.
-/

noncomputable section

open Set Filter Function MeasureTheory Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The arcs `g` are the arcs `h` on `[a, 1)` with straightened ends at the time one, with no new
point in `C`. -/
structure StraightenedEnds {K : Type*} (h : K → ℝ → M) (a : ℝ) (C : Set M) (g : K → ℝ → M) :
    Prop where
  eqOn : ∀ k, ∃ T ∈ Ioo a 1, EqOn (g k) (h k) (Iic T)
  apply_one : ∀ k, g k 1 = h k 1
  contMDiffOn : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (g k) (Ioc a 1)
  velocity_ne_zero : ∀ k, ∀ t ∈ Ioc a 1,
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g k) (Ioc a 1) t (1 : ℝ) ≠ 0
  velocity_transversal : ∀ k,
    (show EuclideanPlane from mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g k) (Ioc a 1) 1 (1 : ℝ)) 0 ≠ 0
  velocity_distinct : ∀ k j, h k 1 = h j 1 → k ≠ j → ∀ r : ℝ, 0 < r →
    (show EuclideanPlane from mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g k) (Ioc a 1) 1 (1 : ℝ)) ≠
      r • (show EuclideanPlane from mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g j) (Ioc a 1) 1 (1 : ℝ))
  isInteriorPoint : ∀ k, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (g k t)
  injective : ∀ k j, ∀ t ∈ Ico a 1, ∀ s ∈ Ico a 1, g k t = g j s → k = j ∧ t = s
  apply_eq_of_mem : ∀ k, ∀ t ∈ Ico a 1, g k t ∈ C → g k t = h k t
  homotopic : ∀ k, ∃ H : ℝ × ℝ → M, ContinuousOn H (Icc 0 1 ×ˢ Icc a 1) ∧
    (∀ t ∈ Icc a 1, H (0, t) = h k t ∧ H (1, t) = g k t) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = h k a ∧ H (s, 1) = h k 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (H (s, t))

/-- The chart at the limit of an arc, centred there. -/
def endChart (h : ℝ → M) (x : M) : EuclideanPlane :=
  extChartAt (𝓡∂ 2) (h 1) x - extChartAt (𝓡∂ 2) (h 1) (h 1)

/-- The point with given centred coordinates at the limit of an arc. -/
def endPoint (h : ℝ → M) (v : EuclideanPlane) : M :=
  (extChartAt (𝓡∂ 2) (h 1)).symm (extChartAt (𝓡∂ 2) (h 1) (h 1) + v)

variable {K : Type*} {h : K → ℝ → M} {a : ℝ}

@[simp] lemma endChart_self (h : ℝ → M) : endChart h (h 1) = 0 := sub_self _

@[simp] lemma endPoint_zero (h : ℝ → M) : endPoint h 0 = h 1 := by
  rw [endPoint, add_zero]; exact extChartAt_to_inv _

lemma endPoint_endChart {h : ℝ → M} {x : M} (hx : x ∈ (extChartAt (𝓡∂ 2) (h 1)).source) :
    endPoint h (endChart h x) = x := by
  rw [endPoint, endChart, add_sub_cancel]; exact (extChartAt (𝓡∂ 2) (h 1)).left_inv hx

lemma endChart_endPoint {h : ℝ → M} {v : EuclideanPlane}
    (hv : extChartAt (𝓡∂ 2) (h 1) (h 1) + v ∈ (extChartAt (𝓡∂ 2) (h 1)).target) :
    endPoint h v ∈ (extChartAt (𝓡∂ 2) (h 1)).source ∧ endChart h (endPoint h v) = v := by
  refine ⟨(extChartAt (𝓡∂ 2) (h 1)).map_target hv, ?_⟩
  rw [endChart, endPoint, (extChartAt (𝓡∂ 2) (h 1)).right_inv hv, add_sub_cancel_left]

lemma extChartAt_apply_zero_of_isBoundaryPoint {x : M} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    extChartAt (𝓡∂ 2) x x 0 = 0 := by
  have h' : extChartAt (𝓡∂ 2) x x ∈ frontier (range (𝓡∂ 2)) := hx
  rw [range_modelWithCornersEuclideanHalfSpace, frontier_halfSpace 2 0 0] at h'
  exact h'.symm

/-- In centred coordinates at a boundary point interior points have positive first coordinate. -/
lemma isInteriorPoint_iff_endChart [IsManifold (𝓡∂ 2) ∞ M] {h : ℝ → M}
    (hp : (𝓡∂ 2).IsBoundaryPoint (h 1)) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ 2) (h 1)).source) :
    (𝓡∂ 2).IsInteriorPoint x ↔ 0 < endChart h x 0 := by
  rw [Skein.isInteriorPoint_iff_extChartAt hx, interior_range_modelWithCornersEuclideanHalfSpace,
    mem_ofPred_eq, endChart, PiLp.sub_apply, extChartAt_apply_zero_of_isBoundaryPoint hp, sub_zero]

/-- The point with given centred coordinates is interior when the first is positive. -/
lemma isInteriorPoint_endPoint_iff [IsManifold (𝓡∂ 2) ∞ M] {h : ℝ → M}
    (hp : (𝓡∂ 2).IsBoundaryPoint (h 1)) {v : EuclideanPlane}
    (hv : extChartAt (𝓡∂ 2) (h 1) (h 1) + v ∈ (extChartAt (𝓡∂ 2) (h 1)).target) :
    (𝓡∂ 2).IsInteriorPoint (endPoint h v) ↔ 0 < v 0 := by
  obtain ⟨h1, h2⟩ := endChart_endPoint hv
  rw [isInteriorPoint_iff_endChart hp h1, h2]

/-- Arcs `h` read near their ends in the charts there, with radial tails: `γ k` is the tail of
`h k` in centred coordinates, followed from the time `T k`. -/
structure EndTails (h : K → ℝ → M) (a : ℝ) (C : Set M) (α T : K → ℝ)
    (γ : K → ℝ → EuclideanPlane) : Prop where
  α_mem : ∀ k, a < α k
  T_mem : ∀ k, T k ∈ Ioo (α k) 1
  mem_source : ∀ k, ∀ t ∈ Icc (α k) 1, h k t ∈ (extChartAt (𝓡∂ 2) (h k 1)).source
  contDiffOn : ∀ k, ContDiffOn ℝ ∞ (γ k) (Ioi (α k))
  eq_chart : ∀ k, ∀ t ∈ Ioc (α k) (T k), γ k t = endChart (h k) (h k t)
  apply_one : ∀ k, γ k 1 = 0
  deriv_ne_zero : ∀ k, ∀ t ∈ Ioc (α k) 1, deriv (γ k) t ≠ 0
  mix_mem : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (T k) 1,
    extChartAt (𝓡∂ 2) (h k 1) (h k 1) + ((1 - s) • endChart (h k) (h k t) + s • γ k t) ∈
      (extChartAt (𝓡∂ 2) (h k 1)).target
  pos : ∀ k, ∀ t ∈ Ico (T k) 1, 0 < γ k t 0
  ne_old : ∀ k j, ∀ t ∈ Ioo (T k) 1, ∀ s ∈ Ico a 1, s ≤ T j →
    endPoint (h k) (γ k t) ≠ h j s
  notMem : ∀ k, ∀ t ∈ Ioo (T k) 1, endPoint (h k) (γ k t) ∉ C
  injective : ∀ k j, ∀ t ∈ Ioo (T k) 1, ∀ s ∈ Ioo (T j) 1,
    endPoint (h k) (γ k t) = endPoint (h j) (γ j s) → k = j ∧ t = s
  end_transversal : ∀ k, deriv (γ k) 1 0 ≠ 0
  end_distinct : ∀ k j, h k 1 = h j 1 → k ≠ j → ∀ r : ℝ, 0 < r →
    deriv (γ k) 1 ≠ r • deriv (γ j) 1

/-- The arc `h` up to the time `T`, then the tail with coordinates `γ`. -/
def withTail (h : ℝ → M) (T : ℝ) (γ : ℝ → EuclideanPlane) (t : ℝ) : M :=
  if t ≤ T then h t else endPoint h (γ t)

namespace EndTails

variable [IsManifold (𝓡∂ 2) ∞ M] {C : Set M} {α T : K → ℝ} {γ : K → ℝ → EuclideanPlane}
  (E : EndTails h a C α T γ)
include E

omit [IsManifold (𝓡∂ 2) ∞ M] in
lemma target {k : K} {t : ℝ} (ht : t ∈ Icc (T k) 1) :
    extChartAt (𝓡∂ 2) (h k 1) (h k 1) + γ k t ∈ (extChartAt (𝓡∂ 2) (h k 1)).target := by
  simpa using E.mix_mem k 1 (right_mem_Icc.2 zero_le_one) t ht

omit [IsManifold (𝓡∂ 2) ∞ M] in
lemma target' {k : K} {t : ℝ} (ht : t ∈ Ioc (α k) 1) :
    extChartAt (𝓡∂ 2) (h k 1) (h k 1) + γ k t ∈ (extChartAt (𝓡∂ 2) (h k 1)).target := by
  rcases le_or_gt t (T k) with h' | h'
  · rw [E.eq_chart k t ⟨ht.1, h'⟩, endChart, add_sub_cancel]
    exact (extChartAt (𝓡∂ 2) (h k 1)).map_source (E.mem_source k t (Ioc_subset_Icc_self ht))
  · exact E.target ⟨h'.le, ht.2⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
lemma withTail_eq {k : K} {t : ℝ} (ht : t ∈ Ioc (α k) 1) :
    withTail (h k) (T k) (γ k) t = endPoint (h k) (γ k t) := by
  rcases le_or_gt t (T k) with h' | h'
  · rw [withTail, if_pos h', E.eq_chart k t ⟨ht.1, h'⟩,
      endPoint_endChart (E.mem_source k t (Ioc_subset_Icc_self ht))]
  · exact if_neg h'.not_ge

omit [IsManifold (𝓡∂ 2) ∞ M] in
lemma apply_one' (k : K) : withTail (h k) (T k) (γ k) 1 = h k 1 := by
  rw [E.withTail_eq ⟨(E.T_mem k).1.trans (E.T_mem k).2, le_rfl⟩, E.apply_one, endPoint_zero]

lemma isInteriorPoint_withTail (hi : ∀ k, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (h k t))
    (hp : ∀ k, (𝓡∂ 2).IsBoundaryPoint (h k 1)) (k : K) {t : ℝ} (ht : t ∈ Ico a 1) :
    (𝓡∂ 2).IsInteriorPoint (withTail (h k) (T k) (γ k) t) := by
  rcases le_or_gt t (T k) with h' | h'
  · rw [withTail, if_pos h']; exact hi k t ht
  · have hm : t ∈ Icc (T k) 1 := ⟨h'.le, ht.2.le⟩
    rw [withTail, if_neg h'.not_ge, isInteriorPoint_endPoint_iff (hp k) (E.target hm)]
    exact E.pos k t ⟨h'.le, ht.2⟩

lemma contMDiffOn_withTail (hs : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (h k) (Ioo a 1)) (k : K) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (withTail (h k) (T k) (γ k)) (Ioc a 1) := fun t ht => by
  rcases lt_or_ge t (T k) with h' | h'
  · refine ((hs k).contMDiffAt (isOpen_Ioo.mem_nhds ⟨ht.1, h'.trans (E.T_mem k).2⟩)
      ).contMDiffWithinAt.congr_of_eventuallyEq ?_ (if_pos h'.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h')] with s hs
    exact if_pos (le_of_lt hs)
  · have htα : t ∈ Ioc (α k) 1 := ⟨(E.T_mem k).1.trans_le h', ht.2⟩
    refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ ?_ (E.withTail_eq htα)
      (f := fun s => endPoint (h k) (γ k s))
    · have hsm : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun s => endPoint (h k) (γ k s)) (Ioc (α k) 1) :=
        (contMDiffOn_extChartAt_symm _).comp (contDiffOn_const.add ((E.contDiffOn k).mono
          Ioc_subset_Ioi_self)).contMDiffOn fun s hs => E.target' hs
      refine (hsm t htα).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htα.1)] with s hs hs'
      exact ⟨hs', hs.2⟩
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htα.1)] with s hs hs'
      exact E.withTail_eq ⟨hs', hs.2⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
lemma derivWithin_chart {k : K} {t : ℝ} (ht : t ∈ Ioc (α k) 1) :
    derivWithin (extChartAt (𝓡∂ 2) (h k 1) ∘ withTail (h k) (T k) (γ k)) (Ioc a 1) t =
      deriv (γ k) t := by
  have ht' : t ∈ Ioc a 1 := ⟨(E.α_mem k).trans ht.1, ht.2⟩
  have hev : extChartAt (𝓡∂ 2) (h k 1) ∘ withTail (h k) (T k) (γ k) =ᶠ[𝓝[Ioc a 1] t]
      fun s => extChartAt (𝓡∂ 2) (h k 1) (h k 1) + γ k s := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with s hs1 hs2
    rw [comp_apply, E.withTail_eq ⟨hs2, hs1.2⟩, endPoint,
      (extChartAt (𝓡∂ 2) (h k 1)).right_inv (E.target' ⟨hs2, hs1.2⟩)]
  rw [hev.derivWithin_eq (hev.self_of_nhdsWithin ht')]
  exact (((E.contDiffOn k).contDiffAt (Ioi_mem_nhds ht.1)).differentiableAt (by simp)
    ).hasDerivAt.const_add _ |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc _ _ t ht')

lemma velocity_one (hs : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (h k) (Ioo a 1)) (k : K) :
    (show EuclideanPlane from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (withTail (h k) (T k) (γ k)) (Ioc a 1) 1 (1 : ℝ)) =
      deriv (γ k) 1 := by
  have hk : (1 : ℝ) ∈ Ioc (α k) 1 := ⟨(E.T_mem k).1.trans (E.T_mem k).2, le_rfl⟩
  have hm : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (withTail (h k) (T k) (γ k)) (Ioc a 1) 1 :=
    (E.contMDiffOn_withTail hs k 1 ⟨(E.α_mem k).trans hk.1, le_rfl⟩).mdifferentiableWithinAt
      (by simp)
  rw [← E.derivWithin_chart hk, hm.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, E.apply_one' k, modelWithCornersSelf_coe, range_id,
    inter_univ, preimage_id_eq, id_eq]
  exact (fderivWithin_derivWithin :
    fderivWithin ℝ (extChartAt (𝓡∂ 2) (h k 1) ∘ withTail (h k) (T k) (γ k)) (Ioc a 1) 1 1 =
      derivWithin (extChartAt (𝓡∂ 2) (h k 1) ∘ withTail (h k) (T k) (γ k)) (Ioc a 1) 1)

lemma velocity_ne_zero (hs : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (h k) (Ioo a 1))
    (hv : ∀ k, ∀ t ∈ Ioo a 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) (h k) t (1 : ℝ) ≠ 0) (k : K) {t : ℝ}
    (ht : t ∈ Ioc a 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (withTail (h k) (T k) (γ k)) (Ioc a 1) t (1 : ℝ) ≠ 0 := by
  rcases lt_or_ge t (T k) with h' | h'
  · have hmem : Ioc a 1 ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht.1 (h'.trans (E.T_mem k).2))
      Ioo_subset_Ioc_self
    have he : withTail (h k) (T k) (γ k) =ᶠ[𝓝 t] h k :=
      eventuallyEq_of_mem (Iio_mem_nhds h') fun s hs => if_pos (le_of_lt hs)
    rw [mfderivWithin_of_mem_nhds hmem, he.mfderiv_eq]
    exact hv k t ⟨ht.1, h'.trans (E.T_mem k).2⟩
  · intro h0
    have htα : t ∈ Ioc (α k) 1 := ⟨(E.T_mem k).1.trans_le h', ht.2⟩
    refine E.deriv_ne_zero k t htα ?_
    rw [← E.derivWithin_chart htα]
    refine derivWithin_extChartAt_comp_eq_zero ((uniqueDiffOn_Ioc a 1).uniqueMDiffOn t ht) ?_
      ((E.contMDiffOn_withTail hs k t ht).mdifferentiableWithinAt (by simp)) h0
    rw [E.withTail_eq htα]
    exact (endChart_endPoint (E.target' htα)).1

omit [IsManifold (𝓡∂ 2) ∞ M] in
lemma injective_withTail
    (hinj : ∀ k j, ∀ t ∈ Ico a 1, ∀ s ∈ Ico a 1, h k t = h j s → k = j ∧ t = s) {k j : K}
    {t : ℝ} (ht : t ∈ Ico a 1) {s : ℝ} (hs : s ∈ Ico a 1)
    (e : withTail (h k) (T k) (γ k) t = withTail (h j) (T j) (γ j) s) : k = j ∧ t = s := by
  simp only [withTail] at e
  split_ifs at e with h1 h2 h2
  · exact hinj k j t ht s hs e
  · exact absurd e.symm (E.ne_old j k s ⟨not_le.1 h2, hs.2⟩ t ht h1)
  · exact absurd e (E.ne_old k j t ⟨not_le.1 h1, ht.2⟩ s hs h2)
  · exact E.injective k j t ⟨not_le.1 h1, ht.2⟩ s ⟨not_le.1 h2, hs.2⟩ e

lemma exists_homotopy (hc : ∀ k, ContinuousOn (h k) (Icc a 1))
    (hi : ∀ k, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (h k t))
    (hp : ∀ k, (𝓡∂ 2).IsBoundaryPoint (h k 1)) (k : K) :
    ∃ H : ℝ × ℝ → M, ContinuousOn H (Icc 0 1 ×ˢ Icc a 1) ∧
      (∀ t ∈ Icc a 1, H (0, t) = h k t ∧ H (1, t) = withTail (h k) (T k) (γ k) t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = h k a ∧ H (s, 1) = h k 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (H (s, t)) := by
  set f : ℝ × ℝ → EuclideanPlane := fun q =>
    (1 - q.1) • endChart (h k) (h k q.2) + q.1 • γ k q.2 with hf
  set H : ℝ × ℝ → M := fun q => if q.2 ≤ T k then h k q.2 else endPoint (h k) (f q) with hH
  have haT : a < T k := (E.α_mem k).trans (E.T_mem k).1
  have hsrc : ∀ {t}, T k ≤ t → t ≤ 1 → h k t ∈ (extChartAt (𝓡∂ 2) (h k 1)).source :=
    fun h1 h2 => E.mem_source k _ ⟨(E.T_mem k).1.le.trans h1, h2⟩
  have hHnew : ∀ q : ℝ × ℝ, T k ≤ q.2 → H q = endPoint (h k) (f q) := fun q hq => by
    rcases hq.eq_or_lt with e0 | h'
    · rw [show H q = h k q.2 from if_pos e0.ge, hf]
      simp only [← e0, E.eq_chart k (T k) ⟨(E.T_mem k).1, le_rfl⟩, ← add_smul, sub_add_cancel,
        one_smul]
      exact (endPoint_endChart (hsrc le_rfl (E.T_mem k).2.le)).symm
    · exact if_neg h'.not_ge
  refine ⟨H, ?_, fun t ht => ⟨?_, ?_⟩, fun s _ => ⟨if_pos haT.le, ?_⟩, fun s hs t ht => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc haT.le (E.T_mem k).2.le, prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · exact ((hc k).comp continuous_snd.continuousOn fun q hq =>
        ⟨hq.2.1, hq.2.2.trans (E.T_mem k).2.le⟩).congr fun q hq => if_pos hq.2.2
    · refine ContinuousOn.congr ?_ fun q hq => hHnew q hq.2.1
      have hw : ContinuousOn (fun t => endChart (h k) (h k t)) (Icc (T k) 1) :=
        ContinuousOn.sub (ContinuousOn.comp (t := (extChartAt (𝓡∂ 2) (h k 1)).source)
          (continuousOn_extChartAt (h k 1)) ((hc k).mono (Icc_subset_Icc_left haT.le))
          fun t ht => hsrc ht.1 ht.2) continuousOn_const
      have hγc : ContinuousOn (γ k) (Icc (T k) 1) :=
        (E.contDiffOn k).continuousOn.mono fun t ht => (E.T_mem k).1.trans_le ht.1
      have h1 : ContinuousOn (fun q : ℝ × ℝ => endChart (h k) (h k q.2))
          (Icc 0 1 ×ˢ Icc (T k) 1) :=
        ContinuousOn.comp (g := fun t => endChart (h k) (h k t)) (f := Prod.snd) hw
          continuous_snd.continuousOn fun q hq => hq.2
      have h2 : ContinuousOn (fun q : ℝ × ℝ => γ k q.2) (Icc 0 1 ×ˢ Icc (T k) 1) :=
        ContinuousOn.comp (g := γ k) (f := Prod.snd) hγc continuous_snd.continuousOn
          fun q hq => hq.2
      have hfc : ContinuousOn f (Icc 0 1 ×ˢ Icc (T k) 1) :=
        ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
          (continuous_fst.continuousOn.smul h2)
      exact ContinuousOn.comp (g := (extChartAt (𝓡∂ 2) (h k 1)).symm)
        (f := fun q => extChartAt (𝓡∂ 2) (h k 1) (h k 1) + f q)
        (continuousOn_extChartAt_symm (h k 1)) (continuousOn_const.add hfc)
        fun q hq => E.mix_mem k q.1 hq.1 q.2 hq.2
  · rcases le_or_gt t (T k) with h' | h'
    · exact if_pos h'
    · rw [hHnew (0, t) h'.le, hf]
      simp [endPoint_endChart (hsrc h'.le ht.2)]
  · rcases le_or_gt t (T k) with h' | h'
    · exact (if_pos h').trans (if_pos h').symm
    · rw [hHnew (1, t) h'.le, hf, withTail, if_neg h'.not_ge]
      simp
  · rw [hHnew (s, 1) (E.T_mem k).2.le, hf]
    simp [E.apply_one k]
  · rcases le_or_gt t (T k) with h' | h'
    · rw [show H (s, t) = h k t from if_pos h']
      exact hi k t ht
    · have hm : t ∈ Icc (T k) 1 := ⟨h'.le, ht.2.le⟩
      have hmix := E.mix_mem k s hs t hm
      rw [hHnew (s, t) h'.le, hf, isInteriorPoint_endPoint_iff (hp k) hmix]
      have h1 := (isInteriorPoint_iff_endChart (hp k) (hsrc h'.le ht.2.le)).1 (hi k t ht)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
      have h2 := E.pos k t ⟨h'.le, ht.2⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) h1.le) (mul_pos hs0 h2)

/-- Tails give straightened ends. -/
theorem straightenedEnds (hc : ∀ k, ContinuousOn (h k) (Icc a 1))
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (h k) (Ioo a 1))
    (hv : ∀ k, ∀ t ∈ Ioo a 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) (h k) t (1 : ℝ) ≠ 0)
    (hi : ∀ k, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (h k t))
    (hp : ∀ k, (𝓡∂ 2).IsBoundaryPoint (h k 1))
    (hinj : ∀ k j, ∀ t ∈ Ico a 1, ∀ s ∈ Ico a 1, h k t = h j s → k = j ∧ t = s) :
    StraightenedEnds h a C fun k => withTail (h k) (T k) (γ k) where
  eqOn k := ⟨T k, ⟨(E.α_mem k).trans (E.T_mem k).1, (E.T_mem k).2⟩, fun _ ht => if_pos ht⟩
  apply_one := E.apply_one'
  contMDiffOn := E.contMDiffOn_withTail hs
  velocity_ne_zero k _ ht := E.velocity_ne_zero hs hv k ht
  velocity_transversal k := by rw [E.velocity_one hs k]; exact E.end_transversal k
  velocity_distinct k j e hne r hr := by
    rw [E.velocity_one hs k, E.velocity_one hs j]; exact E.end_distinct k j e hne r hr
  isInteriorPoint k _ ht := E.isInteriorPoint_withTail hi hp k ht
  injective _ _ _ ht _ hs e := E.injective_withTail hinj ht hs e
  apply_eq_of_mem k t ht hC := by
    simp only [withTail] at hC ⊢
    split_ifs at hC ⊢ with h'
    · rfl
    · exact absurd hC (E.notMem k t ⟨not_le.1 h', ht.2⟩)
  homotopic := E.exists_homotopy hc hi hp

end EndTails

/-- A function that falls from above a regular value `r` to zero first takes it with negative
derivative, on an interval where it decreases. -/
theorem exists_entrance {ρ : ℝ → ℝ} {a r : ℝ} (ha : a < 1) (hr : 0 < r)
    (hc : ContinuousOn ρ (Icc a 1)) (hd : ∀ t ∈ Ioo a 1, ContDiffAt ℝ 1 ρ t) (hra : r < ρ a)
    (h1 : ρ 1 = 0) (hreg : ∀ t ∈ Ioo a 1, ρ t = r → deriv ρ t ≠ 0) :
    ∃ α β, a < α ∧ α < β ∧ β ≤ 1 ∧ (∀ t ∈ Ioo α β, deriv ρ t < 0) ∧
      (∀ t ∈ Icc a α, r < ρ t) ∧ r ∈ ρ '' Ioo α β := by
  have hcl : IsClosed (Icc a 1 ∩ ρ ⁻¹' Iic r) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set Z := Icc a 1 ∩ ρ ⁻¹' Iic r
  have hne : Z.Nonempty := ⟨1, right_mem_Icc.2 ha.le, by simp [h1, hr.le]⟩
  set t₀ := sInf Z
  have ht₀ : t₀ ∈ Z := hcl.csInf_mem hne ⟨a, fun t ht => ht.1.1⟩
  have hbefore : ∀ t ∈ Ico a t₀, r < ρ t := fun t ht => by
    by_contra! hle
    exact ht.2.not_ge (csInf_le ⟨a, fun t ht => ht.1.1⟩ ⟨⟨ht.1, ht.2.le.trans ht₀.1.2⟩, hle⟩)
  have hgt : a < t₀ := ht₀.1.1.lt_of_ne fun e =>
    (show ρ t₀ ≤ r from ht₀.2).not_gt (e ▸ hra)
  have hd₀ : t₀ ∈ Ioo a 1 := ⟨hgt, ht₀.1.2.lt_of_ne fun e => by
    have : (𝓝[Ico a 1] (1 : ℝ)).NeBot := right_nhdsWithin_Ico_neBot ha
    have h' : Tendsto ρ (𝓝[Icc a 1] 1) (𝓝 (ρ 1)) := hc 1 (right_mem_Icc.2 ha.le)
    rw [h1] at h'
    obtain ⟨t, ht, ht'⟩ := (((h'.eventually (gt_mem_nhds hr)).filter_mono
      (nhdsWithin_mono _ Ico_subset_Icc_self)).and
        (eventually_mem_nhdsWithin (s := Ico a 1) (a := (1 : ℝ)))).exists
    exact (hbefore t (e.symm ▸ ht')).not_gt ht⟩
  have heq : ρ t₀ = r := by
    refine le_antisymm ht₀.2 ?_
    have hne' : (𝓝[Ico a t₀] t₀).NeBot := right_nhdsWithin_Ico_neBot hgt
    exact ge_of_tendsto ((hc t₀ ⟨hgt.le, ht₀.1.2⟩).mono_left (nhdsWithin_mono _
      fun t ht => ⟨ht.1, ht.2.le.trans ht₀.1.2⟩))
      (eventually_mem_nhdsWithin.mono fun t ht => (hbefore t ht).le)
  have hneg : deriv ρ t₀ < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt fun hpos => ?_) (hreg t₀ hd₀ heq)
    have hd' := ((hd t₀ hd₀).differentiableAt one_ne_zero).hasDerivAt
    have hev := (hasDerivAt_iff_tendsto_slope_left_right.1 hd').1.eventually (lt_mem_nhds hpos)
    obtain ⟨t, hts, ht⟩ := (hev.and (Ioo_mem_nhdsLT hgt)).exists
    rw [slope_def_field, lt_div_iff_of_neg (by linarith [ht.2] : t - t₀ < 0)] at hts
    linarith [hbefore t (Ioo_subset_Ico_self ht), heq]
  have hcd : ContinuousAt (deriv ρ) t₀ :=
    (ContDiffOn.continuousOn_deriv_of_isOpen (fun t ht => (hd t ht).contDiffWithinAt) isOpen_Ioo
      le_rfl).continuousAt (isOpen_Ioo.mem_nhds hd₀)
  obtain ⟨d, hd', hdsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hcd.eventually (gt_mem_nhds hneg)) (Ioo_mem_nhds hd₀.1 hd₀.2))
  have hin : ∀ t ∈ Ioo (t₀ - d) (t₀ + d), deriv ρ t < 0 ∧ t ∈ Ioo a 1 := fun t ht =>
    hdsub (by rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨he1, he2⟩ : t₀ - d / 2 ∈ Ioo (t₀ - d) (t₀ + d) ∧ t₀ + d / 2 ∈ Ioo (t₀ - d) (t₀ + d) :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨t₀ - d / 2, t₀ + d / 2, (hin _ he1).2.1, by linarith, (hin _ he2).2.2.le,
    fun t ht => (hin t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1,
    fun t ht => hbefore t ⟨ht.1, by linarith [ht.2]⟩, t₀, ⟨by linarith, by linarith⟩, heq⟩

/-- Finitely many continuous functions above `r` on compact intervals and taking `r` just after
also take a common slightly larger value there. -/
theorem exists_common_raise [Finite K] {ρ : K → ℝ → ℝ} {a r R : ℝ} {α β : K → ℝ} (hR : r < R)
    (ha : ∀ k, a < α k) (hc : ∀ k, ContinuousOn (ρ k) (Icc a (β k)))
    (hb : ∀ k, α k < β k) (hgt : ∀ k, ∀ t ∈ Icc a (α k), r < ρ k t)
    (hmem : ∀ k, r ∈ ρ k '' Ioo (α k) (β k)) :
    ∃ e > (0 : ℝ), r + e < R ∧ ∀ k,
      (∀ t ∈ Icc a (α k), r + e < ρ k t) ∧ r + e ∈ ρ k '' Ioo (α k) (β k) := by
  have hk : ∀ k, ∀ᶠ e in 𝓝 (0 : ℝ), ∀ t ∈ Icc a (α k), r + e < ρ k t := fun k => by
    obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (ha k).le)
      ((hc k).mono (Icc_subset_Icc_right (hb k).le))
    filter_upwards [gt_mem_nhds (sub_pos.2 (hgt k t₁ ht₁))] with e he t ht
    linarith [show ρ k t₁ ≤ ρ k t from hmin ht]
  have hk' : ∀ k, ∀ᶠ e in 𝓝[>] (0 : ℝ), r + e ∈ ρ k '' Ioo (α k) (β k) := fun k => by
    obtain ⟨t₁, ht₁, e₁⟩ := hmem k
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hgt k (α k) (right_mem_Icc.2 (ha k).le)))] with e he
    obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo' ht₁.1.le ((hc k).mono
      (Icc_subset_Icc (ha k).le ht₁.2.le))
      (⟨by linarith [he.1], by linarith [he.2]⟩ : r + e ∈ Ioo (ρ k t₁) (ρ k (α k)))
    exact ⟨t, ⟨ht.1, ht.2.trans ht₁.2⟩, hte⟩
  obtain ⟨e, ⟨⟨h1, h2⟩, h3⟩, he⟩ := (((((eventually_all.2 hk).and
    (gt_mem_nhds (sub_pos.2 hR))).filter_mono nhdsWithin_le_nhds).and
    (eventually_all.2 hk')).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨e, he, by linarith, fun k => ⟨h1 k, h3 k⟩⟩

variable [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Near their ends the arcs run in separated coordinate half discs, which no earlier piece
enters. -/
theorem exists_endDiscs [Finite K] {C : Set M} (hC : IsCompact C)
    (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x) (ha : a < 1)
    (hc : ∀ k, ContinuousOn (h k) (Icc a 1))
    (hi : ∀ k, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (h k t))
    (hp : ∀ k, (𝓡∂ 2).IsBoundaryPoint (h k 1)) :
    ∃ a' ∈ Ioo a 1, ∃ (V : M → Set M) (R₀ R₁ : ℝ), (range fun k => h k 1).PairwiseDisjoint V ∧
      0 < R₁ ∧ R₁ ≤ R₀ ∧
      (∀ k, ∀ v : EuclideanPlane, ‖v‖ < R₀ → 0 ≤ v 0 →
        extChartAt (𝓡∂ 2) (h k 1) (h k 1) + v ∈ (extChartAt (𝓡∂ 2) (h k 1)).target ∧
          endPoint (h k) v ∈ V (h k 1)) ∧
      (∀ k, ∀ t ∈ Icc a' 1, h k t ∈ (extChartAt (𝓡∂ 2) (h k 1)).source ∧
        h k t ∈ V (h k 1) ∧ ‖endChart (h k) (h k t)‖ < R₀) ∧
      ∀ k j, ∀ v : EuclideanPlane, ‖v‖ < R₁ → 0 ≤ v 0 → endPoint (h k) v ∉ h j '' Icc a a' ∪ C := by
  obtain ⟨V, hV, hVdis⟩ := (Set.finite_range fun k => h k 1).t2_separation
  set y := fun k => extChartAt (𝓡∂ 2) (h k 1) (h k 1) with hy
  have hmem : ∀ k, ∀ v : EuclideanPlane, 0 ≤ v 0 → y k + v ∈ range (𝓡∂ 2) := fun k v hv => by
    rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, PiLp.add_apply, hy,
      extChartAt_apply_zero_of_isBoundaryPoint (hp k), zero_add]
    exact hv
  have hdisc : ∀ k, ∀ᶠ v in 𝓝[range (𝓡∂ 2)] y k, v ∈ (extChartAt (𝓡∂ 2) (h k 1)).target ∧
      (extChartAt (𝓡∂ 2) (h k 1)).symm v ∈ V (h k 1) := fun k => by
    refine Eventually.and (extChartAt_target_mem_nhdsWithin _) (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm (h k 1)).preimage_mem_nhds ?_))
    rw [extChartAt_to_inv]
    exact (hV _).2.mem_nhds (hV _).1
  choose ε hε hεsub using fun k => Metric.mem_nhdsWithin_iff.1 (hdisc k)
  obtain ⟨R₀, hR₀, hR₀ε⟩ : ∃ R₀ > (0 : ℝ), ∀ k, R₀ ≤ ε k :=
    (((eventually_all.2 fun k => eventually_le_nhds (hε k)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists.imp fun x hx => ⟨hx.2, hx.1⟩
  have htail : ∀ k, ∀ᶠ t in 𝓝[Icc a 1] (1 : ℝ), h k t ∈ (extChartAt (𝓡∂ 2) (h k 1)).source ∧
      h k t ∈ V (h k 1) ∧ ‖endChart (h k) (h k t)‖ < R₀ := fun k => by
    have h1 : Tendsto (h k) (𝓝[Icc a 1] 1) (𝓝 (h k 1)) := hc k 1 (right_mem_Icc.2 ha.le)
    refine h1.eventually (p := fun x => x ∈ (extChartAt (𝓡∂ 2) (h k 1)).source ∧
      x ∈ V (h k 1) ∧ ‖endChart (h k) x‖ < R₀) ?_
    refine Eventually.and (extChartAt_source_mem_nhds _) (Eventually.and
      ((hV _).2.mem_nhds (hV _).1) ?_)
    exact ((continuousAt_extChartAt (h k 1)).eventually (Metric.ball_mem_nhds _ hR₀)).mono
      fun x hx => mem_ball_iff_norm.1 hx
  obtain ⟨a', ha', ha'1⟩ : ∃ a' ∈ Ioo a 1, ∀ k, ∀ t ∈ Icc a' 1,
      h k t ∈ (extChartAt (𝓡∂ 2) (h k 1)).source ∧ h k t ∈ V (h k 1) ∧
        ‖endChart (h k) (h k t)‖ < R₀ := by
    have := eventually_all.2 htail
    rw [nhdsWithin_Icc_eq_nhdsLE ha] at this
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 this
    obtain ⟨a', ha'⟩ := nonempty_Ioo.2 (max_lt ha hl)
    exact ⟨a', ⟨(le_max_left _ _).trans_lt ha'.1, ha'.2⟩,
      fun k t ht => hl' ⟨((le_max_right _ _).trans ha'.1.le).trans ht.1, ht.2⟩ k⟩
  have hold : ∀ k, ∀ᶠ v in 𝓝[range (𝓡∂ 2)] y k,
      ∀ j, (extChartAt (𝓡∂ 2) (h k 1)).symm v ∉ h j '' Icc a a' ∪ C := fun k => by
    refine eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) (h k 1)).preimage_mem_nhds
        (t := (h j '' Icc a a' ∪ C)ᶜ) ?_)
    rw [extChartAt_to_inv]
    refine (((isCompact_Icc.image_of_continuousOn ((hc j).mono
      (Icc_subset_Icc_right ha'.2.le))).union hC).isClosed.isOpen_compl.mem_nhds ?_)
    rintro (⟨t, ht, e⟩ | hkC)
    · exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _ |>.1 (hp k))
        (e ▸ hi j t ⟨ht.1, ht.2.trans_lt ha'.2⟩)
    · exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _ |>.1 (hp k)) (hCi _ hkC)
  choose δ hδ hδsub using fun k => Metric.mem_nhdsWithin_iff.1 (hold k)
  obtain ⟨R₁, hR₁, hR₁δ, hR₁₀⟩ : ∃ R₁ > (0 : ℝ), (∀ k, R₁ ≤ δ k) ∧ R₁ ≤ R₀ :=
    (((eventually_all.2 fun k => eventually_le_nhds (hδ k)).and (eventually_le_nhds hR₀)
      ).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists.imp
        fun x hx => ⟨hx.2, hx.1.1, hx.1.2⟩
  exact ⟨a', ha', V, R₀, R₁, hVdis, hR₁, hR₁₀, fun k v hv hv0 => hεsub k
    ⟨mem_ball_iff_norm.2 (by rw [add_sub_cancel_left]; exact hv.trans_le (hR₀ε k)),
      hmem k v hv0⟩, ha'1,
    fun k j v hv hv0 => hδsub k
      ⟨mem_ball_iff_norm.2 (by rw [add_sub_cancel_left]; exact hv.trans_le (hR₁δ k)),
        hmem k v hv0⟩ j⟩

/-- Disjoint arcs with ends on the boundary have tails. -/
theorem exists_endTails [Finite K] {C : Set M} (hC : IsCompact C)
    (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x) (ha : a < 1) (hc : ∀ k, ContinuousOn (h k) (Icc a 1))
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (h k) (Ioo a 1))
    (hi : ∀ k, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (h k t))
    (hp : ∀ k, (𝓡∂ 2).IsBoundaryPoint (h k 1))
    (hinj : ∀ k j, ∀ t ∈ Ico a 1, ∀ s ∈ Ico a 1, h k t = h j s → k = j ∧ t = s) :
    ∃ α T γ, EndTails h a C α T γ := by
  obtain ⟨a', ha', V, R₀, R₁, hVdis, hR₁, hR₁₀, hball, ha'1, hfar⟩ :=
    exists_endDiscs hC hCi ha hc hi hp
  set w : K → ℝ → EuclideanPlane := fun k t => endChart (h k) (h k t) with hwdef
  have hsub : Ico a' 1 ⊆ Ico a 1 := Ico_subset_Ico_left ha'.1.le
  have hw0 : ∀ k, ∀ t ∈ Ico a' 1, 0 < w k t 0 := fun k t ht => by
    exact (isInteriorPoint_iff_endChart (hp k) (ha'1 k t (Ico_subset_Icc_self ht)).1).1
      (hi k t (hsub ht))
  have hwne : ∀ k, ∀ t ∈ Ico a' 1, w k t ≠ 0 := fun k t ht e => by
    simpa [e] using hw0 k t ht
  have hwinv : ∀ k, ∀ t ∈ Icc a' 1, endPoint (h k) (w k t) = h k t := fun k t ht =>
    endPoint_endChart (ha'1 k t ht).1
  have hwc : ∀ k, ContinuousOn (w k) (Icc a' 1) := fun k =>
    ((continuousOn_extChartAt (h k 1)).comp ((hc k).mono (Icc_subset_Icc_left ha'.1.le))
      fun t ht => (ha'1 k t ht).1).sub continuousOn_const
  have hwd : ∀ k, ContDiffOn ℝ ∞ (w k) (Ioo a' 1) := fun k => by
    refine ContDiffOn.sub ?_ contDiffOn_const
    intro t ht
    refine contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffAt_extChartAt' ?_
      ).comp_contMDiffWithinAt t ((hs k t ⟨ha'.1.trans ht.1, ht.2⟩).mono
        (Ioo_subset_Ioo_left ha'.1.le)))
    simpa using (ha'1 k t (Ioo_subset_Icc_self ht)).1
  set ρ : K → ℝ → ℝ := fun k t => ‖w k t‖ with hρdef
  have hρd : ∀ k, ∀ t ∈ Ioo a' 1, ContDiffAt ℝ ∞ (ρ k) t := fun k t ht =>
    ((hwd k).contDiffAt (isOpen_Ioo.mem_nhds ht)).norm ℝ (hwne k t (Ioo_subset_Ico_self ht))
  obtain ⟨r, ⟨hr, hrR⟩, hreg⟩ : ∃ r ∈ Ioo (0 : ℝ) R₁, ∀ k, ∀ t ∈ Ioo a' 1,
      ρ k t = r → deriv (ρ k) t ≠ 0 := by
    by_contra! hall
    have h0 : volume (⋃ k, ρ k '' {t ∈ Ioo a' 1 | deriv (ρ k) t = 0}) = 0 :=
      measure_iUnion_null fun k => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun t ht => by
          have := (((hρd k t ht.1).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
            ).hasFDerivWithinAt (s := {t ∈ Ioo a' 1 | deriv (ρ k) t = 0})
          simpa [ht.2] using this)
        (fun t _ => by simp [ContinuousLinearMap.det])
    have := measure_mono_null (fun r hr => by
      obtain ⟨k, t, ht, e, e'⟩ := hall r hr
      exact mem_iUnion.2 ⟨k, t, ⟨ht, e'⟩, e⟩ : Ioo 0 R₁ ⊆ _) h0
    simp [Real.volume_Ioo, hR₁.not_ge] at this
  have hρa : ∀ k, r < ρ k a' := fun k => by
    by_contra! hle
    exact hfar k k (w k a') (hle.trans_lt hrR) (hw0 k a' ⟨le_rfl, ha'.2⟩).le
      (.inl ⟨a', right_mem_Icc.2 ha'.1.le, (hwinv k a' (left_mem_Icc.2 ha'.2.le)).symm⟩)
  choose α β hαa hαβ hβ hneg hbefore hrmem using fun k => exists_entrance ha'.2 hr (hwc k).norm
    (fun t ht => (hρd k t ht).of_le (by simp)) (hρa k) (by simp [w]) (hreg k)
  obtain ⟨e, he, heR, heρ⟩ := exists_common_raise hrR hαa
    (fun k => (hwc k).norm.mono (Icc_subset_Icc_right (hβ k))) hαβ hbefore hrmem
  have hJ : ∀ k, Ioo (α k) (β k) ⊆ Ioo a' 1 := fun k => Ioo_subset_Ioo (hαa k).le (hβ k)
  have hanti : ∀ k, StrictAntiOn (ρ k) (Ioo (α k) (β k)) := fun k =>
    strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (((hwc k).norm).mono ((hJ k).trans Ioo_subset_Icc_self))
      (by rw [interior_Ioo]; exact hneg k)
  choose T γ hγ using fun k => exists_radialTail ((hwd k).mono (hJ k)) (hβ k) (hneg k) hr
    (show r < r + e / 2 by linarith) (show r + e / 2 < r + e by linarith) (hrmem k) (heρ k).2
  have hσ : ∀ x, 0 < radialClamp r (r + e / 2) x := fun x =>
    hr.trans_le (radialClamp_mem (show r < r + e / 2 by linarith)).1
  have hTmem : ∀ k, T k ∈ Ioo a' 1 := fun k => hJ k (hγ k).mem
  have hnT : ∀ k, ‖γ k (T k)‖ = r + e := fun k => by
    obtain ⟨T', hT', heq⟩ := (hγ k).eqOn
    rw [heq ⟨(hγ k).mem.1, hT'⟩, (hγ k).norm_apply]
  have hne : ∀ k, ∀ t ∈ Ico (T k) 1, γ k t ≠ 0 := fun k t ht e0 => by
    have h' := (hγ k).strictAntiOn (Ico_subset_Icc_self ht)
      (right_mem_Icc.2 (ht.1.trans ht.2.le)) ht.2
    simp [e0, (hγ k).apply_one] at h'
  have hpos : ∀ k, ∀ t ∈ Ico (T k) 1, 0 < γ k t 0 := fun k t ht => by
    obtain ⟨τ, hτ, -, heq⟩ := (hγ k).exists_radius t ht
    rw [heq]
    exact mul_pos (div_pos (norm_pos_iff.2 (hne k t ht)) (hσ _))
      (hw0 k τ (Ioo_subset_Ico_self (hJ k hτ)))
  have hsmall : ∀ k, ∀ t ∈ Icc (T k) 1, ‖γ k t‖ ≤ r + e ∧ 0 ≤ γ k t 0 := fun k t ht => by
    refine ⟨hnT k ▸ (hγ k).strictAntiOn.antitoneOn (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1, ?_⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · simp [(hγ k).apply_one]
    · exact (hpos k t ⟨ht.1, h1⟩).le
  have hR : ∀ k, ∀ t ∈ Icc (T k) 1, ‖γ k t‖ < R₀ := fun k t ht =>
    (hsmall k t ht).1.trans_lt (heR.trans_le hR₁₀)
  have hinV : ∀ k, ∀ t ∈ Icc (T k) 1, endPoint (h k) (γ k t) ∈ V (h k 1) := fun k t ht =>
    (hball k _ (hR k t ht) (hsmall k t ht).2).2
  have hsame : ∀ {k j x}, x ∈ V (h k 1) → x ∈ V (h j 1) → h k 1 = h j 1 := fun {k j x} h1 h2 => by
    by_contra hne
    exact disjoint_left.1 (hVdis (mem_range_self k) (mem_range_self j) hne) h1 h2
  have hcongr : ∀ {k j}, h k 1 = h j 1 → endPoint (h k) = endPoint (h j) ∧
      endChart (h k) = endChart (h j) := fun {k j} e0 => by
    constructor <;> funext v <;> simp only [endPoint, endChart, e0]
  refine ⟨α, T, γ, fun k => ha'.1.trans (hαa k), fun k => ⟨(hγ k).mem.1, (hTmem k).2⟩,
    fun k t ht => (ha'1 k t ⟨(hαa k).le.trans ht.1, ht.2⟩).1, fun k => (hγ k).contDiffOn,
    fun k t ht => ?_, fun k => (hγ k).apply_one, fun k => (hγ k).deriv_ne_zero,
    fun k s hs t ht => ?_, hpos, ?_, ?_, ?_, fun k => ?_, ?_⟩
  · obtain ⟨T', hT', heq⟩ := (hγ k).eqOn
    exact heq ⟨ht.1, ht.2.trans_lt hT'⟩
  · have hwt : ‖w k t‖ < R₀ ∧ 0 ≤ w k t 0 := by
      refine ⟨(ha'1 k t ⟨(hTmem k).1.le.trans ht.1, ht.2⟩).2.2, ?_⟩
      rcases ht.2.eq_or_lt with rfl | h'
      · simp [w]
      · exact (hw0 k t ⟨(hTmem k).1.le.trans ht.1, h'⟩).le
    refine (hball k _ ?_ ?_).1
    · exact mem_ball_zero_iff.1 ((convex_ball (0 : EuclideanPlane) R₀) (mem_ball_zero_iff.2 hwt.1)
        (mem_ball_zero_iff.2 (hR k t ht)) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hwt.2) (mul_nonneg hs.1 (hsmall k t ht).2)
  · intro k j t ht s hs hsT e0
    have hm : t ∈ Icc (T k) 1 := Ioo_subset_Icc_self ht
    have hlt : ‖γ k t‖ < r + e :=
      hnT k ▸ (hγ k).strictAntiOn (left_mem_Icc.2 (ht.1.le.trans ht.2.le)) hm ht.1
    rcases le_or_gt s a' with hsa | hsa
    · exact hfar k j _ (hlt.trans heR) (hsmall k t hm).2 (.inl ⟨s, ⟨hs.1, hsa⟩, e0.symm⟩)
    have hsI : s ∈ Icc a' 1 := ⟨hsa.le, hs.2.le⟩
    have hkj := hsame (hinV k t hm) (by rw [e0]; exact (ha'1 j s hsI).2.1)
    have hval : γ k t = w j s := by
      rw [← (endChart_endPoint (hball k _ (hR k t hm) (hsmall k t hm).2).1).2, e0,
        (hcongr hkj).2]
    rw [hval] at hlt
    rcases le_or_gt s (α j) with h1 | h1
    · exact hlt.not_gt ((heρ j).1 s ⟨hsa.le, h1⟩)
    · refine hlt.not_ge ?_
      rw [← (hγ j).norm_apply]
      exact (hanti j).antitoneOn ⟨h1, hsT.trans_lt (hγ j).mem.2⟩ (hγ j).mem hsT
  · intro k t ht hmem
    have hm : t ∈ Icc (T k) 1 := Ioo_subset_Icc_self ht
    exact hfar k k _ (((hnT k ▸ (hγ k).strictAntiOn (left_mem_Icc.2 (ht.1.le.trans ht.2.le)) hm
      ht.1 : ‖γ k t‖ < r + e)).trans heR) (hsmall k t hm).2 (.inr hmem)
  · intro k j t ht s hs e0
    have hm : t ∈ Icc (T k) 1 := Ioo_subset_Icc_self ht
    have hms : s ∈ Icc (T j) 1 := Ioo_subset_Icc_self hs
    have hkj := hsame (hinV k t hm) (e0 ▸ hinV j s hms)
    have hval : γ k t = γ j s := by
      rw [← (endChart_endPoint (hball k _ (hR k t hm) (hsmall k t hm).2).1).2, e0,
        (hcongr hkj).2, (endChart_endPoint (hball j _ (hR j s hms) (hsmall j s hms).2).1).2]
    obtain ⟨τ, hτ, -, hk⟩ := (hγ k).exists_radius t ⟨ht.1.le, ht.2⟩
    obtain ⟨τ', hτ', -, hj⟩ := (hγ j).exists_radius s ⟨hs.1.le, hs.2⟩
    rw [hval] at hk
    have hwe : w k τ = w j τ' := smul_right_injective _ (div_pos (norm_pos_iff.2
      (hne j s ⟨hs.1.le, hs.2⟩)) (hσ _)).ne' (hk.symm.trans hj)
    have := hwinv k τ (Ioo_subset_Icc_self (hJ k hτ))
    rw [hwe, (hcongr hkj).1, hwinv j τ' (Ioo_subset_Icc_self (hJ j hτ'))] at this
    obtain ⟨rfl, -⟩ := hinj k j τ (hsub (Ioo_subset_Ico_self (hJ k hτ))) τ'
      (hsub (Ioo_subset_Ico_self (hJ j hτ'))) this.symm
    exact ⟨rfl, (hγ k).strictAntiOn.injOn hm hms (by simp only [hval])⟩
  · obtain ⟨c, hc0, τ, hτ, -, hd⟩ := (hγ k).exists_radial
    rw [hd.deriv, PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 hc0.ne') (hw0 k τ (Ioo_subset_Ico_self (hJ k hτ))).ne'
  · intro k j hkj hne' r' hr' heq
    obtain ⟨c, hc0, τ, hτ, hn, hd⟩ := (hγ k).exists_radial
    obtain ⟨c', hc0', τ', hτ', hn', hd'⟩ := (hγ j).exists_radial
    rw [hd.deriv, hd'.deriv, smul_smul, mul_neg, neg_smul, neg_smul, neg_inj] at heq
    have hcc : c = r' * c' := by
      have := congrArg (fun v : EuclideanPlane => ‖v‖) heq
      simp only [norm_smul, hn, hn', Real.norm_eq_abs, abs_of_pos hc0,
        abs_of_pos (mul_pos hr' hc0')] at this
      exact mul_right_cancel₀ hr.ne' this
    rw [← hcc] at heq
    have hwe : w k τ = w j τ' := smul_right_injective _ hc0.ne' heq
    have := hwinv k τ (Ioo_subset_Icc_self (hJ k hτ))
    rw [hwe, (hcongr hkj).1, hwinv j τ' (Ioo_subset_Icc_self (hJ j hτ'))] at this
    exact hne' (hinj k j τ (hsub (Ioo_subset_Ico_self (hJ k hτ))) τ'
      (hsub (Ioo_subset_Ico_self (hJ j hτ'))) this.symm).1

/-- Disjoint arcs can be straightened at their ends on the boundary. -/
theorem exists_straightenedEnds [Finite K] {C : Set M} (hC : IsCompact C)
    (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x) (ha : a < 1)
    (hc : ∀ k, ContinuousOn (h k) (Icc a 1))
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (h k) (Ioo a 1))
    (hv : ∀ k, ∀ t ∈ Ioo a 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) (h k) t (1 : ℝ) ≠ 0)
    (hi : ∀ k, ∀ t ∈ Ico a 1, (𝓡∂ 2).IsInteriorPoint (h k t))
    (hp : ∀ k, (𝓡∂ 2).IsBoundaryPoint (h k 1))
    (hinj : ∀ k j, ∀ t ∈ Ico a 1, ∀ s ∈ Ico a 1, h k t = h j s → k = j ∧ t = s) :
    ∃ g, StraightenedEnds h a C g :=
  let ⟨_, _, _, hE⟩ := exists_endTails hC hCi ha hc hs hi hp hinj
  ⟨_, hE.straightenedEnds hc hs hv hi hp hinj⟩

end Canon
