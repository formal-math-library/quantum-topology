/-
Shifts of a surface along its boundary near a boundary point.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Shifts along the boundary

Near a boundary point of a surface with boundary there is a parameter `a` along the boundary and
a family of homeomorphisms of the surface, depending continuously on a number `d`, that fix
everything off a small compact set, keep the boundary, and move the boundary point with parameter
`a` to the one with parameter `a + d` for small `a`.  So a homeomorphism of the boundary near a
point that moves every parameter by the same small amount extends to the surface.

## Main results

* `Manifold.exists_boundaryShift`: the family.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Manifold

/-- The cutoff of a shift: one for coordinates within `R`, zero beyond `2 * R`. -/
def shiftCutoff (R p q : ℝ) : ℝ :=
  max 0 (min 1 (2 - max |p| |q| / R))

theorem shiftCutoff_of_le {R p q : ℝ} (hR : 0 < R) (hp : |p| ≤ R) (hq : |q| ≤ R) :
    shiftCutoff R p q = 1 := by
  have : max |p| |q| / R ≤ 1 := (div_le_one hR).2 (max_le hp hq)
  rw [shiftCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem shiftCutoff_of_two_le {R p q : ℝ} (hR : 0 < R) (h : 2 * R ≤ max |p| |q|) :
    shiftCutoff R p q = 0 := by
  have : 2 ≤ max |p| |q| / R := (le_div_iff₀ hR).2 h
  rw [shiftCutoff, min_eq_right (by linarith), max_eq_left (by linarith)]

theorem shiftCutoff_mem (R p q : ℝ) : shiftCutoff R p q ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_shiftCutoff (R : ℝ) : Continuous fun a : ℝ × ℝ => shiftCutoff R a.1 a.2 := by
  unfold shiftCutoff
  fun_prop

theorem abs_shiftCutoff_sub_le {R : ℝ} (hR : 0 < R) (p q q' : ℝ) :
    |shiftCutoff R p q - shiftCutoff R p q'| ≤ |q - q'| / R := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
    show 2 - max |p| |q| / R - (2 - max |p| |q'| / R) = (max |p| |q'| - max |p| |q|) / R by ring,
    abs_div, abs_of_pos hR]
  refine (div_le_div_iff_of_pos_right hR).2 ?_
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_sub_comm q q']
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- The shifted parameter increases with the parameter when the shift is small. -/
theorem strictMono_shift {R d : ℝ} (hR : 0 < R) (hd : |d| < R) (p : ℝ) :
    StrictMono fun q => q + shiftCutoff R p q * d := fun q q' h => by
  have h1 := abs_shiftCutoff_sub_le hR p q q'
  rw [abs_sub_comm q q', abs_of_pos (sub_pos.2 h)] at h1
  have h2 : |(shiftCutoff R p q' - shiftCutoff R p q) * d| < q' - q := by
    rw [abs_mul, abs_sub_comm]
    calc |shiftCutoff R p q - shiftCutoff R p q'| * |d|
        ≤ (q' - q) / R * |d| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < (q' - q) / R * R := mul_lt_mul_of_pos_left hd (div_pos (sub_pos.2 h) hR)
      _ = q' - q := div_mul_cancel₀ _ hR.ne'
  have h3 := (abs_lt.1 h2).1
  show q + shiftCutoff R p q * d < q' + shiftCutoff R p q' * d
  linarith

/-- The shift of a parameter takes every value. -/
theorem surjective_shift {R : ℝ} (p d : ℝ) :
    Surjective fun q => q + shiftCutoff R p q * d := fun y => by
  have hb : ∀ q, |shiftCutoff R p q * d| ≤ |d| := fun q => by
    rw [abs_mul, abs_of_nonneg (shiftCutoff_mem R p q).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (shiftCutoff_mem R p q).2
  have hc : Continuous fun q => q + shiftCutoff R p q * d :=
    continuous_id.add (((continuous_shiftCutoff R).comp
      (continuous_const.prodMk continuous_id)).mul continuous_const)
  obtain ⟨q, -, hq⟩ := intermediate_value_Icc
    (show y - |d| ≤ y + |d| by linarith [abs_nonneg d]) hc.continuousOn
    (show y ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hb (y - |d|))).2],
      by linarith [(abs_le.1 (hb (y + |d|))).1]⟩)
  exact ⟨q, hq⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- **Shifts along the boundary.**  Near a boundary point there are a parameter `κ` along the
boundary on an open set `U`, with inverse `line`, and a continuous family of bijections that keep
the boundary, fix what is off a compact subset `K` of `U`, fix the boundary points of parameter
beyond `2 * R` and add the shift to parameters up to `R`.  The set `U` may be taken in any given
neighbourhood of the point. -/
theorem exists_boundaryShift [IsManifold (𝓡∂ 2) ∞ X] {b₀ : X} (hb₀ : b₀ ∈ (𝓡∂ 2).boundary X)
    {O : Set X} (hO : O ∈ 𝓝 b₀) :
    ∃ (R : ℝ) (U K : Set X) (κ : X → ℝ) (line : ℝ → X) (Ψ : ℝ → X → X),
      0 < R ∧ IsOpen U ∧ b₀ ∈ U ∧ U ⊆ O ∧ κ b₀ = 0 ∧ line 0 = b₀ ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ line (Ioo (-(3 * R)) (3 * R)) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ d, ∀ x ∉ K, Ψ d x = x) ∧
      (∀ d, |d| < R → MapsTo (Ψ d) U U) ∧
      ContinuousOn line (Icc (-(3 * R)) (3 * R)) ∧
      (∀ a ∈ Icc (-(3 * R)) (3 * R),
        line a ∈ U ∩ (𝓡∂ 2).boundary X ∧ κ (line a) = a) ∧
      (∀ x ∈ U ∩ (𝓡∂ 2).boundary X, |κ x| ≤ 3 * R → line (κ x) = x) ∧
      Continuous (uncurry Ψ) ∧ (∀ d, |d| < R → Bijective (Ψ d)) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ d x, |d| < R → (Ψ d x ∈ (𝓡∂ 2).boundary X ↔ x ∈ (𝓡∂ 2).boundary X)) ∧
      (∀ d, ∀ x ∈ (𝓡∂ 2).boundary X, |d| < R → x ∈ U → |κ x| ≤ 3 * R →
        ∃ c ∈ Icc (0 : ℝ) 1, (|κ x| ≤ R → c = 1) ∧ (2 * R ≤ |κ x| → c = 0) ∧
          |κ x + c * d| ≤ 3 * R ∧ Ψ d x = line (κ x + c * d)) ∧
      (∀ d, ∀ x ∈ (𝓡∂ 2).boundary X, (x ∈ U → 2 * R ≤ |κ x|) → Ψ d x = x) := by
  classical
  set e := chartAt (EuclideanHalfSpace 2) b₀
  set a₀ := (e b₀).1 1
  have hb₀e : b₀ ∈ e.source := mem_chart_source _ _
  have hbd : ∀ b ∈ e.source, b ∈ (𝓡∂ 2).boundary X ↔ (e b).1 0 = 0 := fun b hb => by
    rw [show b ∈ (𝓡∂ 2).boundary X ↔ (𝓡∂ 2).IsBoundaryPoint b from Iff.rfl,
      Brouwer.isBoundaryPoint_iff_of_mem_source (𝓡∂ 2) e hb,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    exact eq_comm
  let pt : ℝ × ℝ → EuclideanHalfSpace 2 := fun a =>
    ⟨!₂[max a.1 0, a₀ + a.2], by simp⟩
  have hpt : Continuous pt :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst.max continuous_const, continuous_const.add continuous_snd]))
      |>.subtype_mk _
  have hpt0 : ∀ y : EuclideanHalfSpace 2, pt (y.1 0, y.1 1 - a₀) = y := fun y => by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [pt, max_eq_left y.2]
  have hb0 : pt (0, 0) = e b₀ := by
    conv_rhs => rw [← hpt0 (e b₀), (hbd b₀ hb₀e).1 hb₀]
    simp [a₀]
  set O' := interior O
  have hW : e.target ∩ e.symm ⁻¹' O' ∈ 𝓝 (pt (0, 0)) :=
    (e.symm.isOpen_inter_preimage isOpen_interior).mem_nhds ⟨hb0 ▸ e.map_source hb₀e, by
      show e.symm (pt (0, 0)) ∈ O'
      rw [hb0, e.left_inv hb₀e]
      exact mem_interior_iff_mem_nhds.2 hO⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hpt.continuousAt.preimage_mem_nhds hW)
  set R := δ / 4 with hR'
  have hR : 0 < R := by positivity
  have hinO : ∀ a : ℝ × ℝ, |a.1| ≤ 3 * R → |a.2| ≤ 3 * R → e.symm (pt a) ∈ O' := fun a h1 h2 => by
    refine (hball ?_).2
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)
  have hin : ∀ a : ℝ × ℝ, |a.1| ≤ 3 * R → |a.2| ≤ 3 * R → pt a ∈ e.target := fun a h1 h2 => by
    refine (hball ?_).1
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)
  let sh : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun d y =>
    pt (y.1 0, y.1 1 - a₀ + shiftCutoff R (y.1 0) (y.1 1 - a₀) * max (-R) (min R d))
  have hclamp : ∀ d : ℝ, |max (-R) (min R d)| ≤ R := fun d =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp' : ∀ d : ℝ, |d| < R → max (-R) (min R d) = d := fun d hd => by
    rw [min_eq_right (abs_lt.1 hd).2.le, max_eq_right (abs_lt.1 hd).1.le]
  have hfixed : ∀ d y, shiftCutoff R (y.1 0) (y.1 1 - a₀) = 0 → sh d y = y := fun d y h => by
    simp only [sh, h, zero_mul, add_zero, hpt0]
  have htgt : ∀ d, ∀ y ∈ e.target, sh d y ∈ e.target := fun d y hy => by
    by_cases h : 2 * R ≤ max |y.1 0| |y.1 1 - a₀|
    · rwa [hfixed d y (shiftCutoff_of_two_le hR h)]
    · push Not at h
      refine hin _ ((le_max_left _ _).trans (h.le.trans (by linarith))) ?_
      refine (abs_add_le _ _).trans ?_
      have h2 : |shiftCutoff R (y.1 0) (y.1 1 - a₀) * max (-R) (min R d)| ≤ R := by
        rw [abs_mul, abs_of_nonneg (shiftCutoff_mem _ _ _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (shiftCutoff_mem _ _ _).2).trans (hclamp d)
      linarith [le_max_right |y.1 0| |y.1 1 - a₀|]
  have hshc : Continuous (uncurry sh) := by
    have hc : ∀ i : Fin 2, Continuous fun a : ℝ × EuclideanHalfSpace 2 => a.2.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)
    exact hpt.comp ((hc 0).prodMk (((hc 1).sub continuous_const).add
      (((continuous_shiftCutoff R).comp ((hc 0).prodMk ((hc 1).sub continuous_const))).mul
        (continuous_const.max (continuous_const.min continuous_fst)))))
  let Ψ : ℝ → X → X := fun d x => if x ∈ e.source then e.symm (sh d (e x)) else x
  have hΨ : ∀ d x, x ∈ e.source → Ψ d x = e.symm (sh d (e x)) := fun d x hx => if_pos hx
  have hΨsrc : ∀ d x, x ∈ e.source → Ψ d x ∈ e.source ∧ e (Ψ d x) = sh d (e x) := fun d x hx => by
    rw [hΨ d x hx]
    exact ⟨e.map_target (htgt d _ (e.map_source hx)), e.right_inv (htgt d _ (e.map_source hx))⟩
  have hsh0 : ∀ d y, (sh d y).1 0 = y.1 0 := fun d y => by simp [sh, pt, max_eq_left y.2]
  have hΨbd : ∀ d x, Ψ d x ∈ (𝓡∂ 2).boundary X ↔ x ∈ (𝓡∂ 2).boundary X := fun d x => by
    by_cases hx : x ∈ e.source
    · rw [hbd _ (hΨsrc d x hx).1, hbd x hx, (hΨsrc d x hx).2, hsh0]
    · simp only [Ψ, if_neg hx]
  -- the moved points lie in a compact subset of the source
  have hS : IsClosed (e.symm '' (pt '' (Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R)))) := by
    refine (IsCompact.image_of_continuousOn ((isCompact_Icc.prod isCompact_Icc).image hpt)
      (e.continuousOn_symm.mono ?_)).isClosed
    rintro _ ⟨a, ⟨h1, h2⟩, rfl⟩
    exact hin a ((abs_le.2 h1).trans (by linarith)) ((abs_le.2 h2).trans (by linarith))
  have hout : ∀ d x, x ∉ e.symm '' (pt '' (Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R))) →
      Ψ d x = x := fun d x hx => by
    by_cases hxe : x ∈ e.source
    · rw [hΨ d x hxe, hfixed d _ (shiftCutoff_of_two_le hR (not_lt.1 fun h => hx ⟨e x,
        ⟨(_, _), ⟨abs_le.1 ((le_max_left _ _).trans h.le), abs_le.1 ((le_max_right _ _).trans h.le)⟩,
          hpt0 _⟩, e.left_inv hxe⟩)), e.left_inv hxe]
    · simp only [Ψ, if_neg hxe]
  have hΨc : Continuous (uncurry Ψ) := by
    refine continuous_iff_continuousAt.2 fun ⟨d, x⟩ => ?_
    by_cases hx : x ∈ e.source
    · have h0 : ContinuousAt (fun a : ℝ × X => e a.2) (d, x) :=
        ContinuousAt.comp (g := e) (f := Prod.snd) (x := (d, x)) (e.continuousAt hx)
          continuousAt_snd
      have h0' : ContinuousAt (fun a : ℝ × X => sh a.1 (e a.2)) (d, x) :=
        ContinuousAt.comp (g := uncurry sh) (f := fun a : ℝ × X => (a.1, e a.2)) (x := (d, x))
          hshc.continuousAt (continuousAt_fst.prodMk h0)
      have h1 : ContinuousAt (fun a : ℝ × X => e.symm (sh a.1 (e a.2))) (d, x) :=
        ContinuousAt.comp (g := e.symm) (f := fun a : ℝ × X => sh a.1 (e a.2)) (x := (d, x))
          (e.continuousAt_symm (htgt d _ (e.map_source hx))) h0'

      refine h1.congr ?_
      filter_upwards [(continuous_snd.continuousAt (x := (d, x))).preimage_mem_nhds
        (e.open_source.mem_nhds hx)] with a ha
      exact (hΨ a.1 a.2 ha).symm
    · refine continuousAt_snd.congr ?_
      have hx' : x ∈ (e.symm '' (pt '' (Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R))))ᶜ := by
        rintro ⟨y, ⟨a, ⟨h1, h2⟩, rfl⟩, rfl⟩
        exact hx (e.map_target
          (hin a ((abs_le.2 h1).trans (by linarith)) ((abs_le.2 h2).trans (by linarith))))
      filter_upwards [(continuous_snd.continuousAt (x := (d, x))).preimage_mem_nhds
        (hS.isOpen_compl.mem_nhds hx')] with a ha
      exact (hout a.1 a.2 ha).symm
  let κ : X → ℝ := fun x => (e x).1 1 - a₀
  have hpt1 : ∀ a, (pt a).1 1 - a₀ = a.2 := fun a => by simp [pt]
  have hline : ∀ a ∈ Icc (-(3 * R)) (3 * R), pt (0, a) ∈ e.target := fun a ha =>
    hin (0, a) (by simp; linarith) (abs_le.2 ha)
  set U := e.source ∩ O'
  set K := e.symm '' (pt '' (Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R))) with hK
  have hKU : K ⊆ U := by
    rintro _ ⟨_, ⟨a, ⟨h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨e.map_target (hin a ((abs_le.2 h1).trans (by linarith))
      ((abs_le.2 h2).trans (by linarith))), hinO a ((abs_le.2 h1).trans (by linarith))
      ((abs_le.2 h2).trans (by linarith))⟩
  have hKc : IsCompact K := by
    refine ((isCompact_Icc.prod isCompact_Icc).image hpt).image_of_continuousOn
      (e.continuousOn_symm.mono ?_)
    rintro _ ⟨a, ⟨h1, h2⟩, rfl⟩
    exact hin a ((abs_le.2 h1).trans (by linarith)) ((abs_le.2 h2).trans (by linarith))
  refine ⟨R, U, K, κ, fun a => e.symm (pt (0, a)), Ψ, hR, e.open_source.inter isOpen_interior,
    ⟨hb₀e, mem_interior_iff_mem_nhds.2 hO⟩, fun x hx => interior_subset hx.2, sub_self _,
    by show e.symm (pt (0, 0)) = b₀; rw [hb0, e.left_inv hb₀e], ?_, ?_, hKc, hKU, hout, ?_, ?_, ?_,
    ?_, hΨc, ?_, ?_, fun d x _ => hΨbd d x, ?_, ?_⟩
  · exact (((EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      ((𝓡∂ 2).contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓡∂ 2) (x := b₀)))).sub
      contMDiffOn_const).mono inter_subset_left
  · refine ((contMDiffOn_chart_symm (I := 𝓡∂ 2) (x := b₀)).comp
      (Manifold.HalfSpace.contMDiff_symm_comp
        (p := fun a : ℝ => !₂[max (0 : ℝ) 0, a₀ + a]) ?_ fun a => by simp).contMDiffOn ?_).congr ?_
    · refine (contDiff_euclidean.2 fun i => ?_).contMDiff
      fin_cases i <;> simp <;> fun_prop
    · intro a ha
      have hsymm : (𝓡∂ 2).symm !₂[max (0 : ℝ) 0, a₀ + a] = pt (0, a) :=
        Subtype.ext (Manifold.HalfSpace.val_symm (by simp))
      show (𝓡∂ 2).symm !₂[max (0 : ℝ) 0, a₀ + a] ∈ e.target
      rw [hsymm]
      exact hin (0, a) (by simp; linarith) (abs_le.2 (Ioo_subset_Icc_self ha))
    · intro a _
      show e.symm (pt (0, a)) = e.symm ((𝓡∂ 2).symm !₂[max (0 : ℝ) 0, a₀ + a])
      have hsymm : (𝓡∂ 2).symm !₂[max (0 : ℝ) 0, a₀ + a] = pt (0, a) :=
        Subtype.ext (Manifold.HalfSpace.val_symm (by simp))
      rw [hsymm]
  · intro d hd x hx
    by_cases hk : x ∈ K
    · by_contra hn
      have hnK : Ψ d x ∉ K := fun h => hn (hKU h)
      have := hout d x
      obtain ⟨_, ⟨a, ⟨h1, h2⟩, rfl⟩, rfl⟩ := hk
      have ht := hin a ((abs_le.2 h1).trans (by linarith)) ((abs_le.2 h2).trans (by linarith))
      refine hn ⟨(hΨsrc d _ (e.map_target ht)).1, ?_⟩
      rw [hΨ d _ (e.map_target ht), e.right_inv ht]
      have hp : (pt a).1 0 = max a.1 0 := by simp [pt]
      refine hinO _ ?_ ?_
      · simp only [hp]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans ((abs_le.2 h1).trans (by linarith))) (by linarith)
      · simp only [hpt1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (shiftCutoff_mem _ _ _).1]
        have := mul_le_of_le_one_left (abs_nonneg (max (-R) (min R d)))
          (shiftCutoff_mem R ((pt a).1 0) a.2).2
        linarith [hclamp d, abs_le.2 h2]
    · rwa [hout d x hk]
  · exact e.continuousOn_symm.comp (hpt.comp (continuous_const.prodMk continuous_id)).continuousOn
      hline
  · intro a ha
    have ht := hline a ha
    refine ⟨⟨⟨e.map_target ht, hinO (0, a) (by simp; linarith) (abs_le.2 ha)⟩, ?_⟩, ?_⟩
    · rw [hbd _ (e.map_target ht), e.right_inv ht]
      simp [pt]
    · show (e (e.symm (pt (0, a)))).1 1 - a₀ = a
      rw [e.right_inv ht, hpt1]
  · intro x hx _
    show e.symm (pt (0, (e x).1 1 - a₀)) = x
    have h := hpt0 (e x)
    rw [(hbd x hx.1.1).1 hx.2] at h
    rw [h, e.left_inv hx.1.1]
  · intro d hd
    have hinj : ∀ x y, Ψ d x = Ψ d y → x = y := fun x y h => by
      by_cases hx : x ∈ e.source <;> by_cases hy : y ∈ e.source
      · have h' : sh d (e x) = sh d (e y) := by rw [← (hΨsrc d x hx).2, h, (hΨsrc d y hy).2]
        have h0 : (e x).1 0 = (e y).1 0 := by rw [← hsh0 d (e x), h', hsh0]
        have h1 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1 - a₀) h'
        simp only [sh, hpt1, hclamp' d hd, h0] at h1
        have h2 : (e x).1 1 = (e y).1 1 := by
          linarith [(strictMono_shift hR hd ((e y).1 0)).injective h1]
        refine e.injOn hx hy (Subtype.ext ?_)
        ext i
        fin_cases i
        exacts [h0, h2]
      · exact absurd (h ▸ (hΨsrc d x hx).1) (by simpa only [Ψ, if_neg hy] using hy)
      · exact absurd (h.symm ▸ (hΨsrc d y hy).1) (by simpa only [Ψ, if_neg hx] using hx)
      · simpa only [Ψ, if_neg hx, if_neg hy] using h
    refine ⟨hinj, fun z => ?_⟩
    by_cases hz : z ∈ e.source
    · obtain ⟨q, hq⟩ := surjective_shift (R := R) ((e z).1 0) d ((e z).1 1 - a₀)
      simp only at hq
      by_cases hbox : 2 * R ≤ max |(e z).1 0| |q|
      · rw [shiftCutoff_of_two_le hR hbox, zero_mul, add_zero] at hq
        refine ⟨z, ?_⟩
        rw [hΨ d z hz, hfixed d _ (shiftCutoff_of_two_le hR (hq ▸ hbox)), e.left_inv hz]
      · push Not at hbox
        have ht : pt ((e z).1 0, q) ∈ e.target :=
          hin _ ((le_max_left _ _).trans (hbox.le.trans (by linarith)))
            ((le_max_right _ _).trans (hbox.le.trans (by linarith)))
        refine ⟨e.symm (pt ((e z).1 0, q)), ?_⟩
        rw [hΨ d _ (e.map_target ht), e.right_inv ht]
        have : sh d (pt ((e z).1 0, q)) = e z := by
          simp only [sh, hpt1, hclamp' d hd,
            show (pt ((e z).1 0, q)).1 0 = (e z).1 0 by simp [pt, max_eq_left (e z).2]]
          rw [hq, hpt0]
        rw [this, e.left_inv hz]
    · exact ⟨z, if_neg hz⟩
  · intro x
    by_cases hx : x ∈ e.source
    · rw [hΨ 0 x hx]
      have : sh 0 (e x) = e x := by
        simp only [sh, min_eq_right hR.le, max_eq_right (neg_nonpos.2 hR.le), mul_zero, add_zero,
          hpt0]
      rw [this, e.left_inv hx]
    · exact if_neg hx
  · intro d x hxb hd hxU hκ
    have hx := hxU.1
    refine ⟨shiftCutoff R 0 (κ x), shiftCutoff_mem _ _ _,
      fun h => shiftCutoff_of_le hR (by simpa using hR.le) h,
      fun h => shiftCutoff_of_two_le hR (h.trans (le_max_right _ _)), ?_, ?_⟩
    · by_cases h2 : 2 * R ≤ |κ x|
      · rwa [shiftCutoff_of_two_le hR (h2.trans (le_max_right _ _)), zero_mul, add_zero]
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (shiftCutoff_mem _ _ _).1]
        have h3 := mul_le_of_le_one_left (abs_nonneg d) (shiftCutoff_mem R 0 (κ x)).2
        linarith
    · show Ψ d x = e.symm (pt (0, κ x + shiftCutoff R 0 (κ x) * d))
      rw [hΨ d x hx]
      simp only [sh, hclamp' d hd, (hbd x hx).1 hxb, κ]
  · intro d x hxb h
    by_cases hx : x ∈ U
    · rw [hΨ d x hx.1, hfixed d _ (shiftCutoff_of_two_le hR ((h hx).trans (le_max_right _ _))),
        e.left_inv hx.1]
    · exact hout d x fun hk => hx (hKU hk)

end Manifold
