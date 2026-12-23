/-
Closing the strands of a family of relative band germs: the glued maps.
-/
import Canon.Lemmas.Skein.Bridge.Ribbon
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.RelFibred.Collared

/-!
# Closed strands of a family of relative band germs

Let a family of relative band germs `(B u, A u)` move only over the unit disc of the base chart
`e` of a fibre chart `ψ`.  Over a larger disc, bounded by a wall circle, the curves of the family
are, at the time `0`, whole closed curves and finitely many strands which end on the wall.  This
file closes every strand up, outside the wall, by a band of space read in the fibre chart, and
studies the closed germ obtained in this way.

## Main definitions

* `Skein.RelFibred.periodicGlue P Q`: the map of period `1` which is `P` on the first half of a
  period and `Q` on the second.
* `Skein.RelFibred.strandMap`, `Skein.RelFibred.closingMap`, `Skein.RelFibred.closedStrand`: a
  strand of the family, with the time slowed down near its two ends; a closing band; and the two
  glued periodically.
* `Skein.RelFibred.IsClosing`: the data of the strands, the closing bands, the truncation of the
  transverse parameter and the cut-off of the time, with the properties which make the closed
  strands a family of band germs.

## Main results

* `Skein.RelFibred.IsClosing.contMDiff_closedStrand`: the closed strand is jointly smooth in
  the time and the two parameters.
* `Skein.RelFibred.IsClosing.closedStrand_apply_zero`: its centre line is the strand of the time
  `u` followed by the centre line of the closing band.
* `Skein.RelFibred.IsClosing.injective_mfderiv_strandMap`: the strand part is immersed along the
  centre line.
* `Skein.RelFibred.IsClosing.closedStrand_injective`: the centre lines of the closed strands are
  embedded and pairwise disjoint.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-! ### Gluing two maps periodically -/

/-- The map of period `1` in the second variable which on the first half of each period is the
map `P` and on the second half the map `Q`, both read at the fractional part of the variable. -/
def periodicGlue (P Q : ℝ × ℝ × ℝ → W) (q : ℝ × ℝ × ℝ) : W :=
  if Int.fract q.2.1 < 1 / 2 then P (q.1, Int.fract q.2.1, q.2.2)
  else Q (q.1, Int.fract q.2.1, q.2.2)

omit [TopologicalSpace W] in
/-- The glued map has period `1` in the second variable. -/
theorem periodicGlue_add_one (P Q : ℝ × ℝ × ℝ → W) (u s t : ℝ) :
    periodicGlue P Q (u, s + 1, t) = periodicGlue P Q (u, s, t) := by
  simp only [periodicGlue, Int.fract_add_one]

omit [TopologicalSpace W] in
/-- On the first half of a period the glued map is the first map. -/
theorem periodicGlue_of_lt {P Q : ℝ × ℝ × ℝ → W} {u s t : ℝ} (h : Int.fract s < 1 / 2) :
    periodicGlue P Q (u, s, t) = P (u, Int.fract s, t) := by
  simp only [periodicGlue, if_pos h]

omit [TopologicalSpace W] in
/-- On the second half of a period the glued map is the second map. -/
theorem periodicGlue_of_le {P Q : ℝ × ℝ × ℝ → W} {u s t : ℝ} (h : 1 / 2 ≤ Int.fract s) :
    periodicGlue P Q (u, s, t) = Q (u, Int.fract s, t) := by
  simp only [periodicGlue, if_neg (not_lt.2 h)]

omit [TopologicalSpace W] in
/-- Near a parameter in the first half of a period the glued map is the first map, translated,
if the two maps agree near the beginning of the period. -/
theorem eventually_periodicGlue_eq_left {P Q : ℝ × ℝ × ℝ → W} {η : ℝ} (hη : 0 < η)
    (h : ∀ u t, ∀ s ∈ Ioo (-η) η, P (u, s, t) = Q (u, s + 1, t)) {q₀ : ℝ × ℝ × ℝ}
    (hq₀ : Int.fract q₀.2.1 < 1 / 2) :
    ∀ᶠ q in 𝓝 q₀, periodicGlue P Q q = P (q.1, q.2.1 - ⌊q₀.2.1⌋, q.2.2) := by
  obtain ⟨r, hr, hrη, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ η ∧ r ≤ 1 / 2 ∧
      r ≤ 1 / 2 - Int.fract q₀.2.1 :=
    ⟨min η (min (1 / 2) (1 / 2 - Int.fract q₀.2.1)), lt_min hη (lt_min (by norm_num)
      (by linarith)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) q₀ := by fun_prop
  have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, |q.2.1 - q₀.2.1| < r :=
    hc.eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hev] with q hq
  obtain ⟨u, s, t⟩ := q
  have hf0 := Int.fract_nonneg q₀.2.1
  have hfl : q₀.2.1 = Int.fract q₀.2.1 + ⌊q₀.2.1⌋ := (Int.fract_add_floor _).symm
  rw [abs_lt] at hq
  simp only at hq ⊢
  rcases lt_or_ge (s - ⌊q₀.2.1⌋) 0 with hneg | hpos
  · -- just before the beginning of the period
    have hfr : Int.fract s = s - ⌊q₀.2.1⌋ + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊q₀.2.1⌋ - 1, ?_⟩
      push_cast
      ring
    rw [periodicGlue_of_le (by rw [hfr]; linarith), hfr]
    exact (h u t _ ⟨by linarith, by linarith⟩).symm
  · have hfr : Int.fract s = s - ⌊q₀.2.1⌋ := by
      rw [Int.fract_eq_iff]
      exact ⟨hpos, by linarith, ⌊q₀.2.1⌋, by ring⟩
    rw [periodicGlue_of_lt (by rw [hfr]; linarith), hfr]

omit [TopologicalSpace W] in
/-- Near a parameter in the second half of a period the glued map is the second map,
translated, if the two maps agree near the middle of the period. -/
theorem eventually_periodicGlue_eq_right {P Q : ℝ × ℝ × ℝ → W} {η : ℝ} (hη : 0 < η)
    (h : ∀ u t, ∀ s ∈ Ioo (1 / 2 - η) (1 / 2 + η), P (u, s, t) = Q (u, s, t))
    {q₀ : ℝ × ℝ × ℝ} (hq₀ : 1 / 2 ≤ Int.fract q₀.2.1) :
    ∀ᶠ q in 𝓝 q₀, periodicGlue P Q q = Q (q.1, q.2.1 - ⌊q₀.2.1⌋, q.2.2) := by
  have hf1 := Int.fract_lt_one q₀.2.1
  obtain ⟨r, hr, hrη, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ η ∧ r ≤ 1 - Int.fract q₀.2.1 :=
    ⟨min η (1 - Int.fract q₀.2.1), lt_min hη (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) q₀ := by fun_prop
  have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, |q.2.1 - q₀.2.1| < r :=
    hc.eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hev] with q hq
  obtain ⟨u, s, t⟩ := q
  have hfl : q₀.2.1 = Int.fract q₀.2.1 + ⌊q₀.2.1⌋ := (Int.fract_add_floor _).symm
  rw [abs_lt] at hq
  simp only at hq ⊢
  have hfr : Int.fract s = s - ⌊q₀.2.1⌋ := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, ⌊q₀.2.1⌋, by ring⟩
  rcases lt_or_ge (s - ⌊q₀.2.1⌋) (1 / 2) with hlt | hge
  · rw [periodicGlue_of_lt (by rw [hfr]; exact hlt), hfr]
    exact h u t _ ⟨by linarith, by linarith⟩
  · rw [periodicGlue_of_le (by rw [hfr]; exact hge), hfr]

/-- The glued map is smooth, if the first map is smooth on the first half of the period, the
second map on the second half, and the two agree near the middle and, translated by the period,
near the beginning. -/
theorem contMDiff_periodicGlue {P Q : ℝ × ℝ × ℝ → W} {η : ℝ} (hη : 0 < η)
    (h1 : ∀ u t, ∀ s ∈ Ioo (1 / 2 - η) (1 / 2 + η), P (u, s, t) = Q (u, s, t))
    (h2 : ∀ u t, ∀ s ∈ Ioo (-η) η, P (u, s, t) = Q (u, s + 1, t))
    (hP : ∀ q : ℝ × ℝ × ℝ, q.2.1 ∈ Ico (0 : ℝ) (1 / 2) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ P q)
    (hQ : ∀ q : ℝ × ℝ × ℝ, q.2.1 ∈ Ico (1 / 2 : ℝ) 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Q q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (periodicGlue P Q) := by
  intro q₀
  have hsh : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 - (⌊q₀.2.1⌋ : ℝ), q.2.2) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hfr : q₀.2.1 - ⌊q₀.2.1⌋ = Int.fract q₀.2.1 := rfl
  rcases lt_or_ge (Int.fract q₀.2.1) (1 / 2) with hlt | hge
  · have hPq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ P (q₀.1, q₀.2.1 - (⌊q₀.2.1⌋ : ℝ), q₀.2.2) :=
      hP _ ⟨by rw [hfr]; exact Int.fract_nonneg _, by rw [hfr]; exact hlt⟩
    exact (ContMDiffAt.comp q₀ hPq hsh.contMDiffAt).congr_of_eventuallyEq
      (eventually_periodicGlue_eq_left hη h2 hlt)
  · have hQq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Q (q₀.1, q₀.2.1 - (⌊q₀.2.1⌋ : ℝ), q₀.2.2) :=
      hQ _ ⟨by rw [hfr]; exact hge, by rw [hfr]; exact Int.fract_lt_one _⟩
    exact (ContMDiffAt.comp q₀ hQq hsh.contMDiffAt).congr_of_eventuallyEq
      (eventually_periodicGlue_eq_right hη h1 hge)

/-! ### Differentials of maps which agree on the axes -/

/-- If two maps of the plane into a manifold are differentiable at a point and agree near this
point on the two lines through it parallel to the axes, and the differential of the second one
at the point is injective, so is the differential of the first. -/
theorem injective_mfderiv_of_eventuallyEq_axes {f g : ℝ × ℝ → W} {q : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f q) (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g q)
    (h1 : ∀ᶠ s in 𝓝 q.1, f (s, q.2) = g (s, q.2)) (h2 : ∀ᶠ t in 𝓝 q.2, f (q.1, t) = g (q.1, t))
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g q)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f q) := by
  have hι1 : HasFDerivAt (fun s : ℝ => ((s, q.2) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hι2 : HasFDerivAt (fun t : ℝ => ((q.1, t) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hm1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, q.2) : ℝ × ℝ)) q.1 :=
    hι1.differentiableAt.mdifferentiableAt
  have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((q.1, t) : ℝ × ℝ)) q.2 :=
    hι2.differentiableAt.mdifferentiableAt
  have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, q.2) : ℝ × ℝ)) q.1 =
      ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hι1.fderiv
  have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((q.1, t) : ℝ × ℝ)) q.2 =
      ContinuousLinearMap.inr ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hι2.fderiv
  have e1 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ fun s : ℝ => ((s, q.2) : ℝ × ℝ)) q.1 =
      mfderiv 𝓘(ℝ, ℝ) I (g ∘ fun s : ℝ => ((s, q.2) : ℝ × ℝ)) q.1 :=
    Filter.EventuallyEq.mfderiv_eq h1
  have e2 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ fun t : ℝ => ((q.1, t) : ℝ × ℝ)) q.2 =
      mfderiv 𝓘(ℝ, ℝ) I (g ∘ fun t : ℝ => ((q.1, t) : ℝ × ℝ)) q.2 :=
    Filter.EventuallyEq.mfderiv_eq h2
  have c1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) q.1 (g := f)
    (f := fun s : ℝ => ((s, q.2) : ℝ × ℝ)) hf hm1
  have c1' := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) q.1 (g := g)
    (f := fun s : ℝ => ((s, q.2) : ℝ × ℝ)) hg hm1
  have c2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) q.2 (g := f)
    (f := fun t : ℝ => ((q.1, t) : ℝ × ℝ)) hf hm2
  have c2' := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) q.2 (g := g)
    (f := fun t : ℝ => ((q.1, t) : ℝ × ℝ)) hg hm2
  rw [e1, c1', hd1] at c1
  rw [e2, c2', hd2] at c2
  set Lf : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I f q with hLf
  set Lg : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I g q with hLg
  have k1 : Lg.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = Lf.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    c1
  have k2 : Lg.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) = Lf.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    c2
  have key : Lf = Lg := by
    rw [← ContinuousLinearMap.coprod_comp_inl_inr Lf, ← ContinuousLinearMap.coprod_comp_inl_inr Lg,
      k1, k2]
  have hinj' : Function.Injective Lg := hinj
  rw [← key] at hinj'
  exact hinj'

variable {F : Type*} [TopologicalSpace F] {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {B : ℝ → Fin n → ℝ × ℝ → W} {A : ℝ → Fin m → ℝ × ℝ → W}

/-! ### Families of relative band germs -/

/-- A family of relative band germs is jointly smooth in the time and the two parameters at the
parameters of the closed germs and at the inner parameters of the rectangles. -/
theorem IsRelGermFamily.contMDiffAt_relGerm (hG : IsRelGermFamily I s χ δ B A)
    {y : Fin (n + m)} {q : ℝ × ℝ × ℝ}
    (hq : relPer n m y = true ∨ (q.2.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Ioo (-1 : ℝ) 1)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => relGerm (B q.1) (A q.1) y q.2) q := by
  induction y using Fin.addCases with
  | left i =>
    simp only [relGerm_castAdd]
    exact (hG.1 i).contMDiffAt
  | right j =>
    simp only [relGerm_natAdd]
    have hq' : q.2.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Ioo (-1 : ℝ) 1 := by simpa using hq
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) :=
      isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)
    exact (hG.2.1 j q ⟨mem_univ _, Ioo_subset_Icc_self hq'.1,
      Ioo_subset_Icc_self hq'.2⟩).contMDiffAt (Filter.mem_of_superset
        (hopen.mem_nhds ⟨mem_univ _, hq'.1, hq'.2⟩)
        (prod_mono subset_rfl (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))

/-- A relative band germ is immersed along its centre lines, at the parameters in the interior
of the windows. -/
theorem IsRelBandGerm.injective_mfderiv_relGerm (hba : IsRelBandGerm I s χ δ b a)
    {y : Fin (n + m)} {σ : ℝ} (hσ : window (relPer n m) y ∈ 𝓝 σ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (relGerm b a y) (σ, 0)) := by
  induction y using Fin.addCases with
  | left i =>
    rw [relGerm_castAdd]
    exact hba.isBandGerm.2.2.1 i σ
  | right j =>
    rw [relGerm_natAdd]
    have hσ' : σ ∈ Ioo (0 : ℝ) 1 := by simpa using window_mem_nhds_iff.1 hσ
    have hnhds : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hσ'.1 hσ'.2) (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [← mfderivWithin_of_mem_nhds hnhds]
    exact hba.injective_mfderivWithin j σ (Ioo_subset_Icc_self hσ')

/-! ### The closed germ of a strand -/

/-- The **strand map** of the curve `y` of a family of relative band germs: the point of
parameter `(u, s, t)` is the point `(a + l * s, T t)` of the germ of the time `u * μ s`.  It runs
through the part of the curve with the parameters `a + l * s`, the time being slowed down by the
cut-off `μ` and the transverse parameter truncated by `T`. -/
def strandMap (B : ℝ → Fin n → ℝ × ℝ → W) (A : ℝ → Fin m → ℝ × ℝ → W) (y : Fin (n + m))
    (a l : ℝ) (μ T : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : W :=
  relGerm (B (q.1 * μ q.2.1)) (A (q.1 * μ q.2.1)) y (a + l * q.2.1, T q.2.2)

/-- The **closing map** of a band `C` of space read in a chart `ψ`: the point of parameter
`(u, s, t)` is the image of the point `(2 * s - 1, T t)` of the band.  It does not depend on
the time `u`. -/
def closingMap (ψ : EuclideanSpace ℝ (Fin 3) → W) (C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (T : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : W :=
  ψ (C (2 * q.2.1 - 1, T q.2.2))

/-- The **closed strand**: the map of period `1` in the second variable which on the first half
of a period is the strand map of the part `[a, b]` of the curve `y` and on the second half the
closing map of the band `C`. -/
def closedStrand (ψ : EuclideanSpace ℝ (Fin 3) → W) (B : ℝ → Fin n → ℝ × ℝ → W)
    (A : ℝ → Fin m → ℝ × ℝ → W) (y : Fin (n + m)) (a b : ℝ)
    (C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (μ T : ℝ → ℝ) : ℝ × ℝ × ℝ → W :=
  periodicGlue (strandMap B A y a (2 * (b - a)) μ T) (closingMap ψ C T)

/-- **Closing data** for a family of relative band germs `(B u, A u)` which moves only over the
unit disc of the chart `e`, the base chart of the fibre chart `ψ`.  There is a wall radius
`ρ₁ > ρ > 1`; the strands are the parts `[α κ, β κ]` of the curves `x κ`, which at the time `0`
lie over the closed disc of radius `ρ₁` and end on the wall, are pairwise disjoint, and contain
every parameter whose point lies over the open disc of radius `ρ₁`, except for the closed
curves which lie entirely over this disc; the bands `C κ` of space lie outside the wall and
continue the strand `κ`, at the time `0`, beyond its two ends, by the germ of the family near
the exit and near the entry; `T` truncates the transverse parameter to the size `η` and is the
identity near `0`; and the cut-off `μ` vanishes near the two ends of the half period `[0, 1/2]`
and is `1` on `[d, 1/2 - d]`, which contains in its interior all parameters of the strands,
read affinely on `[0, 1/2]`, whose points lie over the closed disc of radius `ρ`. -/
structure IsClosing (p : W → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → W) (B : ℝ → Fin n → ℝ × ℝ → W)
    (A : ℝ → Fin m → ℝ × ℝ → W) (ρ ρ₁ : ℝ) {K : ℕ} (x : Fin K → Fin (n + m))
    (α β : Fin K → ℝ) (C : Fin K → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (μ T : ℝ → ℝ)
    (η d : ℝ) : Prop where
  /-- The disc over which the germs are compared contains the unit disc. -/
  one_lt : 1 < ρ
  /-- The wall lies outside the disc over which the germs are compared. -/
  lt : ρ < ρ₁
  /-- A strand is a nondegenerate interval shorter than a period. -/
  lt_lt : ∀ κ, α κ < β κ ∧ β κ < α κ + 1
  /-- A strand of an arc does not reach the ends of the arc. -/
  mem_Ioo : ∀ κ, relPer n m (x κ) = false → 0 < α κ ∧ β κ < 1
  /-- The strands lie inside the wall at the time `0`. -/
  mem_closedBall : ∀ κ, ∀ σ ∈ Icc (α κ) (β κ),
    p (relGerm (B 0) (A 0) (x κ) (σ, 0)) ∈ e.symm '' Metric.closedBall 0 ρ₁
  /-- The exits of the strands are not inside the wall. -/
  notMem_ball : ∀ κ, p (relGerm (B 0) (A 0) (x κ) (β κ, 0)) ∉ e.symm '' Metric.ball 0 ρ₁
  /-- Different strands have no parameter point in common. -/
  eq_of_sameParam : ∀ κ κ', ∀ σ ∈ Icc (α κ) (β κ), ∀ σ' ∈ Icc (α κ') (β κ'),
    SameParam (relPer n m) (x κ) (x κ') σ σ' → κ = κ'
  /-- Every parameter inside the wall lies on a closed curve which is entirely inside the wall
  or in the interior of a strand. -/
  cover : ∀ y, ∀ σ ∈ window (relPer n m) y,
    p (relGerm (B 0) (A 0) y (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁ →
    (relPer n m y = true ∧
      ∀ σ', p (relGerm (B 0) (A 0) y (σ', 0)) ∈ e.symm '' Metric.ball 0 ρ₁) ∨
    ∃ κ, x κ = y ∧ ∃ z : ℤ, σ + z ∈ Ioo (α κ) (β κ)
  /-- The closing bands are smooth. -/
  contDiff : ∀ κ, ContDiff ℝ ∞ (C κ)
  /-- A closing band leaves along the germ of its strand at the exit. -/
  apply_exit : ∀ κ s t, |s| < 2 * η → |t| < η →
    ψ (C κ (s, t)) = relGerm (B 0) (A 0) (x κ) (β κ + (β κ - α κ) * s, t)
  /-- A closing band arrives along the germ of its strand at the entry. -/
  apply_entry : ∀ κ s t, |s - 1| < 2 * η → |t| < η →
    ψ (C κ (s, t)) = relGerm (B 0) (A 0) (x κ) (α κ - (β κ - α κ) * (1 - s), t)
  /-- The closing bands are immersed along their centre lines. -/
  injective_fderiv : ∀ κ, ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ (C κ) (s, 0))
  /-- The centre lines of the closing bands are embedded and pairwise disjoint. -/
  injective : ∀ κ κ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    C κ (s, 0) = C κ' (s', 0) → κ = κ' ∧ s = s'
  /-- The centre lines of the closing bands lie outside the wall. -/
  lt_norm : ∀ κ, ∀ s ∈ Ioo (0 : ℝ) 1, ρ₁ < ‖Reidemeister.shadowL (C κ (s, 0))‖
  /-- The size of the junctions is positive. -/
  pos : 0 < η
  /-- The size of the junctions is at most `1`. -/
  le_one : η ≤ 1
  /-- The truncation is smooth. -/
  contDiff_trunc : ContDiff ℝ ∞ T
  /-- The truncation takes its values in the junction size. -/
  abs_trunc_lt : ∀ t, |T t| < η
  /-- The truncation is the identity near `0`. -/
  trunc_eq : ∀ t, |t| ≤ η / 2 → T t = t
  /-- The cut-off is smooth. -/
  contDiff_cutoff : ContDiff ℝ ∞ μ
  /-- The cut-off takes its values in the unit interval. -/
  cutoff_mem : ∀ s, μ s ∈ Icc (0 : ℝ) 1
  /-- The cut-off vanishes near the two ends of the half period. -/
  cutoff_eq_zero : ∀ s, s ≤ η ∨ 1 / 2 - η ≤ s → μ s = 0
  /-- The cut-off is `1` in the middle of the half period. -/
  cutoff_eq_one : ∀ s ∈ Icc d (1 / 2 - d), μ s = 1
  /-- The parameters of the strands over the disc of radius `ρ` lie in the middle of the half
  period. -/
  mem_Ioo_of_mem : ∀ κ, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
    p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0)) ∈
      e.symm '' Metric.closedBall 0 ρ → s ∈ Ioo d (1 / 2 - d)

namespace IsClosing

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → W} {ρ ρ₁ : ℝ} {K : ℕ} {x : Fin K → Fin (n + m)}
  {α β : Fin K → ℝ} {C : Fin K → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {μ T : ℝ → ℝ} {η d : ℝ}

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Near the middle of the period the strand map is the closing map. -/
theorem strandMap_eq_closingMap (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (κ : Fin K)
    (u t : ℝ) {s : ℝ} (hs : s ∈ Ioo (1 / 2 - η) (1 / 2 + η)) :
    strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, s, t) =
      closingMap ψ (C κ) T (u, s, t) := by
  have hμ : μ s = 0 := h.cutoff_eq_zero s (Or.inr hs.1.le)
  simp only [strandMap, closingMap, hμ, mul_zero]
  rw [h.apply_exit κ (2 * s - 1) (T t) (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
    (h.abs_trunc_lt t)]
  congr 2
  ring

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Near the beginning of the period the strand map is the closing map of the period before. -/
theorem strandMap_eq_closingMap_add_one (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (κ : Fin K) (u t : ℝ) {s : ℝ} (hs : s ∈ Ioo (-η) η) :
    strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, s, t) =
      closingMap ψ (C κ) T (u, s + 1, t) := by
  have hμ : μ s = 0 := h.cutoff_eq_zero s (Or.inl hs.2.le)
  simp only [strandMap, closingMap, hμ, mul_zero]
  rw [h.apply_entry κ (2 * (s + 1) - 1) (T t)
    (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]) (h.abs_trunc_lt t)]
  congr 2
  ring

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The parameters of the first half of the period are parameters of the strand. -/
theorem mem_Ico (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (κ : Fin K) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) (1 / 2)) : α κ + 2 * (β κ - α κ) * s ∈ Ico (α κ) (β κ) := by
  have hl := (h.lt_lt κ).1
  refine ⟨?_, ?_⟩
  · nlinarith [hs.1]
  · nlinarith [hs.2]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The parameters of a strand lie in the interior of the window of its curve. -/
theorem window_mem_nhds (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (κ : Fin K) {σ : ℝ}
    (hσ : σ ∈ Icc (α κ) (β κ)) : window (relPer n m) (x κ) ∈ 𝓝 σ := by
  rw [window_mem_nhds_iff]
  cases hx : relPer n m (x κ)
  · exact Or.inr ⟨(h.mem_Ioo κ hx).1.trans_le hσ.1, hσ.2.trans_lt (h.mem_Ioo κ hx).2⟩
  · exact Or.inl rfl

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The parameters of a strand are parameters of its curve. -/
theorem mem_window (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (κ : Fin K) {σ : ℝ}
    (hσ : σ ∈ Icc (α κ) (β κ)) : σ ∈ window (relPer n m) (x κ) :=
  mem_of_mem_nhds (h.window_mem_nhds κ hσ)

/-- The strand map is smooth on the first half of the period. -/
theorem contMDiffAt_strandMap (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A) (κ : Fin K) {q : ℝ × ℝ × ℝ}
    (hq : q.2.1 ∈ Ico (0 : ℝ) (1 / 2)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T) q := by
  have hin : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ =>
      (q.1 * μ q.2.1, α κ + 2 * (β κ - α κ) * q.2.1, T q.2.2) := by
    rw [contMDiff_iff_contDiff]
    have h1 := h.contDiff_cutoff
    have h2 := h.contDiff_trunc
    fun_prop
  have hσ := h.mem_Ico κ hq
  have hw := window_mem_nhds_iff.1 (h.window_mem_nhds κ (Ico_subset_Icc_self hσ))
  have hT := abs_lt.1 ((h.abs_trunc_lt q.2.2).trans_le h.le_one)
  exact ContMDiffAt.comp q (hG.contMDiffAt_relGerm (y := x κ)
    (q := (q.1 * μ q.2.1, α κ + 2 * (β κ - α κ) * q.2.1, T q.2.2))
    (hw.imp_right fun hw' => ⟨hw', hT.1, hT.2⟩)) hin.contMDiffAt

/-- The closing map is smooth. -/
theorem contMDiff_closingMap (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (κ : Fin K) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (closingMap ψ (C κ) T) := by
  have hin : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun q : ℝ × ℝ × ℝ =>
      C κ (2 * q.2.1 - 1, T q.2.2) := by
    rw [contMDiff_iff_contDiff]
    have h1 := h.contDiff κ
    have h2 := h.contDiff_trunc
    fun_prop
  exact hψ.comp hin

/-- The closed strands are smooth. -/
theorem contMDiff_closedStrand (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A) (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (κ : Fin K) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T) :=
  contMDiff_periodicGlue h.pos (fun u t _ hs => h.strandMap_eq_closingMap κ u t hs)
    (fun u t _ hs => h.strandMap_eq_closingMap_add_one κ u t hs)
    (fun _ hq => h.contMDiffAt_strandMap hG κ hq) fun q _ => (h.contMDiff_closingMap hψ κ) q

/-! ### Stationary parameters -/

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A parameter of a family which moves only over a disc of a chart of the base, whose point
does not lie over the disc at some time, is stationary: at all times the germ of the family
along the transverse line at this parameter is that of the time `0`. -/
theorem _root_.Skein.RelFibred.IsLocalFamilyOn.eventually_eq_of_notMem {N : ℕ}
    {G : ℝ → Fin N → ℝ × ℝ → W} {per : Fin N → Bool} {r : ℝ}
    (hloc : IsLocalFamilyOn p e r G per) {y : Fin N} {σ : ℝ} (hσ : σ ∈ window per y) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hn : p (G u₀ y (σ, 0)) ∉ e.symm '' Metric.closedBall 0 r)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∀ᶠ t in 𝓝 (0 : ℝ), G u y (σ, t) = G 0 y (σ, t) := by
  rcases hloc y σ hσ with h1 | h2
  · exact h1 u hu
  · exact absurd (h2 u₀ hu₀) hn

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A point of a family which moves only over a disc lies over a larger disc at every time, if
it does at the time `0`. -/
theorem _root_.Skein.RelFibred.IsLocalFamilyOn.mem_closedBall_of_mem {N : ℕ}
    {G : ℝ → Fin N → ℝ × ℝ → W} {per : Fin N → Bool} {r r' : ℝ}
    (hloc : IsLocalFamilyOn p e r G per) (hr : r ≤ r')
    {y : Fin N} {σ : ℝ} (hσ : σ ∈ window per y)
    (h0 : p (G 0 y (σ, 0)) ∈ e.symm '' Metric.closedBall 0 r') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : p (G u y (σ, 0)) ∈ e.symm '' Metric.closedBall 0 r' := by
  rcases hloc y σ hσ with h1 | h2
  · rw [(h1 u hu).self_of_nhds]
    exact h0
  · exact image_mono (Metric.closedBall_subset_closedBall hr) (h2 u hu)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A point of a family which moves only over a disc lies over a larger open disc at the time
`0`, if it does at some time. -/
theorem _root_.Skein.RelFibred.IsLocalFamilyOn.mem_ball_zero_of_mem {N : ℕ}
    {G : ℝ → Fin N → ℝ × ℝ → W} {per : Fin N → Bool} {r r' : ℝ}
    (hloc : IsLocalFamilyOn p e r G per) (hr : r < r')
    {y : Fin N} {σ : ℝ} (hσ : σ ∈ window per y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : p (G u y (σ, 0)) ∈ e.symm '' Metric.ball 0 r') :
    p (G 0 y (σ, 0)) ∈ e.symm '' Metric.ball 0 r' := by
  rcases hloc y σ hσ with h1 | h2
  · rw [← (h1 u hu).self_of_nhds]
    exact h
  · exact image_mono (Metric.closedBall_subset_ball hr) (h2 0 ⟨le_rfl, zero_le_one⟩)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A parameter of the first half of the period lies in the middle, where the cut-off is `1`,
or its point does not lie over the unit disc at the time `0`. -/
theorem mem_Ioo_or_notMem (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (κ : Fin K) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    s ∈ Ioo d (1 / 2 - d) ∨ p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0)) ∉
      e.symm '' Metric.closedBall 0 1 := by
  by_cases hm : p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0)) ∈
      e.symm '' Metric.closedBall 0 ρ
  · exact Or.inl (h.mem_Ioo_of_mem κ s hs hm)
  · exact Or.inr fun hm' => hm (image_mono (Metric.closedBall_subset_closedBall h.one_lt.le) hm')

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The truncation vanishes at `0`. -/
theorem trunc_zero (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) : T 0 = 0 :=
  h.trunc_eq 0 (by rw [abs_zero]; linarith [h.pos])

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Near `0` the truncation is the identity. -/
theorem eventually_trunc_eq (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) :
    ∀ᶠ t in 𝓝 (0 : ℝ), T t = t := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos h.pos)] with t ht
  have h1 := Metric.mem_ball.1 ht
  rw [Real.dist_eq, sub_zero] at h1
  exact h.trunc_eq t h1.le

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The parameters of the closed first half of the period are parameters of the strand. -/
theorem mem_Icc (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (κ : Fin K) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : α κ + 2 * (β κ - α κ) * s ∈ Icc (α κ) (β κ) := by
  have hl := (h.lt_lt κ).1
  exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- At a stationary parameter the strand map does not depend on the time, near the centre
line. -/
theorem eventually_strandMap_eq (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m)) (κ : Fin K)
    {s : ℝ} (hσ : α κ + 2 * (β κ - α κ) * s ∈ window (relPer n m) (x κ))
    (hn : p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0)) ∉
      e.symm '' Metric.closedBall 0 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, s, t) =
      strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (0, s, t) := by
  have hu' : u * μ s ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hu.1 (h.cutoff_mem s).1, mul_le_one₀ hu.2 (h.cutoff_mem s).1 (h.cutoff_mem s).2⟩
  have hev := hloc.eventually_eq_of_notMem hσ ⟨le_rfl, zero_le_one⟩ hn hu'
  have hT : Filter.Tendsto T (𝓝 0) (𝓝 0) := by
    have := h.contDiff_trunc.continuous.tendsto 0
    rwa [h.trunc_zero] at this
  filter_upwards [hT.eventually hev] with t ht
  simp only [strandMap, zero_mul]
  exact ht

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- On the centre line the strand map is the centre line of the strand at the same time. -/
theorem strandMap_apply_zero (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m)) (κ : Fin K)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, s, 0) =
      relGerm (B u) (A u) (x κ) (α κ + 2 * (β κ - α κ) * s, 0) := by
  simp only [strandMap, h.trunc_zero]
  rcases h.mem_Ioo_or_notMem κ hs with hm | hn
  · rw [h.cutoff_eq_one s ⟨hm.1.le, hm.2.le⟩, mul_one]
  · have hσ := h.mem_window κ (h.mem_Icc κ hs)
    have hu' : u * μ s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 (h.cutoff_mem s).1,
        mul_le_one₀ hu.2 (h.cutoff_mem s).1 (h.cutoff_mem s).2⟩
    have e1 := (hloc.eventually_eq_of_notMem hσ ⟨le_rfl, zero_le_one⟩ hn hu').self_of_nhds
    have e2 := (hloc.eventually_eq_of_notMem hσ ⟨le_rfl, zero_le_one⟩ hn hu).self_of_nhds
    exact e1.trans e2.symm

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- In the middle of the first half of the period the strand map is the germ of the strand at
the same time, run through affinely. -/
theorem eventually_strandMap_eq_relGerm (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (κ : Fin K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo d (1 / 2 - d)) (u : ℝ) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, 0),
      strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, r.1, r.2) =
        relGerm (B u) (A u) (x κ) (α κ + 2 * (β κ - α κ) * r.1, r.2) := by
  have h1 : ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, 0), r.1 ∈ Ioo d (1 / 2 - d) :=
    (continuous_fst.tendsto (s₀, (0 : ℝ))).eventually (isOpen_Ioo.mem_nhds hs₀)
  have h2 : ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, 0), T r.2 = r.2 :=
    (continuous_snd.tendsto (s₀, (0 : ℝ))).eventually h.eventually_trunc_eq
  filter_upwards [h1, h2] with r hr1 hr2
  simp only [strandMap]
  rw [h.cutoff_eq_one r.1 ⟨hr1.1.le, hr1.2.le⟩, mul_one, hr2]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- At the time `0` the strand map is the germ of the strand, run through affinely, near the
centre line. -/
theorem eventually_strandMap_zero_eq (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (κ : Fin K)
    (s₀ : ℝ) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, 0),
      strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (0, r.1, r.2) =
        relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * r.1, r.2) := by
  have h2 : ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, 0), T r.2 = r.2 :=
    (continuous_snd.tendsto (s₀, (0 : ℝ))).eventually h.eventually_trunc_eq
  filter_upwards [h2] with r hr2
  simp only [strandMap, zero_mul]
  rw [hr2]

/-- A map of the strip which near a parameter of the first half of the period is the germ of a
strand at a time of `[0, 1]`, run through affinely, is immersed there. -/
theorem injective_mfderiv_of_eventuallyEq (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A) (κ : Fin K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) (1 / 2))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {f : ℝ × ℝ → W}
    (hf : f =ᶠ[𝓝 (s₀, 0)]
      fun r => relGerm (B u) (A u) (x κ) (α κ + 2 * (β κ - α κ) * r.1, r.2)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s₀, 0)) := by
  rw [hf.mfderiv_eq]
  have hw := h.window_mem_nhds κ (Ico_subset_Icc_self (h.mem_Ico κ hs₀))
  have hba := hG.2.2 u hu
  have hl : 2 * (β κ - α κ) ≠ 0 := by linarith [(h.lt_lt κ).1]
  have hA : HasFDerivAt (fun r : ℝ × ℝ => (α κ + 2 * (β κ - α κ) * r.1, r.2))
      (((2 * (β κ - α κ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s₀, 0) :=
    ((hasFDerivAt_fst.const_mul (2 * (β κ - α κ))).const_add (α κ)).prodMk hasFDerivAt_snd
  refine Bridge.injective_mfderiv_comp_of_hasFDerivAt (f := relGerm (B u) (A u) (x κ))
    ((hba.eventually_contMDiffAt_relGerm hw).self_of_nhds.mdifferentiableAt (by simp)) hA
    (hba.injective_mfderiv_relGerm hw) ?_
  intro v w hvw
  have h1 := congrArg Prod.fst hvw
  have h2 := congrArg Prod.snd hvw
  simp only [ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  exact Prod.ext (mul_left_cancel₀ hl h1) h2

/-- At a fixed time the strand map is differentiable on the first half of the period. -/
theorem mdifferentiableAt_strandMap (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hG : IsRelGermFamily I s χ δ B A) (κ : Fin K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) (1 / 2))
    (v : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
      (fun r : ℝ × ℝ => strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (v, r.1, r.2))
      (s₀, 0) := by
  have hinc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun r : ℝ × ℝ => (v, r.1, r.2) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  exact (ContMDiffAt.comp (s₀, (0 : ℝ)) (h.contMDiffAt_strandMap hG κ (q := (v, s₀, 0)) hs₀)
    hinc.contMDiffAt).mdifferentiableAt (by simp)

/-- The strand map is immersed along its centre line, on the first half of the period, at the
times of `[0, 1]`. -/
theorem injective_mfderiv_strandMap
    (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hpc : Continuous p) (hcl : IsClosed (e.symm '' Metric.closedBall 0 1)) (κ : Fin K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) (1 / 2)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (fun r : ℝ × ℝ => strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, r.1, r.2))
      (s₀, 0)) := by
  rcases h.mem_Ioo_or_notMem κ (Ico_subset_Icc_self hs₀) with hm | hn
  · exact h.injective_mfderiv_of_eventuallyEq hG κ hs₀ hu
      (h.eventually_strandMap_eq_relGerm κ hm u)
  · -- a stationary parameter: the differential is that of the time `0`
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hσ₀ := Ico_subset_Icc_self (h.mem_Ico κ hs₀)
    have hw := h.window_mem_nhds κ hσ₀
    have haff : Continuous fun s : ℝ => α κ + 2 * (β κ - α κ) * s := by fun_prop
    -- the parameters near `s₀` are parameters of the curve and stationary
    have hev1 : ∀ᶠ s in 𝓝 s₀, α κ + 2 * (β κ - α κ) * s ∈ window (relPer n m) (x κ) :=
      haff.continuousAt.eventually hw
    have hcore : ContinuousAt (fun σ => p (relGerm (B 0) (A 0) (x κ) (σ, 0)))
        (α κ + 2 * (β κ - α κ) * s₀) :=
      hpc.continuousAt.comp (((hG.2.2 0 h0).continuousOn_core (x κ)).continuousAt hw)
    have hcomp : ContinuousAt
        (fun s => p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0))) s₀ :=
      ContinuousAt.comp (g := fun σ => p (relGerm (B 0) (A 0) (x κ) (σ, 0)))
        (f := fun s : ℝ => α κ + 2 * (β κ - α κ) * s) hcore haff.continuousAt
    have hev2 : ∀ᶠ s in 𝓝 s₀, p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0)) ∉
        e.symm '' Metric.closedBall 0 1 :=
      hcomp.eventually (hcl.isOpen_compl.mem_nhds hn)
    refine injective_mfderiv_of_eventuallyEq_axes (q := (s₀, 0))
      (h.mdifferentiableAt_strandMap hG κ hs₀ u) (h.mdifferentiableAt_strandMap hG κ hs₀ 0) ?_ ?_
      (h.injective_mfderiv_of_eventuallyEq hG κ hs₀ h0 (h.eventually_strandMap_zero_eq κ s₀))
    · filter_upwards [hev1, hev2] with s hs1 hs2
      exact (h.eventually_strandMap_eq hloc κ hs1 hs2 hu).self_of_nhds
    · exact h.eventually_strandMap_eq hloc κ (h.mem_window κ hσ₀) hn hu

/-! ### The closed strands -/

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- On the first half of a period a closed strand is the strand map. -/
theorem closedStrand_of_lt (ψ : EuclideanSpace ℝ (Fin 3) → W) (B : ℝ → Fin n → ℝ × ℝ → W)
    (A : ℝ → Fin m → ℝ × ℝ → W) (y : Fin (n + m)) (a b : ℝ)
    (C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (μ T : ℝ → ℝ) (u t : ℝ) {s : ℝ}
    (hs : Int.fract s < 1 / 2) :
    closedStrand ψ B A y a b C μ T (u, s, t) =
      strandMap B A y a (2 * (b - a)) μ T (u, Int.fract s, t) :=
  periodicGlue_of_lt hs

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- On the second half of a period a closed strand is the closing map. -/
theorem closedStrand_of_le (ψ : EuclideanSpace ℝ (Fin 3) → W) (B : ℝ → Fin n → ℝ × ℝ → W)
    (A : ℝ → Fin m → ℝ × ℝ → W) (y : Fin (n + m)) (a b : ℝ)
    (C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (μ T : ℝ → ℝ) (u t : ℝ) {s : ℝ}
    (hs : 1 / 2 ≤ Int.fract s) :
    closedStrand ψ B A y a b C μ T (u, s, t) = closingMap ψ C T (u, Int.fract s, t) :=
  periodicGlue_of_le hs

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Near a parameter of the first half of a period a closed strand is the strand map,
translated. -/
theorem eventually_closedStrand_eq_strandMap (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (κ : Fin K) (u : ℝ) {s₀ : ℝ} (t₀ : ℝ) (hs₀ : Int.fract s₀ < 1 / 2) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, t₀), closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, r.1, r.2) =
      strandMap B A (x κ) (α κ) (2 * (β κ - α κ)) μ T (u, r.1 - ⌊s₀⌋, r.2) := by
  have h1 := eventually_periodicGlue_eq_left h.pos
    (fun u t _ hs => h.strandMap_eq_closingMap_add_one κ u t hs) (q₀ := (u, s₀, t₀)) hs₀
  have hc : Continuous fun r : ℝ × ℝ => (u, r.1, r.2) := by fun_prop
  exact (hc.tendsto (s₀, t₀)).eventually h1

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Near a parameter of the second half of a period a closed strand is the closing band,
translated. -/
theorem eventually_closedStrand_eq_closing (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (κ : Fin K) (u : ℝ) {s₀ : ℝ} (hs₀ : 1 / 2 ≤ Int.fract s₀) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, 0), closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, r.1, r.2) =
      ψ (C κ (2 * (r.1 - ⌊s₀⌋) - 1, r.2)) := by
  have h1 := eventually_periodicGlue_eq_right h.pos
    (fun u t _ hs => h.strandMap_eq_closingMap κ u t hs) (q₀ := (u, s₀, 0)) hs₀
  have hc : Continuous fun r : ℝ × ℝ => (u, r.1, r.2) := by fun_prop
  have h2 : ∀ᶠ r : ℝ × ℝ in 𝓝 (s₀, 0), T r.2 = r.2 :=
    (continuous_snd.tendsto (s₀, (0 : ℝ))).eventually h.eventually_trunc_eq
  filter_upwards [(hc.tendsto (s₀, 0)).eventually h1, h2] with r hr1 hr2
  refine hr1.trans ?_
  simp only [closingMap, hr2]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- **The centre line of a closed strand**: at the parameters of the first half of a period,
the middle included, its points are the points of the strand at the same time; at the others
they are the points of the centre line of the closing band. -/
theorem closedStrand_apply_zero (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m)) (κ : Fin K)
    (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (Int.fract s ≤ 1 / 2 ∧ closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, s, 0) =
        relGerm (B u) (A u) (x κ) (α κ + 2 * (β κ - α κ) * Int.fract s, 0)) ∨
      (1 / 2 < Int.fract s ∧ closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, s, 0) =
        ψ (C κ (2 * Int.fract s - 1, 0))) := by
  have hf0 := Int.fract_nonneg s
  rcases lt_trichotomy (Int.fract s) (1 / 2) with hlt | heq | hgt
  · exact Or.inl ⟨hlt.le, by
      rw [closedStrand_of_lt _ _ _ _ _ _ _ _ _ _ _ hlt,
        h.strandMap_apply_zero hloc κ ⟨hf0, hlt.le⟩ hu]⟩
  · refine Or.inl ⟨heq.le, ?_⟩
    rw [closedStrand_of_le _ _ _ _ _ _ _ _ _ _ _ heq.ge,
      ← h.strandMap_eq_closingMap κ u 0 (s := Int.fract s)
        ⟨by rw [heq]; linarith [h.pos], by rw [heq]; linarith [h.pos]⟩,
      h.strandMap_apply_zero hloc κ ⟨hf0, heq.le⟩ hu]
  · refine Or.inr ⟨hgt, ?_⟩
    rw [closedStrand_of_le _ _ _ _ _ _ _ _ _ _ _ hgt.le]
    simp only [closingMap, h.trunc_zero]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The points of the strands lie inside the wall at all times. -/
theorem mem_closedBall_relGerm (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m)) (κ : Fin K)
    {σ : ℝ} (hσ : σ ∈ Icc (α κ) (β κ)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    p (relGerm (B u) (A u) (x κ) (σ, 0)) ∈ e.symm '' Metric.closedBall 0 ρ₁ :=
  hloc.mem_closedBall_of_mem (h.one_lt.le.trans h.lt.le) (h.mem_window κ hσ)
    (h.mem_closedBall κ σ hσ) hu

/-- The points of the centre lines of the closing bands lie outside the wall. -/
theorem notMem_closedBall_closing [IsManifold I ∞ W] {o : Manifold.Orientation I W}
    (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (hψ : IsFibreChart o p e ψ) (κ : Fin K)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    p (ψ (C κ (c, 0))) ∉ e.symm '' Metric.closedBall 0 ρ₁ := by
  intro hm
  have h1 := (hψ.mem_symm_image_iff.1 hm).2
  rw [hψ.chart_proj, mem_closedBall_zero_iff] at h1
  exact absurd h1 (not_le.2 (h.lt_norm κ c hc))

/-- **The centre lines of the closed strands are embedded and pairwise disjoint**, at the times
of `[0, 1]`. -/
theorem closedStrand_injective [IsManifold I ∞ W] {o : Manifold.Orientation I W}
    (h : IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d) (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hψ : IsFibreChart o p e ψ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {κ κ' : Fin K} {s s' : ℝ}
    (heq : closedStrand ψ B A (x κ) (α κ) (β κ) (C κ) μ T (u, s, 0) =
      closedStrand ψ B A (x κ') (α κ') (β κ') (C κ') μ T (u, s', 0)) :
    κ = κ' ∧ ∃ z : ℤ, s' = s + z := by
  have hf0 := Int.fract_nonneg s
  have hf0' := Int.fract_nonneg s'
  have hfin : Int.fract s' = Int.fract s → ∃ z : ℤ, s' = s + z := fun hff =>
    ⟨⌊s'⌋ - ⌊s⌋, by
      have e1 := Int.fract_add_floor s
      have e2 := Int.fract_add_floor s'
      push_cast
      linarith⟩
  rcases h.closedStrand_apply_zero hloc κ s hu with ⟨hf, e1⟩ | ⟨hf, e1⟩ <;>
    rcases h.closedStrand_apply_zero hloc κ' s' hu with ⟨hf', e2⟩ | ⟨hf', e2⟩
  · -- two points of strands
    rw [e1, e2] at heq
    have hσ := h.mem_Icc κ ⟨hf0, hf⟩
    have hσ' := h.mem_Icc κ' ⟨hf0', hf'⟩
    have hsp := (hG.2.2 u hu).sameParam (h.mem_window κ hσ) (h.mem_window κ' hσ') heq
    obtain rfl := h.eq_of_sameParam κ κ' _ hσ _ hσ' hsp
    refine ⟨rfl, hfin ?_⟩
    have hl := h.lt_lt κ
    have hσeq : α κ + 2 * (β κ - α κ) * Int.fract s' = α κ + 2 * (β κ - α κ) * Int.fract s := by
      obtain ⟨-, hsp' | ⟨-, z, hz⟩⟩ := hsp
      · exact hsp'
      · have hz1 : |(z : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hσ.1, hσ.2, hσ'.1, hσ'.2]
        have hz0 : z = 0 := by
          have : |z| < 1 := by exact_mod_cast hz1
          exact Int.abs_lt_one_iff.1 this
        rw [hz, hz0, Int.cast_zero, add_zero]
    have hl' : 2 * (β κ - α κ) ≠ 0 := by linarith
    exact mul_left_cancel₀ hl' (add_left_cancel hσeq)
  · -- a point of a strand and a point of a closing band
    rw [e1, e2] at heq
    have hc : 2 * Int.fract s' - 1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [Int.fract_lt_one s']⟩
    exact absurd (heq ▸ h.mem_closedBall_relGerm hloc κ (h.mem_Icc κ ⟨hf0, hf⟩) hu)
      (h.notMem_closedBall_closing hψ κ' hc)
  · rw [e1, e2] at heq
    have hc : 2 * Int.fract s - 1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [Int.fract_lt_one s]⟩
    exact absurd (heq ▸ h.mem_closedBall_relGerm hloc κ' (h.mem_Icc κ' ⟨hf0', hf'⟩) hu)
      (h.notMem_closedBall_closing hψ κ hc)
  · -- two points of closing bands
    rw [e1, e2] at heq
    obtain ⟨rfl, hcc⟩ := h.injective κ κ' (2 * Int.fract s - 1)
      ⟨by linarith, by linarith [Int.fract_lt_one s]⟩ (2 * Int.fract s' - 1)
      ⟨by linarith, by linarith [Int.fract_lt_one s']⟩ (hψ.injective heq)
    exact ⟨rfl, hfin (by linarith)⟩

end IsClosing

end Skein.RelFibred
