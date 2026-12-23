/-
Functionals on Euclidean space averaged over one coordinate.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Integral
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotTerms
import Canon.Lemmas.RefinedNotions.LocalConstancy.ApplyFamily
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Functionals cut along a coordinate

The average of an array along a vector, at a small scale, is an integral of arrays each of which
depends on the values at the points with one value of a coordinate only.  So a functional applied to
the average is the integral of functionals that see these points only.

## Main definitions

* `BVTheory.lineAverage`: the average of an array along a vector.
* `BVTheory.sliceFunctional`: the part of a functional that sees one value of a coordinate.
* `BVTheory.SeesOnly`: functionals that depend on the values in a set of points.

## Main results

* `BVTheory.IsDistribution.apply_intervalIntegral`: functionals commute with integrals over
  intervals.
* `BVTheory.exists_integral_sliceFunctional`: the average over a coordinate is an integral of parts.
-/

open scoped Manifold ContDiff Topology
open Set Function MeasureTheory Filter

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {F : Functional E k}

/-! ### Smooth families of arrays -/

/-- A member of a smooth family is smooth. -/
theorem isSmoothKernel_of_family {σ : ℝ → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) (t : ℝ) :
    IsSmoothKernel (σ t) :=
  isSmoothKernel_iff_contDiff.2 (hσ.comp (contDiff_const.prodMk contDiff_id))

/-- The integrals over an interval of a smooth family of arrays are a smooth family. -/
theorem contDiff_intervalIntegral_family {σ : ℝ → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) (a : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => ∫ y in a..p.1, σ y p.2 := by
  have he : (fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => ∫ y in a..p.1, σ y p.2) =
      fun p => (p.1 - a) • ∫ r in (0 : ℝ)..1, σ (a + (p.1 - a) * r) p.2 := funext fun p => by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun r => σ r p.2) (p.1 - a) a
    simpa using h.symm
  rw [he]
  refine (contDiff_fst.sub contDiff_const).smul (contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n))) r => σ (a + (p.1 - a) * r) p.2) ?_)
  exact hσ.comp ((contDiff_const.add (((contDiff_fst.comp contDiff_fst).sub contDiff_const).mul
    contDiff_snd)).prodMk (contDiff_snd.comp contDiff_fst))

/-- **A functional with compact support commutes with the integral of a smooth family over an
interval.** -/
theorem IsDistribution.apply_intervalIntegral (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) {σ : ℝ → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) (a b : ℝ) :
    (F fun x => ∫ y in a..b, σ y x) = ∫ y in a..b, F (σ y) := by
  have hc : ∀ x, Continuous fun r => σ r x := fun x =>
    (hσ.comp (contDiff_id.prodMk contDiff_const)).continuous
  let S : ℝ → Kernel E k := fun t x => ∫ y in a..t, σ y x
  have hd : ∀ t, HasDerivAt (fun r => F (S r)) (F (σ t)) t := fun t => by
    refine (hF.hasDerivAt_apply hFc (σ := S) (contDiff_intervalIntegral_family hσ a) t).congr_deriv
      (congrArg F (funext fun x => funext fun α => ?_))
    exact (hasDerivAt_pi.1 (intervalIntegral.integral_hasDerivAt_right
      ((hc x).intervalIntegrable a t) ((hc x).stronglyMeasurableAtFilter _ _)
      (hc x).continuousAt) α).deriv
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => hd t)
    ((hF.contDiff_apply hFc hσ).continuous.intervalIntegrable _ _)
  have h0 : S a = 0 := funext fun x => by simp [S]
  rw [h, h0, hF.map_zero, sub_zero]

/-- The projection of a smooth family is one. -/
theorem contDiff_projectKernel_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ : P → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) :
    ContDiff ℝ ∞ fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      E.projectKernel (σ p.1) p.2 := by
  refine contDiff_pi.2 fun α => ContDiff.sum fun β _ => ContDiff.mul ?_ (contDiff_pi.1 hσ β)
  exact contDiff_prod fun i _ => (contMDiff_iff_contDiff.1 (E.contMDiff_proj (α i) (β i))).comp
    ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) i).comp contDiff_snd)

/-! ### Averages along a vector -/

variable {ρ : ℝ → ℝ} {l : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ}
  {v : Fin k → EuclideanSpace ℝ (Fin n)} {t : ℝ} {s : Kernel E k}

/-- The average of the projection of an array along a vector, with a weight on the unit interval,
at the scale `t`. -/
def lineAverage (ρ : ℝ → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin n)) (t : ℝ) (s : Kernel E k) :
    Kernel E k :=
  fun x => ∫ z in (0 : ℝ)..1, ρ z • E.projectKernel s (x - (t * z) • v)

/-- The averages at all scales are a smooth family. -/
theorem contDiff_lineAverage (hρ : ContDiff ℝ ∞ ρ) (hs : IsSmoothKernel s) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => lineAverage ρ v p.1 s p.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × (Fin k → EuclideanSpace ℝ (Fin n))) × ℝ =>
      q.1.2 - (q.1.1 * q.2) • v :=
    (contDiff_snd.comp contDiff_fst).sub
      (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).smul contDiff_const)
  have h2 := (isSmoothKernel_iff_contDiff.1 hs.projectKernel).comp h1
  have h3 : ContDiff ℝ ∞ fun q : (ℝ × (Fin k → EuclideanSpace ℝ (Fin n))) × ℝ => ρ q.2 :=
    hρ.comp contDiff_snd
  exact contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n))) z =>
      ρ z • E.projectKernel s (p.2 - (p.1 * z) • v)) (h3.smul h2)

/-- The array that has at `x` the value at the point with the value `y` of the coordinate `l` on the
line through `x`, with a weight at the scale `t`. -/
def sliceArray (ρ : ℝ → ℝ) (l : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (t : ℝ) (s : Kernel E k) (y : ℝ) : Kernel E k :=
  fun x => (t⁻¹ * ρ (t⁻¹ * (l x - y))) • E.projectKernel s (x + (y - l x) • v)

/-- These arrays are a smooth family. -/
theorem contDiff_sliceArray_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hρ : ContDiff ℝ ∞ ρ) (hl : ContDiff ℝ ∞ l) {σ : P → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) :
    ContDiff ℝ ∞ fun p : (ℝ × P) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      sliceArray ρ l v t (σ p.1.2) p.1.1 p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : (ℝ × P) × (Fin k → EuclideanSpace ℝ (Fin n)) => l p.2 :=
    hl.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × P) × (Fin k → EuclideanSpace ℝ (Fin n)) => p.1.1 :=
    contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (ℝ × P) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      (p.1.2, p.2 + (p.1.1 - l p.2) • v) :=
    (contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.add ((h1.sub h0).smul contDiff_const))
  have h3 := (contDiff_projectKernel_family hσ).comp h2
  have h4 : ContDiff ℝ ∞ fun p : (ℝ × P) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      t⁻¹ * ρ (t⁻¹ * (l p.2 - p.1.1)) :=
    contDiff_const.mul (hρ.comp (contDiff_const.mul (h0.sub h1)))
  exact h4.smul h3

/-- For one array and all values of the coordinate they are a smooth family. -/
theorem contDiff_sliceArray (hρ : ContDiff ℝ ∞ ρ) (hl : ContDiff ℝ ∞ l) (hs : IsSmoothKernel s) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      sliceArray ρ l v t s p.1 p.2 := by
  have h1 := contDiff_sliceArray_family (v := v) (t := t) hρ hl (P := ℝ) (σ := fun _ => s)
    ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      ((p.1, (0 : ℝ)), p.2) := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have h3 := h1.comp h2
  exact h3

/-- **The average is an integral of slices.** -/
theorem lineAverage_eq_integral (hρ : support ρ ⊆ Ioc 0 1) (ht : 0 < t) {a b : ℝ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (ha : a < l x - t) (hb : l x ≤ b) (s : Kernel E k) :
    lineAverage ρ v t s x = ∫ y in a..b, sliceArray ρ l v t s y x := by
  let f : ℝ → (Fin k → Fin E.size) → ℝ := fun w =>
    (t⁻¹ * ρ (t⁻¹ * w)) • E.projectKernel s (x - w • v)
  have h1 : lineAverage ρ v t s x = ∫ z, ρ z • E.projectKernel s (x - (t * z) • v) :=
    intervalIntegral.integral_eq_integral_of_support_subset
      ((support_smul_subset_left ρ _).trans hρ)
  have h2 : ∫ z, ρ z • E.projectKernel s (x - (t * z) • v) = t • ∫ z, f (t * z) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [f]
    rw [inv_mul_cancel_left₀ ht.ne', smul_smul, mul_inv_cancel_left₀ ht.ne']
  have h3 : ∫ y in a..b, f (l x - y) = ∫ y, f (l x - y) := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun y hy => ?_
    have hy' : t⁻¹ * (l x - y) ∈ Ioc (0 : ℝ) 1 := hρ fun h0 => hy (by simp [f, h0])
    have h4 : 0 < l x - y := (mul_pos_iff_of_pos_left (inv_pos.2 ht)).1 hy'.1
    have h5 := hy'.2
    rw [inv_mul_le_iff₀ ht, mul_one] at h5
    exact ⟨by linarith, by linarith⟩
  rw [h1, h2, Measure.integral_comp_mul_left, abs_inv, abs_of_pos ht, smul_smul,
    mul_inv_cancel₀ ht.ne', one_smul, ← integral_sub_left_eq_self f volume (l x), ← h3]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [f, sliceArray]
  congr 2
  module

/-! ### Parts of functionals -/

/-- The part of a functional that sees the value `y` of a coordinate, at the scale `t`. -/
def sliceFunctional (F : Functional E k) (ρ : ℝ → ℝ) (l : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (t y : ℝ) : Functional E k :=
  onSmooth fun s => F (sliceArray ρ l v t s y)

/-- It is a functional whose support is moved to the points with that value. -/
theorem IsDistribution.sliceFunctional_spec (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hρ : ContDiff ℝ ∞ ρ) (hρs : support ρ ⊆ Ioc 0 1)
    (hl : ContDiff ℝ ∞ l) (ht : 0 < t) (y : ℝ) :
    IsDistribution (sliceFunctional F ρ l v t y) ∧ distSupport (sliceFunctional F ρ l v t y) ⊆
      (fun x => x + (y - l x) • v) '' (distSupport F ∩ {x | |y - l x| ≤ t}) := by
  have hm : Continuous fun x : Fin k → EuclideanSpace ℝ (Fin n) => x + (y - l x) • v :=
    continuous_id.add ((continuous_const.sub hl.continuous).smul continuous_const)
  have hA : ∀ {s : Kernel E k}, IsSmoothKernel s → IsSmoothKernel (sliceArray ρ l v t s y) :=
    fun hs => isSmoothKernel_of_family (contDiff_sliceArray hρ hl hs) y
  have hH : ∀ {s : Kernel E k}, IsSmoothKernel s →
      sliceFunctional F ρ l v t y s = F (sliceArray ρ l v t s y) := fun hs => onSmooth_apply _ hs
  refine isDistribution_of_localised ((hFc.inter_right (isClosed_le ((continuous_const.sub
      hl.continuous).abs) continuous_const)).image hm)
    (fun s s' hs hs' => ?_) (fun c s hs => ?_) (fun s hs => onSmooth_of_not _ hs)
    (fun φ hφ hφ1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [hH hs, hH hs', hH (hs.add hs'),
      ← hF.map_add _ _ ((isAdmissible_iff hFc).2 (hA hs)) ((isAdmissible_iff hFc).2 (hA hs'))]
    refine congrArg F (funext fun x => funext fun α => ?_)
    simp [sliceArray, FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib]
  · rw [hH hs, hH (hs.const_smul c), ← hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hA hs))]
    refine congrArg F (funext fun x => funext fun α => ?_)
    simp [sliceArray, FieldBundle.projectKernel, mul_left_comm _ c, Finset.mul_sum]
  · rw [hH hs, hH (hs.mul_fun hφ)]
    refine hF.apply_congr hFc (hA (hs.mul_fun hφ)) (hA hs) fun x hx => ?_
    by_cases hxy : |y - l x| ≤ t
    · have h := hm.continuousAt.eventually (hφ1 _ ⟨x, ⟨hx, hxy⟩, rfl⟩)
      filter_upwards [h] with z hz
      simp only [sliceArray, projectKernel_mul_fun, Pi.smul_apply', hz, Pi.one_apply, one_smul]
    · have h : ∀ᶠ z in 𝓝 x, t < |y - l z| :=
        (continuous_const.sub hl.continuous).abs.continuousAt.eventually_const_lt (not_le.1 hxy)
      filter_upwards [h] with z hz
      have h0 : ρ (t⁻¹ * (l z - y)) = 0 := by
        by_contra hne
        have h1 := hρs hne
        have h2 : 0 < l z - y := (mul_pos_iff_of_pos_left (inv_pos.2 ht)).1 h1.1
        have h3 := h1.2
        rw [inv_mul_le_iff₀ ht, mul_one] at h3
        rw [abs_sub_comm, abs_of_pos h2] at hz
        exact absurd h3 (not_le.2 hz)
      simp [sliceArray, h0]
  · rw [hH hs, hH hs.projectKernel]
    exact congrArg F (funext fun x => by simp only [sliceArray, projectKernel_projectKernel])
  · have hσ' := contMDiff_family_iff_contDiff.1 hσ
    have hs : ∀ r, IsSmoothKernel (σ r) := fun r =>
      isSmoothKernel_iff_contDiff.2 (hσ'.comp (contDiff_const.prodMk contDiff_id))
    simp only [hH (hs _)]
    have h1 := contDiff_sliceArray_family (v := v) (t := t) hρ hl hσ'
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
        ((y, p.1), p.2) := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have h3 := h1.comp h2
    exact hF.contDiff_apply hFc h3

variable {C C' : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ}

/-- It has the same degree. -/
theorem sliceFunctional_mem (hF : F ∈ slotTerms E (fun _ : Fin k => C) d) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : support ρ ⊆ Ioc 0 1) (hl : ContDiff ℝ ∞ l) (ht : 0 < t)
    (hC : ∀ x ∈ distSupport F, ∀ y, |y - l x| ≤ t → ∀ i, (x + (y - l x) • v) i ∈ C') (y : ℝ) :
    sliceFunctional F ρ l v t y ∈ slotTerms E (fun _ : Fin k => C') d := by
  obtain ⟨hd, hc, -, hdeg⟩ := hF
  obtain ⟨h1, h2⟩ := hd.sliceFunctional_spec hc hρ hρs hl ht y (v := v)
  have hm : Continuous fun x : Fin k → EuclideanSpace ℝ (Fin n) => x + (y - l x) • v :=
    continuous_id.add ((continuous_const.sub hl.continuous).smul continuous_const)
  refine ⟨h1, ((hc.inter_right (isClosed_le ((continuous_const.sub hl.continuous).abs)
    continuous_const)).image hm).of_isClosed_subset (isClosed_distSupport _) h2, h2.trans ?_,
    fun s hs h0 => ?_⟩
  · rintro _ ⟨x, ⟨hx, hxy⟩, rfl⟩ i -
    exact hC x hx y hxy i
  · rw [sliceFunctional, onSmooth_apply _ hs.1]
    refine hdeg.apply_eq_zero hd hc (isSmoothKernel_of_family (contDiff_sliceArray hρ hl hs.1) y)
      fun x α hα => ?_
    rw [sliceArray, Pi.smul_apply, FieldBundle.projectKernel, Finset.sum_eq_zero fun β _ => ?_,
      smul_zero]
    by_cases h : ∏ i, E.proj ((x + (y - l x) • v) i) (α i) (β i) = 0
    · rw [h, zero_mul]
    · rw [h0 _ β (by rw [← wordDegree_eq_of_prod_proj_ne_zero h, hα]), mul_zero]

/-- The values of the functional depend only on the values of the array in a set of points. -/
def SeesOnly (F : Functional E k) (S : Set (Fin k → EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ s s', IsSmoothKernel s → IsSmoothKernel s' → EqOn s s' S → F s = F s'

/-- What sees a set of points sees a larger one. -/
theorem SeesOnly.mono {S S' : Set (Fin k → EuclideanSpace ℝ (Fin n))} (h : SeesOnly F S)
    (hS : S ⊆ S') : SeesOnly F S' :=
  fun s s' hs hs' he => h s s' hs hs' (he.mono hS)

/-- The part sees only the points with the given value of the coordinate. -/
theorem SeesOnly.sliceFunctional (hρ : ContDiff ℝ ∞ ρ) (hl : ContDiff ℝ ∞ l)
    {S : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hF : SeesOnly F S) (y : ℝ) :
    SeesOnly (sliceFunctional F ρ l v t y) ((fun x => x + (y - l x) • v) '' S) :=
  fun s s' hs hs' he => by
    rw [BVTheory.sliceFunctional, onSmooth_apply _ hs, onSmooth_apply _ hs']
    refine hF _ _ (isSmoothKernel_of_family (contDiff_sliceArray hρ hl hs) y)
      (isSmoothKernel_of_family (contDiff_sliceArray hρ hl hs') y) fun x hx => funext fun α => ?_
    have h := he ⟨x, hx, rfl⟩
    simp only [sliceArray, FieldBundle.projectKernel, Pi.smul_apply]
    rw [h]

/-- **A functional applied to the averages is the integral of its parts.** -/
theorem exists_integral_sliceFunctional (hF : F ∈ slotTerms E (fun _ : Fin k => C) d)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : support ρ ⊆ Ioc 0 1) (hl : ContDiff ℝ ∞ l) (ht : 0 < t)
    (hC' : IsCompact C')
    (hC : ∀ x ∈ distSupport F, ∀ y, |y - l x| ≤ t → ∀ i, (x + (y - l x) • v) i ∈ C') :
    ∃ I ∈ slotTerms E (fun _ : Fin k => C') d, ∃ a c : ℝ, ∀ s, IsSmoothKernel s →
      I s = F (lineAverage ρ v t s) ∧
      (ContDiff ℝ ∞ fun r => c * sliceFunctional F ρ l v t (a + c * r) s) ∧
      I s = ∫ r in (0 : ℝ)..1, c * sliceFunctional F ρ l v t (a + c * r) s := by
  obtain ⟨hd, hc, -, -⟩ := id hF
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn hl.continuous.continuousOn
  have hmem := sliceFunctional_mem hF hρ hρs hl ht hC
  set a : ℝ := -R - t - 2
  set b : ℝ := R + 1
  have hsm : ∀ s, IsSmoothKernel s → ContDiff ℝ ∞ fun y => sliceFunctional F ρ l v t y s :=
    fun s hs => by
      simp only [sliceFunctional, onSmooth_apply _ hs]
      exact hd.contDiff_apply hc (contDiff_sliceArray hρ hl hs)
  obtain ⟨I, hI, hIC, hIs⟩ := exists_isDistribution_integral (a := a) (b := b)
    (G := sliceFunctional F ρ l v t) (fun r _ => (hmem r).1) (isCompact_univ_pi fun _ => hC')
    (fun r _ => (hmem r).2.2.1) fun s hs => (hsm s hs.1).continuous.continuousOn
  refine ⟨I, ⟨hI, (isCompact_univ_pi fun _ => hC').of_isClosed_subset (isClosed_distSupport _) hIC,
    hIC, fun s hs hs0 => ?_⟩, a, b - a, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · rw [hIs s hs.1, intervalIntegral.integral_congr fun r _ => (hmem r).2.2.2 s hs hs0]
    simp
  · have hσ := contDiff_sliceArray (v := v) (t := t) hρ hl hs
    have h0 := hd.apply_intervalIntegral hc hσ a b
    have h1 : ∀ y, sliceFunctional F ρ l v t y s = F (sliceArray ρ l v t s y) := fun y => by
      rw [sliceFunctional, onSmooth_apply _ hs]
    rw [hIs s hs, intervalIntegral.integral_congr fun y _ => h1 y]
    refine h0.symm.trans (hd.apply_congr hc
      (isSmoothKernel_of_family (σ := fun r x => ∫ y in a..r, sliceArray ρ l v t s y x)
        (contDiff_intervalIntegral_family hσ a) b)
      (isSmoothKernel_of_family (σ := fun t => lineAverage ρ v t s) (contDiff_lineAverage hρ hs) t)
      fun x hx => ?_)
    have h2 : ∀ᶠ z in 𝓝 x, |l z| < R + 1 :=
      hl.continuous.abs.continuousAt.eventually_lt_const (lt_of_le_of_lt (hR x hx) (lt_add_one R))
    filter_upwards [h2] with z hz
    have h3 := abs_lt.1 hz
    exact (lineAverage_eq_integral hρs ht (by simp only [a]; linarith)
      (by simp only [b]; linarith) s).symm
  · exact contDiff_const.mul ((hsm s hs).comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  · have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun y => sliceFunctional F ρ l v t y s) (b - a) a
    rw [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h
    rw [hIs s hs, ← h, intervalIntegral.integral_const_mul]

end BVTheory
