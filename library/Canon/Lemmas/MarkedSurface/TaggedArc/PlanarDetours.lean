/-
Two detours around a point of the plane are not isotopic.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCurves
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Detours around a point

A curve from `0` to `1` that misses `1/2` has a side on which it passes `1/2`, read off from the
lift of the curve along the exponential. Moving the curve with fixed ends and without hitting
`1/2` keeps this lift's two ends. So the detours above and below `1/2` are told apart.

## Main definitions and results

* `MarkedSurface.PlanarCurves.detour c`: the sheared segment from `0` to `1`.
* `MarkedSurface.PlanarCurves.PassesAbove`: a curve contains a path homotopic to the upper detour.
* `MarkedSurface.PlanarCurves.passesAbove_image_iff`: an isotopy fixing `0`, `1/2` and `1` keeps
  this.
-/

open Set unitInterval

noncomputable section

namespace MarkedSurface.PlanarCurves

/-- The marked points `0`, `1/2` and `1`. -/
def detourMarks : Finset ℂ := {0, 1 / 2, 1}

/-- The segment from `0` to `1`, bent by the shear. -/
def detour (c : ℝ) : Set ℂ := shear c '' realSegment 0 1

/-- The set `C` contains a path from `0` to `1` off `1/2` with the lift along the exponential of
the detour above `1/2`: the lift descends by half a turn. -/
def PassesAbove (C : Set ℂ) : Prop :=
  ∃ L : C(I, ℂ), L 0 = Complex.log (1 / 2) + Real.pi * Complex.I ∧ L 1 = Complex.log (1 / 2) ∧
    ∀ t, Complex.exp (L t) + 1 / 2 ∈ C

/-- The lift of the ends is kept by a homotopy with fixed ends which misses `1/2`. -/
theorem exists_lift_end (H : C(I × I, ℂ)) (hH : ∀ s t, H (s, t) ≠ 1 / 2)
    (h0 : ∀ s, H (s, 0) = H (0, 0)) (h1 : ∀ s, H (s, 1) = H (0, 1)) (L : C(I, ℂ))
    (hL : ∀ t, Complex.exp (L t) = H (0, t) - 1 / 2) :
    ∃ L' : C(I, ℂ), L' 0 = L 0 ∧ L' 1 = L 1 ∧ ∀ t, Complex.exp (L' t) + 1 / 2 = H (1, t) := by
  have cov := Complex.isCoveringMap_exp
  let K : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨H x - 1 / 2, sub_ne_zero.2 (hH x.1 x.2)⟩, by fun_prop⟩
  have hK : ∀ t, K (0, t) = ⟨Complex.exp (L t), Complex.exp_ne_zero _⟩ := fun t =>
    Subtype.ext (hL t).symm
  let F := cov.liftHomotopy K L hK
  have hF : ∀ s t, Complex.exp (F (s, t)) = H (s, t) - 1 / 2 := fun s t =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts K L hK) (s, t))
  have hend : ∀ t, (∀ s, H (s, t) = H (0, t)) → F (1, t) = L t := fun t ht => by
    have h := cov.isSeparatedMap.eq_of_comp_eq cov.isLocalHomeomorph.isLocallyInjective
      (g₁ := fun s => F (s, t)) (g₂ := fun _ => L t) (by fun_prop) continuous_const
      (funext fun s => Subtype.ext (((hF s t).trans (by rw [ht s])).trans (hL t).symm)) 0
      (cov.liftHomotopy_zero K L hK t)
    exact congrFun h 1
  exact ⟨⟨fun t => F (1, t), by fun_prop⟩, hend 0 h0, hend 1 h1, fun t => by
    simp [hF 1 t]⟩

/-- A moving family of homeomorphisms that fix `0`, `1/2` and `1` keeps the side on which a curve
passes `1/2`. -/
theorem passesAbove_image_iff (h : I → ℂ ≃ₜ ℂ) (hh : Continuous fun x : I × ℂ => h x.1 x.2)
    (h0 : h 0 = Homeomorph.refl ℂ) (hfix : ∀ s, ∀ z ∈ detourMarks, h s z = z) (C : Set ℂ) :
    PassesAbove (h 1 '' C) ↔ PassesAbove C := by
  have hmid : ∀ s w, h s w = 1 / 2 → w = 1 / 2 := fun s w e =>
    (h s).injective (e.trans (hfix s _ (by simp [detourMarks])).symm)
  have hlift : ∀ L : C(I, ℂ), L 0 = Complex.log (1 / 2) + Real.pi * Complex.I →
      L 1 = Complex.log (1 / 2) → Complex.exp (L 0) + 1 / 2 = 0 ∧ Complex.exp (L 1) + 1 / 2 = 1 :=
    fun L a b => by
      rw [a, b, Complex.exp_add, Complex.exp_log (by norm_num), Complex.exp_pi_mul_I]
      norm_num
  constructor
  · rintro ⟨L, a, b, hC⟩
    have hδ : Continuous fun t => (h 1).symm (Complex.exp (L t) + 1 / 2) :=
      (h 1).symm.continuous.comp (by fun_prop)
    let H : C(I × I, ℂ) := ⟨fun x => h (σ x.1) ((h 1).symm (Complex.exp (L x.2) + 1 / 2)),
      hh.comp ((continuous_symm.comp continuous_fst).prodMk (hδ.comp continuous_snd))⟩
    have hz : ∀ t z, z ∈ detourMarks → Complex.exp (L t) + 1 / 2 = z → ∀ s, H (s, t) = z := by
      intro t z hz e s
      have hs : (h 1).symm z = z := by rw [Homeomorph.symm_apply_eq, hfix 1 z hz]
      show h (σ s) ((h 1).symm _) = z
      rw [e, hs, hfix _ z hz]
    obtain ⟨e0, e1⟩ := hlift L a b
    obtain ⟨L', a', b', hL'⟩ := exists_lift_end H
      (fun s t e => Complex.exp_ne_zero (L t) (by
        have := hmid _ _ e
        rw [Homeomorph.symm_apply_eq, hfix 1 _ (by simp [detourMarks])] at this
        simp at this))
      (fun s => (hz 0 0 (by simp [detourMarks]) e0 s).trans
        (hz 0 0 (by simp [detourMarks]) e0 0).symm)
      (fun s => (hz 1 1 (by simp [detourMarks]) e1 s).trans
        (hz 1 1 (by simp [detourMarks]) e1 0).symm)
      L (fun t => by simp [H, symm_zero])
    refine ⟨L', a'.trans a, b'.trans b, fun t => ?_⟩
    obtain ⟨c, hc, e⟩ := hC t
    rw [hL' t]
    rw [show H (1, t) = (h 1).symm (Complex.exp (L t) + 1 / 2) by simp [H, symm_one, h0], ← e,
      Homeomorph.symm_apply_apply]
    exact hc
  · rintro ⟨L, a, b, hC⟩
    let H : C(I × I, ℂ) := ⟨fun x => h x.1 (Complex.exp (L x.2) + 1 / 2),
      hh.comp (continuous_fst.prodMk (by fun_prop))⟩
    obtain ⟨e0, e1⟩ := hlift L a b
    obtain ⟨L', a', b', hL'⟩ := exists_lift_end H
      (fun s t e => Complex.exp_ne_zero (L t) (by simpa using hmid _ _ e))
      (fun s => by
        show h s _ = h 0 _
        rw [e0, hfix _ 0 (by simp [detourMarks]), hfix _ 0 (by simp [detourMarks])])
      (fun s => by
        show h s _ = h 0 _
        rw [e1, hfix _ 1 (by simp [detourMarks]), hfix _ 1 (by simp [detourMarks])])
      L (fun t => by simp [H, h0])
    exact ⟨L', a'.trans a, b'.trans b, fun t => ⟨_, hC t, (hL' t).symm⟩⟩

/-- The upper detour passes above `1/2`. -/
theorem passesAbove_detour : PassesAbove (detour 1) := by
  let w : I → ℂ := fun t => shear 1 (segmentPath 0 1 t) - 1 / 2
  have hw : Continuous w := ((shear 1).continuous.comp (continuous_segmentPath 0 1)).sub continuous_const
  have hre : ∀ t : I, (w t).re = t - 1 / 2 ∧ (w t).im = Real.sin (Real.pi * t) := fun t => by
    constructor <;> simp [w, shear, segmentPath]
  have hmem : ∀ t, -Complex.I * w t ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff]
    obtain ⟨hr, hi⟩ := hre t
    rcases t.2.1.eq_or_lt with e | e
    · refine Or.inr ?_
      simp [hr, ← e]
    rcases t.2.2.eq_or_lt with e' | e'
    · refine Or.inr ?_
      simp [hr, e']
      norm_num
    refine Or.inl ?_
    simpa [hi] using
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos e) (by nlinarith [Real.pi_pos])
  refine ⟨⟨fun t => Complex.log (-Complex.I * w t) + Complex.log Complex.I,
    ((continuous_const.mul hw).clog hmem).add continuous_const⟩, ?_, ?_, fun t => ?_⟩
  · have hw0 : -Complex.I * w 0 = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      obtain ⟨hr, hi⟩ := hre 0
      apply Complex.ext <;> simp [hr, hi]
    show Complex.log _ + _ = _
    rw [hw0, Complex.log_ofReal_mul (by norm_num) Complex.I_ne_zero, Complex.log_I,
      Complex.ofReal_log (by norm_num)]
    push_cast
    ring
  · have hw1 : -Complex.I * w 1 = ((1 / 2 : ℝ) : ℂ) * -Complex.I := by
      obtain ⟨hr, hi⟩ := hre 1
      apply Complex.ext <;> simp [hr, hi]
      norm_num
    show Complex.log _ + _ = _
    rw [hw1, Complex.log_ofReal_mul (by norm_num) (by simp), Complex.log_neg_I, Complex.log_I,
      Complex.ofReal_log (by norm_num)]
    push_cast
    ring
  · show Complex.exp (_ + _) + 1 / 2 ∈ _
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hmem t)),
      Complex.exp_log Complex.I_ne_zero]
    refine ⟨segmentPath 0 1 t, mem_range_self t, ?_⟩
    linear_combination (shear 1 (segmentPath 0 1 t) - 1 / 2) * Complex.I_sq

/-- The lower detour does not pass above `1/2`. -/
theorem not_passesAbove_detour : ¬ PassesAbove (detour (-1)) := by
  rintro ⟨L, a, b, hC⟩
  have hlog : (Complex.log (1 / 2)).im = 0 := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 (Complex.continuous_im.comp L.continuous)
    (show Real.pi / 2 ∈ Icc (L 1).im (L 0).im by
      rw [a, b]
      simp
      constructor <;> linarith [Real.pi_pos])
  obtain ⟨_, ⟨u, rfl⟩, e⟩ := hC t
  have him := congrArg Complex.im e
  simp [shear, segmentPath, Complex.exp_im, show (L t).im = Real.pi / 2 from ht] at him
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
    (by nlinarith [Real.pi_pos, u.2.2])
  linarith [Real.exp_pos (L t).re]

/-- Complex conjugation exchanges the two detours. -/
theorem conj_image_detour (c : ℝ) : Complex.conjCLE '' detour c = detour (-c) := by
  rw [detour, detour, image_image]
  refine image_congr fun z hz => ?_
  obtain ⟨t, rfl⟩ := hz
  apply Complex.ext <;> simp [shear, segmentPath]

end MarkedSurface.PlanarCurves
