/-
The hill, the cutoff and the oriented ball of a crossing chart.
-/
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.TangleSkeinStack
import Canon.Lemmas.Analysis.PeriodicBump
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# The profile and the ball of a crossing chart

Two inputs for flattening a crossing of two vertical bands inside a chart of the surface.

## Main statements

* `Skein.KCF.exists_contDiff_periodic_one_bump`: a smooth function supported in `(-1, 1)`,
  placed at a parameter `t₀` at the scale `l < 1 / 2` and repeated with period `1`.
* `Skein.KCF.exists_periodic_hill_cutoff`: round a parameter, a function of period `1` which is
  the hill `Skein.hill` of width `a / 6` on an arc, and a cutoff of period `1` which is `1` on
  that arc.
* `Skein.KCF.exists_isOrientedBall_of_chart`: a smooth injective immersion `ψ` of the plane into
  an oriented surface gives the oriented coordinate ball `q ↦ (ψ (± δ q₀, δ q₁), ρ q₂)` of the
  thickened surface, the sign depending on whether `ψ` preserves the orientation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

/-- **A bump of period one.**  Let `ζ` be a smooth function on the line which vanishes at the
points `y` with `r ≤ |y|`, where `r < 1`, and let `0 < l < 1 / 2`.  There is a smooth function `b`
of period `1` with `b (t₀ + x) = ζ (x / l)` for `|x| ≤ l` which vanishes at every parameter at
distance at least `l` from all the points `t₀ + k`; every value of `b` is a value of `ζ`. -/
theorem exists_contDiff_periodic_one_bump {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {r : ℝ} (hr : r < 1)
    (hsupp : ∀ y, r ≤ |y| → ζ y = 0) (t₀ : ℝ) {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ Function.Periodic b 1 ∧
      (∀ x, |x| ≤ l → b (t₀ + x) = ζ (x / l)) ∧
      (∀ t, (∀ k : ℤ, l ≤ |t - t₀ - k|) → b t = 0) ∧ ∀ t, ∃ y, b t = ζ y := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨b, hb, hbp, hb1, hb0⟩ := PeriodicBump.exists_contDiff_periodic_bump hζ hr hsupp
    (2 * Real.pi * t₀) (l := 2 * Real.pi * l) (by positivity) (by nlinarith [Real.pi_pos])
  have hper : Function.Periodic (fun t => b (2 * Real.pi * t)) 1 := by
    intro t
    change b (2 * Real.pi * (t + 1)) = b (2 * Real.pi * t)
    rw [mul_add, mul_one]
    exact hbp _
  have h1 : ∀ x, |x| ≤ l → b (2 * Real.pi * (t₀ + x)) = ζ (x / l) := by
    intro x hx
    rw [mul_add, hb1 _ (by rw [abs_mul, abs_of_pos hπ]; exact mul_le_mul_of_nonneg_left hx hπ.le),
      mul_div_mul_left _ _ hπ.ne']
  have h0 : ∀ t, (∀ k : ℤ, l ≤ |t - t₀ - k|) → b (2 * Real.pi * t) = 0 := by
    intro t ht
    refine hb0 _ fun k => ?_
    rw [show 2 * Real.pi * t - 2 * Real.pi * t₀ - k * (2 * Real.pi) =
      2 * Real.pi * (t - t₀ - k) by ring, abs_mul, abs_of_pos hπ]
    exact mul_le_mul_of_nonneg_left (ht k) hπ.le
  refine ⟨fun t => b (2 * Real.pi * t), hb.comp (contDiff_const.mul contDiff_id), hper, h1, h0,
    fun t => ?_⟩
  change ∃ y, b (2 * Real.pi * t) = ζ y
  by_cases ht : ∀ k : ℤ, l ≤ |t - t₀ - k|
  · exact ⟨1, by rw [h0 t ht, hsupp 1 (by rw [abs_one]; exact hr.le)]⟩
  · simp only [not_forall, not_le] at ht
    obtain ⟨k, hk⟩ := ht
    refine ⟨(t - t₀ - k) / l, ?_⟩
    rw [← h1 _ hk.le]
    have e := (hper.int_mul k) (t₀ + (t - t₀ - k))
    simp only [mul_one] at e
    rw [← e]
    congr 2
    ring

/-- **A hill and a cutoff of period one.**  Round the parameter `t₀`: `P` is the hill of width
`a / 6` on the arc `|x| ≤ a / 2` and vanishes on the rest of the period; `χ` has values in
`[0, 1]`, is `1` on the arc `|x| ≤ a / 2` and vanishes at the parameters which are not within
`3 a / 4` of `t₀` modulo `1`. -/
theorem exists_periodic_hill_cutoff (t₀ : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ P χ : ℝ → ℝ, ContDiff ℝ ∞ P ∧ Function.Periodic P 1 ∧
      (∀ x, |x| ≤ a / 2 → P (t₀ + x) = hill (x / (a / 6))) ∧
      (∀ t, (∀ k : ℤ, a / 2 ≤ |t - t₀ - k|) → P t = 0) ∧
      ContDiff ℝ ∞ χ ∧ Function.Periodic χ 1 ∧ (∀ t, 0 ≤ χ t) ∧ (∀ t, χ t ≤ 1) ∧
      (∀ x, |x| ≤ a / 2 → χ (t₀ + x) = 1) ∧
      ∀ t, (∀ k : ℤ, 3 * a / 4 ≤ |t - t₀ - k|) → χ t = 0 := by
  -- the hill, compressed by the factor three
  obtain ⟨P, hP, hPp, hP1, hP0, -⟩ := exists_contDiff_periodic_one_bump
    (ζ := fun y => hill (3 * y)) (r := 1 / 3)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (by norm_num)
    (fun y hy => Real.smoothTransition.zero_of_nonpos (by
      have h1 : (1 / 3 : ℝ) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (by norm_num) hy 2
      nlinarith)) t₀ (l := a / 2) (by positivity) (by linarith)
  -- a plateau
  obtain ⟨χ, hχ, hχp, hχ1, hχ0, hχr⟩ := exists_contDiff_periodic_one_bump
    (ζ := fun y => Real.smoothTransition (3 * (8 / 9 - y * y))) (r := 19 / 20)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (by norm_num)
    (fun y hy => Real.smoothTransition.zero_of_nonpos (by
      have h1 : (19 / 20 : ℝ) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (by norm_num) hy 2
      nlinarith)) t₀ (l := 3 * a / 4) (by positivity) (by linarith)
  refine ⟨P, χ, hP, hPp, fun x hx => ?_, hP0, hχ, hχp, fun t => ?_, fun t => ?_, fun x hx => ?_,
    hχ0⟩
  · rw [hP1 x hx]
    congr 1
    field_simp
    ring
  · obtain ⟨y, hy⟩ := hχr t
    rw [hy]
    exact Real.smoothTransition.nonneg _
  · obtain ⟨y, hy⟩ := hχr t
    rw [hy]
    exact Real.smoothTransition.le_one _
  · rw [hχ1 x (by linarith [abs_nonneg x])]
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : |x / (3 * a / 4)| ≤ 2 / 3 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * a / 4), div_le_iff₀ (by positivity)]
      linarith
    have h2 : (x / (3 * a / 4)) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs (x / (3 * a / 4))]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The ball of a chart.**  A smooth injective immersion of the plane into an oriented surface
gives an oriented coordinate ball of the thickened surface, after rescaling and, if it reverses
the orientation, a reflection of the first coordinate. -/
theorem exists_isOrientedBall_of_chart (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {ψ : ℝ × ℝ → S} (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ)
    (himm : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p)) (hinj : Function.Injective ψ)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ IsOrientedBall (thickenedOrientation o)
      (fun q : EuclideanSpace ℝ (Fin 3) => (ψ (e * δ * q 0, δ * q 1), ρ * q 2)) := by
  -- the plane as a product of two lines
  have hψ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ ψ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hψ
  have himm' : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ψ p) := by
    intro p
    have := himm p
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact this
  have hbij : ∀ p, Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ψ p) := by
    intro p
    refine ⟨himm' p, ?_⟩
    have hfr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
      rw [hE]
      simp
    let D : ℝ × ℝ →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ψ p
    have hD : Function.Injective D := himm' p
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := D.toLinearMap)).1 hD
  have hψ1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 1 ψ univ := (hψ'.of_le (by simp)).contMDiffOn
  have hmd : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ψ := hψ'.mdifferentiable (by simp)
  -- the linear changes of the plane
  have hG : ∀ a d : ℝ, MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (a * q.1 + 0 * q.2, 0 * q.1 + d * q.2)) := fun a d q =>
    (Manifold.hasMFDerivAt_plane (Manifold.hasFDerivAt_plane_linear a 0 0 d q)).mdifferentiableAt
  -- the ball, once the chart preserves the orientation after the change
  have key : ∀ e : ℝ, e ≠ 0 →
      (Manifold3.realLine.prod Manifold3.realLine).Preserves o
        (ψ ∘ fun q : ℝ × ℝ => (e * δ * q.1 + 0 * q.2, 0 * q.1 + δ * q.2)) →
      IsOrientedBall (thickenedOrientation o)
        (fun q : EuclideanSpace ℝ (Fin 3) => (ψ (e * δ * q 0, δ * q 1), ρ * q 2)) := by
    intro e he hpres
    have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
        (ψ ∘ fun q : ℝ × ℝ => (e * δ * q.1 + 0 * q.2, 0 * q.1 + δ * q.2)) := by
      refine hψ'.comp ?_
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ContDiff.contMDiff (by fun_prop)
    have hinj' : Function.Injective
        (ψ ∘ fun q : ℝ × ℝ => (e * δ * q.1 + 0 * q.2, 0 * q.1 + δ * q.2)) := by
      refine hinj.comp fun q q' hqq' => ?_
      have h1 : e * δ * q.1 + 0 * q.2 = e * δ * q'.1 + 0 * q'.2 := congrArg Prod.fst hqq'
      have h2 : 0 * q.1 + δ * q.2 = 0 * q'.1 + δ * q'.2 := congrArg Prod.snd hqq'
      refine Prod.ext ?_ ?_
      · have : e * δ * (q.1 - q'.1) = 0 := by linarith
        have h3 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero he hδ.ne')
        linarith
      · have : δ * (q.2 - q'.2) = 0 := by linarith
        have h3 := (mul_eq_zero.1 this).resolve_left hδ.ne'
        linarith
    have hball := isOrientedBall_planeChart hsm hpres hinj'.injOn
    have hpush := Skein.TangleStack.isOrientedBall_push (o := o) hball (h := fun t => ρ * t)
      (by fun_prop) (fun t => by simpa using hρ)
    convert hpush using 1
    funext q
    simp
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold3.realLine.prod Manifold3.realLine) o
    (hbij (0, 0)) with h | h
  · refine ⟨1, Or.inl rfl, key 1 one_ne_zero fun q => ?_⟩
    have hψq : ∀ x, (Manifold3.realLine.prod Manifold3.realLine).PreservesAt o ψ x := fun x =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hψ1 (fun y _ => hbij y) (mem_univ _) h (mem_univ x)
    exact Manifold.Orientation.PreservesAt.comp (hψq _)
      (preserves_plane_linear (a := 1 * δ) (b := 0) (c := 0) (d := δ) (by nlinarith) q)
      (hmd _) (hG _ _ q)
  · refine ⟨-1, Or.inr rfl, key (-1) (by norm_num) fun q => ?_⟩
    have hψq : ∀ x, (Manifold3.realLine.prod Manifold3.realLine).PreservesAt (-o) ψ x := fun x =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hψ1 (fun y _ => hbij y) (mem_univ _) h (mem_univ x)
    have hGq : (Manifold3.realLine.prod Manifold3.realLine).PreservesAt
        (-(Manifold3.realLine.prod Manifold3.realLine))
        (fun q : ℝ × ℝ => (-1 * δ * q.1 + 0 * q.2, 0 * q.1 + δ * q.2)) q :=
      Manifold.Orientation.preservesAt_neg_plane_of_det_neg rfl rfl
        (Manifold.hasFDerivAt_plane_linear (-1 * δ) 0 0 δ q)
        (by rw [Manifold.det_plane_linear]; nlinarith)
    exact Manifold.Orientation.PreservesAt.comp (hψq _).of_neg_right hGq (hmd _) (hG _ _ q)

end Skein.KCF
