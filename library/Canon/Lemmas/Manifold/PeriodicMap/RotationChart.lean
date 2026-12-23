/-
Rotation charts along the fixed set of an orientation-preserving map of finite order in
dimension three.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Slices
import Canon.Lemmas.LinearAlgebra.FiniteOrderRotation
import Canon.Lemmas.Manifold.PeriodicMap.LinearChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The fixed set of a periodic map of a 3-manifold consists of smooth curves

Let `h` be a smooth map of finite order of a connected 3-manifold, other than the identity, whose
differentials at the fixed points have positive determinant.  At every fixed point a smooth chart
to `ℝ × ℂ` turns `h` into a rotation `(t, z) ↦ (t, ζ z)` with `ζ ≠ 1` a root of unity; so on a
compact manifold the fixed points form a set of smooth curves.

## Main results

* `Manifold.PeriodicMap.exists_rotation_chart`.
* `Manifold.PeriodicMap.isSmoothCurves_fixedPoints`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.PeriodicMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → M} {n : ℕ} {x : M}

/-- A root of unity `exp (2πi k / n)` with `0 < k < n` is not `1`. -/
theorem exp_two_pi_mul_div_ne_one {k : ℕ} (hk : k ≠ 0) (hkn : k < n) :
    Complex.exp (2 * Real.pi * Complex.I * (k / n)) ≠ 1 := by
  intro h1
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h1
  rw [mul_comm (j : ℂ)] at hj
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hkn)
  have hj' := mul_left_cancel₀ (by simp [Complex.I_ne_zero, Real.pi_ne_zero]) hj
  rw [div_eq_iff hn] at hj'
  have hj'' : (k : ℤ) = j * n := by exact_mod_cast hj'
  have hdvd : (n : ℤ) ∣ k := Dvd.intro_left j hj''.symm
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Int.natCast_dvd_natCast.1 hdvd))
    (not_le.2 hkn)

/-- **Rotation charts.**  At a fixed point of an orientation-preserving map of order dividing `n`
of a connected 3-manifold, other than the identity, there is a smooth chart in `ℝ × ℂ` in which
the map is a rotation about the real axis through `2π k / n`, `0 < k < n`. -/
theorem exists_rotation_chart [T2Space M] [PreconnectedSpace M]
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hn : n ≠ 0) (hper : h^[n] = id) (hne : h ≠ id)
    (hdet : ∀ y, h y = y → ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) h y v) → 0 < LinearMap.det A.toLinearMap)
    (hx : h x = x) :
    ∃ (Φ : OpenPartialHomeomorph M (ℝ × ℂ)) (k : ℕ), k ≠ 0 ∧ k < n ∧ x ∈ Φ.source ∧ Φ x = 0 ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ.symm Φ.target ∧
      MapsTo h Φ.source Φ.source ∧
      (∀ y ∈ Φ.source,
        Φ (h y) = ((Φ y).1, Complex.exp (2 * Real.pi * Complex.I * (k / n)) * (Φ y).2)) ∧
      ∀ y ∈ Φ.source, h y = y ↔ (Φ y).2 = 0 := by
  obtain ⟨ψ, A, hA, hAn, hxψ, hψx, hψs, hψi, hmaps, heq⟩ := exists_linear_chart hh hn hper hx
  have hA1 : A.toLinearMap ≠ 1 := fun h1 => hne (eq_id_of_mfderiv_eq_id hh hn hper hx fun v =>
    (hA v).symm.trans (LinearMap.congr_fun h1 v))
  have hpow : A.toLinearMap ^ n = 1 := by
    rw [← ContinuousLinearMap.toLinearMap_pow, hAn]; rfl
  obtain ⟨L, k, hk0, hkn, hL⟩ := LinearMap.exists_rotation_coordinates finrank_euclideanSpace_fin
    hn hpow (hdet x hx A hA) hA1
  let Φ : OpenPartialHomeomorph M (ℝ × ℂ) := ψ.transHomeomorph L.toHomeomorph
  have hΦ : ∀ y, Φ y = L (ψ y) := fun y => rfl
  have hrot : ∀ y ∈ ψ.source,
      Φ (h y) = ((Φ y).1, Complex.exp (2 * Real.pi * Complex.I * (k / n)) * (Φ y).2) := by
    intro y hy
    rw [hΦ, hΦ, heq y hy]
    exact hL _
  refine ⟨Φ, k, hk0, hkn, hxψ, by rw [hΦ, hψx, map_zero],
    L.contDiff.contMDiff.comp_contMDiffOn hψs,
    hψi.comp L.symm.contDiff.contMDiff.contMDiffOn (fun p hp => hp), hmaps, hrot, fun y hy => ?_⟩
  constructor
  · intro hfix
    have h1 := congrArg Prod.snd (hrot y hy)
    rw [hfix] at h1
    simp only at h1
    have h2 : (Complex.exp (2 * Real.pi * Complex.I * (k / n)) - 1) * (Φ y).2 = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (exp_two_pi_mul_div_ne_one hk0 hkn))
  · intro hz
    refine ψ.injOn (hmaps hy) hy (L.injective ?_)
    show Φ (h y) = Φ y
    rw [hrot y hy, hz, mul_zero]
    exact Prod.ext rfl hz.symm

/-- The fixed points of an orientation-preserving map of finite order, other than the identity,
of a compact connected 3-manifold form a set of smooth curves. -/
theorem isSmoothCurves_fixedPoints [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hn : n ≠ 0) (hper : h^[n] = id) (hne : h ≠ id)
    (hdet : ∀ y, h y = y → ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) h y v) → 0 < LinearMap.det A.toLinearMap) :
    BranchedCover.IsSmoothCurves (𝓡 3) {y | h y = y} where
  isCompact := (isClosed_eq hh.continuous continuous_id).isCompact
  exists_arc y hy := by
    obtain ⟨Φ, k, -, -, hyΦ, hΦy, hΦs, hΦi, -, -, hfix⟩ :=
      exists_rotation_chart hh hn hper hne hdet hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (Φ.open_target.mem_nhds (hΦy ▸ Φ.map_source hyΦ))
    set a : ℝ := r / Real.pi with ha
    have ha0 : 0 < a := div_pos hr Real.pi_pos
    let φ : ℝ → ℝ × ℂ := fun t => (a * Real.arctan t, 0)
    have hφmem : ∀ t, φ t ∈ Φ.target := fun t => hball (by
      have h1 := Real.arctan_lt_pi_div_two t
      have h2 := Real.neg_pi_div_two_lt_arctan t
      have h3 : a * (Real.pi / 2) = r / 2 := by rw [ha]; field_simp
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_lt_iff,
        Real.norm_eq_abs, abs_lt]
      exact ⟨⟨by nlinarith, by nlinarith⟩, hr⟩)
    have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul Real.contDiff_arctan).prodMk contDiff_const
    refine ⟨Φ.source ∩ Φ ⁻¹' {p | |p.1| < a * (Real.pi / 4)}, fun t => Φ.symm (φ t),
      Φ.isOpen_inter_preimage (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const),
      ⟨hyΦ, by simp [hΦy]; positivity⟩, hΦi.comp_contMDiff hφ.contMDiff hφmem, fun t _ h0 => ?_,
      fun s _ t _ hst => ?_, ?_⟩
    · have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Φ.symm (φ t)) t :=
        (hΦi.comp_contMDiff hφ.contMDiff hφmem).mdifferentiableAt (by simp)
      have hΦd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ (Φ.symm (φ t)) :=
        (hΦs.contMDiffAt (Φ.open_source.mem_nhds (Φ.map_target (hφmem t)))).mdifferentiableAt
          (by simp)
      have h1 := mfderiv_comp_apply t hΦd hγ (1 : ℝ)
      rw [h0] at h1
      have h2 : Φ ∘ (fun t => Φ.symm (φ t)) = φ := funext fun t => Φ.right_inv (hφmem t)
      rw [h2, mfderiv_eq_fderiv] at h1
      have hd : HasDerivAt φ (a * (1 / (1 + t ^ 2)), 0) t :=
        ((Real.hasDerivAt_arctan t).const_mul a).prodMk (hasDerivAt_const t (0 : ℂ))
      have h3 : fderiv ℝ φ t 1 = 0 := h1.trans (map_zero _)
      rw [fderiv_apply_one_eq_deriv, hd.deriv] at h3
      have h4 := congrArg Prod.fst h3
      simp only [Prod.fst_zero] at h4
      have : 0 < a * (1 / (1 + t ^ 2)) := by positivity
      linarith
    · have := congrArg Prod.fst (Φ.symm.injOn (hφmem s) (hφmem t) hst)
      exact Real.arctan_injective (mul_left_cancel₀ ha0.ne' this)
    · ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(hfix _ (Φ.map_target (hφmem t))).2 (by rw [Φ.right_inv (hφmem t)]),
          Φ.map_target (hφmem t), ?_⟩
        rw [mem_preimage, Φ.right_inv (hφmem t), mem_ofPred_eq, abs_mul, abs_of_pos ha0,
          mul_lt_mul_iff_right₀ ha0, abs_lt, ← Real.arctan_one, ← Real.arctan_neg]
        exact ⟨Real.arctan_strictMono ht.1, Real.arctan_strictMono ht.2⟩
      · rintro ⟨hzfix, hzΦ, hz⟩
        have hz2 : (Φ z).2 = 0 := (hfix z hzΦ).1 hzfix
        have hz1 : |(Φ z).1 / a| < Real.pi / 4 := by
          rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0, mul_comm]; exact hz
        rw [abs_lt] at hz1
        have hpi := Real.pi_pos
        have htan : Real.arctan (Real.tan ((Φ z).1 / a)) = (Φ z).1 / a :=
          Real.arctan_tan (by linarith) (by linarith)
        refine ⟨Real.tan ((Φ z).1 / a), ⟨?_, ?_⟩, ?_⟩
        · rw [← Real.arctan_strictMono.lt_iff_lt, htan, Real.arctan_neg, Real.arctan_one]
          exact hz1.1
        · rw [← Real.arctan_strictMono.lt_iff_lt, htan, Real.arctan_one]
          exact hz1.2
        · show Φ.symm (φ _) = z
          have : φ (Real.tan ((Φ z).1 / a)) = Φ z :=
            Prod.ext (by show a * _ = _; rw [htan]; field_simp) hz2.symm
          rw [this, Φ.left_inv hzΦ]

end Manifold.PeriodicMap
