/-
The full turn of a ball in three-space, with a rise in a shell about it.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.TimeFlow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFrame

/-!
# The full turn of a handle

The inner part of a handle is turned once about the axis, and the outer part does not move. In a
neck between them the first coordinate of a point grows from zero to one period; while it does, the
point rises a little. The isotopy is the flow of a field that turns about the axis and rises along
it, at rates that depend on the distance from the axis.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsTurn`: how far the points of the neck move.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isotopy_about_axis`: the flow of such a field.
* `SeibergWitten.HeegaardPlug.exists_turn`: the isotopy.
-/

open Complex Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A field with compact support has a flow, which runs along every line of the field. -/
private theorem exists_isotopy_of_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} (hV : ContDiff ℝ ∞ V) {K : Set E} (hK : IsCompact K)
    (h0 : ∀ x ∉ K, V x = 0) :
    ∃ ψ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ x t, HasDerivAt (fun t => ψ t x) (V (ψ t x)) t) ∧
      ∀ (γ : ℝ → E) (r : ℝ), (∀ t ∈ Ioo (-r) r, HasDerivAt γ (V (γ t)) t) →
        ∀ t ∈ Ioo (-r) r, ψ t (γ 0) = γ t := by
  let W : (p : ℝ × E) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p := fun p => ((1 : ℝ), V p.2)
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
      (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × E))) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h2 : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
        fun x : E => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) E) :=
      contMDiff_vectorSpace_iff_contDiff.2 hV
    exact (contMDiff_equivTangentBundleProd_symm.comp
      ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd)) :)
  obtain ⟨ψ, hψ, hψW, -⟩ := exists_isotopy_of_timeField hW (fun _ => rfl) hK fun p hp => h0 p.2 hp
  have hd (x : E) (t : ℝ) : HasDerivAt (fun t => ψ t x) (V (ψ t x)) t := by
    have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (t, ψ t x)).comp t (hψW x t)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasFDerivAt (fun t => ψ t x) ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ψ t x))) t :=
      h1.congr_fderiv (ContinuousLinearMap.ext fun c => rfl)
    exact h2.hasDerivAt.congr_deriv (by simp)
  refine ⟨ψ, hψ, hd, fun γ r hγ t ht => ?_⟩
  obtain ⟨C, hC⟩ := hV.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro hK h0) (by simp)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := C)
    (f := fun t => ψ t (γ 0)) (g := γ) (t₀ := 0) (fun _ _ => hC.lipschitzOnWith)
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩ (fun t _ => ⟨hd _ t, mem_univ _⟩)
    (fun t ht => ⟨hγ t ht, mem_univ _⟩) (by rw [hψ.2.1]; rfl) ht

/-- A function of the distance from the axis which vanishes near the axis is smooth. -/
theorem contDiff_comp_distance {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {A : ℝ} (hA : 0 < A)
    (h0 : ∀ r ≤ A, f r = 0) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => f √(p 0 ^ 2 + p 1 ^ 2) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id i
  have hs : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2 :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p 0 ^ 2 + p 1 ^ 2 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hs.continuous.sqrt.continuousAt.eventually_lt continuousAt_const
      (show √(p 0 ^ 2 + p 1 ^ 2) < A by simpa [hp] using hA)] with q hq using h0 _ hq.le
  · exact hf.contDiffAt.comp p (hs.contDiffAt.sqrt hp)

/-- **The flow of a field that turns about the axis** and moves the points along it, at rates `θ`
and `η` that depend on the distance from the axis and on the last coordinate. -/
theorem exists_isotopy_about_axis {θ η : ℝ → ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => θ √(p 0 ^ 2 + p 1 ^ 2) (p 2))
    (hη : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => η √(p 0 ^ 2 + p 1 ^ 2) (p 2)) {B h : ℝ}
    (h0 : ∀ r y, B ≤ r ∨ h ≤ |y| → θ r y = 0 ∧ η r y = 0) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ s p, ψ s p 0 ^ 2 + ψ s p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2) ∧
      (∀ s p, η √(p 0 ^ 2 + p 1 ^ 2) (p 2) = 0 → ∀ α, θ √(p 0 ^ 2 + p 1 ^ 2) (p 2) = α →
        ψ s p = !₂[Real.cos (α * s) * p 0 - Real.sin (α * s) * p 1,
          Real.sin (α * s) * p 0 + Real.cos (α * s) * p 1, p 2]) ∧
      ∀ (p : EuclideanSpace ℝ (Fin 3)) (α r : ℝ) (y : ℝ → ℝ), y 0 = p 2 →
        (∀ s ∈ Ioo (-r) r, θ √(p 0 ^ 2 + p 1 ^ 2) (y s) = α ∧
          HasDerivAt y (η √(p 0 ^ 2 + p 1 ^ 2) (y s)) s) → ∀ s ∈ Ioo (-r) r, ψ s p =
            !₂[Real.cos (α * s) * p 0 - Real.sin (α * s) * p 1,
              Real.sin (α * s) * p 0 + Real.cos (α * s) * p 1, y s] := by
  let V (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    !₂[-(θ √(p 0 ^ 2 + p 1 ^ 2) (p 2) * p 1), θ √(p 0 ^ 2 + p 1 ^ 2) (p 2) * p 0,
      η √(p 0 ^ 2 + p 1 ^ 2) (p 2)]
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id i
  have hV : ContDiff ℝ ∞ V := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [(hθ.mul (hc 1)).neg, hθ.mul (hc 0), hη]
  have hK (p) (hp : p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|B| + |h|)) : V p = 0 := by
    obtain ⟨h1, h2⟩ := h0 √(p 0 ^ 2 + p 1 ^ 2) (p 2) (by
      by_contra! h1
      refine hp (mem_closedBall_zero_iff.2 (le_of_sq_le_sq ?_ (by positivity)))
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.1.le 2
      rw [Real.sq_sqrt (by positivity)] at h2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1.2.le.trans (le_abs_self h)) 2
      have h4 : 0 ≤ |B| * |h| := by positivity
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith [sq_abs B, sq_abs (p 2)])
    ext i
    fin_cases i <;> simp [V, h1, h2]
  obtain ⟨ψ, hψ, hd, hγ⟩ := exists_isotopy_of_field hV (isCompact_closedBall 0 (|B| + |h|)) hK
  have hψ' (p : EuclideanSpace ℝ (Fin 3)) (α r : ℝ) (y : ℝ → ℝ) (hy : y 0 = p 2)
      (hr : ∀ s ∈ Ioo (-r) r, θ √(p 0 ^ 2 + p 1 ^ 2) (y s) = α ∧
        HasDerivAt y (η √(p 0 ^ 2 + p 1 ^ 2) (y s)) s) (s : ℝ) (hs : s ∈ Ioo (-r) r) : ψ s p =
          !₂[Real.cos (α * s) * p 0 - Real.sin (α * s) * p 1,
            Real.sin (α * s) * p 0 + Real.cos (α * s) * p 1, y s] := by
    refine Eq.trans (congrArg (ψ s) ?_) (hγ (fun s =>
      !₂[Real.cos (α * s) * p 0 - Real.sin (α * s) * p 1,
        Real.sin (α * s) * p 0 + Real.cos (α * s) * p 1, y s]) r (fun t ht => ?_) s hs)
    · ext i
      fin_cases i <;> simp [hy]
    · have hd : (Real.cos (α * t) * p 0 - Real.sin (α * t) * p 1) ^ 2 +
          (Real.sin (α * t) * p 0 + Real.cos (α * t) * p 1) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq (α * t)
      have h1 : HasDerivAt (fun s => α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
      obtain ⟨h2, h3⟩ := hr t ht
      refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
      fin_cases i
      · refine ((h1.cos.mul_const _).sub (h1.sin.mul_const _)).congr_deriv ?_
        simp [V, hd, h2]
        ring
      · refine ((h1.sin.mul_const _).add (h1.cos.mul_const _)).congr_deriv ?_
        simp [V, hd, h2]
        ring
      · simpa [V, hd] using h3
  refine ⟨ψ, hψ, fun s p => ?_, fun s p hp α hα => hψ' p α (|s| + 1) (fun _ => p 2) rfl
    (fun t _ => ⟨hα, (hasDerivAt_const t _).congr_deriv hp.symm⟩) s
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩, hψ'⟩
  have h1 (i : Fin 3) (t : ℝ) : HasDerivAt (fun t => ψ t p i) (V (ψ t p) i) t :=
    Knot.hasDerivAt_euclidean_iff.1 (hd p t) i
  have h2 (t : ℝ) : HasDerivAt (fun t => ψ t p 0 ^ 2 + ψ t p 1 ^ 2) 0 t :=
    (((h1 0 t).pow 2).add ((h1 1 t).pow 2)).congr_deriv (by simp [V]; ring)
  simpa [hψ.2.1] using
    is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) s 0

/-- A full turn between the times `a` and `b` of a neck: the first coordinate of the point at the
time `t` grows by `χ t` periods, and the second one by `β t`. The second one is positive while the
first one changes. -/
structure IsTurn (a b κ : ℝ) (χ β : ℝ → ℝ) : Prop where
  contDiff_turn : ContDiff ℝ ∞ χ
  contDiff_rise : ContDiff ℝ ∞ β
  turn_mem (t : ℝ) : χ t ∈ Icc (0 : ℝ) 1
  rise_mem (t : ℝ) : β t ∈ Icc 0 κ
  rise_eq_zero (t : ℝ) (ht : t ∉ Ioo a b) : β t = 0
  exists_times : ∃ a' b', a < a' ∧ a' < b' ∧ b' < b ∧ (∀ t ≤ a', χ t = 0) ∧
    (∀ t, b' ≤ t → χ t = 1) ∧ ∀ t ∈ Icc a' b', 0 < β t

/-- **A full turn of the inner part of a handle.** -/
theorem exists_turn {w : ℝ} (hw : 0 < w) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hR1 : ∀ t, 0 < deriv R t) (hR0 : 0 < R 0) {a b h : ℝ} (ha : 0 < a) (hab : a < b) (hh : 0 < h) :
    ∃ κ > 0, ∃ (χ β : ℝ → ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      EuclideanSpace ℝ (Fin 3)), IsTurn a b κ χ β ∧ IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ s p, √(p 0 ^ 2 + p 1 ^ 2) < R a → |p 2| < h / 2 → ψ s p = !₂[
        Real.cos (2 * π * s) * p 0 + Real.sin (2 * π * s) * p 1,
        -Real.sin (2 * π * s) * p 0 + Real.cos (2 * π * s) * p 1, p 2]) ∧
      (∀ s p, R b < √(p 0 ^ 2 + p 1 ^ 2) ∨ h < |p 2| → ψ s p = p) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ → ψ s (neckPoint w R (z, t)) =
        neckPoint w R (⟨z.re - s * (w * (1 - χ t)), z.im + s * β t⟩, t)) ∧
      ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ → |neckPoint w R (z, t) 2| ≤ h ∧
        ψ 1 (neckPoint w R (z, t)) = neckPoint w R (z + (w * χ t : ℝ) + (β t : ℝ) * I, t) := by
  have hm : StrictMono R := strictMono_of_deriv_pos hR1
  obtain ⟨a', ha', b', hb', h1⟩ : ∃ a' > a, ∃ b' < b, a' < b' :=
    ⟨a + (b - a) / 3, by linarith, b - (b - a) / 3, by linarith, by linarith⟩
  have hA : 0 < R a := hR0.trans (hm ha)
  have hB : 0 < R b := hA.trans (hm hab)
  -- the half width of the neck, and the height of the rise
  let κ := h * π * R 0 ^ 2 / (4 * w)
  have hκ : 0 < κ := by positivity
  obtain ⟨c, hc, hch, hcκ⟩ : ∃ c > 0, c ≤ h / 8 ∧ c ≤ κ * w / (π * R b ^ 2) :=
    ⟨min (h / 8) (κ * w / (π * R b ^ 2)), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  let X (r : ℝ) : ℝ := Real.smoothTransition ((r - R a') / (R b' - R a'))
  let Y (r : ℝ) : ℝ := c * (Real.smoothTransition (r - R a) * Real.smoothTransition (R b - r))
  have hd : 0 < R b' - R a' := sub_pos.2 (hm h1)
  have hX : ContDiff ℝ ∞ X :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hY : ContDiff ℝ ∞ Y := contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))
  have hXA (r : ℝ) (hr : r ≤ R a') : X r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hXB (r : ℝ) (hr : R b' ≤ r) : X r = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  have hYA (r : ℝ) (hr : r ≤ R a) : Y r = 0 := by
    simp [Y, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hr)]
  have hYB (r : ℝ) (hr : R b ≤ r) : Y r = 0 := by
    simp [Y, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hr)]
  have hY0 (r : ℝ) : Y r ∈ Icc 0 c :=
    ⟨mul_nonneg hc.le
        (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)),
      mul_le_of_le_one_right hc.le (mul_le_one₀ (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))⟩
  let k : ContDiffBump (0 : ℝ) := ⟨h / 2, h, by linarith, by linarith⟩
  have hk : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => k (p 2) :=
    k.contDiff.comp (contDiff_euclidean.1 contDiff_id 2)
  have hk1 {y : ℝ} (hy : |y| ≤ h / 2) : k y = 1 :=
    k.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy)
  obtain ⟨ψ, hψ, -, hψ0, hψ1⟩ := exists_isotopy_about_axis
    (θ := fun r y => -(2 * π * (1 - X r)) * k y) (η := fun r y => Y r * k y) (B := R b) (h := h)
    ((contDiff_const.mul (contDiff_const.sub (contDiff_comp_distance hX (hA.trans (hm ha'))
      fun r => hXA r))).neg.mul hk) ((contDiff_comp_distance hY hA hYA).mul hk) fun r y hr => by
        obtain hr | hr := hr
        · simp [hXB r ((hm hb').le.trans hr), hYB r hr]
        · simp [k.zero_of_le_dist (by simpa [Real.dist_eq] using hr : k.rOut ≤ dist y 0)]
  have hneck (s) (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (hz : |z.im| ≤ κ) :
      |neckPoint w R (z, t) 2| ≤ h / 4 ∧ ψ s (neckPoint w R (z, t)) =
        neckPoint w R (⟨z.re - s * (w * (1 - X (R t))), z.im + s * (π * R t ^ 2 * Y (R t) / w)⟩,
          t) := by
    have hRt : R 0 ≤ R t := hm.monotone ht
    have hr : √(neckPoint w R (z, t) 0 ^ 2 + neckPoint w R (z, t) 1 ^ 2) = R t := by
      rw [neckPoint_sq_add_sq, Real.sqrt_sq (hR0.le.trans hRt)]
    have h0 : 0 < R t := hR0.trans_le hRt
    have h2 : |neckPoint w R (z, t) 2| ≤ h / 4 := by
      have h3 : 0 < π * R t ^ 2 := by positivity
      rw [neckPoint_eq]
      refine (abs_div _ _).trans_le ((div_le_iff₀ (abs_pos.2 h3.ne')).2 ?_)
      rw [abs_mul, abs_of_pos hw, abs_of_pos h3]
      calc w * |z.im| ≤ w * κ := mul_le_mul_of_nonneg_left hz hw.le
        _ = h / 4 * (π * R 0 ^ 2) := by simp only [κ]; field_simp
        _ ≤ h / 4 * (π * R t ^ 2) := by gcongr
    refine ⟨h2, (hψ1 _ (-(2 * π * (1 - X (R t)))) 2
      (fun s => neckPoint w R (z, t) 2 + s * Y (R t)) (by simp) (fun s hs => ?_) s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans ?_⟩
    · have h3 : |s * Y (R t)| ≤ 2 * (h / 8) := by
        rw [abs_mul, abs_of_nonneg (hY0 _).1]
        exact mul_le_mul (abs_lt.2 hs).le ((hY0 _).2.trans hch) (hY0 _).1 (by norm_num)
      rw [hr, hk1 ((abs_add_le _ _).trans (by linarith)), mul_one, mul_one]
      exact ⟨rfl, (((hasDerivAt_id s).mul_const _).const_add _).congr_deriv (one_mul _)⟩
    · have h3 : 2 * π * (z.re - s * (w * (1 - X (R t)))) / w =
          2 * π * z.re / w - 2 * π * (1 - X (R t)) * s := by
        field_simp
      have h4 : w * (z.im + s * (π * R t ^ 2 * Y (R t) / w)) / (π * R t ^ 2) =
          w * z.im / (π * R t ^ 2) + s * Y (R t) := by
        field_simp
      rw [neckPoint_eq, neckPoint_eq, h3, h4, Real.cos_sub, Real.sin_sub]
      ext i
      fin_cases i <;> simp <;> ring
  refine ⟨κ, hκ, fun t => X (R t), fun t => π * R t ^ 2 * Y (R t) / w, ψ, ?_, hψ,
    fun s p hp hp2 => ?_, fun s p hp => ?_, fun s hs z t ht hz => (hneck s hs z t ht hz).2,
    fun z t ht hz => ?_⟩
  · refine ⟨hX.comp hR, ((contDiff_const.mul (hR.pow 2)).mul (hY.comp hR)).div_const _,
      fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t => ?_,
      fun t ht => ?_, a', b', ha', h1, hb', fun t ht => hXA _ (hm.monotone ht),
      fun t ht => hXB _ (hm.monotone ht), fun t ht => ?_⟩
    · have h2 : 0 ≤ π * R t ^ 2 := by positivity
      refine ⟨div_nonneg (mul_nonneg h2 (hY0 _).1) hw.le, (div_le_iff₀ hw).2 ?_⟩
      by_cases h3 : R t ∈ Ioo (R a) (R b)
      · refine (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hA.trans h3.1).le h3.2.le 2) Real.pi_pos.le) (hY0 _).2 (hY0 _).1
          (by positivity)).trans ?_
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).1 hcκ
      · have h4 : Y (R t) = 0 := by
          by_cases h4 : R t ≤ R a
          · exact hYA _ h4
          · exact hYB _ (not_lt.1 fun h5 => h3 ⟨not_le.1 h4, h5⟩)
        rw [h4, mul_zero]
        positivity
    · have h4 : Y (R t) = 0 := by
        by_cases h4 : t ≤ a
        · exact hYA _ (hm.monotone h4)
        · exact hYB _ (hm.monotone (not_lt.1 fun h5 => ht ⟨not_le.1 h4, h5⟩))
      simp [h4]
    · have h2 : R a < R t := hm (ha'.trans_le ht.1)
      have h3 : R t < R b := hm (ht.2.trans_lt hb')
      exact div_pos (mul_pos (mul_pos Real.pi_pos (pow_pos (hA.trans h2) 2)) (mul_pos hc
        (mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 h2))
          (Real.smoothTransition.pos_of_pos (sub_pos.2 h3))))) hw
  · have h2 := hψ0 s p (by simp [hYA _ hp.le]) (-(2 * π)) (by
      simp [hXA _ (hp.le.trans (hm ha').le), hk1 hp2.le])
    simpa using h2
  · have h2 : Y √(p 0 ^ 2 + p 1 ^ 2) * k (p 2) = 0 ∧
        -(2 * π * (1 - X √(p 0 ^ 2 + p 1 ^ 2))) * k (p 2) = 0 := by
      obtain hp | hp := hp
      · simp [hXB _ ((hm hb').le.trans hp.le), hYB _ hp.le]
      · simp [k.zero_of_le_dist (by simpa [Real.dist_eq] using hp.le : k.rOut ≤ dist (p 2) 0)]
    refine (hψ0 s p h2.1 0 h2.2).trans ?_
    ext i
    fin_cases i <;> simp
  · obtain ⟨h2, h3⟩ := hneck 1 (by simp) z t ht hz
    have hz' (x y : ℝ) : (z + x + y * I).re = z.re + x ∧ (z + x + y * I).im = z.im + y := by simp
    have h4 : 2 * π * (z.re + w * X (R t)) / w =
        2 * π * (z.re - w * (1 - X (R t))) / w + 2 * π := by
      field_simp
      ring
    rw [one_mul, one_mul] at h3
    refine ⟨h2.trans (by linarith), h3.trans ?_⟩
    rw [neckPoint_eq, neckPoint_eq, (hz' _ _).1, (hz' _ _).2, h4, Real.cos_add_two_pi,
      Real.sin_add_two_pi]

end SeibergWitten.HeegaardPlug
