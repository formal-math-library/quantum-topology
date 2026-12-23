import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.TorusChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Curves which are star-shaped about a point of a chart

A positive periodic function `r` gives the plane curve `t ↦ z + turnPolar (t, r t)`, star-shaped
about `z`. Mapped to a surface it is a simple closed curve, and two such curves are isotopic when
the curves interpolating their centres and radii stay where the map is one to one.

## Main definitions

* `starPoint z r`: the plane curve;
* `rayRadius c z ρ`: the radius function, about an interior point `z`, of a round circle.

## Main results

* `exists_curve_starPoint`: the curve in a surface;
* `exists_isIsotopicToIdIn_starPoint`: the isotopy;
* `exists_isIsotopicToIdIn_sphere_starPoint`: the isotopy to a circle.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

/-- The point at angle `t` turns and distance `r t` from `z`. -/
def starPoint (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  z + turnPolar (t, r t)

/-- Polar coordinates are linear in the radius. -/
theorem turnPolar_smul (t s : ℝ) : turnPolar (t, s) = s • turnPolar (t, 1) := by
  simp only [turnPolar, ← map_smul, Complex.real_smul, Complex.ofReal_one, one_mul]

/-- Polar coordinates have period one in the angle. -/
theorem turnPolar_add_one (t s : ℝ) : turnPolar (t + 1, s) = turnPolar (t, s) := by
  simp only [turnPolar, mul_add, mul_one, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp [Complex.exp_two_pi_mul_I]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A star-shaped plane curve is carried to a simple closed curve by a map which is a local
diffeomorphism along it and one to one on it. -/
theorem exists_curve_starPoint {f : EuclideanSpace ℝ (Fin 2) → M} {z : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hper : Periodic r 1) (hpos : ∀ t, 0 < r t)
    (hf : ∀ t, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (starPoint z r t))
    (hfi : InjOn f (range (starPoint z r))) :
    ∃ γ : SimpleClosedCurve (𝓡 2) M, γ.toFun = f ∘ starPoint z r := by
  have ha : ContDiff ℝ ∞ (starPoint z r) :=
    contDiff_const.add (contDiff_turnPolar.comp (contDiff_id.prodMk hr))
  have had : ∀ t, deriv (starPoint z r) t ≠ 0 := fun t => by
    have h : HasDerivAt (starPoint z r) (fderiv ℝ turnPolar (t, r t) (1, deriv r t)) t :=
      (((contDiff_turnPolar.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk ((hr.differentiable (by simp) t).hasDerivAt))).const_add z
    rw [h.deriv, Ne, ← map_zero (fderiv ℝ turnPolar (t, r t)),
      (bijective_fderiv_turnPolar (q := (t, r t)) (hpos t)).1.eq_iff]
    simp
  refine ⟨{ toFun := f ∘ starPoint z r
            contMDiff_toFun := fun t => (hf t).contMDiffAt.comp t ha.contMDiff.contMDiffAt
            periodic := fun t => by simp [starPoint, hper t, turnPolar_add_one]
            injective_mod := fun s t h =>
              (turnPolar_eq (p := (s, r s)) (q := (t, r t)) (hpos s) (hpos t)
                (add_left_cancel (hfi ⟨s, rfl⟩ ⟨t, rfl⟩ h))).2
            immersion := fun t h0 => ?_ }, rfl⟩
  rw [mfderiv_comp t ((hf t).mdifferentiableAt (by simp))
    (ha.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h0
  refine had t ?_
  rw [← fderiv_apply_one_eq_deriv]
  exact (bijective_differential (hf t) (by simp)).1 (h0.trans (map_zero _).symm)

/-- Two star-shaped curves are isotopic in `U` when the curves interpolating their centres and
radii stay in a set which `f` maps one to one into `U` by a local diffeomorphism. -/
theorem exists_isIsotopicToIdIn_starPoint [T2Space M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ∀ v ∈ S, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f v) (hfi : InjOn f S) {U : Set M}
    (hU : IsOpen U) (hfU : MapsTo f S U) {z₀ z₁ : EuclideanSpace ℝ (Fin 2)} {r₀ r₁ : ℝ → ℝ}
    (hr₀ : ContDiff ℝ ∞ r₀) (hr₁ : ContDiff ℝ ∞ r₁) (hp₀ : Periodic r₀ 1) (hp₁ : Periodic r₁ 1)
    (hpos₀ : ∀ t, 0 < r₀ t) (hpos₁ : ∀ t, 0 < r₁ t)
    (hS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      starPoint ((1 - u) • z₀ + u • z₁) (fun t => (1 - u) * r₀ t + u * r₁ t) t ∈ S) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧
      ∀ t, h (f (starPoint z₀ r₀ t)) = f (starPoint z₁ r₁ t) := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσdef
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    starPoint ((1 - σ p.1) • z₀ + σ p.1 • z₁) (fun t => (1 - σ p.1) * r₀ t + σ p.1 * r₁ t) p.2
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hG : ContDiff ℝ ∞ G :=
    (((contDiff_const.sub hσs).smul contDiff_const).add (hσs.smul contDiff_const)).add
      (contDiff_turnPolar.comp (contDiff_snd.prodMk
        (((contDiff_const.sub hσs).mul (hr₀.comp contDiff_snd)).add
          (hσs.mul (hr₁.comp contDiff_snd)))))
  have hGS : ∀ p, G p ∈ S := fun p => hS _ (hσ p.1) p.2
  obtain ⟨h, hh, hend⟩ := exists_isIsotopicToIdIn_of_family o
    (H := f ∘ G) (fun p => (hf _ (hGS p)).contMDiffAt.comp p hG.contMDiff.contMDiffAt)
    (fun u _ => by
      have hpos : ∀ t, 0 < (1 - σ u) * r₀ t + σ u * r₁ t := fun t =>
        (convex_Ioi (0 : ℝ)) (hpos₀ t) (hpos₁ t) (by linarith [(hσ u).2]) (hσ u).1 (by ring)
      obtain ⟨γ, hγ⟩ := exists_curve_starPoint (f := f) (z := (1 - σ u) • z₀ + σ u • z₁)
        ((contDiff_const.mul hr₀).add (contDiff_const.mul hr₁))
        (fun t => by simp only [hp₀ t, hp₁ t]) hpos (fun t => hf _ (hS _ (hσ u) t))
        (hfi.mono (range_subset_iff.2 (hS _ (hσ u))))
      exact ⟨γ, fun t => congrFun hγ t⟩)
    (fun u t => by simp [G, starPoint, hp₀ t, hp₁ t, turnPolar_add_one]) hU
    (fun u _ t => hfU (hGS _))
  refine ⟨h, hh, fun t => ?_⟩
  simpa [G, σ, starPoint] using hend t

/-- The radius function about `z` of the circle of radius `ρ` with centre `c`. -/
def rayRadius (c z : EuclideanSpace ℝ (Fin 2)) (ρ t : ℝ) : ℝ :=
  ⟪c - z, turnPolar (t, 1)⟫ +
    Real.sqrt (⟪c - z, turnPolar (t, 1)⟫ ^ 2 + (ρ ^ 2 - ‖c - z‖ ^ 2))

variable {c z : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}

/-- The radius function about an interior point is smooth. -/
theorem contDiff_rayRadius (h : ‖c - z‖ < ρ) : ContDiff ℝ ∞ (rayRadius c z ρ) := by
  have hi : ContDiff ℝ ∞ fun t : ℝ => ⟪c - z, turnPolar (t, 1)⟫ :=
    contDiff_const.inner ℝ (contDiff_turnPolar.comp (contDiff_id.prodMk contDiff_const))
  refine hi.add (((hi.pow 2).add contDiff_const).sqrt fun t => ?_)
  nlinarith [norm_nonneg (c - z), sq_nonneg ⟪c - z, turnPolar (t, 1)⟫]

/-- The radius function has period one. -/
theorem periodic_rayRadius : Periodic (rayRadius c z ρ) 1 := fun t => by
  simp [rayRadius, turnPolar_add_one]

/-- The radius function about an interior point is positive. -/
theorem rayRadius_pos (h : ‖c - z‖ < ρ) (t : ℝ) : 0 < rayRadius c z ρ t := by
  set a := ⟪c - z, turnPolar (t, 1)⟫
  have hlt : |a| < Real.sqrt (a ^ 2 + (ρ ^ 2 - ‖c - z‖ ^ 2)) := by
    rw [Real.lt_sqrt (abs_nonneg a), sq_abs]
    nlinarith [norm_nonneg (c - z)]
  show 0 < a + _
  linarith [neg_abs_le a]

/-- Along a ray from an interior point the distance to the centre compares with the radius as the
parameter does with the radius function. -/
theorem norm_add_turnPolar_sub_sq (h : ‖c - z‖ < ρ) (t s : ℝ) :
    ‖z + turnPolar (t, s) - c‖ ^ 2 - ρ ^ 2 =
      (s - rayRadius c z ρ t) * (s + rayRadius c z ρ t - 2 * ⟪c - z, turnPolar (t, 1)⟫) := by
  set a := ⟪c - z, turnPolar (t, 1)⟫ with ha
  have hq : (0 : ℝ) ≤ a ^ 2 + (ρ ^ 2 - ‖c - z‖ ^ 2) := by
    nlinarith [norm_nonneg (c - z), sq_nonneg a]
  have h1 : ‖turnPolar (t, 1)‖ = 1 := by simp [norm_turnPolar]
  rw [show z + turnPolar (t, s) - c = s • turnPolar (t, 1) - (c - z) by
      rw [← turnPolar_smul]; abel,
    norm_sub_sq_real, real_inner_smul_left, real_inner_comm, ← ha, norm_smul, h1,
    Real.norm_eq_abs, mul_one, sq_abs]
  have hs := Real.sq_sqrt hq
  simp only [rayRadius, ← ha]
  linear_combination hs

/-- The second factor is positive on the ray. -/
theorem add_rayRadius_sub_pos (h : ‖c - z‖ < ρ) {t s : ℝ} (hs : 0 ≤ s) :
    0 < s + rayRadius c z ρ t - 2 * ⟪c - z, turnPolar (t, 1)⟫ := by
  set a := ⟪c - z, turnPolar (t, 1)⟫ with ha
  have hlt : |a| < Real.sqrt (a ^ 2 + (ρ ^ 2 - ‖c - z‖ ^ 2)) := by
    rw [Real.lt_sqrt (abs_nonneg a), sq_abs]
    nlinarith [norm_nonneg (c - z)]
  simp only [rayRadius, ← ha]
  linarith [le_abs_self a]

/-- A point of the ray is in the open disc exactly before the circle. -/
theorem norm_add_turnPolar_sub_lt_iff (h : ‖c - z‖ < ρ) {t s : ℝ} (hs : 0 ≤ s) :
    ‖z + turnPolar (t, s) - c‖ < ρ ↔ s < rayRadius c z ρ t := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h.le
  have hK := add_rayRadius_sub_pos h (t := t) hs
  rw [← sq_lt_sq₀ (norm_nonneg _) hρ, ← sub_neg, norm_add_turnPolar_sub_sq h]
  exact ⟨fun h' => sub_neg.1 (neg_of_mul_neg_left h' hK.le),
    fun h' => mul_neg_of_neg_of_pos (sub_neg.2 h') hK⟩

/-- A point of the ray is in the closed disc exactly up to the circle. -/
theorem norm_add_turnPolar_sub_le_iff (h : ‖c - z‖ < ρ) {t s : ℝ} (hs : 0 ≤ s) :
    ‖z + turnPolar (t, s) - c‖ ≤ ρ ↔ s ≤ rayRadius c z ρ t := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h.le
  have hK := add_rayRadius_sub_pos h (t := t) hs
  rw [← sq_le_sq₀ (norm_nonneg _) hρ, ← sub_nonpos, norm_add_turnPolar_sub_sq h]
  exact ⟨fun h' => sub_nonpos.1 (nonpos_of_mul_nonpos_left h' hK),
    fun h' => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h') hK.le⟩

/-- The point at the radius function is on the circle. -/
theorem norm_starPoint_rayRadius_sub (h : ‖c - z‖ < ρ) (t : ℝ) :
    ‖starPoint z (rayRadius c z ρ) t - c‖ = ρ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h.le
  rw [← sq_eq_sq₀ (norm_nonneg _) hρ, ← sub_eq_zero, starPoint,
    norm_add_turnPolar_sub_sq h, sub_self, zero_mul]

/-- The curve of the radius function runs through the whole circle. -/
theorem range_starPoint_rayRadius (h : ‖c - z‖ < ρ) :
    range (starPoint z (rayRadius c z ρ)) = sphere c ρ := by
  refine Subset.antisymm (range_subset_iff.2 fun t => mem_sphere_iff_norm.2
    (norm_starPoint_rayRadius_sub h t)) fun x hx => ?_
  set t := (Complex.orthonormalBasisOneI.repr.symm (x - z)).arg / (2 * Real.pi) with ht
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h.le
  have hxz : z + turnPolar (t, ‖x - z‖) = x := by rw [turnPolar_arg, add_sub_cancel]
  have h0 := norm_add_turnPolar_sub_sq h t ‖x - z‖
  rw [hxz, mem_sphere_iff_norm.1 hx, sub_self] at h0
  rcases mul_eq_zero.1 h0.symm with h1 | h1
  · exact ⟨t, by rw [starPoint, ← sub_eq_zero.1 h1, hxz]⟩
  · exact absurd h1 (add_rayRadius_sub_pos h (norm_nonneg _)).ne'

/-- About the centre the radius function is the radius. -/
theorem rayRadius_self (h : 0 ≤ ρ) (t : ℝ) : rayRadius c c ρ t = ρ := by
  simp [rayRadius, Real.sqrt_sq h]

/-- A circle is the star-shaped curve of constant radius about its centre. -/
theorem range_starPoint_const (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    range (starPoint c fun _ => R) = sphere c R := by
  rw [← range_starPoint_rayRadius (c := c) (z := c) (ρ := R) (by simpa using hR)]
  simp only [funext fun t => rayRadius_self (c := c) hR.le t]

/-- A star-shaped curve about a point inside a circle is isotopic in `U` to the circle when the
points of each ray between them lie in a set which `f` maps one to one into `U`. -/
theorem exists_isIsotopicToIdIn_sphere_starPoint [T2Space M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ∀ v ∈ S, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f v) (hfi : InjOn f S) {U : Set M}
    (hU : IsOpen U) (hfU : MapsTo f S U) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hp : Periodic r 1)
    (hpos : ∀ t, 0 < r t) (hz : ‖c - z‖ < ρ)
    (hS : ∀ t s, 0 < s → (‖z + turnPolar (t, s) - c‖ ≤ ρ ∨ s ≤ r t) →
      (ρ ≤ ‖z + turnPolar (t, s) - c‖ ∨ r t ≤ s) → z + turnPolar (t, s) ∈ S) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧
      h '' (f '' sphere c ρ) = f '' range (starPoint z r) := by
  obtain ⟨h, hh, he⟩ := exists_isIsotopicToIdIn_starPoint o hf hfi hU hfU (z₀ := z) (z₁ := z)
    (contDiff_rayRadius hz) hr periodic_rayRadius hp (rayRadius_pos hz) hpos fun u hu t => by
      rw [show (1 - u) • z + u • z = z by rw [← add_smul, sub_add_cancel, one_smul], starPoint]
      set a := rayRadius c z ρ t
      set s := (1 - u) * a + u * r t with hsdef
      have hs : 0 < s := (convex_Ioi (0 : ℝ)) (rayRadius_pos hz t) (hpos t) (sub_nonneg.2 hu.2)
        hu.1 (sub_add_cancel 1 u)
      have hge : ρ ≤ ‖z + turnPolar (t, s) - c‖ ↔ a ≤ s := by
        rw [← not_lt, norm_add_turnPolar_sub_lt_iff hz hs.le, not_lt]
      rcases le_total a (r t) with h' | h'
      · exact hS t s hs (.inr (by rw [hsdef]; nlinarith [hu.1, hu.2]))
          (.inl (hge.2 (by rw [hsdef]; nlinarith [hu.1, hu.2])))
      · exact hS t s hs (.inl ((norm_add_turnPolar_sub_le_iff hz hs.le).2
          (by rw [hsdef]; nlinarith [hu.1, hu.2]))) (.inr (by rw [hsdef]; nlinarith [hu.1, hu.2]))
  refine ⟨h, hh, ?_⟩
  rw [← range_starPoint_rayRadius hz, ← range_comp, ← range_comp, ← range_comp]
  exact congrArg Set.range (funext he)

end Canon

end
