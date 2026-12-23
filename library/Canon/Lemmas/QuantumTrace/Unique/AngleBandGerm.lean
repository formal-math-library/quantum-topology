/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandSmooth
import Canon.Lemmas.QuantumTrace.Unique.BaryFraming
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam
import Canon.Lemmas.QuantumTrace.Unique.TrianglePlane
import Canon.Lemmas.Skein.Wall.FramingHomotopy

/-!
# Angle bands over the cores of a germ of a tangle

The bands over the curves of a diagram whose transversals make prescribed angles with the
vertical (`Skein.angleBand`) have the curves of the diagram, at the prescribed heights, as their
cores.  So over the cores of a germ of a tangle they form a germ of a tangle again, whatever the
angles: a germ of a tangle is determined by its cores and by the injectivity of its
differentials along them (`Skein.KRel.IsTangleGerm.of_sameCores`).

## Main statements

* `Skein.contMDiffOn_angleBand`, `Skein.injective_modelDerivWithin_angleBand`: an angle band
  over a curve of the one face of a smooth triangulated surface is smooth, with an injective
  differential along its core.
* `Skein.IsTwistData.of_isTangleGerm`: heights and angles over a diagram under the cores of a
  germ of a tangle are twist data.
* `Skein.IsTwistData.of_angle`: twist data remain twist data when the angles are changed.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation KRel

/-! ### The differential of an angle band along its core, in barycentric coordinates -/

/-- The shadow and the height of an angle band over a smooth curve with smooth heights and a
smooth angle are smooth functions of the two variables of the band. -/
theorem contDiff_angleBary {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ}
    (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i) (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1)) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => angleShadow y φ p :=
    (contDiff_angleShadow_param (P := ℝ) hy (Φ := fun q => φ q.2) (hφ.comp contDiff_snd)).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((0 : ℝ), p))
  exact h1.prodMk ((hη.comp contDiff_fst).add
    (contDiff_snd.mul (Real.contDiff_cos.comp (hφ.comp contDiff_fst))))

/-- The derivative along the core of the shadow and the height of an angle band: the velocity
of the curve and the derivative of the height. -/
theorem fderiv_angleBary_core_fst {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ}
    (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i) (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    (τ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1))) (τ, 0)
      (1, 0) = (deriv y τ, deriv η τ) := by
  have hβ := ((contDiff_angleBary hy hη hφ).differentiable (by simp) (τ, 0)).hasFDerivAt
  have hι : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (0 : ℝ))
  have h1 := hβ.comp_hasDerivAt τ hι
  have hy' : Differentiable ℝ y := (contDiff_pi.2 hy).differentiable (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (y t, η t)) (deriv y τ, deriv η τ) τ :=
    (hy' τ).hasDerivAt.prodMk ((hη.differentiable (by simp)) τ).hasDerivAt
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  simp [angleShadow_zero]

/-- The transversal derivative on the core of the shadow and the height of an angle band: the
quarter turn of the velocity of the curve, scaled by the sine of the angle and by the factor
which keeps the shadow in the triangle, and the cosine of the angle. -/
theorem fderiv_angleBary_core_snd {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ}
    (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i) (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    (τ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1))) (τ, 0)
      (0, 1) = ((Real.sin (φ τ) * (y τ 0 * y τ 1 * y τ 2) /
        (4 * (1 + ∑ i, deriv y τ i ^ 2))) • baryTurn (deriv y τ), Real.cos (φ τ)) := by
  have hβ := ((contDiff_angleBary hy hη hφ).differentiable (by simp) (τ, 0)).hasFDerivAt
  have hι : HasDerivAt (fun s : ℝ => (τ, s)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id (0 : ℝ))
  have h1 := hβ.comp_hasDerivAt (0 : ℝ) hι
  have hcl : HasDerivAt bandClamp 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq bandClamp_eventuallyEq
  have hsc : HasDerivAt (fun s : ℝ => bandClamp s * Real.sin (φ τ) * (y τ 0 * y τ 1 * y τ 2) /
      (4 * (1 + ∑ i, deriv y τ i ^ 2)))
      (Real.sin (φ τ) * (y τ 0 * y τ 1 * y τ 2) / (4 * (1 + ∑ i, deriv y τ i ^ 2))) 0 := by
    have h := ((hcl.mul_const (Real.sin (φ τ))).mul_const (y τ 0 * y τ 1 * y τ 2)).div_const
      (4 * (1 + ∑ i, deriv y τ i ^ 2))
    simpa using h
  have hsh : HasDerivAt (fun s : ℝ => angleShadow y φ (τ, s))
      ((Real.sin (φ τ) * (y τ 0 * y τ 1 * y τ 2) / (4 * (1 + ∑ i, deriv y τ i ^ 2))) •
        baryTurn (deriv y τ)) 0 :=
    (hsc.smul_const (baryTurn (deriv y τ))).const_add (y τ)
  have hht : HasDerivAt (fun s : ℝ => η τ + s * Real.cos (φ τ)) (Real.cos (φ τ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos (φ τ))).const_add (η τ)
  exact h1.unique (hsh.prodMk hht)

/-- **The shadow and the height of an angle band have an injective differential along the
core**, at a time at which the curve of barycentric coordinates has a nonzero velocity and
either lies in the open triangle or has an angle whose sine vanishes: the velocity of the curve
and its quarter turn are orthogonal, and where the sine of the angle vanishes the transversal
is vertical. -/
theorem injective_fderiv_angleBary {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ}
    (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i) (hsum : ∀ τ, y τ 0 + y τ 1 + y τ 2 = 1)
    (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ) {τ : ℝ}
    (hne : ∃ i, deriv (fun s => y s i) τ ≠ 0)
    (hend : (∀ i, 0 < y τ i) ∨ Real.sin (φ τ) = 0) :
    Function.Injective (fderiv ℝ
      (fun p : ℝ × ℝ => (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1))) (τ, 0)) := by
  set L := fderiv ℝ
    (fun p : ℝ × ℝ => (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1))) (τ, 0) with hL
  have hdi : ∀ i, DifferentiableAt ℝ (fun s => y s i) τ := fun i =>
    ((hy i).differentiable (by simp)) τ
  have hv : ∀ i, deriv y τ i = deriv (fun s => y s i) τ := fun i =>
    congrFun (deriv_pi hdi) i
  -- the coordinates of the velocity add up to zero
  have hv0 : deriv y τ 0 + deriv y τ 1 + deriv y τ 2 = 0 := by
    have h1 : HasDerivAt (fun s => y s 0 + y s 1 + y s 2)
        (deriv (fun s => y s 0) τ + deriv (fun s => y s 1) τ + deriv (fun s => y s 2) τ) τ :=
      ((hdi 0).hasDerivAt.add (hdi 1).hasDerivAt).add (hdi 2).hasDerivAt
    have h2 : HasDerivAt (fun s => y s 0 + y s 1 + y s 2) 0 τ :=
      (hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => hsum s)
    rw [hv, hv, hv]
    exact h1.unique h2
  set v0 := deriv y τ 0 with hv0_def
  set v1 := deriv y τ 1 with hv1_def
  set v2 := deriv y τ 2 with hv2_def
  have hvne : v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    rw [← hv] at hi
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hB0 : baryTurn (deriv y τ) 0 = v2 - v1 := rfl
  have hB1 : baryTurn (deriv y τ) 1 = v0 - v2 := rfl
  have hB2 : baryTurn (deriv y τ) 2 = v1 - v0 := rfl
  set μ := Real.sin (φ τ) * (y τ 0 * y τ 1 * y τ 2) / (4 * (1 + ∑ i, deriv y τ i ^ 2))
    with hμ
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have hdec : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdec, map_add, map_smul, map_smul, hL, fderiv_angleBary_core_fst hy hη hφ τ,
    fderiv_angleBary_core_snd hy hη hφ τ, ← hμ] at hab
  have hsh : a • deriv y τ + b • μ • baryTurn (deriv y τ) = 0 := congrArg Prod.fst hab
  have hht : a * deriv η τ + b * Real.cos (φ τ) = 0 := by
    simpa using congrArg Prod.snd hab
  have e0 : a * v0 + b * (μ * (v2 - v1)) = 0 := by
    have := congrFun hsh 0
    simpa [hB0] using this
  have e1 : a * v1 + b * (μ * (v0 - v2)) = 0 := by
    have := congrFun hsh 1
    simpa [hB1] using this
  have e2 : a * v2 + b * (μ * (v1 - v0)) = 0 := by
    have := congrFun hsh 2
    simpa [hB2] using this
  -- the velocity is orthogonal to its quarter turn
  have hsq : 0 < v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
    rcases hvne with h | h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg v1, sq_nonneg v2]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg v0, sq_nonneg v2]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg v0, sq_nonneg v1]
  have ha : a = 0 := by
    have h : a * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) = 0 := by
      linear_combination v0 * e0 + v1 * e1 + v2 * e2
    exact (mul_eq_zero.1 h).resolve_right hsq.ne'
  subst ha
  have hb : b = 0 := by
    by_contra hb
    have hcos : Real.cos (φ τ) = 0 := by
      have : b * Real.cos (φ τ) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hb
    have hsin : Real.sin (φ τ) ≠ 0 := fun hs => by
      have := Real.sin_sq_add_cos_sq (φ τ)
      rw [hs, hcos] at this
      norm_num at this
    have hpos : ∀ i, 0 < y τ i := hend.resolve_right hsin
    have hμne : μ ≠ 0 := by
      rw [hμ]
      have hden : 0 < 4 * (1 + ∑ i, deriv y τ i ^ 2) := by
        have : 0 ≤ ∑ i, deriv y τ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
      exact div_ne_zero (mul_ne_zero hsin
        (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)).ne') hden.ne'
    have f0 : v2 - v1 = 0 := by
      have : b * μ * (v2 - v1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hb hμne)
    have f1 : v0 - v2 = 0 := by
      have : b * μ * (v0 - v2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hb hμne)
    have h0 : v0 = 0 := by linarith
    have h1 : v1 = 0 := by linarith
    have h2 : v2 = 0 := by linarith
    rcases hvne with h | h | h
    · exact h h0
    · exact h h1
    · exact h h2
  subst hb
  rfl

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E}

/-! ### One angle band -/

/-- An angle band over a closed curve of period `1` with heights of period `1`, whose angle
increases by full turns over a period, has the period `1`. -/
theorem angleBand_add_one (lam : Surface.IdealTriangulation S F E) (f : F)
    {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ} {k : ℤ} (hy : ∀ τ, y (τ + 1) = y τ)
    (hη : ∀ τ, η (τ + 1) = η τ) (hφ : ∀ τ, φ (τ + 1) = φ τ + k * (2 * Real.pi)) (τ s : ℝ) :
    angleBand lam f y η φ (τ + 1, s) = angleBand lam f y η φ (τ, s) := by
  have hd : deriv y (τ + 1) = deriv y τ := by
    rw [← deriv_comp_add_const (f := y) (a := 1)]
    exact congrArg (fun z => deriv z τ) (funext hy)
  have hsin : Real.sin (φ (τ + 1)) = Real.sin (φ τ) := by
    rw [hφ, Real.sin_add_int_mul_two_pi]
  have hcos : Real.cos (φ (τ + 1)) = Real.cos (φ τ) := by
    rw [hφ, Real.cos_add_int_mul_two_pi]
  have hsh : angleShadow y φ (τ + 1, s) = angleShadow y φ (τ, s) := by
    simp only [angleShadow, hy, hd, hsin]
  simp only [angleBand, hsh, hη, hcos]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- An angle band over a smooth curve of the one face of a smooth triangulated surface with
three boundary sides, with smooth heights and a smooth angle, is smooth on the strip over every
set of times at which the curve is in the ideal triangle. -/
theorem contMDiffOn_angleBand [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F)
    {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ} (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i)
    (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ) {D : Set ℝ}
    (hD : ∀ τ ∈ D, y τ ∈ idealTriangle) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (angleBand lam f y η φ) (D ×ˢ univ) := by
  obtain ⟨par, pl, hP, hpar⟩ :=
    h.exists_isTrianglePlane f (hside.comp (Prod.mk_right_injective f))
  have hparam := hP.coords.contMDiffOn_angleBand_param hpar (P := ℝ) hy hD hη
    (Φ := fun q => φ q.2) (hφ.comp contDiff_snd)
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => ((0 : ℝ), p) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact hparam.comp hι.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩

/-- **The differential of an angle band along its core is injective**, at a time at which the
curve has a nonzero velocity and either lies in the open triangle or has an angle whose sine
vanishes. -/
theorem injective_modelDerivWithin_angleBand [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F)
    {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ} (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i)
    (hsum : ∀ τ, y τ 0 + y τ 1 + y τ 2 = 1) (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    {D : Set ℝ} (hDu : UniqueDiffOn ℝ D) (hD : ∀ τ ∈ D, y τ ∈ idealTriangle) {τ : ℝ}
    (hτ : τ ∈ D) (hne : ∃ i, deriv (fun s => y s i) τ ≠ 0)
    (hend : (∀ i, 0 < y τ i) ∨ Real.sin (φ τ) = 0) :
    Function.Injective (Manifold.modelDerivWithin ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (angleBand lam f y η φ) (D ×ˢ univ) (τ, 0)) := by
  obtain ⟨par, pl, hP, hpar⟩ :=
    h.exists_isTrianglePlane f (hside.comp (Prod.mk_right_injective f))
  have hp : ((τ, 0) : ℝ × ℝ) ∈ D ×ˢ (univ : Set ℝ) := ⟨hτ, mem_univ _⟩
  have hu : UniqueDiffWithinAt ℝ (D ×ˢ (univ : Set ℝ)) (τ, 0) :=
    (hDu.prod uniqueDiffOn_univ) _ hp
  have hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (angleBand lam f y η φ) (D ×ˢ univ) (τ, 0) :=
    (contMDiffOn_angleBand h hside f hy hη hφ hD _ hp).mdifferentiableWithinAt (by simp)
  have h1 : fderivWithin ℝ (baryCo pl ∘ angleBand lam f y η φ) (D ×ˢ univ) (τ, 0) =
      fderiv ℝ (fun p : ℝ × ℝ => (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1)))
        (τ, 0) := by
    rw [← ((contDiff_angleBary hy hη hφ).differentiable (by simp)).differentiableAt.fderivWithin
      hu]
    exact fderivWithin_congr (fun p hp' => baryCo_angleBand hP hpar η φ (hD p.1 hp'.1))
      (baryCo_angleBand hP hpar η φ (hD τ hτ))
  have h3 := injective_fderiv_angleBary hy hsum hη hφ hne hend
  rw [← h1, fderivWithin_baryCo_comp hP hb hu] at h3
  exact Function.Injective.of_comp h3

variable {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F}
  {x : Fin m → ℝ → Fin 3 → ℝ} {ηc φc : Fin n → ℝ → ℝ} {ηa φa : Fin m → ℝ → ℝ}
  {kc : Fin n → ℤ} {ka : Fin m → ℤ}

/-! ### Twist data over the cores of a germ -/

/-- **Angle bands over the cores of a germ of a tangle are a germ of a tangle.**  If a germ of
a tangle of a smooth triangulated surface with one face and three boundary sides has its cores
over a diagram, with the heights `ηc`, `ηa`, then for all smooth angles with full turns the
angle bands over the diagram with these heights form a germ of a tangle: the heights and the
angles are twist data over the diagram. -/
theorem IsTwistData.of_isTangleGerm [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (hc : ∀ i τ, c i (τ, 0) = (lam.arcCurve (g i) (y i) τ, ηc i τ))
    (ha : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, a j (τ, 0) = (lam.arcCurve (f j) (x j) τ, ηa j τ))
    (hηc : ∀ i, ContDiff ℝ ∞ (ηc i)) (hηc1 : ∀ i τ, ηc i (τ + 1) = ηc i τ)
    (hηa : ∀ j, ContDiff ℝ ∞ (ηa j))
    (hφc : ∀ i, ContDiff ℝ ∞ (φc i))
    (hφc1 : ∀ i τ, φc i (τ + 1) = φc i τ + kc i * (2 * Real.pi))
    (hφa : ∀ j, ContDiff ℝ ∞ (φa j))
    (hφa1 : ∀ j, ∃ δ : ℝ, 0 < δ ∧ (∀ τ ≤ δ, φa j τ = 0) ∧
      ∀ τ, 1 - δ ≤ τ → φa j τ = ka j * (2 * Real.pi)) :
    IsTwistData lam g y f x ηc ηa φc φa kc ka := by
  refine ⟨hd, hηc, hηc1, hηa, hφc, hφc1, hφa, hφa1, ?_⟩
  -- the angles of the arcs at the two ends are full turns
  have hsin : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), Real.sin (φa j t) = 0 := by
    intro j t ht
    obtain ⟨δ, hδ, h0, h1⟩ := hφa1 j
    rcases ht with rfl | rfl
    · rw [h0 0 hδ.le, Real.sin_zero]
    · rw [h1 1 (by linarith), ← zero_add ((ka j : ℝ) * (2 * Real.pi)),
        Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcos : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), Real.cos (φa j t) = 1 := by
    intro j t ht
    obtain ⟨δ, hδ, h0, h1⟩ := hφa1 j
    rcases ht with rfl | rfl
    · rw [h0 0 hδ.le, Real.cos_zero]
    · rw [h1 1 (by linarith), Real.cos_int_mul_two_pi]
  refine hg.of_sameCores
    (γ := Sum.elim (loopAngleBands lam g y ηc φc) (arcAngleBands lam f x ηa φa))
    (fun k => ?_) (fun i s t => ?_) (fun k s hs => ?_) (fun k s hs => ?_) (fun j t ht s => ?_)
    (fun j t ht s => ?_) (fun j t ht => ?_)
  · rcases k with i | j
    · exact contMDiffOn_angleBand h hside (g i) (hd.isFaceLoop i).contDiff (hηc i) (hφc i)
        fun τ _ => (hd.isFaceLoop i).mem τ
    · exact contMDiffOn_angleBand h hside (f j) (hd.isFaceStrand j).contDiff (hηa j) (hφa j)
        (hd.isFaceStrand j).mem
  · exact angleBand_add_one lam (g i) (hd.isFaceLoop i).periodic (hηc1 i) (hφc1 i) s t
  · rcases k with i | j
    · exact (angleBand_core lam (g i) (y i) (ηc i) (φc i) s).trans (hc i s).symm
    · exact (angleBand_core lam (f j) (x j) (ηa j) (φa j) s).trans (ha j s hs).symm
  · rcases k with i | j
    · have hi := hd.isFaceLoop i
      exact injective_modelDerivWithin_angleBand h hside (g i) hi.contDiff hi.sum_eq (hηc i)
        (hφc i) uniqueDiffOn_univ (fun τ _ => hi.mem τ) (mem_univ s) (hi.deriv_ne s)
        (Or.inl (hi.pos s))
    · have hj := hd.isFaceStrand j
      refine injective_modelDerivWithin_angleBand h hside (f j) hj.contDiff hj.sum_eq (hηa j)
        (hφa j) (uniqueDiffOn_Icc zero_lt_one) hj.mem hs (hj.deriv_ne s hs) ?_
      by_cases hs01 : s = 0 ∨ s = 1
      · exact Or.inr (hsin j s hs01)
      · refine Or.inl fun i => lt_of_le_of_ne ((hj.mem s hs).1.1 i) fun h0 => hs01 ?_
        exact (hj.eq_zero_iff s hs).1 ⟨i, h0.symm⟩
  · obtain ⟨par, pl, hP, hpar⟩ :=
      h.exists_isTrianglePlane (f j) (hside.comp (Prod.mk_right_injective (f j)))
    have hj := hd.isFaceStrand j
    exact (hP.coords.angleBand_mem_boundary_iff hpar (ηa j) (φa j) (p := (t, s))
      (hj.mem t ht)).trans (hj.eq_zero_iff t ht)
  · refine lam.arcCurve_congr rfl ?_
    rw [angleShadow_of_sin_eq_zero (p := (t, s)) (hsin j t ht),
      angleShadow_of_sin_eq_zero (p := (t, 0)) (hsin j t ht)]
  · have hder : HasDerivAt (fun s : ℝ => ηa j t + s * Real.cos (φa j t))
        (Real.cos (φa j t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos (φa j t))).const_add (ηa j t)
    change 0 < deriv (fun s : ℝ => ηa j t + s * Real.cos (φa j t)) 0
    rw [hder.deriv, hcos j t ht]
    exact one_pos

/-- **Twist data with other angles.**  Twist data over a diagram of a smooth triangulated
surface with one face and three boundary sides remain twist data when the angles are replaced
by any smooth angles with full turns: the cores of the angle bands do not depend on the
angles. -/
theorem IsTwistData.of_angle [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hT : IsTwistData lam g y f x ηc ηa φc φa kc ka)
    {φc' : Fin n → ℝ → ℝ} {φa' : Fin m → ℝ → ℝ} {kc' : Fin n → ℤ} {ka' : Fin m → ℤ}
    (hφc : ∀ i, ContDiff ℝ ∞ (φc' i))
    (hφc1 : ∀ i τ, φc' i (τ + 1) = φc' i τ + kc' i * (2 * Real.pi))
    (hφa : ∀ j, ContDiff ℝ ∞ (φa' j))
    (hφa1 : ∀ j, ∃ δ : ℝ, 0 < δ ∧ (∀ τ ≤ δ, φa' j τ = 0) ∧
      ∀ τ, 1 - δ ≤ τ → φa' j τ = ka' j * (2 * Real.pi)) :
    IsTwistData lam g y f x ηc ηa φc' φa' kc' ka' :=
  IsTwistData.of_isTangleGerm h hside hT.isTangleDiagram hT.isTangleGerm
    (fun i τ => angleBand_core lam (g i) (y i) (ηc i) (φc i) τ)
    (fun j τ _ => angleBand_core lam (f j) (x j) (ηa j) (φa j) τ)
    hT.contDiff_loopHeight hT.loopHeight_add_one hT.contDiff_arcHeight hφc hφc1 hφa hφa1

end Skein
