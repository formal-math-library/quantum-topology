/-
The local picture of a nondegenerate tangency of two moving plane curves.
-/
import Canon.Lemmas.Reidemeister.EdgeData
import Canon.Lemmas.Analysis.PlaneFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The local picture of a nondegenerate tangency

Two jointly smooth families `c₁`, `c₂ : ℝ → ℝ → ℝ²` of plane curves are given, and at the time
`e` the curves `c₁ e` and `c₂ e` touch at the parameters `(a₀, b₀)`.  The tangency is
nondegenerate when the system "common point and parallel velocities",

`(u, a, b) ↦ (c₁ u a - c₂ u b, planeDet (deriv (c₁ u) a) (deriv (c₂ u) b))`,

has an injective derivative at `(e, a₀, b₀)`.  The main result,
`Reidemeister.Smooth.exists_local_tangency`, is the list of the common points of `c₁ u` and `c₂ u`
in a small box of parameters round `(a₀, b₀)` for the times `u` near `e`: none on one side of `e`,
the tangency alone at `e`, and two transversal crossings of opposite signs on the other side.
This is the change of a plane diagram at a second Reidemeister move.

## Route

* `Reidemeister.Smooth.exists_implicit_curve`: the zero set of
  `G (u, a, b) = c₁ u a - c₂ u b` is, near `(e, a₀, b₀)`, a curve `a ↦ (U a, a, B a)` (inverse
  function theorem for `(u, a, b) ↦ (G (u, a, b), a)`; the partial derivatives of `G` in `u` and
  in `b` are independent by `Reidemeister.Smooth.planeDet_ne_zero_of_injective`).
* `Reidemeister.Smooth.exists_tangency_curve`: along this curve the determinant of the two
  velocities is `-planeDet (∂G/∂u) (∂c₂/∂b) * U'`, and it has a nonzero derivative at `a₀` by the
  nondegeneracy; hence `U'` changes sign at `a₀`.
* `Reidemeister.Smooth.exists_two_preimages_of_deriv_sign`: a function whose derivative changes
  sign at `a₀` takes the values on one side of `U a₀` exactly twice near `a₀`, and the values on
  the other side not at all.
-/

open Set Filter Topology Diagram
open scoped ContDiff

namespace Reidemeister.Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The difference of two jointly smooth families of curves, as a function of the time and
the two curve parameters, is smooth. -/
theorem contDiff_sub_families {c₁ c₂ : ℝ → ℝ → F}
    (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁)) (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂)) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2 := by
  have e1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => Function.uncurry c₁ (x.1, x.2.1) :=
    h₁.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have e2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => Function.uncurry c₂ (x.1, x.2.2) :=
    h₂.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact e1.sub e2

/-- The derivative of the difference of two families in the direction of the first curve
parameter is the velocity of the first curve. -/
theorem fderiv_sub_families_left {c₁ c₂ : ℝ → ℝ → F}
    (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁)) (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂))
    (x : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) x (0, 1, 0) =
      deriv (c₁ x.1) x.2.1 := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2)
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) x)
      ((fun s : ℝ => (x.1, s, x.2.2)) x.2.1) :=
    ((contDiff_sub_families h₁ h₂).differentiable (by simp) x).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) x.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have h3 := HasFDerivAt.comp_hasDerivAt x.2.1 h1 h2
  have h4 : HasDerivAt (fun s : ℝ => c₁ x.1 s - c₂ x.1 x.2.2) (deriv (c₁ x.1) x.2.1) x.2.1 :=
    (Knot.hasDerivAt_slice (h₁.differentiable (by simp)) x.1
      x.2.1).differentiableAt.hasDerivAt.sub_const _
  exact h3.unique h4

/-- The derivative of the difference of two families in the direction of the second curve
parameter is minus the velocity of the second curve. -/
theorem fderiv_sub_families_right {c₁ c₂ : ℝ → ℝ → F}
    (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁)) (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂))
    (x : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) x (0, 0, 1) =
      -deriv (c₂ x.1) x.2.2 := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2)
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) x)
      ((fun s : ℝ => (x.1, x.2.1, s)) x.2.2) :=
    ((contDiff_sub_families h₁ h₂).differentiable (by simp) x).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) x.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have h3 := HasFDerivAt.comp_hasDerivAt x.2.2 h1 h2
  have h4 : HasDerivAt (fun s : ℝ => c₁ x.1 x.2.1 - c₂ x.1 s) (-deriv (c₂ x.1) x.2.2) x.2.2 :=
    (Knot.hasDerivAt_slice (h₂.differentiable (by simp)) x.1
      x.2.2).differentiableAt.hasDerivAt.const_sub _
  exact h3.unique h4

/-- The determinant of the velocities of two jointly smooth families of plane curves is a smooth
function of the time and the two curve parameters. -/
theorem contDiff_planeDet_deriv {c₁ c₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁)) (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂)) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      planeDet (deriv (c₁ x.1) x.2.1) (deriv (c₂ x.1) x.2.2) := by
  have e1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (c₁ x.1) x.2.1 :=
    (Knot.contDiff_deriv_slice h₁).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have e2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (c₂ x.1) x.2.2 :=
    (Knot.contDiff_deriv_slice h₂).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  unfold planeDet
  exact ((contDiff_euclidean.1 e1 0).mul (contDiff_euclidean.1 e2 1)).sub
    ((contDiff_euclidean.1 e1 1).mul (contDiff_euclidean.1 e2 0))

/-- A plane vector whose determinant with a nonzero vector vanishes is a multiple of it. -/
theorem exists_eq_smul_of_planeDet_eq_zero {y v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (h : planeDet y v = 0) : ∃ μ : ℝ, y = μ • v := by
  unfold planeDet at h
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    refine ⟨y 1 / v 1, ?_⟩
    ext i
    fin_cases i
    · have : y 0 * v 1 = 0 := by rw [h0] at h; linarith
      have hy : y 0 = 0 := by
        rcases mul_eq_zero.1 this with h' | h'
        · exact h'
        · exact absurd h' h1
      simp [hy, h0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / v 0, ?_⟩
    ext i
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith

/-- Linear algebra of the tangency: a linear map `L` from `ℝ³` to the plane that sends the second
basis vector to a vector parallel to the (nonzero) image of the third one, and whose kernel is
not killed by a linear form `ℓ`, sends the first and the third basis vectors to independent
vectors. -/
theorem planeDet_ne_zero_of_injective {L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hinj : ∀ x, L x = 0 → ℓ x = 0 → x = 0)
    (hv : L (0, 0, 1) ≠ 0) (hpar : planeDet (L (0, 1, 0)) (L (0, 0, 1)) = 0) :
    planeDet (L (1, 0, 0)) (L (0, 0, 1)) ≠ 0 := by
  intro hw
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_planeDet_eq_zero hv hw
  obtain ⟨lam, hlam⟩ := exists_eq_smul_of_planeDet_eq_zero hv hpar
  have hx₁ : L (1, 0, -μ) = 0 := by
    have : ((1 : ℝ), (0 : ℝ), -μ) =
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) - μ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      simp
    rw [this, map_sub, map_smul, hμ, sub_self]
  have hx₂ : L (0, 1, -lam) = 0 := by
    have : ((0 : ℝ), (1 : ℝ), -lam) =
        ((0 : ℝ), (1 : ℝ), (0 : ℝ)) - lam • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      simp
    rw [this, map_sub, map_smul, hlam, sub_self]
  by_cases hβ : ℓ (0, 1, -lam) = 0
  · have := hinj _ hx₂ hβ
    have h1 : (1 : ℝ) = 0 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) this
    exact one_ne_zero h1
  · set x : ℝ × ℝ × ℝ :=
      ℓ (0, 1, -lam) • ((1 : ℝ), (0 : ℝ), -μ) - ℓ (1, 0, -μ) • ((0 : ℝ), (1 : ℝ), -lam) with hx
    have hL : L x = 0 := by
      rw [hx, map_sub, map_smul, map_smul, hx₁, hx₂, smul_zero, smul_zero, sub_zero]
    have hℓ : ℓ x = 0 := by
      rw [hx, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have := hinj _ hL hℓ
    rw [hx] at this
    have h1 : ℓ (0, 1, -lam) = 0 := by
      simpa using congrArg (fun x : ℝ × ℝ × ℝ => x.1) this
    exact hβ h1

/-- The implicit function theorem for a plane-valued function `G` of three real variables
`(u, a, b)`: at a zero where the partial derivatives in `u` and in `b` are independent, the zero
set is, near this zero, the curve `a ↦ (U a, a, B a)` for two functions `U`, `B` that are
differentiable near `a₀`. -/
theorem exists_implicit_curve {G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hG : ContDiff ℝ ∞ G)
    {e a₀ b₀ : ℝ} (h0 : G (e, a₀, b₀) = 0)
    (hdet : planeDet (fderiv ℝ G (e, a₀, b₀) (1, 0, 0)) (fderiv ℝ G (e, a₀, b₀) (0, 0, 1)) ≠ 0) :
    ∃ U B : ℝ → ℝ, U a₀ = e ∧ B a₀ = b₀ ∧
      (∀ᶠ a in 𝓝 a₀, G (U a, a, B a) = 0 ∧ DifferentiableAt ℝ U a ∧ DifferentiableAt ℝ B a) ∧
      ∀ᶠ x in 𝓝 (e, a₀, b₀), G x = 0 → x.1 = U x.2.1 ∧ x.2.2 = B x.2.1 := by
  set p₀ : ℝ × ℝ × ℝ := (e, a₀, b₀) with hp₀
  set L := fderiv ℝ G p₀ with hL
  let Φ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun x => (G x, x.2.1)
  have hΦ : ContDiff ℝ ∞ Φ := hG.prodMk (contDiff_fst.comp contDiff_snd)
  let π : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Φ' : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := L.prod π
  have hΦ' : HasFDerivAt Φ Φ' p₀ :=
    (hG.differentiable (by simp) p₀).hasFDerivAt.prodMk π.hasFDerivAt
  have hinj : Function.Injective Φ' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, da, db⟩ hx
    have h1 : L (du, da, db) = 0 := congrArg Prod.fst hx
    have h2 : da = 0 := congrArg Prod.snd hx
    subst h2
    have h3 : (du, (0 : ℝ), db) =
        du • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + db • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      simp
    rw [h3, map_add, map_smul, map_smul] at h1
    have hdu : du * planeDet (L (1, 0, 0)) (L (0, 0, 1)) = 0 := by
      have := congrArg (fun y => planeDet y (L (0, 0, 1))) h1
      simpa [planeDet_add_left, planeDet_smul_left, planeDet_self, planeDet_zero_left] using this
    have hdb : db * planeDet (L (1, 0, 0)) (L (0, 0, 1)) = 0 := by
      have := congrArg (fun y => planeDet (L (1, 0, 0)) y) h1
      simpa [planeDet_add_right, planeDet_smul_right, planeDet_self, planeDet_zero_right]
        using this
    have hdu0 : du = 0 := (mul_eq_zero.1 hdu).resolve_right hdet
    have hdb0 : db = 0 := (mul_eq_zero.1 hdb).resolve_right hdet
    simp [hdu0, hdb0]
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by
    simp
  let Φe : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (LinearMap.linearEquivOfInjective Φ'.toLinearMap hinj hfin).toContinuousLinearEquiv
  have hΦe : (Φe : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) = Φ' := by
    ext x <;> rfl
  have hΦat : ContDiffAt ℝ ∞ Φ p₀ := hΦ.contDiffAt
  have hΦe' : HasFDerivAt Φ (Φe : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) p₀ := by
    rw [hΦe]; exact hΦ'
  set φ := hΦat.toOpenPartialHomeomorph Φ hΦe' (by simp) with hφ
  have hp₀s : p₀ ∈ φ.source := hΦat.mem_toOpenPartialHomeomorph_source hΦe' (by simp)
  have hq₀t : Φ p₀ ∈ φ.target := hΦat.image_mem_toOpenPartialHomeomorph_target hΦe' (by simp)
  have hsymm : ContDiffAt ℝ ∞ φ.symm (Φ p₀) := hΦat.to_localInverse hΦe' (by simp)
  have hΦp₀ : Φ p₀ = (0, a₀) := by
    show (G p₀, a₀) = (0, a₀)
    rw [h0]
  have hsymm1 : ∀ᶠ y in 𝓝 (Φ p₀), ContDiffAt ℝ 1 φ.symm y :=
    (hsymm.of_le (by simp)).eventually (by simp)
  let p : ℝ → ℝ × ℝ × ℝ := fun a => φ.symm (0, a)
  have hpa₀ : p a₀ = p₀ := by
    show φ.symm (0, a₀) = p₀
    rw [← hΦp₀]
    exact φ.left_inv hp₀s
  refine ⟨fun a => (p a).1, fun a => (p a).2.2, ?_, ?_, ?_, ?_⟩
  · show (p a₀).1 = e
    rw [hpa₀]
  · show (p a₀).2.2 = b₀
    rw [hpa₀]
  · have hcont : Tendsto (fun a : ℝ => ((0 : EuclideanSpace ℝ (Fin 2)), a)) (𝓝 a₀) (𝓝 (Φ p₀)) := by
      rw [hΦp₀]
      exact (continuous_const.prodMk continuous_id).tendsto a₀
    have ht : ∀ᶠ a in 𝓝 a₀, ((0 : EuclideanSpace ℝ (Fin 2)), a) ∈ φ.target :=
      hcont.eventually (φ.open_target.mem_nhds hq₀t)
    have hd : ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ 1 φ.symm ((0 : EuclideanSpace ℝ (Fin 2)), a) :=
      hcont.eventually hsymm1
    filter_upwards [ht, hd] with a hat had
    have hΦp : Φ (p a) = (0, a) := φ.right_inv hat
    have h2 : (p a).2.1 = a := congrArg Prod.snd hΦp
    have h1 : G (p a) = 0 := congrArg Prod.fst hΦp
    have hpd : DifferentiableAt ℝ p a :=
      (had.differentiableAt (by simp)).comp a
        ((differentiableAt_const _).prodMk differentiableAt_id)
    refine ⟨?_, hpd.fst, hpd.snd.snd⟩
    have h3 : ((p a).1, a, (p a).2.2) = p a := by
      ext <;> simp [h2]
    show G ((p a).1, a, (p a).2.2) = 0
    rw [h3]
    exact h1
  · filter_upwards [φ.open_source.mem_nhds hp₀s] with x hx hGx
    have h1 : φ.symm (Φ x) = x := φ.left_inv hx
    have hΦx : Φ x = (0, x.2.1) := by simp [Φ, hGx]
    rw [hΦx] at h1
    exact ⟨(congrArg Prod.fst h1).symm, (congrArg (fun y : ℝ × ℝ × ℝ => y.2.2) h1).symm⟩

/-- A function whose derivative is negative before `a₀` and positive after it, near `a₀`, is
strictly decreasing before `a₀` and strictly increasing after it. -/
theorem strictAntiOn_strictMonoOn_of_deriv {V : ℝ → ℝ} {a₀ r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hd : ∀ a, |a - a₀| < r → DifferentiableAt ℝ V a)
    (hV' : ∀ a, |a - a₀| < r → a ≠ a₀ → 0 < deriv V a * (a - a₀)) :
    StrictAntiOn V (Icc (a₀ - ρ) a₀) ∧ StrictMonoOn V (Icc a₀ (a₀ + ρ)) := by
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro a ha
      exact (hd a (by rw [abs_lt]; constructor <;>
        linarith [ha.1, ha.2])).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Icc] at ha
      have h := hV' a (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]) ha.2.ne
      by_contra hneg
      push Not at hneg
      nlinarith [ha.2]
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro a ha
      exact (hd a (by rw [abs_lt]; constructor <;>
        linarith [ha.1, ha.2])).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Icc] at ha
      have h := hV' a (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]) ha.1.ne'
      by_contra hneg
      push Not at hneg
      nlinarith [ha.1]

/-- The fold: if the derivative of `U` changes sign at `a₀`, from the sign of `-σ` to the sign of
`σ`, then near `a₀` the value `U a₀` is taken only at `a₀`, the values on the side of `-σ` are not
taken, and the values on the side of `σ` are taken exactly twice, once on either side of `a₀`; a
function `B` that is continuous at `a₀` stays near `B a₀` at these two points. -/
theorem exists_two_preimages_of_deriv_sign {U B : ℝ → ℝ} {a₀ e b₀ r σ : ℝ} (hr : 0 < r)
    (hσ : σ = 1 ∨ σ = -1)
    (hU0 : U a₀ = e) (hB0 : B a₀ = b₀) (hB : ContinuousAt B a₀)
    (hUd : ∀ a, |a - a₀| < r → DifferentiableAt ℝ U a)
    (hU' : ∀ a, |a - a₀| < r → a ≠ a₀ → 0 < σ * deriv U a * (a - a₀)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ < r ∧ ∃ δ > 0,
      (∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), U a = e → a = a₀) ∧
      (∀ u, 0 < σ * (e - u) → ∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), U a ≠ u) ∧
      ∀ u, 0 < σ * (u - e) → σ * (u - e) < δ →
        ∃ a a', a ∈ Ioo (a₀ - ρ) a₀ ∧ a' ∈ Ioo a₀ (a₀ + ρ) ∧ U a = u ∧ U a' = u ∧
          B a ∈ Ioo (b₀ - ρ) (b₀ + ρ) ∧ B a' ∈ Ioo (b₀ - ρ) (b₀ + ρ) ∧
          ∀ x ∈ Icc (a₀ - ρ) (a₀ + ρ), U x = u → x = a ∨ x = a' := by
  set V : ℝ → ℝ := fun a => σ * (U a - e) with hV
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hV0 : V a₀ = 0 := by simp [hV, hU0]
  have hVd : ∀ a, |a - a₀| < r → DifferentiableAt ℝ V a := fun a ha =>
    ((hUd a ha).sub_const e).const_mul σ
  have hVderiv : ∀ a, |a - a₀| < r → deriv V a = σ * deriv U a := fun a ha =>
    (((hUd a ha).hasDerivAt.sub_const e).const_mul σ).deriv
  have hV' : ∀ a, |a - a₀| < r → a ≠ a₀ → 0 < deriv V a * (a - a₀) := by
    intro a ha hne
    rw [hVderiv a ha]
    exact hU' a ha hne
  have hUV : ∀ a u, U a = u ↔ V a = σ * (u - e) := by
    intro a u
    constructor
    · intro h
      simp [hV, h]
    · intro h
      have : U a - e = u - e := mul_left_cancel₀ hσ0 h
      linarith
  set ρ := min ρ₀ (r / 2) with hρ
  have hρpos : 0 < ρ := lt_min hρ₀ (by linarith)
  have hρr : ρ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨hanti, hmono⟩ := strictAntiOn_strictMonoOn_of_deriv hρpos hρr hVd hV'
  have hpos : ∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), a ≠ a₀ → 0 < V a := by
    intro a ha hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hanti ⟨ha.1, h.le⟩ ⟨by linarith, le_refl _⟩ h
      rwa [hV0] at this
    · have := hmono ⟨le_refl _, by linarith⟩ ⟨h.le, ha.2⟩ h
      rwa [hV0] at this
  obtain ⟨η, hη, hBη⟩ : ∃ η > 0, ∀ a, |a - a₀| < η → |B a - b₀| < ρ := by
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hB ρ hρpos
    refine ⟨η, hη, fun a ha => ?_⟩
    have := h (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, hB0] at this
  set ρ' := min (ρ / 2) (η / 2) with hρ'
  have hρ'pos : 0 < ρ' := lt_min (by linarith) (by linarith)
  have hρ'ρ : ρ' < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ'η : ρ' < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hm₁ : 0 < V (a₀ - ρ') := hpos _ ⟨by linarith, by linarith⟩ (by linarith)
  have hm₂ : 0 < V (a₀ + ρ') := hpos _ ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨ρ, hρpos, min_le_left _ _, hρr, min (V (a₀ - ρ')) (V (a₀ + ρ')), lt_min hm₁ hm₂,
    ?_, ?_, ?_⟩
  · intro a ha hUa
    by_contra hne
    have := hpos a ha hne
    rw [(hUV a e).1 hUa] at this
    simp at this
  · intro u hu a ha hUa
    have h1 : V a = σ * (u - e) := (hUV a u).1 hUa
    have h2 : 0 ≤ V a := by
      by_cases hne : a = a₀
      · rw [hne, hV0]
      · exact (hpos a ha hne).le
    nlinarith
  · intro u hu hδ
    have hcont : ∀ s t, a₀ - ρ ≤ s → t ≤ a₀ + ρ → ContinuousOn V (Icc s t) := by
      intro s t hs ht x hx
      exact (hVd x (by rw [abs_lt]; constructor <;>
        linarith [hx.1, hx.2])).continuousAt.continuousWithinAt
    obtain ⟨a, ha, hVa⟩ : ∃ a ∈ Ioo (a₀ - ρ') a₀, V a = σ * (u - e) := by
      have := intermediate_value_Ioo' (show a₀ - ρ' ≤ a₀ by linarith)
        (hcont (a₀ - ρ') a₀ (by linarith) (by linarith))
      exact this ⟨by rw [hV0]; exact hu, lt_of_lt_of_le hδ (min_le_left _ _)⟩
    obtain ⟨a', ha', hVa'⟩ : ∃ a' ∈ Ioo a₀ (a₀ + ρ'), V a' = σ * (u - e) := by
      have := intermediate_value_Ioo (show a₀ ≤ a₀ + ρ' by linarith)
        (hcont a₀ (a₀ + ρ') (by linarith) (by linarith))
      exact this ⟨by rw [hV0]; exact hu, lt_of_lt_of_le hδ (min_le_right _ _)⟩
    refine ⟨a, a', ⟨by linarith [ha.1], ha.2⟩, ⟨ha'.1, by linarith [ha'.2]⟩, (hUV a u).2 hVa,
      (hUV a' u).2 hVa', ?_, ?_, ?_⟩
    · have := hBη a (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2])
      rw [abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hBη a' (by rw [abs_lt]; constructor <;> linarith [ha'.1, ha'.2])
      rw [abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · intro x hx hUx
      have hVx : V x = σ * (u - e) := (hUV x u).1 hUx
      rcases le_or_gt x a₀ with h | h
      · left
        exact hanti.injOn ⟨hx.1, h⟩ ⟨by linarith [ha.1], ha.2.le⟩ (hVx.trans hVa.symm)
      · right
        exact hmono.injOn ⟨h.le, hx.2⟩ ⟨ha'.1.le, by linarith [ha'.2]⟩ (hVx.trans hVa'.symm)

/-- The curve of common points near a nondegenerate tangency.  Near a tangency of the curves
`c₁ e` and `c₂ e` at the parameters `(a₀, b₀)` that is nondegenerate in the sense of `hnd`, the
common points of `c₁ u` and `c₂ u` are the points `(u, a, b) = (U a, a, B a)` of a curve
parametrised by `a`; the derivative of `U` changes sign at `a₀`, and so does the determinant of
the two velocities along the curve. -/
theorem exists_tangency_curve {c₁ c₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁)) (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂))
    {e a₀ b₀ : ℝ} (h0 : c₁ e a₀ = c₂ e b₀) (hv₂ : deriv (c₂ e) b₀ ≠ 0)
    (hpar : planeDet (deriv (c₁ e) a₀) (deriv (c₂ e) b₀) = 0)
    (hnd : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (c₁ x.1 x.2.1 - c₂ x.1 x.2.2, planeDet (deriv (c₁ x.1) x.2.1) (deriv (c₂ x.1) x.2.2)))
        (e, a₀, b₀))) :
    ∃ (U B : ℝ → ℝ) (r σ κ : ℝ), 0 < r ∧ (σ = 1 ∨ σ = -1) ∧ U a₀ = e ∧ B a₀ = b₀ ∧
      ContinuousAt B a₀ ∧
      (∀ a, |a - a₀| < r → c₁ (U a) a = c₂ (U a) (B a) ∧ DifferentiableAt ℝ U a ∧
        (a ≠ a₀ → 0 < σ * deriv U a * (a - a₀) ∧
          0 < κ * (a - a₀) * planeDet (deriv (c₁ (U a)) a) (deriv (c₂ (U a)) (B a)))) ∧
      ∀ u a b, |u - e| < r → |a - a₀| < r → |b - b₀| < r → c₁ u a = c₂ u b →
        u = U a ∧ b = B a := by
  have hG := contDiff_sub_families h₁ h₂
  have hT := contDiff_planeDet_deriv h₁ h₂
  have hGa := fderiv_sub_families_left h₁ h₂
  have hGb := fderiv_sub_families_right h₁ h₂
  have hGd := fun x => (hG.differentiable (by simp) x).hasFDerivAt
  have hTd := fun x => (hT.differentiable (by simp) x).hasFDerivAt
  -- the nondegeneracy, in terms of the two derivatives
  have hnd' : ∀ x, fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (e, a₀, b₀) x = 0 →
      fderiv ℝ (fun x : ℝ × ℝ × ℝ => planeDet (deriv (c₁ x.1) x.2.1) (deriv (c₂ x.1) x.2.2))
        (e, a₀, b₀) x = 0 → x = 0 := by
    intro x hx1 hx2
    apply hnd
    rw [((hGd (e, a₀, b₀)).prodMk (hTd (e, a₀, b₀))).fderiv]
    simp [hx1, hx2]
  have hw : planeDet
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (e, a₀, b₀) (1, 0, 0))
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (e, a₀, b₀) (0, 0, 1)) ≠ 0 := by
    apply planeDet_ne_zero_of_injective hnd'
    · rw [hGb]
      simpa using hv₂
    · rw [hGa, hGb, ← neg_one_smul ℝ, planeDet_smul_right, hpar, mul_zero]
  obtain ⟨U, B, hU0, hB0, hcurve, huniq⟩ :=
    exists_implicit_curve hG (by simp [h0] : c₁ e a₀ - c₂ e b₀ = 0) hw
  obtain ⟨-, hUa₀, hBa₀⟩ := hcurve.self_of_nhds
  -- the derivative of `G` vanishes along the velocity of the curve
  have hzero : ∀ᶠ a in 𝓝 a₀,
      fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (U a, a, B a)
        (deriv U a, 1, deriv B a) = 0 := by
    filter_upwards [hcurve.eventually_nhds] with a ha
    obtain ⟨-, hUa, hBa⟩ := ha.self_of_nhds
    have hP : HasDerivAt (fun a => (U a, a, B a)) (deriv U a, 1, deriv B a) a :=
      hUa.hasDerivAt.prodMk ((hasDerivAt_id a).prodMk hBa.hasDerivAt)
    have hGP := HasFDerivAt.comp_hasDerivAt a (hGd (U a, a, B a)) hP
    have hGP0 : HasDerivAt (fun a' => c₁ (U a') a' - c₂ (U a') (B a')) 0 a :=
      (hasDerivAt_const a (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq
        (ha.mono fun a' h => h.1)
    exact hGP.unique hGP0
  -- the derivative of `U` in terms of the determinant of the velocities
  have hU' : ∀ᶠ a in 𝓝 a₀,
      deriv U a * planeDet
        (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (U a, a, B a) (1, 0, 0))
        (deriv (c₂ (U a)) (B a)) =
      -planeDet (deriv (c₁ (U a)) a) (deriv (c₂ (U a)) (B a)) := by
    filter_upwards [hzero] with a ha
    have hsplit : (deriv U a, (1 : ℝ), deriv B a) =
        deriv U a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          (-deriv B a) • -((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      simp
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_neg, hGa, hGb, neg_neg] at ha
    have h := congrArg (fun y => planeDet y (deriv (c₂ (U a)) (B a))) ha
    simp only [planeDet_add_left, planeDet_smul_left, planeDet_self, planeDet_zero_left, mul_zero,
      add_zero] at h
    linarith
  -- the determinant of the velocities along the curve has a nonzero derivative at `a₀`
  have hP₀ : HasDerivAt (fun a => (U a, a, B a)) (deriv U a₀, 1, deriv B a₀) a₀ :=
    hUa₀.hasDerivAt.prodMk ((hasDerivAt_id a₀).prodMk hBa₀.hasDerivAt)
  have hτ := HasFDerivAt.comp_hasDerivAt a₀ (hTd (U a₀, a₀, B a₀)) hP₀
  have hτ' : fderiv ℝ (fun x : ℝ × ℝ × ℝ => planeDet (deriv (c₁ x.1) x.2.1) (deriv (c₂ x.1) x.2.2))
      (U a₀, a₀, B a₀) (deriv U a₀, 1, deriv B a₀) ≠ 0 := by
    intro h
    have hz := hzero.self_of_nhds
    rw [hU0, hB0] at h hz
    have := hnd' _ hz h
    exact one_ne_zero (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) this)
  set τ' := fderiv ℝ
    (fun x : ℝ × ℝ × ℝ => planeDet (deriv (c₁ x.1) x.2.1) (deriv (c₂ x.1) x.2.2))
    (U a₀, a₀, B a₀) (deriv U a₀, 1, deriv B a₀) with hτ'def
  have hτ0 : planeDet (deriv (c₁ (U a₀)) a₀) (deriv (c₂ (U a₀)) (B a₀)) = 0 := by
    rw [hU0, hB0]
    exact hpar
  have hτsign : ∀ᶠ a in 𝓝 a₀, a ≠ a₀ →
      0 < τ' * (a - a₀) * planeDet (deriv (c₁ (U a)) a) (deriv (c₂ (U a)) (B a)) := by
    have hopen : ∀ᶠ y in 𝓝 τ', 0 < τ' * y :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.eventually
        (lt_mem_nhds (mul_self_pos.2 hτ'))
    have h := (hasDerivAt_iff_tendsto_slope.1 hτ).eventually hopen
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with a ha hne
    have h1 := ha hne
    rw [slope_def_field] at h1
    simp only [Function.comp_apply] at h1
    rw [hτ0, sub_zero] at h1
    generalize planeDet (deriv (c₁ (U a)) a) (deriv (c₂ (U a)) (B a)) = t at h1 ⊢
    have hne' : a - a₀ ≠ 0 := sub_ne_zero.2 hne
    have heq : τ' * (a - a₀) * t = τ' * (t / (a - a₀)) * ((a - a₀) * (a - a₀)) := by
      field_simp
    rw [heq]
    exact mul_pos h1 (mul_self_pos.2 hne')
  -- the determinant of the time derivative of the difference and the second velocity
  have hD₀ : planeDet
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (U a₀, a₀, B a₀) (1, 0, 0))
      (deriv (c₂ (U a₀)) (B a₀)) ≠ 0 := by
    rw [hU0, hB0]
    intro h
    apply hw
    rw [hGb, ← neg_one_smul ℝ, planeDet_smul_right, h, mul_zero]
  have hDc : ContinuousAt (fun a => planeDet
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (U a, a, B a) (1, 0, 0))
      (deriv (c₂ (U a)) (B a))) a₀ := by
    apply continuousAt_planeDet_comp
    · have hgu : Continuous fun x : ℝ × ℝ × ℝ =>
          fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) x (1, 0, 0) :=
        (hG.continuous_fderiv (by simp)).clm_apply continuous_const
      exact ContinuousAt.comp (g := fun x : ℝ × ℝ × ℝ =>
          fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) x (1, 0, 0))
        hgu.continuousAt hP₀.continuousAt
    · exact ContinuousAt.comp (g := fun q : ℝ × ℝ => deriv (c₂ q.1) q.2)
        (Knot.contDiff_deriv_slice h₂).continuous.continuousAt
        (hUa₀.continuousAt.prodMk hBa₀.continuousAt)
  set D₀ := planeDet
    (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (U a₀, a₀, B a₀) (1, 0, 0))
    (deriv (c₂ (U a₀)) (B a₀)) with hD₀def
  have hDsign : ∀ᶠ a in 𝓝 a₀, 0 < D₀ * planeDet
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (U a, a, B a) (1, 0, 0))
      (deriv (c₂ (U a)) (B a)) :=
    (continuousAt_const.mul hDc).tendsto.eventually (lt_mem_nhds (mul_self_pos.2 hD₀))
  -- the side of the times with two common points
  obtain ⟨σ, hσ, hσκ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (-τ' * D₀) := by
    rcases lt_or_gt_of_ne (mul_ne_zero (neg_ne_zero.2 hτ') hD₀) with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hall : ∀ᶠ a in 𝓝 a₀, c₁ (U a) a = c₂ (U a) (B a) ∧ DifferentiableAt ℝ U a ∧
      (a ≠ a₀ → 0 < σ * deriv U a * (a - a₀) ∧
        0 < τ' * (a - a₀) * planeDet (deriv (c₁ (U a)) a) (deriv (c₂ (U a)) (B a))) := by
    filter_upwards [hcurve, hU', hτsign, hDsign] with a h1 h2 h3 h4
    refine ⟨sub_eq_zero.1 h1.1, h1.2.1, fun hne => ⟨?_, h3 hne⟩⟩
    have h5 := h3 hne
    generalize planeDet (deriv (c₁ (U a)) a) (deriv (c₂ (U a)) (B a)) = t at h2 h5
    generalize planeDet
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => c₁ x.1 x.2.1 - c₂ x.1 x.2.2) (U a, a, B a) (1, 0, 0))
      (deriv (c₂ (U a)) (B a)) = Da at h2 h4
    generalize deriv U a = X at h2 ⊢
    have ht : t = -(X * Da) := by linarith
    subst ht
    have key : (σ * X * (a - a₀)) * ((σ * (-τ' * D₀)) * (Da * Da)) =
        (σ * σ) * ((τ' * (a - a₀) * -(X * Da)) * (D₀ * Da)) := by
      ring
    have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hDa : 0 < Da * Da := mul_self_pos.2 (by rintro rfl; simp at h4)
    have hpos : 0 < (σ * X * (a - a₀)) * ((σ * (-τ' * D₀)) * (Da * Da)) := by
      rw [key, hσσ, one_mul]
      exact mul_pos h5 h4
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle (mul_pos hσκ hDa).le
    linarith
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.eventually_nhds_iff.1 hall
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.eventually_nhds_iff.1 huniq
  refine ⟨U, B, min r₁ r₂, σ, τ', lt_min hr₁ hr₂, hσ, hU0, hB0, hBa₀.continuousAt, ?_, ?_⟩
  · intro a ha
    exact hr₁' (by rw [Real.dist_eq]; exact lt_of_lt_of_le ha (min_le_left _ _))
  · intro u a b hu ha hb hab
    have hx : dist (u, a, b) (e, a₀, b₀) < r₂ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (lt_of_lt_of_le hu (min_le_right _ _))
        (max_lt (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_lt_of_le hb (min_le_right _ _)))
    exact hr₂' hx (sub_eq_zero.2 hab)

/-- **The local picture of a nondegenerate tangency** (L-tan).  Let `c₁`, `c₂` be two jointly
smooth families of plane curves such that at the time `e` the curves `c₁ e` and `c₂ e` are
tangent at the parameters `a₀`, `b₀`, and the tangency is nondegenerate: the system "common
point and parallel velocities" has an injective derivative at `(e, a₀, b₀)`.  Then in every small
box `|a - a₀| ≤ ρ`, `|b - b₀| ≤ ρ` of parameters, for the times `u` near `e`: at `u = e` the
tangency is the only common point; on one side of `e` there is no common point; on the other side
there are exactly two, one with `a < a₀` and one with `a > a₀`, and they are transversal
crossings of opposite signs. -/
theorem exists_local_tangency {c₁ c₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁)) (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂))
    {e a₀ b₀ : ℝ} (h0 : c₁ e a₀ = c₂ e b₀)
    (_ : deriv (c₁ e) a₀ ≠ 0) (hv₂ : deriv (c₂ e) b₀ ≠ 0)
    (hpar : planeDet (deriv (c₁ e) a₀) (deriv (c₂ e) b₀) = 0)
    (hnd : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (c₁ x.1 x.2.1 - c₂ x.1 x.2.2, planeDet (deriv (c₁ x.1) x.2.1) (deriv (c₂ x.1) x.2.2)))
        (e, a₀, b₀))) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), ∀ b ∈ Icc (b₀ - ρ) (b₀ + ρ), c₁ e a = c₂ e b →
        a = a₀ ∧ b = b₀) ∧
      (∀ u, 0 < σ * (e - u) → σ * (e - u) < δ →
        ∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), ∀ b ∈ Icc (b₀ - ρ) (b₀ + ρ), c₁ u a ≠ c₂ u b) ∧
      ∀ u, 0 < σ * (u - e) → σ * (u - e) < δ →
        ∃ a b a' b', a ∈ Ioo (a₀ - ρ) a₀ ∧ a' ∈ Ioo a₀ (a₀ + ρ) ∧
          b ∈ Ioo (b₀ - ρ) (b₀ + ρ) ∧ b' ∈ Ioo (b₀ - ρ) (b₀ + ρ) ∧
          c₁ u a = c₂ u b ∧ c₁ u a' = c₂ u b' ∧
          planeDet (deriv (c₁ u) a) (deriv (c₂ u) b) *
            planeDet (deriv (c₁ u) a') (deriv (c₂ u) b') < 0 ∧
          ∀ x ∈ Icc (a₀ - ρ) (a₀ + ρ), ∀ y ∈ Icc (b₀ - ρ) (b₀ + ρ), c₁ u x = c₂ u y →
            (x = a ∧ y = b) ∨ (x = a' ∧ y = b') := by
  intro ρ₀ hρ₀
  obtain ⟨U, B, r, σ, κ, hr, hσ, hU0, hB0, hBc, hcurve, huniq⟩ :=
    exists_tangency_curve h₁ h₂ h0 hv₂ hpar hnd
  obtain ⟨ρ, hρ, hρρ₀, hρr, δ, hδ, hone, hnone, htwo⟩ :=
    exists_two_preimages_of_deriv_sign hr hσ hU0 hB0 hBc (fun a ha => (hcurve a ha).2.1)
      (fun a ha hne => ((hcurve a ha).2.2 hne).1) hρ₀
  have hbox : ∀ {x x₀ : ℝ}, x ∈ Icc (x₀ - ρ) (x₀ + ρ) → |x - x₀| < r := by
    intro x x₀ hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have htime : ∀ u, |σ * (u - e)| < min δ r → |u - e| < r := by
    intro u hu
    have h1 : |σ * (u - e)| = |u - e| := by
      rcases hσ with h | h <;> rw [h] <;> simp [abs_sub_comm]
    rw [h1] at hu
    exact lt_of_lt_of_le hu (min_le_right _ _)
  refine ⟨ρ, hρ, hρρ₀, min δ r, lt_min hδ hr, σ, hσ, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨h1, h2⟩ := huniq e a b (by simpa using hr) (hbox ha) (hbox hb) hab
    have h3 := hone a ha h1.symm
    rw [h3] at h2
    exact ⟨h3, by rw [h2, hB0]⟩
  · intro u hu hδu a ha b hb hab
    have hu' : |u - e| < r := by
      apply htime
      rw [abs_lt]
      constructor <;> nlinarith
    obtain ⟨h1, -⟩ := huniq u a b hu' (hbox ha) (hbox hb) hab
    exact hnone u hu a ha h1.symm
  · intro u hu hδu
    have hu' : |u - e| < r := by
      apply htime
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨a, a', ha, ha', hUa, hUa', hBa, hBa', huq⟩ :=
      htwo u hu (lt_of_lt_of_le hδu (min_le_left _ _))
    have har : |a - a₀| < r := hbox ⟨ha.1.le, by linarith [ha.2]⟩
    have har' : |a' - a₀| < r := hbox ⟨by linarith [ha'.1], ha'.2.le⟩
    have hc := (hcurve a har).1
    have hc' := (hcurve a' har').1
    have s1 := ((hcurve a har).2.2 ha.2.ne).2
    have s2 := ((hcurve a' har').2.2 ha'.1.ne').2
    rw [hUa] at hc s1
    rw [hUa'] at hc' s2
    refine ⟨a, B a, a', B a', ha, ha', hBa, hBa', hc, hc', ?_, ?_⟩
    · have h3 : (a - a₀) * (a' - a₀) < 0 :=
        mul_neg_of_neg_of_pos (by linarith [ha.2]) (by linarith [ha'.1])
      have h4 := mul_pos s1 s2
      generalize planeDet (deriv (c₁ u) a) (deriv (c₂ u) (B a)) = t₁ at h4 ⊢
      generalize planeDet (deriv (c₁ u) a') (deriv (c₂ u) (B a')) = t₂ at h4 ⊢
      by_contra hge
      push Not at hge
      have h5 : κ * (a - a₀) * t₁ * (κ * (a' - a₀) * t₂) =
          (κ * κ) * (((a - a₀) * (a' - a₀)) * (t₁ * t₂)) := by
        ring
      have h6 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg κ)
        (mul_nonpos_of_nonpos_of_nonneg h3.le hge)
      linarith
    · intro x hx y hy hxy
      obtain ⟨h1, h2⟩ := huniq u x y hu' (hbox hx) (hbox hy) hxy
      rcases huq x hx h1.symm with h | h
      · exact Or.inl ⟨h, by rw [h2, h]⟩
      · exact Or.inr ⟨h, by rw [h2, h]⟩

end Reidemeister.Smooth
