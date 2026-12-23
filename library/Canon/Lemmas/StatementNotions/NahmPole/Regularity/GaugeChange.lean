/-
The Kapustin–Witten equations under a change of gauge.
-/
import Canon.Lemmas.Gauge.NahmPole.Covariance.Gauge
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleEmpty
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Conormal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The equations under a change of gauge

A change of gauge `h` with inverse `k` moves the connection to `k A h + k dh` and the one-form to
`k Φ h`.  The left sides of the equations are then conjugated, so solutions go to solutions; and
`k dh` has values in the Lie algebra.

## Main results

* `KapustinWitten.StatementNotions.jetEquations_conjugate`: the rule at a point.
* `KapustinWitten.StatementNotions.jetEquations_gauge`: the rule for fields.
* `KapustinWitten.StatementNotions.mul_fderiv_mem_span_lieAlgebra`: the values of `k dh`.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace KapustinWitten.StatementNotions

section Pointwise

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {σ : 𝔸 →ₗ[ℝ] 𝔸}

/-- **The equations under a change of gauge, at a point**: if `dθ` is the jet of a form `θ` of
vanishing curvature, the left sides are moved by the conjugation `σ`. -/
theorem jetEquations_conjugate (hσ : ∀ X Y, σ (X * Y) = σ X * σ Y) (θ : Fin 4 → 𝔸)
    (dθ : Fin 4 → Fin 4 → 𝔸)
    (hθ : ∀ μ ν, dθ μ ν - dθ ν μ + (θ μ * θ ν - θ ν * θ μ) = 0)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : OneJet 𝔸) :
    jetEquations g c (fun ν => σ (A.1 ν) + θ ν, fun μ ν => (conjJet σ θ A).2 μ ν + dθ μ ν)
        (conjJet σ θ φ) =
      (fun μ ν => σ ((jetEquations g c A φ).1 μ ν), σ (jetEquations g c A φ).2) := by
  have hd : (fun κ l => (conjJet σ θ φ).2 κ l - (conjJet σ θ φ).2 l κ +
      ((σ (A.1 κ) + θ κ) * σ (φ.1 l) - σ (φ.1 l) * (σ (A.1 κ) + θ κ)) -
      ((σ (A.1 l) + θ l) * σ (φ.1 κ) - σ (φ.1 κ) * (σ (A.1 l) + θ l))) =
      fun κ l => σ (φ.2 κ l - φ.2 l κ + (A.1 κ * φ.1 l - φ.1 l * A.1 κ) -
        (A.1 l * φ.1 κ - φ.1 κ * A.1 l)) := by
    funext κ l
    simp only [conjJet, map_add, map_sub, hσ, add_mul, mul_add]
    abel
  refine Prod.ext (funext₂ fun μ ν => ?_) (divergence_conj hσ θ g⁻¹ c A.1 φ)
  simp only [jetEquations, show (conjJet σ θ φ).1 = fun ν => σ (φ.1 ν) from rfl]
  rw [hd, starTwo_map]
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (hθ μ ν)
  simp only [conjJet, map_add, map_sub, hσ, add_mul, mul_add]
  abel

end Pointwise

section Fields

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {U : Set Coord} {h k : Coord → 𝔸}

/-- **The equations under a change of gauge**: near a point mutually inverse smooth `h`, `k` move
a solution at the point to a solution at the point. -/
theorem jetEquations_gauge (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hk : ContDiffOn ℝ ∞ k U)
    (hhk : ∀ w ∈ U, h w * k w = 1) (hkh : ∀ w ∈ U, k w * h w = 1)
    {A Φ A' Φ' : Coord → Fin 4 → 𝔸} (hA : ∀ μ, ContDiffOn ℝ ∞ (fun w => A w μ) U)
    (hΦ : ∀ μ, ContDiffOn ℝ ∞ (fun w => Φ w μ) U)
    (hA' : ∀ w ∈ U, ∀ μ, A' w μ = k w * A w μ * h w + k w * fderiv ℝ h w (Pi.single μ 1))
    (hΦ' : ∀ w ∈ U, ∀ μ, Φ' w μ = k w * Φ w μ * h w) {g : Matrix (Fin 4) (Fin 4) ℝ}
    {c : Fin 4 → ℝ} {z : Coord} (hz : z ∈ U)
    (he : jetEquations g c (jet A z) (jet Φ z) = 0) :
    jetEquations g c (jet A' z) (jet Φ' z) = 0 := by
  have hzn := hU.mem_nhds hz
  have hdh : DifferentiableAt ℝ h z := (hh.contDiffAt hzn).differentiableAt (by simp)
  have hdk : DifferentiableAt ℝ k z := (hk.contDiffAt hzn).differentiableAt (by simp)
  set σ : 𝔸 →ₗ[ℝ] 𝔸 := LinearMap.mulLeftRight ℝ (k z, h z) with hσdef
  set θ : Fin 4 → 𝔸 := fun μ => k z * fderiv ℝ h z (Pi.single μ 1) with hθdef
  set dθ : Fin 4 → Fin 4 → 𝔸 := fun μ ν =>
    fderiv ℝ (fun w => k w * fderiv ℝ h w (Pi.single ν 1)) z (Pi.single μ 1) with hdθdef
  have hσm : ∀ X Y, σ (X * Y) = σ X * σ Y := fun X Y => by
    simp only [hσdef, LinearMap.mulLeftRight_apply]
    calc k z * (X * Y) * h z = k z * X * (h z * k z) * Y * h z := by
          rw [hhk z hz]; simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hdk' : ∀ μ, fderiv ℝ k z (Pi.single μ 1) = -(θ μ * k z) := fun μ => by
    have hev : (fun w => k w * h w) =ᶠ[𝓝 z] fun _ => (1 : 𝔸) := eventuallyEq_of_mem hzn hkh
    have h2 : fderiv ℝ (fun w => k w * h w) z (Pi.single μ 1) = 0 := by rw [hev.fderiv_eq]; simp
    rw [fderiv_fun_mul' hdk hdh] at h2
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at h2
    have h3 := congrArg (· * k z) (eq_neg_of_add_eq_zero_right h2)
    simp only [mul_assoc, neg_mul, hhk z hz, mul_one] at h3
    simpa [hθdef, mul_assoc] using h3
  have hdc : ∀ {X : Coord → 𝔸}, DifferentiableAt ℝ X z → ∀ μ,
      fderiv ℝ (fun w => k w * X w * h w) z (Pi.single μ 1) =
        σ (fderiv ℝ X z (Pi.single μ 1)) + (σ (X z) * θ μ - θ μ * σ (X z)) := by
    intro X hX μ
    rw [fderiv_fun_mul' (hdk.fun_mul hX) hdh, fderiv_fun_mul' hdk hX]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, hdk', hσdef, hθdef, LinearMap.mulLeftRight_apply, add_mul, neg_mul,
      mul_assoc]
    rw [← mul_assoc (h z) (k z), hhk z hz, one_mul]
    abel
  have hh1 : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU le_rfl
  have hd1 : DifferentiableAt ℝ (fderiv ℝ h) z := (hh1.contDiffAt hzn).differentiableAt (by simp)
  have hdd : ∀ ν, DifferentiableAt ℝ (fun w => fderiv ℝ h w (Pi.single ν 1)) z := fun ν =>
    hd1.clm_apply (differentiableAt_const _)
  have hθd : ∀ μ ν, dθ μ ν = -(θ μ * θ ν) +
      k z * fderiv ℝ (fderiv ℝ h) z (Pi.single μ 1) (Pi.single ν 1) := fun μ ν => by
    simp only [hdθdef]
    rw [fderiv_fun_mul' hdk (hdd ν), fderiv_clm_apply hd1 (differentiableAt_const _)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, map_zero, zero_add, hdk', hθdef,
      neg_mul, mul_assoc]
    abel
  have hflat : ∀ μ ν, dθ μ ν - dθ ν μ + (θ μ * θ ν - θ ν * θ μ) = 0 := fun μ ν => by
    rw [hθd, hθd, ((hh.contDiffAt hzn).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq
        (Pi.single μ 1) (Pi.single ν 1)]
    abel
  have hdiff : ∀ {η : Coord → Fin 4 → 𝔸}, (∀ μ, ContDiffOn ℝ ∞ (fun w => η w μ) U) → ∀ μ,
      DifferentiableAt ℝ (fun w => η w μ) z := fun hη μ =>
    ((hη μ).contDiffAt hzn).differentiableAt (by simp)
  have hjA : jet A' z =
      (fun ν => σ ((jet A z).1 ν) + θ ν, fun μ ν => (conjJet σ θ (jet A z)).2 μ ν + dθ μ ν) := by
    refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
    · exact hA' z hz ν
    · have hev : (fun w => A' w ν) =ᶠ[𝓝 z]
          fun w => k w * A w ν * h w + k w * fderiv ℝ h w (Pi.single ν 1) :=
        eventuallyEq_of_mem hzn fun w hw => hA' w hw ν
      show fderiv ℝ (fun w => A' w ν) z (Pi.single μ 1) = _
      rw [hev.fderiv_eq, fderiv_fun_add ((hdk.fun_mul (hdiff hA ν)).fun_mul hdh)
        (hdk.fun_mul (hdd ν)), _root_.add_apply, hdc (hdiff hA ν)]
      rfl
  have hjΦ : jet Φ' z = conjJet σ θ (jet Φ z) := by
    refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
    · exact hΦ' z hz ν
    · have hev : (fun w => Φ' w ν) =ᶠ[𝓝 z] fun w => k w * Φ w ν * h w :=
        eventuallyEq_of_mem hzn fun w hw => hΦ' w hw ν
      show fderiv ℝ (fun w => Φ' w ν) z (Pi.single μ 1) = _
      rw [hev.fderiv_eq, hdc (hdiff hΦ ν)]
      rfl
  rw [hjA, hjΦ, jetEquations_conjugate hσm θ dθ hflat, he]
  exact Prod.ext (funext₂ fun _ _ => map_zero σ) (map_zero σ)

end Fields

section Group

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)} {U : Set Coord}
  {h k : Coord → Matrix n n ℂ}

/-- For a gauge `h` with values in the group and inverse `k` the form `k dh` has values in the
Lie algebra. -/
theorem mul_fderiv_mem_span_lieAlgebra (hG : Gauge.IsCompactSimpleUnitaryGroup G) (hU : IsOpen U)
    (hmem : ∀ w ∈ U, h w ∈ G) {z : Coord} (hz : z ∈ U) (hd : DifferentiableAt ℝ h z)
    (hk : k z ∈ G) (hkh : k z * h z = 1) (v : Coord) :
    k z * fderiv ℝ h z v ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  refine KnotPoleEmpty.deriv_mem_lieAlgebra hG (γ := fun s => k z * h (z + s • v))
    ((hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).const_mul (k z))
    (by simp [hkh]) ?_
  filter_upwards [hline.continuousAt.preimage_mem_nhds
    (show U ∈ 𝓝 (z + (0 : ℝ) • v) by rw [zero_smul, add_zero]; exact hU.mem_nhds hz)] with s hs
  exact mul_mem hk (hmem _ hs)

end Group

end KapustinWitten.StatementNotions

end
