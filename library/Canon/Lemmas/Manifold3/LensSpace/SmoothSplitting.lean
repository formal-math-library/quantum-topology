/-
The smooth genus one splitting of a lens space.
-/
import Canon.Manifold3.LensSpaceProjection
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold3.CliffordSplitting
import Canon.Lemmas.Manifold3.HeegaardRank
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The two solid tori of a lens space are smooth handlebodies

Off the circle `z = 0` the quotient of the unit sphere of `ℂ²` by `(z, w) ↦ (ζ z, ζ ^ m w)`, `ζ` a
primitive `n`-th root of unity, is unrolled by `(z, w) ↦ (|z| u ^ n, w u ^ (-m))`, `u = z / |z|`,
onto the complement of such a circle in the sphere; near each point the inverse is given by a
branch of the argument.  So the genus one model, read on the solid torus of the Clifford torus, is
carried onto the image of `|w| ≤ |z|` by a map which is a local diffeomorphism at each of its
points and injective on it.

## Main results

* `Manifold3.LensSmooth.isSmoothHandlebody_image`: the image of `|w| ≤ |z|` is a smooth
  handlebody of genus one, and its frontier the image of `|w| = |z|`.
* `Manifold3.IsLensSpaceProjection.isSmoothHeegaardSplitting`: the two solid tori are a smooth
  Heegaard splitting of genus one.
* `Manifold3.IsLensSpaceProjection.genus_pos`: for `p ≥ 2` no splitting has genus zero.
-/

open Set Metric Topology Complex
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.LensSmooth

private theorem fact_finrank_four :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  Manifold.fact_finrank_euclideanSpace_succ 3

attribute [local instance] ComplexSphere.fact_finrank_real fact_finrank_four

/-- The unit complex number at an angle. -/
private def cis (t : ℝ) : ℂ := cexp (t * I)

private theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  rw [cis, cis, cis, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := norm_exp_ofReal_mul_I t

private theorem cis_ne_zero (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

private theorem cis_pow (t : ℝ) (n : ℕ) : cis t ^ n = cis (n * t) := by
  rw [cis, cis, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem cis_zpow (t : ℝ) (m : ℤ) : cis t ^ m = cis (m * t) := by
  rw [cis, cis, ← Complex.exp_int_mul]
  push_cast
  ring_nf

private theorem norm_mul_cis_arg (z : ℂ) : (‖z‖ : ℂ) * cis z.arg = z := norm_mul_exp_arg_mul_I z

private theorem cis_arg {z : ℂ} (hz : z ≠ 0) : cis z.arg = z / ‖z‖ := by
  rw [eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hz), mul_comm]
  exact norm_mul_cis_arg z

private theorem arg_mul_cis {r a : ℝ} (hr : 0 < r) (ha : a ∈ Ioc (-Real.pi) Real.pi) :
    ((r : ℂ) * cis a).arg = a := by
  rw [cis, exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr ha

/-- The branch of the argument around `θ`. -/
private def angle (θ : ℝ) (z : ℂ) : ℝ := θ + (z * cis (-θ)).arg

private theorem norm_mul_cis_angle (θ : ℝ) (z : ℂ) : (‖z‖ : ℂ) * cis (angle θ z) = z := by
  have h := norm_mul_cis_arg (z * cis (-θ))
  rw [norm_mul, norm_cis, mul_one] at h
  rw [angle, cis_add, mul_left_comm, h, mul_left_comm, ← cis_add, add_neg_cancel]
  simp [cis]

/-- The first complex coordinate of a point of `ℝ⁴`. -/
private def fstPair (p : EuclideanSpace ℝ (Fin 4)) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * I

/-- The second complex coordinate of a point of `ℝ⁴`. -/
private def sndPair (p : EuclideanSpace ℝ (Fin 4)) : ℂ := (p 2 : ℂ) + (p 3 : ℂ) * I

private theorem norm_sq_fstPair (p : EuclideanSpace ℝ (Fin 4)) :
    ‖fstPair p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, fstPair, normSq_add_mul_I]

private theorem norm_sq_sndPair (p : EuclideanSpace ℝ (Fin 4)) :
    ‖sndPair p‖ ^ 2 = p 2 ^ 2 + p 3 ^ 2 := by
  rw [Complex.sq_norm, sndPair, normSq_add_mul_I]

/-- Two complex numbers as a point of `ℝ⁴`. -/
private def realPair (a b : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[a.re, a.im, b.re, b.im]

private theorem fstPair_realPair (a b : ℂ) : fstPair (realPair a b) = a :=
  Complex.ext (by simp [fstPair, realPair]) (by simp [fstPair, realPair])

private theorem sndPair_realPair (a b : ℂ) : sndPair (realPair a b) = b :=
  Complex.ext (by simp [sndPair, realPair]) (by simp [sndPair, realPair])

private theorem pair_ext {p q : EuclideanSpace ℝ (Fin 4)} (h₁ : fstPair p = fstPair q)
    (h₂ : sndPair p = sndPair q) : p = q := by
  have a := congrArg Complex.re h₁
  have b := congrArg Complex.im h₁
  have c := congrArg Complex.re h₂
  have d := congrArg Complex.im h₂
  simp [fstPair, sndPair] at a b c d
  ext i
  fin_cases i <;> assumption

private theorem norm_sq_sphere (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere x, Fin.sum_univ_two] at h
  linarith

variable (n : ℕ) (m : ℤ)

/-- A local inverse of the unrolling, on the ambient space. -/
private def branchFun (θ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(‖fstPair p‖ : ℂ) * cis (angle θ (fstPair p) / n),
    sndPair p * cis (angle θ (fstPair p) / n) ^ m]

/-- A local inverse of the unrolling. -/
private def branch (θ : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨branchFun n m θ p.1, by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [norm_eq_of_mem_sphere p, Fin.sum_univ_four] at h
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [branchFun, norm_cis, norm_zpow, norm_sq_fstPair, norm_sq_sndPair]
    linarith⟩

/-- The unrolling, on the ambient space. -/
private def rollFun (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  realPair ((‖x 0‖ : ℂ) * cis (x 0).arg ^ n) (x 1 * (cis (x 0).arg ^ m)⁻¹)

/-- The unrolling. -/
private def roll (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨rollFun n m x.1, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have h₁ := norm_sq_fstPair (rollFun n m x.1)
    have h₂ := norm_sq_sndPair (rollFun n m x.1)
    simp only [rollFun, fstPair_realPair, sndPair_realPair, norm_mul, norm_pow, norm_inv,
      norm_zpow, norm_cis, one_zpow, one_pow, inv_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_norm] at h₁ h₂
    have := norm_sq_sphere x
    simp only [rollFun]
    linarith⟩

private theorem norm_branch (θ : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(branch n m θ p).1 0‖ = ‖fstPair p.1‖ ∧ ‖(branch n m θ p).1 1‖ = ‖sndPair p.1‖ := by
  simp [branch, branchFun, norm_cis, norm_zpow]

private theorem norm_roll (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖fstPair (roll n m x).1‖ = ‖x.1 0‖ ∧ ‖sndPair (roll n m x).1‖ = ‖x.1 1‖ := by
  simp [roll, rollFun, fstPair_realPair, sndPair_realPair, norm_cis, norm_zpow]

variable {n} (hn : n ≠ 0)

include hn

private theorem roll_branch (θ : ℝ) {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : fstPair p.1 ≠ 0) : roll n m (branch n m θ p) = p := by
  have hu : cis ((branch n m θ p).1 0).arg = cis (angle θ (fstPair p.1) / n) := by
    have hne : (‖fstPair p.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp
    have h0 : (branch n m θ p).1 0 = (‖fstPair p.1‖ : ℂ) * cis (angle θ (fstPair p.1) / n) := rfl
    have hne' : (branch n m θ p).1 0 ≠ 0 := by
      rw [h0]
      exact mul_ne_zero hne (cis_ne_zero _)
    rw [cis_arg hne', (norm_branch n m θ p).1, h0, mul_div_cancel_left₀ _ hne]
  refine Subtype.ext (pair_ext ?_ ?_)
  · show fstPair (rollFun n m _) = _
    rw [rollFun, fstPair_realPair, hu, (norm_branch n m θ p).1, cis_pow,
      mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0), norm_mul_cis_angle]
  · show sndPair (rollFun n m _) = _
    rw [rollFun, sndPair_realPair, hu]
    show sndPair p.1 * cis (angle θ (fstPair p.1) / n) ^ m * _ = _
    rw [mul_inv_cancel_right₀ (zpow_ne_zero _ (cis_ne_zero _))]

private theorem angle_roll {θ : ℝ} {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : x.1 0 ≠ 0) (hθ : |(x.1 0 * cis (-(θ / n))).arg| < Real.pi / n) :
    cis (x.1 0).arg = cis (θ / n + (x.1 0 * cis (-(θ / n))).arg) ∧
      angle θ (fstPair (roll n m x).1) = θ + n * (x.1 0 * cis (-(θ / n))).arg := by
  set ψ := (x.1 0 * cis (-(θ / n))).arg with hψ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : cis (x.1 0).arg = cis (θ / n + ψ) := by
    have h : x.1 0 * cis (-(θ / n)) ≠ 0 := mul_ne_zero hx (cis_ne_zero _)
    have h' : cis (θ / n) * cis (-(θ / n)) = 1 := by
      rw [← cis_add, add_neg_cancel]
      simp [cis]
    rw [cis_arg hx, hψ, cis_add, cis_arg h, norm_mul, norm_cis, mul_one, mul_div_assoc',
      mul_left_comm, h', mul_one]
  refine ⟨hu, ?_⟩
  show angle θ (fstPair (rollFun n m x.1)) = _
  rw [rollFun, fstPair_realPair, hu, cis_pow, angle, mul_assoc, ← cis_add,
    show (n : ℝ) * (θ / n + ψ) + -θ = n * ψ by field_simp; ring,
    arg_mul_cis (norm_pos_iff.2 hx)]
  have hb : |(n : ℝ) * ψ| < Real.pi := by
    rw [abs_mul, abs_of_pos hn0, mul_comm]
    exact (lt_div_iff₀ hn0).1 hθ
  exact ⟨(abs_lt.1 hb).1, (abs_lt.1 hb).2.le⟩

private theorem branch_roll {θ : ℝ} {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : x.1 0 ≠ 0) (hθ : |(x.1 0 * cis (-(θ / n))).arg| < Real.pi / n) :
    branch n m θ (roll n m x) = x := by
  obtain ⟨hu, hang⟩ := angle_roll m hn hx hθ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdiv : (θ + n * (x.1 0 * cis (-(θ / n))).arg) / n =
      θ / n + (x.1 0 * cis (-(θ / n))).arg := by
    field_simp
  refine ComplexSphere.ext ?_ ?_
  · show (‖fstPair (roll n m x).1‖ : ℂ) * cis (angle θ (fstPair (roll n m x).1) / n) = _
    rw [(norm_roll n m x).1, hang, hdiv, ← hu]
    exact norm_mul_cis_arg _
  · show sndPair (roll n m x).1 * cis (angle θ (fstPair (roll n m x).1) / n) ^ m = _
    rw [hang, hdiv, ← hu]
    show sndPair (rollFun n m x.1) * _ = _
    rw [rollFun, sndPair_realPair, inv_mul_cancel_right₀ (zpow_ne_zero _ (cis_ne_zero _))]

omit hn in
private theorem contMDiffOn_sphere_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 3 + 1)] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fact (Module.finrank ℝ F = 3 + 1)] {V : Set E} (hV : IsOpen V)
    {F₀ : E → F} {f : sphere (0 : E) 1 → sphere (0 : F) 1} (hf : ∀ x, (f x : F) = F₀ x)
    (hF : ContDiffOn ℝ ∞ F₀ V) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (Subtype.val ⁻¹' V) := by
  let U : TopologicalSpace.Opens (sphere (0 : E) 1) :=
    ⟨_, hV.preimage continuous_subtype_val⟩
  have hU : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : U => f y := by
    refine ContMDiff.codRestrict_sphere (f := fun y : U => (f y : F)) (fun y => ?_) fun y => (f y).2
    have h₁ : ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ (F₀ ∘ Subtype.val) (y : sphere (0 : E) 1) :=
      ((hF.contDiffAt (hV.mem_nhds y.2)).contMDiffAt).comp _
        (contMDiff_coe_sphere (m := ∞) _)
    rw [show (fun y : U => (f y : F)) = fun y : U => F₀ (y : sphere (0 : E) 1) from
      funext fun y => hf y]
    exact h₁.comp y (contMDiff_subtype_val (n := ∞) y)
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 (hU _)).contMDiffWithinAt

omit hn in
private theorem contDiff_cis : ContDiff ℝ ∞ cis :=
  (ofRealCLM.contDiff.mul contDiff_const).cexp

omit hn in
private theorem contDiff_fstPair : ContDiff ℝ ∞ fstPair :=
  ((ofRealCLM.contDiff).comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 4)))).add
    (((ofRealCLM.contDiff).comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 4)))).mul
      contDiff_const)

omit hn in
private theorem contDiff_sndPair : ContDiff ℝ ∞ sndPair :=
  ((ofRealCLM.contDiff).comp (contDiff_piLp_apply (p := 2) (i := (2 : Fin 4)))).add
    (((ofRealCLM.contDiff).comp (contDiff_piLp_apply (p := 2) (i := (3 : Fin 4)))).mul
      contDiff_const)

omit hn in
private theorem contDiffAt_arg {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ arg z := by
  have h : ContDiffAt ℝ ∞ Complex.log z := (contDiffAt_log (n := ∞) hz).restrict_scalars ℝ
  rw [show arg = fun w => (Complex.log w).im from funext fun w => (log_im w).symm]
  exact (imCLM.contDiff.contDiffAt).comp z h

omit hn in
private theorem contDiffOn_branchFun (θ : ℝ) :
    ContDiffOn ℝ ∞ (branchFun n m θ) {p | fstPair p * cis (-θ) ∈ slitPlane} := by
  intro p hp
  have hz : fstPair p ≠ 0 := fun h => by simp [h] at hp
  have ha : ContDiffAt ℝ ∞ (fun x => cis (angle θ (fstPair x) / n)) p :=
    contDiff_cis.contDiffAt.comp p ((contDiffAt_const.add ((contDiffAt_arg hp).comp p
      (contDiff_fstPair.contDiffAt.mul contDiffAt_const))).div_const _)
  refine (contDiffAt_piLp' 2 fun i => ?_).contDiffWithinAt
  fin_cases i
  · simpa [branchFun] using (ofRealCLM.contDiff.contDiffAt.comp p
      (contDiff_fstPair.contDiffAt.norm ℝ hz)).mul ha
  · have h : ContDiffAt ℝ ∞ (fun x => cis ((m : ℝ) * (angle θ (fstPair x) / n))) p :=
      contDiff_cis.contDiffAt.comp p ((contDiffAt_const (c := (m : ℝ))).mul
        ((contDiffAt_const.add ((contDiffAt_arg hp).comp p
          (contDiff_fstPair.contDiffAt.mul contDiffAt_const))).div_const _))
    rw [show (fun x => cis ((m : ℝ) * (angle θ (fstPair x) / n))) =
      fun x => cis (angle θ (fstPair x) / n) ^ m from funext fun x => (cis_zpow _ m).symm] at h
    exact contDiff_sndPair.contDiffAt.mul h

omit hn in
private theorem contDiffOn_rollFun :
    ContDiffOn ℝ ∞ (rollFun n m) {x | x 0 ≠ 0} := by
  intro x hx
  have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℂ (Fin 2) => y i) x := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff).contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℂ (Fin 2) => (‖y 0‖ : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x ((hc 0).norm ℝ hx)
  have hne : (‖x 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  have hu : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℂ (Fin 2) => cis (y 0).arg) x := by
    refine ((hc 0).mul (hnorm.inv hne)).congr_of_eventuallyEq ?_
    filter_upwards [(hc 0).continuousAt.eventually_ne hx] with y hy
    rw [cis_arg hy, div_eq_mul_inv]
    rfl
  have h₀ := hnorm.mul (hu.pow n)
  have hz : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℂ (Fin 2) => cis (y 0).arg ^ m) x := by
    cases m with
    | ofNat k => simpa using hu.pow k
    | negSucc k => simpa [Pi.inv_def] using (hu.pow (k + 1)).inv (pow_ne_zero _ (cis_ne_zero _))
  have h₁ := (hc 1).mul (hz.inv (zpow_ne_zero _ (cis_ne_zero _)))
  refine (contDiffAt_piLp' 2 fun i => ?_).contDiffWithinAt
  fin_cases i
  · exact reCLM.contDiff.contDiffAt.comp x h₀
  · exact imCLM.contDiff.contDiffAt.comp x h₀
  · exact reCLM.contDiff.contDiffAt.comp x h₁
  · exact imCLM.contDiff.contDiffAt.comp x h₁

/-- The branch around `θ` as a diffeomorphism of a slit part of the sphere onto a sector. -/
private def branchDiffeomorph (θ : ℝ) : PartialDiffeomorph (𝓡 3) (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) ∞ where
  toFun := branch n m θ
  invFun := roll n m
  source := Subtype.val ⁻¹' {p | fstPair p * cis (-θ) ∈ slitPlane}
  target := Subtype.val ⁻¹' {x | x 0 * cis (-(θ / n)) ∈ slitPlane ∧
    |(x 0 * cis (-(θ / n))).arg| < Real.pi / n}
  map_source' p hp := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    obtain ⟨harg, hne⟩ := mem_slitPlane_iff_arg.1 hp
    have hr : 0 < ‖fstPair p.1‖ := norm_pos_iff.2 (left_ne_zero_of_mul hne)
    set a := (fstPair p.1 * cis (-θ)).arg
    have hab : |a| < Real.pi := abs_lt.2 ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne harg⟩
    have hlt : |a / n| < Real.pi / n := by
      rw [abs_div, abs_of_pos hn0]
      exact div_lt_div_of_pos_right hab hn0
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpi : Real.pi / n ≤ Real.pi := div_le_self Real.pi_pos.le h1
    have he : (branch n m θ p).1 0 * cis (-(θ / n)) = (‖fstPair p.1‖ : ℂ) * cis (a / n) := by
      show (‖fstPair p.1‖ : ℂ) * cis (angle θ (fstPair p.1) / n) * _ = _
      rw [mul_assoc, ← cis_add, angle, add_div, add_neg_cancel_comm]
    have harg' : ((‖fstPair p.1‖ : ℂ) * cis (a / n)).arg = a / n :=
      arg_mul_cis hr ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
    simp only [mem_preimage, mem_ofPred_eq, he, harg']
    refine ⟨mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero (by exact_mod_cast hr.ne')
      (cis_ne_zero _)⟩, hlt⟩
    rw [harg']
    exact ne_of_lt (by linarith [(abs_lt.1 hlt).2])
  map_target' x hx := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    obtain ⟨hs, hlt⟩ := hx
    have hx0 : x.1 0 ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hs)
    set ψ := (x.1 0 * cis (-(θ / n))).arg
    have hb : |(n : ℝ) * ψ| < Real.pi := by
      rw [abs_mul, abs_of_pos hn0, mul_comm]
      exact (lt_div_iff₀ hn0).1 hlt
    have hroll : fstPair (roll n m x).1 = (‖x.1 0‖ : ℂ) * cis (θ + n * ψ) := by
      conv_lhs => rw [← norm_mul_cis_angle θ (fstPair (roll n m x).1)]
      rw [(norm_roll n m x).1]
      rw [(angle_roll m hn hx0 hlt).2]
    show fstPair (roll n m x).1 * cis (-θ) ∈ slitPlane
    rw [hroll, mul_assoc, ← cis_add, add_neg_cancel_comm, mem_slitPlane_iff_arg,
      arg_mul_cis (norm_pos_iff.2 hx0) ⟨(abs_lt.1 hb).1, (abs_lt.1 hb).2.le⟩]
    exact ⟨ne_of_lt (abs_lt.1 hb).2, mul_ne_zero (by simpa using hx0) (cis_ne_zero _)⟩
  left_inv' p hp := roll_branch m hn θ (left_ne_zero_of_mul (slitPlane_ne_zero hp))
  right_inv' x hx := branch_roll m hn (left_ne_zero_of_mul (slitPlane_ne_zero hx.1)) hx.2
  open_source := (isOpen_slitPlane.preimage
    (contDiff_fstPair.continuous.mul continuous_const)).preimage continuous_subtype_val
  open_target := by
    refine IsOpen.preimage continuous_subtype_val ?_
    have hc : Continuous fun x : EuclideanSpace ℂ (Fin 2) => x 0 * cis (-(θ / n)) := by fun_prop
    have hco : ContinuousOn (fun x : EuclideanSpace ℂ (Fin 2) => |(x 0 * cis (-(θ / n))).arg|)
        ((fun x => x 0 * cis (-(θ / n))) ⁻¹' slitPlane) :=
      continuousOn_of_forall_continuousAt fun x hx =>
        ((continuousAt_arg hx).comp
          (f := fun x : EuclideanSpace ℂ (Fin 2) => x 0 * cis (-(θ / n))) hc.continuousAt).abs
    exact hco.isOpen_inter_preimage (t := Iio (Real.pi / n)) (isOpen_slitPlane.preimage hc) isOpen_Iio
  contMDiffOn_toFun := contMDiffOn_sphere_of_contDiffOn
    (isOpen_slitPlane.preimage (contDiff_fstPair.continuous.mul continuous_const))
    (fun _ => rfl) (contDiffOn_branchFun m θ)
  contMDiffOn_invFun := (contMDiffOn_sphere_of_contDiffOn
    (V := {x : EuclideanSpace ℂ (Fin 2) | x 0 ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const) (fun _ => rfl) (contDiffOn_rollFun m)).mono
      fun _ hx => left_ne_zero_of_mul (slitPlane_ne_zero hx.1)

omit hn in
private theorem eq_of_cis_eq {ζ : Circle} (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) {a b : ℝ}
    (h : cis a = cis b) : ∃ k : ℤ, cis (b / n) = (ζ ^ k : Circle) * cis (a / n) ∧
      cis (b / n) ^ m = (ζ ^ (m * k) : Circle) * cis (a / n) ^ m := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨k, hk⟩ := ComplexSphere.exists_zpow_eq_of_pow_eq_one hζ hn
    (ξ := Circle.exp ((b - a) / n)) (by
      rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn0]
      refine Circle.ext ?_
      rw [Circle.coe_exp, Circle.coe_one]
      show cis (b - a) = 1
      rw [sub_eq_add_neg, cis_add, ← h, ← cis_add, add_neg_cancel]
      simp [cis])
  have h1 : cis (b / n) = (ζ ^ k : Circle) * cis (a / n) := by
    rw [hk, Circle.coe_exp]
    show cis (b / n) = cis _ * _
    rw [← cis_add, ← add_div, sub_add_cancel]
  refine ⟨k, h1, ?_⟩
  rw [h1, mul_zpow, mul_comm m k, zpow_mul, Circle.coe_zpow (ζ ^ k) m]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [T2Space X]
  [IsManifold (𝓡 3) ∞ X]
  {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} {ζ : Circle}

/-- In the quotient of the sphere by `(z, w) ↦ (ζ z, ζ ^ m w)` the image of the piece `|w| ≤ |z|` is
a smooth handlebody of genus one, and its frontier is the image of the torus `|w| = |z|`. -/
theorem isSmoothHandlebody_image (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π)
    (hζ : IsPrimitiveRoot ζ n)
    (hfib : ∀ x y, π x = π y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    IsSmoothHandlebody 1 (π '' {x | ‖x.1 1‖ ≤ ‖x.1 0‖}) ∧
      frontier (π '' {x | ‖x.1 1‖ ≤ ‖x.1 0‖}) = π '' {x | ‖x.1 1‖ = ‖x.1 0‖} := by
  obtain ⟨⟨g, hg, hginj, hgimg⟩, hfr⟩ := CliffordSplitting.isSmoothHandlebody_solidTorus
  let h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X := fun p => π (branch n m 0 p)
  have hone : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖fstPair p.1‖ ^ 2 + ‖sndPair p.1‖ ^ 2 = 1 := fun p => by
    have := norm_sq_sphere (branch n m 0 p)
    rwa [(norm_branch n m 0 p).1, (norm_branch n m 0 p).2] at this
  have hmem : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      p ∈ CliffordSplitting.solidTorus ↔ ‖sndPair p.1‖ ≤ ‖fstPair p.1‖ := fun p => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fstPair, norm_sq_sndPair]
    rfl
  have hne : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖sndPair p.1‖ ≤ ‖fstPair p.1‖ → fstPair p.1 ≠ 0 := fun p hp h0 => by
    have := hone p
    rw [h0, norm_zero] at this hp
    nlinarith [norm_nonneg (sndPair p.1)]
  -- every branch gives the same map
  have hindep : ∀ (θ : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), fstPair p.1 ≠ 0 →
      h p = π (branch n m θ p) := fun θ p hp => by
    have hc : cis (angle 0 (fstPair p.1)) = cis (angle θ (fstPair p.1)) :=
      mul_left_cancel₀ (show (‖fstPair p.1‖ : ℂ) ≠ 0 by simpa using hp)
        ((norm_mul_cis_angle 0 _).trans (norm_mul_cis_angle θ _).symm)
    obtain ⟨k, hk₀, hk₁⟩ := eq_of_cis_eq m hζ hn hc
    refine (hfib _ _).2 ⟨k, ?_, ?_⟩
    · show (‖fstPair p.1‖ : ℂ) * cis _ = _ * ((‖fstPair p.1‖ : ℂ) * cis _)
      rw [hk₀, mul_left_comm]
    · show sndPair p.1 * cis _ ^ m = _ * (sndPair p.1 * cis _ ^ m)
      rw [hk₁, mul_left_comm]
  have hloc : ∀ p, fstPair p.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h p := fun p hp => by
    set θ := (fstPair p.1).arg
    have hps : p ∈ (branchDiffeomorph m hn θ).source := by
      show fstPair p.1 * cis (-θ) ∈ slitPlane
      rw [← norm_mul_cis_arg (fstPair p.1), mul_assoc, ← cis_add, add_neg_cancel]
      simp [cis, hp]
    have hb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (branch n m θ) p :=
      (branchDiffeomorph m hn θ).isLocalDiffeomorphAt _ _ _ hps
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hb.comp (𝓡 3) X (hπ _)) ?_
    filter_upwards [(contDiff_fstPair.continuous.comp
      continuous_subtype_val).continuousAt.eventually_ne hp] with y hy
      using (hindep θ y hy).symm
  have hinj : ∀ p p' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fstPair p.1 ≠ 0 →
      fstPair p'.1 ≠ 0 → h p = h p' → p = p' := fun p p' hp hp' heq => by
    obtain ⟨k, h₀, h₁⟩ := (hfib _ _).1 heq
    rw [← roll_branch m hn 0 hp, ← roll_branch m hn 0 hp']
    set x := branch n m 0 p
    set y := branch n m 0 p'
    have hx : x.1 0 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [(norm_branch n m 0 p).1]
      exact norm_ne_zero_iff.2 hp)
    have hy : y.1 0 ≠ 0 := h₀ ▸ mul_ne_zero (Circle.coe_ne_zero _) hx
    have hu : cis (y.1 0).arg = (ζ ^ k : Circle) * cis (x.1 0).arg := by
      rw [cis_arg hy, cis_arg hx, h₀, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
    have hζn : ((ζ ^ k : Circle) : ℂ) ^ n = 1 := by
      rw [← Circle.coe_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hζ.pow_eq_one, one_zpow, Circle.coe_one]
    refine Subtype.ext ?_
    show rollFun n m x.1 = rollFun n m y.1
    rw [rollFun, rollFun, hu, h₁, h₀, norm_mul, Circle.norm_coe, one_mul, mul_pow, hζn, one_mul,
      mul_zpow, ← Circle.coe_zpow, mul_comm m k, zpow_mul, mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  have himage : ∀ P : ℝ → ℝ → Prop, (∀ a b, P a b → b ≤ a) →
      h '' {p | P ‖fstPair p.1‖ ‖sndPair p.1‖} = π '' {x | P ‖x.1 0‖ ‖x.1 1‖} := fun P hP => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨branch n m 0 p, ?_, rfl⟩
      rwa [mem_ofPred_eq, (norm_branch n m 0 p).1, (norm_branch n m 0 p).2]
    · rintro _ ⟨x, hx, rfl⟩
      have hx0 : x.1 0 ≠ 0 := fun h0 => by
        have h1 := hP _ _ hx
        have h2 := norm_sq_sphere x
        rw [h0, norm_zero] at h1 h2
        nlinarith [norm_nonneg (x.1 1)]
      refine ⟨roll n m x, ?_, ?_⟩
      · rwa [mem_ofPred_eq, (norm_roll n m x).1, (norm_roll n m x).2]
      · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        have hr : fstPair (roll n m x).1 ≠ 0 := norm_ne_zero_iff.1 (by
          rw [(norm_roll n m x).1]
          exact norm_ne_zero_iff.2 hx0)
        rw [hindep (n * (x.1 0).arg) _ hr, branch_roll m hn hx0]
        rw [mul_div_cancel_left₀ _ hn0]
        have e : x.1 0 * cis (-(x.1 0).arg) = (‖x.1 0‖ : ℂ) * cis 0 := by
          rw [← add_neg_cancel (x.1 0).arg, cis_add, ← mul_assoc, norm_mul_cis_arg]
        rw [e, arg_mul_cis (norm_pos_iff.2 hx0)
          ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, abs_zero]
        positivity
  have hg1 : ∀ q ∈ smoothHandlebody 1, fstPair (g q).1 ≠ 0 := fun q hq =>
    hne _ ((hmem _).1 (hgimg ▸ mem_image_of_mem g hq))
  have hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (h ∘ g) (smoothHandlebody 1) := fun q =>
    (hg q).comp (𝓡 3) X (hloc _ (hg1 q q.2))
  have hfinj : InjOn (h ∘ g) (smoothHandlebody 1) := fun a ha b hb hab =>
    hginj ha hb (hinj _ _ (hg1 a ha) (hg1 b hb) hab)
  have himg : (h ∘ g) '' smoothHandlebody 1 = π '' {x | ‖x.1 1‖ ≤ ‖x.1 0‖} := by
    rw [image_comp, hgimg, show CliffordSplitting.solidTorus =
      {p | ‖sndPair p.1‖ ≤ ‖fstPair p.1‖} from Set.ext hmem]
    exact himage (fun a b => b ≤ a) fun _ _ h => h
  refine ⟨⟨h ∘ g, hf, hfinj, himg⟩, ?_⟩
  have hgfr := IsSmoothHandlebody.frontier_eq hg hginj
  rw [hgimg] at hgfr
  rw [← himg, IsSmoothHandlebody.frontier_eq hf hfinj, image_comp, ← hgfr, hfr,
    ← himage (fun a b => b = a) fun _ _ h => h.le]
  congr 1
  ext p
  simp only [mem_ofPred_eq]
  rw [← sq_eq_sq₀ (norm_nonneg (sndPair p.1)) (norm_nonneg _), norm_sq_fstPair, norm_sq_sndPair]

end Manifold3.LensSmooth

namespace Manifold3.IsLensSpaceProjection

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {p : ℕ} {q : ℤ}
  {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- **Lens spaces have smooth splittings of genus one.** The images of the solid tori `|w| ≤ |z|`
and `|z| ≤ |w|` under a projection onto `L(p, q)`, `p ≥ 1`, form a smooth Heegaard splitting. -/
theorem isSmoothHeegaardSplitting (h : IsLensSpaceProjection (𝓡 3) p q π) (hp : 0 < p) :
    IsSmoothHeegaardSplitting 1
      (π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖})
      (π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) := by
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  obtain ⟨h₁, hf₁⟩ :=
    LensSmooth.isSmoothHandlebody_image q hp.ne' h.1 hζ h.eq_iff_exists_zpow
  obtain ⟨q', -, h', himg, himg', -⟩ := h.exists_comp_swap (h.isCoprime hp)
  obtain ⟨h₂, hf₂⟩ :=
    LensSmooth.isSmoothHandlebody_image q' hp.ne' h'.1 hζ h'.eq_iff_exists_zpow
  rw [himg] at h₂ hf₂
  have hi := h.image_inter_image
  have hi' := h'.image_inter_image
  rw [himg, himg'] at hi'
  have hsymm : ({x | ‖x.1 0‖ = ‖x.1 1‖} : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) =
      {x | ‖x.1 1‖ = ‖x.1 0‖} :=
    Set.ext fun _ => eq_comm
  rw [hsymm] at hi hi'
  exact ⟨h₁, h₂, h.image_union_image, hi.trans hf₁.symm,
    (inter_comm _ _).trans (hi'.trans hf₂.symm)⟩

/-- The target of a projection onto `L(p, q)`, `p ≥ 2`, has no splitting of genus zero: its
fundamental group is not trivial. -/
theorem genus_pos (h : IsLensSpaceProjection (𝓡 3) p q π) (hp : 1 < p) {g : ℕ} {H₁ H₂ : Set M}
    (hH : IsHeegaardSplitting g H₁ H₂) : 0 < g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exfalso
    set x := π ComplexSphere.samplePoint
    obtain ⟨s, hs⟩ := hH.exists_closure_range_eq_top x
    rw [range_eq_empty s, Subgroup.closure_empty] at hs
    have : Subsingleton (FundamentalGroup M x) := Subgroup.subsingleton_iff.1
      (subsingleton_of_bot_eq_top hs)
    have hc := h.card_fundamentalGroup (by omega) x
    rw [Nat.card_unique] at hc
    omega
  · exact hg

end Manifold3.IsLensSpaceProjection
