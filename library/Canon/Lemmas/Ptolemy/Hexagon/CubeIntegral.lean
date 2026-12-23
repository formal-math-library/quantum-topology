/-
The integral of the cubic density of a product over the cube.
-/
import Canon.Lemmas.Ptolemy.Hexagon.CubicDensity
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The cubic integral of a product over the cube

For a product `A γ` on the cube `(u, s, t)` with `A` constant in `t` and with commuting
`∂_u γ γ⁻¹`, `∂_s γ γ⁻¹` under the functional, the integral of the cubic density reduces to
integrals over the faces of the cube.

## Main results

* `Ptolemy.Cubic.integral_divergence`: the divergence theorem for the iterated integral.
* `Ptolemy.Cubic.integral_density_mul`: the reduction.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Ptolemy.Cubic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The unit vector of a coordinate of three. -/
def coordVec (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

lemma hasDerivAt_vec (i : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun r : ℝ => Function.update x i r) (coordVec i) (x i) :=
  hasDerivAt_update x i (x i)

variable [CompleteSpace V] {p : (Fin 3 → ℝ) → V}

lemma integral_fderiv_coord (hp : ContDiff ℝ 1 p) (i : Fin 3) (x : Fin 3 → ℝ) :
    ∫ r in (0 : ℝ)..1, fderiv ℝ p (Function.update x i r) (coordVec i) =
      p (Function.update x i 1) - p (Function.update x i 0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => p (Function.update x i r))
    (fun r _ => ?_) ?_
  · have h := hasDerivAt_update x i r
    exact ((hp.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r h
  · refine (((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp ?_).intervalIntegrable
      _ _
    exact continuous_const.update i continuous_id

/-- The iterated integral over the cube. -/
def cubeIntegral (ρ : (Fin 3 → ℝ) → V) : V :=
  ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ρ ![u, s, t]

omit [CompleteSpace V] in
lemma integral_swap {F : ℝ → ℝ → V} (hF : Continuous (Function.uncurry F)) :
    ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, F a b = ∫ b in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1, F a b :=
  intervalIntegral_intervalIntegral_swap <| hF.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set (Set.prod_mono Set.uIoc_subset_uIcc
      Set.uIoc_subset_uIcc) |>.congr_set_ae (by rfl)

omit [CompleteSpace V] in
lemma continuous_vec : Continuous fun x : (ℝ × ℝ) × ℝ => (![x.1.1, x.1.2, x.2] : Fin 3 → ℝ) := by
  refine continuous_pi fun l => ?_
  fin_cases l <;> simp <;> fun_prop

omit [CompleteSpace V] in
lemma continuous_inner {ρ : (Fin 3 → ℝ) → V} (hρ : Continuous ρ) :
    Continuous fun x : ℝ × ℝ => ∫ t in (0 : ℝ)..1, ρ ![x.1, x.2, t] :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : ℝ × ℝ) (t : ℝ) => ρ ![x.1, x.2, t]) (hρ.comp continuous_vec) 0 1

omit [CompleteSpace V] in
lemma cubeIntegral_add {ρ σ : (Fin 3 → ℝ) → V} (hρ : Continuous ρ) (hσ : Continuous σ) :
    cubeIntegral (fun x => ρ x + σ x) = cubeIntegral ρ + cubeIntegral σ := by
  have hi : ∀ {τ : (Fin 3 → ℝ) → V}, Continuous τ → ∀ u s, IntervalIntegrable
      (fun t => τ ![u, s, t]) volume 0 1 := fun {τ} hτ u s => by
    refine (hτ.comp ?_).intervalIntegrable _ _
    exact continuous_vec.comp (Continuous.prodMk_right (u, s))
  have hj : ∀ {τ : (Fin 3 → ℝ) → V}, Continuous τ → ∀ u, IntervalIntegrable
      (fun s => ∫ t in (0 : ℝ)..1, τ ![u, s, t]) volume 0 1 := fun {τ} hτ u =>
    ((continuous_inner hτ).comp (Continuous.prodMk_right u)).intervalIntegrable _ _
  have hk : ∀ {τ : (Fin 3 → ℝ) → V}, Continuous τ → IntervalIntegrable
      (fun u => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, τ ![u, s, t]) volume 0 1 := fun {τ} hτ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u : ℝ) (s : ℝ) => ∫ t in (0 : ℝ)..1, τ ![u, s, t])
      (continuous_inner hτ) 0 1).intervalIntegrable _ _
  simp only [cubeIntegral, intervalIntegral.integral_add (hi hρ _ _) (hi hσ _ _),
    intervalIntegral.integral_add (hj hρ _) (hj hσ _),
    intervalIntegral.integral_add (hk hρ) (hk hσ)]

omit [CompleteSpace V] in
lemma cubeIntegral_neg (ρ : (Fin 3 → ℝ) → V) :
    cubeIntegral (fun x => -ρ x) = -cubeIntegral ρ := by
  simp only [cubeIntegral, intervalIntegral.integral_neg]

omit [CompleteSpace V] in
lemma cubeIntegral_sub {ρ σ : (Fin 3 → ℝ) → V} (hρ : Continuous ρ) (hσ : Continuous σ) :
    cubeIntegral (fun x => ρ x - σ x) = cubeIntegral ρ - cubeIntegral σ := by
  simp only [sub_eq_add_neg]
  rw [cubeIntegral_add (σ := fun x => -σ x) hρ hσ.neg, cubeIntegral_neg]

lemma cubeIntegral_fderiv_zero (hp : ContDiff ℝ 1 p) :
    cubeIntegral (fun x => fderiv ℝ p x (coordVec 0)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (p ![1, s, t] - p ![0, s, t]) := by
  have hc : Continuous fun x => fderiv ℝ p x (coordVec 0) :=
    (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [cubeIntegral, integral_swap (F := fun u s => ∫ t in (0 : ℝ)..1,
    fderiv ℝ p ![u, s, t] (coordVec 0)) (continuous_inner hc)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, fderiv ℝ p ![u, s, t] (coordVec 0) = _
  rw [integral_swap (F := fun u t => fderiv ℝ p ![u, s, t] (coordVec 0))
    (hc.comp (continuous_vec.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h : ∀ r : ℝ, Function.update (![0, s, t] : Fin 3 → ℝ) 0 r = ![r, s, t] := fun r => by
    funext l; fin_cases l <;> simp
  simpa [h] using integral_fderiv_coord hp 0 ![0, s, t]

lemma cubeIntegral_fderiv_one (hp : ContDiff ℝ 1 p) :
    cubeIntegral (fun x => fderiv ℝ p x (coordVec 1)) =
      ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (p ![u, 1, t] - p ![u, 0, t]) := by
  have hc : Continuous fun x => fderiv ℝ p x (coordVec 1) :=
    (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine intervalIntegral.integral_congr fun u _ => ?_
  show ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, fderiv ℝ p ![u, s, t] (coordVec 1) = _
  rw [integral_swap (F := fun s t => fderiv ℝ p ![u, s, t] (coordVec 1))
    (hc.comp (continuous_vec.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h : ∀ r : ℝ, Function.update (![u, 0, t] : Fin 3 → ℝ) 1 r = ![u, r, t] := fun r => by
    funext l; fin_cases l <;> simp
  simpa [h] using integral_fderiv_coord hp 1 ![u, 0, t]

lemma cubeIntegral_fderiv_two (hp : ContDiff ℝ 1 p) :
    cubeIntegral (fun x => fderiv ℝ p x (coordVec 2)) =
      ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (p ![u, s, 1] - p ![u, s, 0]) := by
  refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun s _ => ?_
  have h : ∀ r : ℝ, Function.update (![u, s, 0] : Fin 3 → ℝ) 2 r = ![u, s, r] := fun r => by
    funext l; fin_cases l <;> simp
  simpa [h] using integral_fderiv_coord hp 2 ![u, s, 0]

/-- **The divergence theorem on the cube.** -/
theorem integral_divergence {q r : (Fin 3 → ℝ) → V} (hp : ContDiff ℝ 1 p) (hr : ContDiff ℝ 1 r)
    (hq : ContDiff ℝ 1 q) :
    cubeIntegral (fun x => fderiv ℝ p x (coordVec 1) - fderiv ℝ r x (coordVec 0) -
        fderiv ℝ q x (coordVec 2)) =
      (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (p ![u, 1, t] - p ![u, 0, t])) -
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (r ![1, s, t] - r ![0, s, t])) -
        ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (q ![u, s, 1] - q ![u, s, 0]) := by
  have hc : ∀ {f : (Fin 3 → ℝ) → V}, ContDiff ℝ 1 f → ∀ i,
      Continuous fun x => fderiv ℝ f x (coordVec i) := fun hf i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [cubeIntegral_sub ((hc hp 1).fun_sub (hc hr 0)) (hc hq 2),
    cubeIntegral_sub (hc hp 1) (hc hr 0), cubeIntegral_fderiv_one hp, cubeIntegral_fderiv_zero hr,
    cubeIntegral_fderiv_two hq]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A A' γ γ' : (Fin 3 → ℝ) → 𝔸}
  (T : 𝔸 →L[ℝ] V)

omit [CompleteSpace V] in
lemma IsInversePair.contDiff_rightD {f f' : (Fin 3 → ℝ) → 𝔸} (h : IsInversePair f f')
    (v : Fin 3 → ℝ) : ContDiff ℝ 1 (rightD f f' v) :=
  ((h.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul
    (h.contDiff_inv.of_le (by norm_num))

omit [CompleteSpace V] in
lemma IsInversePair.contDiff_leftD {f f' : (Fin 3 → ℝ) → 𝔸} (h : IsInversePair f f')
    (v : Fin 3 → ℝ) : ContDiff ℝ 1 (leftD f f' v) :=
  (h.contDiff_inv.of_le (by norm_num)).mul
    ((h.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

/-- The boundary term of a segment. -/
def endTerm (A A' γ γ' : (Fin 3 → ℝ) → 𝔸) (x : Fin 3 → ℝ) : V :=
  T (leftD A A' (coordVec 0) x * rightD γ γ' (coordVec 1) x) -
    T (leftD A A' (coordVec 1) x * rightD γ γ' (coordVec 0) x)

/-- The side term in a direction. -/
def sideTerm (A A' γ γ' : (Fin 3 → ℝ) → 𝔸) (i : Fin 3) (x : Fin 3 → ℝ) : V :=
  T (rightD γ γ' (coordVec 2) x * leftD A A' (coordVec i) x)

/-- **The reduction of the cubic integral of a product.** -/
theorem integral_density_mul (hA : IsInversePair A A') (hγ : IsInversePair γ γ')
    (hT : ∀ a b, T (a * b) = T (b * a)) (ht : ∀ x, fderiv ℝ A x (coordVec 2) = 0)
    (hstart : ∀ u s : ℝ, γ ![u, s, 0] = 1)
    (hcomm : ∀ x, T (rightD γ γ' (coordVec 2) x *
      (rightD γ γ' (coordVec 0) x * rightD γ γ' (coordVec 1) x -
        rightD γ γ' (coordVec 1) x * rightD γ γ' (coordVec 0) x)) = 0) :
    cubeIntegral (density T (fun y => A y * γ y) (fun y => γ' y * A' y)
        (coordVec 0) (coordVec 1) (coordVec 2)) =
      (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (sideTerm T A A' γ γ' 0 ![u, 1, t] - sideTerm T A A' γ γ' 0 ![u, 0, t])) -
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (sideTerm T A A' γ γ' 1 ![1, s, t] - sideTerm T A A' γ γ' 1 ![0, s, t])) -
        ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, endTerm T A A' γ γ' ![u, s, 1] := by
  have hside : ∀ i, ContDiff ℝ 1 (sideTerm T A A' γ γ' i) := fun i =>
    T.contDiff.comp ((hγ.contDiff_rightD _).mul (hA.contDiff_leftD _))
  have hl : ∀ i j, ContDiff ℝ 1 fun x =>
      T (leftD A A' (coordVec i) x * rightD γ γ' (coordVec j) x) := fun i j =>
    T.contDiff.comp ((hA.contDiff_leftD _).mul (hγ.contDiff_rightD _))
  have hend : ContDiff ℝ 1 (endTerm T A A' γ γ') := (hl 0 1).sub (hl 1 0)
  have hzero : ∀ (i : Fin 3) (u s : ℝ), i ≠ 2 → rightD γ γ' (coordVec i) ![u, s, 0] = 0 := by
    intro i u s hi
    have hconst : ∀ r, γ (Function.update (![u, s, 0] : Fin 3 → ℝ) i r) = 1 := fun r => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
      · rw [show Function.update (![u, s, 0] : Fin 3 → ℝ) (0 : Fin 3) r = ![r, s, 0] by
          funext l; fin_cases l <;> simp]
        exact hstart _ _
      · rw [show Function.update (![u, s, 0] : Fin 3 → ℝ) (1 : Fin 3) r = ![u, r, 0] by
          funext l; fin_cases l <;> simp]
        exact hstart _ _
    have hd := (hγ.differentiableAt _).hasFDerivAt.comp_hasDerivAt_of_eq
      ((![u, s, 0] : Fin 3 → ℝ) i) (hasDerivAt_vec i _) (Function.update_eq_self i _).symm
    rw [show γ ∘ Function.update (![u, s, 0] : Fin 3 → ℝ) i = fun _ => 1 from funext hconst] at hd
    rw [rightD, hd.unique (hasDerivAt_const _ _), zero_mul]
  have hend0 : ∀ u s : ℝ, endTerm T A A' γ γ' ![u, s, 0] = 0 := fun u s => by
    simp [endTerm, hzero _ u s (by decide : (0 : Fin 3) ≠ 2), hzero _ u s (by decide : (1 : Fin 3) ≠ 2)]
  have key : density T (fun y => A y * γ y) (fun y => γ' y * A' y)
      (coordVec 0) (coordVec 1) (coordVec 2) = fun x =>
        fderiv ℝ (sideTerm T A A' γ γ' 0) x (coordVec 1) -
          fderiv ℝ (sideTerm T A A' γ γ' 1) x (coordVec 0) -
          fderiv ℝ (endTerm T A A' γ γ') x (coordVec 2) := funext fun x => by
    rw [density_mul T hA hγ hT _ _ _ ht x, hcomm, add_zero]
    unfold endTerm sideTerm
    rw [fderiv_fun_sub ((hl 0 1).differentiable one_ne_zero x)
      ((hl 1 0).differentiable one_ne_zero x), _root_.sub_apply]
  rw [key, integral_divergence (hside 0) (hside 1) hend]
  simp [hend0]

omit [CompleteSpace V] in
/-- A derivative in a coordinate direction is that of the restriction to the coordinate. -/
lemma fderiv_apply_coordVec {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : (Fin 3 → ℝ) → W} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    fderiv ℝ f x (coordVec i) = deriv (fun r => f (Function.update x i r)) (x i) :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq (x i) (hasDerivAt_vec i x)
    (Function.update_eq_self i x).symm).deriv.symm

omit [CompleteSpace V] in
/-- The side term through derivatives of restrictions to coordinates. -/
lemma sideTerm_eq_deriv (hA : IsInversePair A A') (hγ : IsInversePair γ γ') (i : Fin 3)
    (x : Fin 3 → ℝ) :
    sideTerm T A A' γ γ' i x =
      T (deriv (fun r => γ (Function.update x 2 r)) (x 2) * γ' x *
        (A' x * deriv (fun r => A (Function.update x i r)) (x i))) := by
  rw [sideTerm, rightD, leftD, fderiv_apply_coordVec (hγ.differentiableAt x),
    fderiv_apply_coordVec (hA.differentiableAt x)]

end Ptolemy.Cubic
