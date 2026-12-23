/-
The anti-self-dual part of the curvature of a solution with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBounds
import Canon.Lemmas.SeibergWitten.LargeField.FormLaplacian

/-!
# The anti-self-dual part of the curvature

Let `(a, φ)` be a solution with the perturbation `r v - b` and `X = ∂ a / ∂ t - ⋆ F` the
anti-self-dual part of the curvature of the path `a`.  Up to terms of lower order the Laplacian of
`|X|` is at least `r |φ|² |X| - 2 r |∇ φ|²`.

## Main definition

* `SeibergWitten.LargeField.antiSelfDual he u a`: the form `X`.

## Main results

* `SeibergWitten.LargeField.le_metricLaplacian_antiSelfDual`: the inequality.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Topology
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The pairing of a one-form with the products of the derivatives of a spinor is bounded by half
the square of their length. -/
theorem abs_sum_mul_inner_sub_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (w : Fin 3 → ℝ) (d : ℍ[ℝ])
    (X : Fin 3 → ℍ[ℝ]) :
    |∑ k : Fin 3, w k * (⟪X k * imQ n, d⟫ - ⟪X (k + 2) * imQ n, X (k + 1)⟫)| ≤
      ‖imQ w‖ / 2 * (‖d‖ ^ 2 + ∑ k, ‖X k‖ ^ 2) := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  set S := ∑ k : Fin 3, w k * (⟪X k * imQ n, d⟫ - ⟪X (k + 2) * imQ n, X (k + 1)⟫)
  set T := ‖d‖ ^ 2 + ∑ k, ‖X k‖ ^ 2
  set Z : Fin 3 → ℍ[ℝ] := fun k => w k • d - w (k + 1) • X (k + 2) + w (k + 2) • X (k + 1)
  have h1 : 2 * S = ∑ k, ⟪X k * imQ n, Z k⟫ - ⟪d * imQ n, ∑ k, w k • X k⟫ := by
    have h2 (a b : ℍ[ℝ]) : ⟪b * imQ n, a⟫ = -⟪a * imQ n, b⟫ := by
      rw [inner_mul_imQ, real_inner_comm]
    simp only [S, Z, Fin.sum_univ_three, inner_sub_right, inner_add_right, real_inner_smul_right,
      zero_add, e11, e12, e21, e22]
    rw [h2 (X 0) d, h2 (X 1) d, h2 (X 2) d, h2 (X 1) (X 0), h2 (X 2) (X 0), h2 (X 2) (X 1)]
    ring
  have hq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 : ‖∑ k, w k • X k‖ ^ 2 + ∑ k, ‖Z k‖ ^ 2 = ‖imQ w‖ ^ 2 * T := by
    simp only [T, Z, hq, Fin.sum_univ_three, zero_add, e11, e12, e21, e22]
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have hN (q : ℍ[ℝ]) : ‖q * imQ n‖ = ‖q‖ := by rw [norm_mul, norm_imQ hn, mul_one]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Option (Fin 3) => i.elim ‖d‖ fun k => ‖X k‖)
    (fun i : Option (Fin 3) => i.elim ‖∑ k, w k • X k‖ fun k => ‖Z k‖)
  simp only [Fintype.sum_option, Option.elim] at h3
  have h4 : |2 * S| ≤ ‖d‖ * ‖∑ k, w k • X k‖ + ∑ k, ‖X k‖ * ‖Z k‖ := by
    rw [h1, add_comm]
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_)) ?_)
    · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hN])
    · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hN])
  have hT : 0 ≤ T := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have h5 : |2 * S| ≤ ‖imQ w‖ * T := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (norm_nonneg _) hT) |>.2
    refine (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans (h3.trans_eq ?_)
    rw [h2]
    ring
  rw [abs_mul, abs_two] at h5
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {a : ℝ → Y → Fin 3 → ℝ}
  {f g : ℝ → Y → ℍ[ℝ]} {r : ℝ} {z : ℝ → MonopoleFloer.Field Y}

/-- The derivatives of the product of a spinor and the conjugate of another one. -/
theorem unitDeriv_mul_star (hf : IsSmoothFunctionFamily f) (hg : IsSmoothFunctionFamily g)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (k : Fin 3) (t : ℝ) (y : Y) :
    unitDeriv he (some k) (fun y => f t y * star (g t y)) y =
      covariantPath he u a (some k) f t y * star (g t y) +
        f t y * star (covariantPath he u a (some k) g t y) := by
  have hf' := (hf.contMDiff t).mdifferentiableAt (x := y) (by simp)
  have hg' := (hg.contMDiff t).mdifferentiableAt (x := y) (by simp)
  have h1 := frameDeriv_fun_bilin e k (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf'
    (G := fun y => star (g t y)) (starQuaternionCLM.mdifferentiableAt.comp y hg')
  simp only [ContinuousLinearMap.mul_apply', frameDeriv_star_quaternion k hg'] at h1
  have h2 (q : ℍ[ℝ]) (hq : q.re = 0) : star q = -q := by
    ext <;> simp [hq]
  have h3 := h2 _ (leftForm_re (he := he) (some k) y)
  have h4 := h2 _ (rightForm_re hdir hn (a t) (some k) y)
  rw [unitDeriv, h1]
  simp only [covariantPath, pathDeriv, star_add, star_mul, h3, h4]
  noncomm_ring

/-- A quaternion determines its real part and its components. -/
theorem coe_add_imQ_inj {c d : ℝ} {w x : Fin 3 → ℝ}
    (h : (c : ℍ[ℝ]) + imQ w = (d : ℍ[ℝ]) + imQ x) : c = d ∧ w = x :=
  ⟨(FrameHodge.reCoord_mk c w).symm.trans
      ((congrArg FrameHodge.reCoord h).trans (FrameHodge.reCoord_mk d x)),
    funext fun i => (FrameHodge.imCoord_mk c w i).symm.trans
      ((congrArg (FrameHodge.imCoord i) h).trans (FrameHodge.imCoord_mk d x i))⟩

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- The component of the derivative of a path of spinors along the complex structure. -/
def phaseDeriv (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ])
    (i : Option (Fin 3)) (t : ℝ) (y : Y) : ℝ :=
  ⟪covariantPath he u a i f t y * imQ (direction he u y), f t y⟫

include hdir hn in
/-- **The equations of first order for the vector of the spinor** of a solution. -/
theorem spinorVector_system {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y) :
    FrameHodge.codifferential he (fun i y => spinorVector (direction he u y) ((z t).2 y) i) y =
        2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) none t y ∧
      ∀ k, frameCurl he (fun i y => spinorVector (direction he u y) ((z t).2 y) i) k y =
        deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t -
          2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y := by
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  have hφN : IsSmoothFunctionFamily fun t y => (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (isSmoothFunctionFamily_const hN)
  set P : Option (Fin 3) → ℍ[ℝ] := fun i =>
    covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y * imQ (direction he u y) *
      star ((z t).2 y)
  have hP (i : Option (Fin 3)) : (P i).re =
      phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) i t y :=
    (Quaternion.inner_def _ _).symm
  have h0 (i : Option (Fin 3)) : (z t).2 y * imQ (direction he u y) *
      star (covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y) = -star (P i) := by
    simp only [P, star_mul, star_star, star_imQ]
    noncomm_ring
  have h1 (k : Fin 3) : unitDeriv he (some k)
      (fun y => imQ (spinorVector (direction he u y) ((z t).2 y))) y =
        P (some k) - star (P (some k)) := by
    simp only [imQ_spinorVector]
    rw [unitDeriv_mul_star (a := fun t => (z t).1) hφN hφ hdir hn,
      covariantPath_mul_direction hdir hn _ hφ, h0, sub_eq_add_neg]
  have h2 : P none = ∑ k : Fin 3, imQ (Pi.single k 1) * P (some k) := by
    simp only [P, covariantPath_none_spinor hz, Finset.sum_mul, mul_assoc]
  have hst (q : ℍ[ℝ]) : star q = ((2 * q.re : ℝ) : ℍ[ℝ]) - q := by
    ext <;> simp
    ring
  have hs : IsSmoothFunctionFamily fun t y => spinorVector (direction he u y) ((z t).2 y) :=
    contMDiff_pi_space.2 fun k => isSmoothFunctionFamily_spinorVector hdir hφ k
  have h3 := sum_units_mul_unitDeriv_imQ (he := he) (hs.contMDiff t) y
  have h4 : imQ (fun k => deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t) =
      P none - star (P none) := by
    have h7 := (hφ.differentiableAt y t).hasDerivAt
    have h8 := ((h7.mul_const (imQ (direction he u y))).mul
      (starQuaternionCLM.hasFDerivAt.comp_hasDerivAt t h7)).deriv
    rw [← pathDeriv_none_imQ e hs]
    simp only [imQ_spinorVector]
    refine h8.trans ?_
    rw [sub_eq_add_neg, ← h0]
    simp only [P, covariantPath_none]
    rfl
  have h5 := coe_add_imQ_inj (c := FrameHodge.codifferential he
    (fun i y => spinorVector (direction he u y) ((z t).2 y) i) y) (d := 2 * (P none).re)
    (w := fun k => frameCurl he (fun i y => spinorVector (direction he u y) ((z t).2 y) i) k y)
    (x := fun k => deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t -
      2 * (P (some k)).re) (h3.symm.trans ?_)
  · exact ⟨by rw [h5.1, hP], fun k => by rw [congrFun h5.2 k, hP]⟩
  · have h6 := sum_smul_units fun k => (P (some k)).re
    have h7 : imQ (fun k => deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t -
        2 * (P (some k)).re) = P none - star (P none) - (2 : ℝ) • imQ fun k => (P (some k)).re := by
      rw [← h4]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h7]
    simp only [h1, hst, mul_sub, Finset.sum_sub_distrib, ← h2, Quaternion.mul_coe_eq_smul, mul_smul,
      ← Finset.smul_sum, h6]
    module

include hdir in
theorem isSmoothFunctionFamily_phaseDeriv (ha : IsSmoothFunctionFamily a)
    (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) :
    IsSmoothFunctionFamily (phaseDeriv he u a f i) :=
  isSmoothFunctionFamily_bilin (innerSL ℝ) (isSmoothFunctionFamily_bilin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_covariantPath hdir ha i hf)
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))) hf

include hdir hn in
/-- The derivatives of the component along the complex structure. -/
theorem pathDeriv_phaseDeriv (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f)
    (i j : Option (Fin 3)) (t : ℝ) (y : Y) : pathDeriv e i (phaseDeriv he u a f j) t y =
      ⟪covariantPath he u a i (covariantPath he u a j f) t y * imQ (direction he u y), f t y⟫ +
        ⟪covariantPath he u a j f t y * imQ (direction he u y), covariantPath he u a i f t y⟫ := by
  have hd := isSmoothFunctionFamily_covariantPath hdir ha j hf
  have h1 : IsSmoothFunctionFamily fun t y => covariantPath he u a j f t y *
      imQ (direction he u y) := isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hd
    (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have h2 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn i h1 hf) t) y
  rwa [covariantPath_mul_direction hdir hn i hd] at h2

include hdir hn in
/-- **The equations of first order for the component along the complex structure.** -/
theorem phaseDeriv_system (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f)
    (k : Fin 3) (t : ℝ) (y : Y) :
    deriv (fun s => phaseDeriv he u a f (some k) s y) t -
        frameCurl he (fun i y => phaseDeriv he u a f (some i) t y) k y -
        frameDeriv e k (phaseDeriv he u a f none t) y =
      (deriv (fun s => a s y k) t - MonopoleFloer.starCurvature he u (a t) y k) / 2 *
          ‖f t y‖ ^ 2 +
        2 * (⟪covariantPath he u a (some k) f t y * imQ (direction he u y),
            covariantPath he u a none f t y⟫ -
          ⟪covariantPath he u a (some (k + 2)) f t y * imQ (direction he u y),
            covariantPath he u a (some (k + 1)) f t y⟫) -
        ⟪leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k * f t y * imQ (direction he u y),
            f t y⟫ := by
  have h1 : deriv (fun s => phaseDeriv he u a f (some k) s y) t = _ :=
    pathDeriv_phaseDeriv hdir hn ha hf none (some k) t y
  have h2 (i : Fin 3) (j : Option (Fin 3)) : frameDeriv e i (phaseDeriv he u a f j t) y = _ :=
    pathDeriv_phaseDeriv hdir hn ha hf (some i) j t y
  have h3 (X Z : ℍ[ℝ]) : ⟪X * imQ (direction he u y), Z⟫ = -⟪Z * imQ (direction he u y), X⟫ := by
    rw [inner_mul_imQ, real_inner_comm]
  have h4 : imQ (direction he u y) * imQ (direction he u y) = -1 :=
    imQ_mul_self_of_dotProduct_self (hn y)
  have h5 := covariantPath_sub_comm_time (he := he) (u := u) ha k hf t y
  have h6 := covariantPath_sub_comm hdir hn ha k hf t y
  rw [h1, h2, h5]
  simp only [frameCurl, h2]
  rw [h6]
  simp only [add_mul, sub_mul, inner_add_left, inner_sub_left, smul_mul_assoc,
    real_inner_smul_left, Finset.sum_mul, sum_inner, mul_assoc (f t y), h4, mul_neg_one,
    inner_neg_left, real_inner_self_eq_norm_sq, phaseDeriv]
  rw [h3 (covariantPath he u a none f t y), h3 (covariantPath he u a (some (k + 1)) f t y)]
  ring

/-- The anti-self-dual part of the curvature of a path of connections, as a path of one-forms. -/
def antiSelfDual (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (a : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) (k : Fin 3) : ℝ :=
  deriv (fun s => a s y k) t - MonopoleFloer.starCurvature he u (a t) y k

include hdir in
theorem isSmoothFunctionFamily_antiSelfDual (ha : IsSmoothFunctionFamily a) :
    IsSmoothFunctionFamily (antiSelfDual he u a) := contMDiff_pi_space.2 fun k =>
  ((ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv).sub
    (isSmoothFunctionFamily_starCurvature hdir ha k)

variable [CompactSpace Y] [T2Space Y] (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hb in
/-- **The equations of first order for the anti-self-dual part** of the curvature of a solution. -/
theorem antiSelfDual_system {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y) :
    FrameHodge.codifferential he (fun i y => antiSelfDual he u (fun t => (z t).1) t y i) y =
        FrameHodge.codifferential he (fun i y => b y i) y +
          r * (2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) none t y -
            FrameHodge.codifferential he (fun i y => v y i) y) ∧
      ∀ k, deriv (fun s => antiSelfDual he u (fun t => (z t).1) s y k) t =
        r * (2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y +
          frameCurl he (fun i y => v y i) k y) - frameCurl he (fun i y => b y i) k y -
            frameCurl he (fun i y => antiSelfDual he u (fun t => (z t).1) t y i) k y := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  set s : ℝ → Y → Fin 3 → ℝ := fun t y => spinorVector (direction he u y) ((z t).2 y)
  have hs : IsSmoothFunctionFamily s :=
    contMDiff_pi_space.2 fun k => isSmoothFunctionFamily_spinorVector hdir hφ k
  have hF : IsSmoothFunctionFamily fun t y k => MonopoleFloer.starCurvature he u (z t).1 y k :=
    contMDiff_pi_space.2 fun k => isSmoothFunctionFamily_starCurvature hdir ha k
  have hX := isSmoothFunctionFamily_antiSelfDual (he := he) hdir ha
  obtain ⟨h1, h2⟩ := spinorVector_system hdir hn hz
  have hsv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => s t y i + -1 * v y i :=
    contMDiff_pi_space.2 fun i => (contMDiff_pi_space.1 (hs.contMDiff t) i).add
      (contMDiff_const.mul (contMDiff_pi_space.1 hv i))
  set g : ℝ → Y → Fin 3 → ℝ := fun t y i =>
    deriv (fun s => (z s).1 y i) t + MonopoleFloer.starCurvature he u (z t).1 y i
  have hg : IsSmoothFunctionFamily g := contMDiff_pi_space.2 fun i =>
    (ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).deriv.add
      (isSmoothFunctionFamily_starCurvature hdir ha i)
  have heq (t : ℝ) (y : Y) (i : Fin 3) : deriv (fun s => (z s).1 y i) t =
      g t y i + -1 * MonopoleFloer.starCurvature he u (z t).1 y i := by
    simp only [g]
    ring
  have hgs (i : Fin 3) : ∀ᶠ p in 𝓝 (t, y), g p.1 p.2 i =
      b p.2 i + r * (s p.1 p.2 i + -1 * v p.2 i) := hz.deriv_form.mono fun p hp => by
    simp only [g, hp i, s]
    ring
  have hgd (i : Fin 3) (j : Option (Fin 3)) : pathDeriv e j (fun t y => g t y i) t y =
      pathDeriv e j (fun t y => b y i + r * (s t y i + -1 * v y i)) t y := pathDeriv_congr (hgs i) j
  constructor
  · have h3 : (fun i y => antiSelfDual he u (fun t => (z t).1) t y i) = fun i y =>
        g t y i + -2 * MonopoleFloer.starCurvature he u (z t).1 y i := by
      funext i y
      rw [antiSelfDual, heq]
      ring
    have h5 : FrameHodge.codifferential he (fun i y => g t y i) y =
        FrameHodge.codifferential he (fun i y => b y i + r * (s t y i + -1 * v y i)) y :=
      congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (· + ·) (hgd i (some i)) (congrArg _ (hgs i).self_of_nhds))
    have h4 : FrameHodge.codifferential he
        (fun i y => MonopoleFloer.starCurvature he u (z t).1 y i) y = 0 :=
      neg_eq_zero.2 (sum_frameDeriv_starCurvature hdir hn (ha.contMDiff t) y)
    rw [h3, codifferential_add_mul (hg.contMDiff t) (hF.contMDiff t), h5,
      codifferential_add_mul hb hsv,
      codifferential_add_mul (hs.contMDiff t) hv, h1, h4]
    ring
  · intro k
    have hXk (t : ℝ) (y : Y) (i : Fin 3) : deriv (fun s => (z s).1 y i) t =
        antiSelfDual he u (fun t => (z t).1) t y i +
          1 * MonopoleFloer.starCurvature he u (z t).1 y i := by
      rw [antiSelfDual]
      ring
    have h3 := deriv_starCurvature (he := he) (u := u) ha k t y
    have h4 := h3
    simp only [hXk] at h3
    simp only [heq] at h4
    rw [frameCurl_add_mul (hX.contMDiff t) (hF.contMDiff t)] at h3
    rw [frameCurl_add_mul (hg.contMDiff t) (hF.contMDiff t),
      frameCurl_congr he (fun i => (hgs i).curry_nhds.self_of_nhds), frameCurl_add_mul hb hsv,
      frameCurl_add_mul (hs.contMDiff t) hv, h2] at h4
    have h5 := ((isSmoothFunctionFamily_spinorVector (he := he) hdir hφ k).differentiableAt
      y t).hasDerivAt
    have h6 := ((isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).differentiableAt
      y t).hasDerivAt
    have h7 : (fun s => antiSelfDual he u (fun t => (z t).1) s y k) = fun t =>
        g t y k + -2 * MonopoleFloer.starCurvature he u (z t).1 y k := by
      funext t
      rw [antiSelfDual, heq]
      ring
    have h8 := ((hg.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      k)).differentiableAt y t).hasDerivAt
    have h9 : deriv (fun t => g t y k) t = _ :=
      (hgd k none).trans (((h5.add_const _).const_mul r).const_add _).deriv
    rw [h7]
    refine (h8.add (h6.const_mul (-2))).deriv.trans ?_
    simp only [ContinuousLinearMap.proj_apply, h9]
    linarith

omit [CompactSpace Y] [T2Space Y] in
/-- The exterior derivatives along the frame of a smooth path of one-forms. -/
theorem isSmoothFunctionFamily_frameCurl {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) :
    IsSmoothFunctionFamily fun t y k => frameCurl he (fun i y => w t y i) k y :=
  have hi (k : Fin 3) : IsSmoothFunctionFamily fun t y => w t y k :=
    hw.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  contMDiff_pi_space.2 fun k => (((hi (k + 2)).frameDeriv he (k + 1)).sub
    ((hi (k + 1)).frameDeriv he (k + 2))).sub (.sum fun l =>
      (isSmoothFunctionFamily_const (contMDiff_structureFunction he _ _ l)).smul (hi l))

include hdir hn hv hb in
/-- **The Laplacian of the anti-self-dual part** of the curvature of a solution. -/
theorem le_metricLaplacian_antiSelfDual {K : ℝ} (hB : HasCoefficientBound he v b K) (hr : 1 ≤ r)
    {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y) :
    r * ‖(z t).2 y‖ ^ 2 * ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ^ 2 -
      2 * r * ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ *
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 -
      24 * K * (r * ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ * (1 + ‖(z t).2 y‖ ^ 2) +
        ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ^ 2) ≤
      smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y *
        metricLaplacian he
          (smoothNorm fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y := by
  have hcb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => -frameCurl he (fun i y => b y i) k y :=
    contMDiff_pi_space.2 fun k => (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hb)
      k).neg
  have hcv := FrameHodge.contMDiff_frameCurl_pi he hv
  have hδb := contMDiff_codifferential (he := he) hb
  have hδv := contMDiff_codifferential (he := he) hv
  have hK := hB.nonneg
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hX := isSmoothFunctionFamily_antiSelfDual (he := he) hdir ha
  set X := antiSelfDual he u fun t => (z t).1
  set p := phaseDeriv he u (fun t => (z t).1) fun t => (z t).2
  have hp (i : Option (Fin 3)) : IsSmoothFunctionFamily (p i) :=
    isSmoothFunctionFamily_phaseDeriv hdir ha hφ i
  set U : ℝ → Y → Fin 3 → ℝ := fun t y k =>
    deriv (fun s => X s y k) t + frameCurl he (fun i y => X t y i) k y
  have hU : IsSmoothFunctionFamily U := IsSmoothFunctionFamily.add (contMDiff_pi_space.2 fun k =>
    (hX.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv)
      (isSmoothFunctionFamily_frameCurl hX)
  have h6 := sum_mul_le_smoothNorm_mul hB.leftCurvature_le hX hU
    (fun t y k => (add_sub_cancel_right _ _).symm) t y
  have hUp (k : Fin 3) : ∀ᶠ q in 𝓝 (t, y), U q.1 q.2 k = -frameCurl he (fun i y => b y i) k q.2 +
      r * (frameCurl he (fun i y => v y i) k q.2 + 2 * p (some k) q.1 q.2) :=
    hz.eventually.mono fun q hq => by
      simp only [U, X, p, (antiSelfDual_system hdir hn hv hb hq).2 k]
      ring
  have h7 (k : Fin 3) : deriv (fun s => U s y k) t = 2 * r * deriv (fun s => p (some k) s y) t := by
    have h8 := ((hp (some k)).differentiableAt y t).hasDerivAt
    refine (pathDeriv_congr (e := e) (f := fun t y => U t y k) (g := fun t y =>
      -frameCurl he (fun i y => b y i) k y + r * (frameCurl he (fun i y => v y i) k y +
        2 * p (some k) t y)) (hUp k) none).trans
      (((((h8.const_mul 2).const_add _).const_mul r).const_add _).deriv.trans ?_)
    ring
  have h8 (k : Fin 3) : frameCurl he (fun i y => U t y i) k y =
      frameCurl he (fun i y => -frameCurl he (fun i y => b y i) i y) k y +
        r * (frameCurl he (fun i y => frameCurl he (fun i y => v y i) i y) k y +
          2 * frameCurl he (fun i y => p (some i) t y) k y) := by
    have hp' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => p (some i) t y :=
      contMDiff_pi_space.2 fun i => (hp (some i)).contMDiff t
    have hcp : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i =>
        frameCurl he (fun i y => v y i) i y + 2 * p (some i) t y :=
      contMDiff_pi_space.2 fun i => (contMDiff_pi_space.1 hcv i).add
        (contMDiff_const.mul (contMDiff_pi_space.1 hp' i))
    rw [frameCurl_congr he (fun i => (hUp i).curry_nhds.self_of_nhds), frameCurl_add_mul hcb hcp,
      frameCurl_add_mul hcv hp']
  have h9 (k : Fin 3) : frameDeriv e k (FrameHodge.codifferential he fun i y => X t y i) y =
      frameDeriv e k (FrameHodge.codifferential he fun i y => b y i) y +
        r * (2 * frameDeriv e k (p none t) y -
          frameDeriv e k (FrameHodge.codifferential he fun i y => v y i) y) := by
    have hp0 := (hp none).contMDiff t
    have h10 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => p none t y + 1 * p none t y :=
      hp0.add (contMDiff_const.mul hp0)
    have h11 : frameDeriv e k (FrameHodge.codifferential he fun i y => X t y i) y =
        frameDeriv e k (fun y => FrameHodge.codifferential he (fun i y => b y i) y +
          r * (p none t y + 1 * p none t y +
            -1 * FrameHodge.codifferential he (fun i y => v y i) y)) y :=
      pathDeriv_congr (f := fun t => FrameHodge.codifferential he fun i y => X t y i)
        (g := fun t y => FrameHodge.codifferential he (fun i y => b y i) y +
          r * (p none t y + 1 * p none t y +
            -1 * FrameHodge.codifferential he (fun i y => v y i) y))
        (hz.eventually.mono fun q hq => by
          simp only [X, p, (antiSelfDual_system hdir hn hv hb hq).1]
          ring) (some k)
    have h12 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => p none t y + 1 * p none t y +
        -1 * FrameHodge.codifferential he (fun i y => v y i) y :=
      h10.add (contMDiff_const.mul hδv)
    rw [h11, frameDeriv_add_mul hδb h12, frameDeriv_add_mul h10 hδv, frameDeriv_add_mul hp0 hp0]
    ring
  have h10 (k : Fin 3) := phaseDeriv_system (he := he) hdir hn ha hφ k t y
  set N := imQ (direction he u y)
  set φ := (z t).2 y
  set D := fun i => covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y
  set L := fun k => leftCurvature (fun i j m => structureFunction he i j m y)
    (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k
  set Q := fun k : Fin 3 => ⟪D (some k) * N, D none⟫ - ⟪D (some (k + 2)) * N, D (some (k + 1))⟫
  have h11 (k : Fin 3) : deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y -
      frameDeriv e k (FrameHodge.codifferential he fun i y => X t y i) y =
      r * (X t y k * ‖φ‖ ^ 2) + 4 * r * Q k - 2 * r * ⟪L k * φ * N, φ⟫ -
        frameCurl he (fun i y => -frameCurl he (fun i y => b y i) i y) k y -
        r * frameCurl he (fun i y => frameCurl he (fun i y => v y i) i y) k y -
        frameDeriv e k (FrameHodge.codifferential he fun i y => b y i) y +
        r * frameDeriv e k (FrameHodge.codifferential he fun i y => v y i) y := by
    have h12 : X t y k = deriv (fun s => (z s).1 y k) t -
      MonopoleFloer.starCurvature he u (z t).1 y k := rfl
    rw [h7, h8, h9, h12]
    linear_combination 2 * r * h10 k
  have hx (k : Fin 3) : |X t y k| ≤ ‖imQ (X t y)‖ := by
    have h12 := inner_imQ (X t y) (X t y)
    rw [real_inner_self_eq_norm_sq] at h12
    refine abs_le_of_sq_le_sq' (b := ‖imQ (X t y)‖) ?_ (norm_nonneg _) |>.2
    rw [h12, sq_abs, sq]
    exact Finset.single_le_sum (f := fun k => X t y k * X t y k)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
  have h12 : ∑ k, X t y k * (r * (X t y k * ‖φ‖ ^ 2)) = r * ‖φ‖ ^ 2 * ‖imQ (X t y)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (imQ (X t y)), inner_imQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h13 := (abs_le.1 (abs_sum_mul_inner_sub_le (hn y) (X t y) (D none) fun k => D (some k))).1
  have h14 : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 =
      ‖D none‖ ^ 2 + ∑ k, ‖D (some k)‖ ^ 2 := by
    rw [gradientNorm_sq, Fintype.sum_option]
  set x := ‖imQ (X t y)‖
  have hx0 : 0 ≤ x := norm_nonneg _
  set M := 2 * r * (K * ‖φ‖ ^ 2) + K + r * K + K + r * K
  have hM : 0 ≤ M := by positivity
  have hr0 : 0 ≤ r := by linarith
  have h15 (k : Fin 3) : X t y k * (r * (X t y k * ‖φ‖ ^ 2)) + 4 * r * (X t y k * Q k) - x * M ≤
      X t y k * (deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y -
        frameDeriv e k (FrameHodge.codifferential he fun i y => X t y i) y) := by
    have h16 : |⟪L k * φ * N, φ⟫| ≤ K * ‖φ‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_mul, norm_imQ (hn y), mul_one, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hB.leftCurvature_le k y) (sq_nonneg _)
    set A := 2 * r * ⟪L k * φ * N, φ⟫ +
      frameCurl he (fun i y => -frameCurl he (fun i y => b y i) i y) k y +
      r * frameCurl he (fun i y => frameCurl he (fun i y => v y i) i y) k y +
      frameDeriv e k (FrameHodge.codifferential he fun i y => b y i) y -
      r * frameDeriv e k (FrameHodge.codifferential he fun i y => v y i) y
    have h17 : |A| ≤ M := by
      have a1 := abs_le.1 h16
      have a2 := abs_le.1 (hB.curl_neg_curl_le k y)
      have a3 := abs_le.1 (hB.curl_curl_le k y)
      have a4 := abs_le.1 (hB.codifferential_le' k y)
      have a5 := abs_le.1 (hB.codifferential_le k y)
      rw [abs_le]
      constructor <;> nlinarith
    have h18 : |X t y k * A| ≤ x * M := by
      rw [abs_mul]
      exact mul_le_mul (hx k) h17 (abs_nonneg _) hx0
    have h19 := (abs_le.1 h18).2
    rw [h11]
    linarith
  have h16 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h15 k).trans h6
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h12,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h16
  rw [h14]
  have h17 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ 4 * r)
  have h18 : x * M ≤ 6 * K * (r * x * (1 + ‖φ‖ ^ 2)) := by
    have a1 : x * K ≤ x * K * r := le_mul_of_one_le_right (by positivity) hr
    have a2 : 0 ≤ 4 * K * (r * x * ‖φ‖ ^ 2) := by positivity
    have a3 : 0 ≤ 2 * K * (r * x) := by positivity
    simp only [M]
    linarith
  have h19 : 0 ≤ 6 * K * (r * x * (1 + ‖φ‖ ^ 2)) := by positivity
  have h20 : 0 ≤ 18 * K * x ^ 2 := by positivity
  push_cast at h16
  simp only [Q, D] at h16 h17 ⊢
  linarith

end SeibergWitten.LargeField
