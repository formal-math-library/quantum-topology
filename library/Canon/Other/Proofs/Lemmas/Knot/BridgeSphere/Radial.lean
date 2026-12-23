import Canon.Other.Proofs.Knot.BridgeNumber
import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.Position
import Canon.Other.Proofs.Lemmas.Knot.Tie.Chart
import Canon.Other.Proofs.Lemmas.Knot.Tie.Conformal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The bridge number by the distance from a point

Stereographic projection on each sphere about the origin carries the horizontal planes to the
spheres, less one point each. So the bridge number is also the least number of maxima of the
distance from the origin on the knots of the type that avoid it. Levels are then spheres, on which
every circle bounds a disc on both sides.

## Main definitions

* `Canon.Knot.IsRadialMorse`: the squared distance from the origin is Morse on the knot.
* `Canon.BridgeSphere.polar`: the map carrying planes to spheres.

## Main statements

* `Canon.Knot.exists_isRadialMorse_ncard_peaks_eq`: a radial Morse position with bridge number
  maxima.
* `Canon.Knot.bridgeNumber_le_of_isRadialMorse`: every radial Morse position bounds the bridge
  number.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function Filter

namespace Canon

/-- Composition with an increasing function keeps the local maxima. -/
lemma isLocalMax_comp_iff_of_strictMono {f g : ℝ → ℝ} (hg : StrictMono g) {t : ℝ} :
    IsLocalMax (g ∘ f) t ↔ IsLocalMax f t :=
  ⟨fun h => h.mono fun _ hs => hg.le_iff_le.1 hs, fun h => h.mono fun _ hs => hg.monotone hs⟩

/-- Composition with an increasing function keeps the peaks. -/
lemma peaks_comp_of_strictMono {f g : ℝ → ℝ} (hg : StrictMono g) : peaks (g ∘ f) = peaks f := by
  simp only [peaks, isLocalMax_comp_iff_of_strictMono hg]

/-- Composition with a function of positive derivative keeps simple critical points simple. -/
lemma HasSimpleCriticalPoints.comp_left {f g : ℝ → ℝ} (hM : HasSimpleCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (hg : ∀ t, ContDiffAt ℝ ∞ g (f t)) (hd : ∀ t, 0 < deriv g (f t)) :
    HasSimpleCriticalPoints (g ∘ f) := by
  have hf' := contDiff_infty_iff_deriv.1 hf
  have hg₁ : ∀ t, DifferentiableAt ℝ g (f t) := fun t => (hg t).differentiableAt (by simp)
  have hg₂ : ∀ t, DifferentiableAt ℝ (deriv g) (f t) := fun t => by
    exact ((((hg t).of_le (m := 2) (by norm_cast)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have e : deriv (g ∘ f) = fun t => deriv g (f t) * deriv f t :=
    funext fun t => deriv_comp t (hg₁ t) (hf'.1 t)
  intro t ht
  rw [e] at ht ⊢
  have h1 : deriv f t = 0 := by simpa [(hd t).ne'] using ht
  have hder : HasDerivAt (fun t => deriv g (f t) * deriv f t)
      (deriv (deriv g) (f t) * deriv f t * deriv f t + deriv g (f t) * deriv (deriv f) t) t :=
    (((hg₂ t).hasDerivAt).comp t (hf'.1 t).hasDerivAt).mul
      (hf'.2.differentiable (by simp) t).hasDerivAt
  rw [hder.deriv, h1, mul_zero, zero_add]
  exact mul_ne_zero (hd t).ne' (hM t h1)

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace BridgeSphere

/-- The map carrying the plane at height `z` to the sphere of radius `exp z` less its lowest
point, by stereographic projection. -/
def polar (x : E) : E :=
  (exp (x 2) / (1 + x 0 ^ 2 + x 1 ^ 2)) • !₂[2 * x 0, 2 * x 1, 1 - x 0 ^ 2 - x 1 ^ 2]

/-- The inverse of `polar`, defined off the downward half axis. -/
def polarInv (y : E) : E := !₂[y 0 / (‖y‖ + y 2), y 1 / (‖y‖ + y 2), log ‖y‖]

lemma polar_den_pos (x : E) : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity

lemma norm_polar (x : E) : ‖polar x‖ = exp (x 2) := by
  have hd := polar_den_pos x
  have h : ‖(!₂[2 * x 0, 2 * x 1, 1 - x 0 ^ 2 - x 1 ^ 2] : E)‖ = 1 + x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) hd.le]
    simp [Fin.sum_univ_three, sq_abs]
    ring
  rw [polar, norm_smul, h, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

lemma norm_add_polar_two_pos (x : E) : 0 < ‖polar x‖ + polar x 2 := by
  have hd := polar_den_pos x
  rw [norm_polar, polar]
  have : exp (x 2) + exp (x 2) / (1 + x 0 ^ 2 + x 1 ^ 2) * (1 - x 0 ^ 2 - x 1 ^ 2)
      = 2 * exp (x 2) / (1 + x 0 ^ 2 + x 1 ^ 2) := by field_simp; ring
  simpa [this] using show 0 < 2 * exp (x 2) / (1 + x 0 ^ 2 + x 1 ^ 2) by positivity

lemma polarInv_polar (x : E) : polarInv (polar x) = x := by
  have hd := polar_den_pos x
  have he := exp_pos (x 2)
  have h2 : exp (x 2) + exp (x 2) / (1 + x 0 ^ 2 + x 1 ^ 2) * (1 - x 0 ^ 2 - x 1 ^ 2)
      = 2 * exp (x 2) / (1 + x 0 ^ 2 + x 1 ^ 2) := by field_simp; ring
  rw [polarInv, norm_polar]
  ext i
  fin_cases i <;> simp [polar, h2] <;> field_simp

lemma polar_polarInv {y : E} (h : 0 < ‖y‖ + y 2) : polar (polarInv y) = y := by
  have hy : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => by simp [h0] at h
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := Tie.norm_sq_coords y
  have hd : 1 + (y 0 / (‖y‖ + y 2)) ^ 2 + (y 1 / (‖y‖ + y 2)) ^ 2 = 2 * ‖y‖ / (‖y‖ + y 2) := by
    field_simp; linear_combination -hsq
  ext i
  fin_cases i <;> simp [polar, polarInv, exp_log hy, hd] <;> field_simp
  linear_combination hsq

lemma contDiff_polar : ContDiff ℝ ∞ polar :=
  ContDiff.smul
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.exp).div (by fun_prop)
      fun x => (polar_den_pos x).ne')
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)

lemma contDiffAt_polarInv {y : E} (h : 0 < ‖y‖ + y 2) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n polarInv y := by
  have hy : y ≠ 0 := fun h0 => by simp [h0] at h
  have hn : ContDiffAt ℝ n (fun z : E => ‖z‖) y := contDiffAt_norm ℝ hy
  have hp : ∀ j : Fin 3, ContDiffAt ℝ n (fun z : E => z j) y := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  refine contDiffAt_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [polarInv]
  · exact (hp 0).div (hn.add (hp 2)) h.ne'
  · exact (hp 1).div (hn.add (hp 2)) h.ne'
  · exact hn.log (norm_ne_zero_iff.2 hy)

/-- Up to the affine map `x ↦ (2 x₀, 2 x₁, x₂ + 1)`, the map `polar` is tangent to the identity at
the origin. -/
def polarTangent (x : E) : E := !₂[polar x 0 / 2, polar x 1 / 2, polar x 2 - 1]

lemma polarTangent_zero : polarTangent 0 = 0 := by
  ext i; fin_cases i <;> simp [polarTangent, polar]

lemma contDiff_polarTangent : ContDiff ℝ ∞ polarTangent :=
  contDiff_euclidean.2 fun j => by
    have h := fun i => contDiff_euclidean.1 contDiff_polar i
    fin_cases j <;> simp [polarTangent]
    · exact (h 0).div_const 2
    · exact (h 1).div_const 2
    · exact (h 2).sub contDiff_const

lemma fderiv_polarTangent_zero : fderiv ℝ polarTangent 0 = 1 := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun x : E => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hden : HasFDerivAt (fun x : E => 1 + x 0 ^ 2 + x 1 ^ 2) (0 : E →L[ℝ] ℝ) 0 :=
    ((((hp 0).pow 2).const_add 1).add ((hp 1).pow 2)).congr_fderiv (by simp)
  have hf : HasFDerivAt (fun x : E => exp (x 2) * (1 + x 0 ^ 2 + x 1 ^ 2)⁻¹)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) 0 :=
    (((hp 2).exp).mul ((hasDerivAt_inv (x := (1 : ℝ)) one_ne_zero).comp_hasFDerivAt_of_eq
      0 hden (by simp))).congr_fderiv (by simp)
  have key : ∀ j : Fin 3, HasFDerivAt (fun x => polarTangent x j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) 0 := by
    intro j
    fin_cases j
    · exact ((hf.mul (hp 0)).congr_fderiv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [polarTangent, polar, div_eq_mul_inv]; ring)
    · exact ((hf.mul (hp 1)).congr_fderiv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [polarTangent, polar, div_eq_mul_inv]; ring)
    · exact (((hf.mul ((((hp 0).pow 2).const_sub 1).sub ((hp 1).pow 2))).sub_const 1).congr_fderiv
        (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [polarTangent, polar, div_eq_mul_inv])
  refine (hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun j => ?_)).fderiv
  exact hasFDerivWithinAt_univ.2 ((key j).congr_fderiv (by ext; simp))

set_option maxHeartbeats 800000 in
/-- Knots keep their type under `polarTangent`. -/
lemma exists_polarTangent (K : Knot) :
    ∃ M : Knot, M.curve = polarTangent ∘ K.curve ∧ K.type = M.type := by
  set H : ℝ → ℝ → E :=
    fun u t => alexanderFamily polarTangent (smoothTransition u) (K.curve t) with hH
  have hHs : ContDiff ℝ ∞ (uncurry H) :=
    (contDiff_alexanderFamily contDiff_polarTangent).comp
      ((smoothTransition.contDiff.comp contDiff_fst).prodMk (K.contDiff_curve.comp contDiff_snd))
  set r : ℝ → E → E := fun s y => s⁻¹ • polarInv !₂[2 * (s * y 0), 2 * (s * y 1), s * y 2 + 1]
    with hr
  have hback : ∀ (s : ℝ) (x : E), !₂[2 * (s * alexanderFamily polarTangent s x 0),
      2 * (s * alexanderFamily polarTangent s x 1), s * alexanderFamily polarTangent s x 2 + 1] = polar (s • x) := by
    intro s x
    have h := smul_alexanderFamily contDiff_polarTangent polarTangent_zero s x
    have hc : ∀ i, s * alexanderFamily polarTangent s x i = polarTangent (s • x) i := fun i => by
      rw [← h]; rfl
    ext i
    fin_cases i <;> simp [hc] <;> simp [polarTangent] <;> ring
  have hinv : ∀ {s : ℝ}, s ≠ 0 → ∀ x, r s (alexanderFamily polarTangent s x) = x := fun {s} hs x => by
    rw [hr]; simp only; rw [hback, polarInv_polar, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hfam : ∀ u, ∃ M : Knot, M.curve = H u := fun u => by
    set s := smoothTransition u with hs_def
    by_cases hs : s = 0
    · refine ⟨K, funext fun t => ?_⟩
      show K.curve t = alexanderFamily polarTangent s (K.curve t)
      rw [hs, alexanderFamily_zero fderiv_polarTangent_zero]
    refine ⟨Knot.ofCurve (H u) (hHs.comp (contDiff_const.prodMk contDiff_id))
      (fun t => congrArg (alexanderFamily polarTangent s) (K.periodic_curve t)) (fun t => ?_)
      (fun a b e => K.coe_eq_of_curve_eq ?_), rfl⟩
    · refine Tie.deriv_comp_ne_zero (h := r s) (K.contDiff_curve.differentiable (by simp) t)
        (((contDiff_alexanderFamily contDiff_polarTangent).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _) ?_
        (Eventually.of_forall fun a => hinv hs _) (K.deriv_curve_ne_zero t)
      show DifferentiableAt ℝ (fun y : E =>
        s⁻¹ • polarInv !₂[2 * (s * y 0), 2 * (s * y 1), s * y 2 + 1]) _
      refine ((DifferentiableAt.comp (𝕜 := ℝ) (g := polarInv)
        (f := fun y : E => (!₂[2 * (s * y 0), 2 * (s * y 1), s * y 2 + 1] : E))
        (alexanderFamily polarTangent s (K.curve t)) ?_ ?_)).const_smul s⁻¹
      · exact (contDiffAt_polarInv (n := 1)
          (by rw [hback]; exact norm_add_polar_two_pos _)).differentiableAt (by simp)
      · exact differentiableAt_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
    · rw [← hinv hs (K.curve a), ← hinv hs (K.curve b)]
      exact congrArg (r s) e
  obtain ⟨M₁, hM₁⟩ := hfam 1
  refine ⟨M₁, funext fun t => ?_, Knot.type_eq_of_family (a := 0) (b := 1) hHs
    (fun u _ => hfam u) ?_ hM₁⟩
  · rw [hM₁]
    simpa [hH, smoothTransition.one] using
      smul_alexanderFamily contDiff_polarTangent polarTangent_zero 1 (K.curve t)
  · funext t
    simp only [hH, smoothTransition.zero]
    exact (alexanderFamily_zero fderiv_polarTangent_zero _).symm

/-- Knots keep their type under `polar`. -/
theorem exists_polar (K : Knot) : ∃ M : Knot, M.curve = polar ∘ K.curve ∧ K.type = M.type := by
  obtain ⟨M₁, hM₁, ht⟩ := exists_polarTangent K
  have hM₁q : ∀ t, M₁.curve t = polarTangent (K.curve t) := fun t => by rw [hM₁]; rfl
  set A := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal ![(2 : ℝ), 2, 1]) with hA
  set B := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal ![(2 : ℝ)⁻¹, 2⁻¹, 1])
    with hB
  have hdiag : ∀ (d : Fin 3 → ℝ) (x : E) (i : Fin 3),
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal d) x i = d i * x i :=
    fun d x i => by simp [Matrix.mulVec_diagonal]
  obtain ⟨M, hM, hMt⟩ := Tie.exists_affine (K := M₁) A B
    (fun x => by ext i; rw [hA, hB, hdiag, hdiag]; fin_cases i <;> simp)
    (fun x => by ext i; rw [hA, hB, hdiag, hdiag]; fin_cases i <;> simp)
    (by rw [hA, Tie.det_toEuclideanCLM]; simp [Matrix.det_diagonal, Fin.prod_univ_three])
    !₂[0, 0, 1]
  refine ⟨M, funext fun t => ?_, ht.trans hMt⟩
  rw [hM]
  ext i
  simp only [PiLp.add_apply, Function.comp_apply, hM₁q]
  rw [hA, hdiag]
  fin_cases i <;> simp [polarTangent] <;> ring

end BridgeSphere

open BridgeSphere

namespace Knot

/-- The knot avoids the origin and the squared distance from the origin has simple critical points
along it. -/
structure IsRadialMorse (K : Knot) : Prop where
  ne_zero : ∀ t, K.curve t ≠ 0
  simple : HasSimpleCriticalPoints fun t => ‖K.curve t‖ ^ 2

/-- A radial Morse position with as many maxima as the bridge number. -/
theorem exists_isRadialMorse_ncard_peaks_eq (K : Knot) :
    ∃ L : Knot, K.1.IsIsotopic L.1 ∧ L.IsRadialMorse ∧
      (peaks fun t => ‖L.curve t‖ ^ 2).ncard = K.bridgeNumber := by
  obtain ⟨K₀, hK₀, hm⟩ := K.exists_isMorse
  obtain ⟨L, hL, hLM, hn⟩ := Nat.sInf_mem (⟨K₀.numMaxima, K₀, hK₀, hm, rfl⟩ :
    {n | ∃ L : Knot, K.1.IsIsotopic L.1 ∧ L.1.IsMorse ∧ L.numMaxima = n}.Nonempty)
  obtain ⟨M, hM, ht⟩ := exists_polar L
  have hsq : (fun t => ‖M.curve t‖ ^ 2) = (fun z => exp z ^ 2) ∘ fun t => L.curve t 2 :=
    funext fun t => by simp [hM, norm_polar]
  refine ⟨M, hL.trans (Knot.type_eq_iff.1 ht), ⟨fun t h => ?_, ?_⟩, ?_⟩
  · have := congrArg (‖·‖) h
    simp [hM, norm_polar] at this
  · rw [hsq]
    refine ((isMorse_iff L).1 hLM).comp_left (L.contDiff_curve_apply 2)
      (fun t => (contDiff_exp.pow 2).contDiffAt) fun t => ?_
    rw [((hasDerivAt_exp _).fun_pow 2).deriv]
    positivity
  · rw [hsq, peaks_comp_of_strictMono fun a b h => by
      show exp a ^ 2 < exp b ^ 2
      gcongr, ← numMaxima_eq_ncard_peaks, hn]
    rfl

/-- A radial Morse position bounds the bridge number by its maxima. -/
theorem bridgeNumber_le_of_isRadialMorse {K L : Knot} (h : K.1.IsIsotopic L.1)
    (hL : L.IsRadialMorse) : K.bridgeNumber ≤ (peaks fun t => ‖L.curve t‖ ^ 2).ncard := by
  -- a direction that the cone over the knot avoids is turned downwards
  obtain ⟨v, hv⟩ : ∃ v : E, v ∉ range fun p : ℝ × ℝ => p.1 • L.curve p.2 :=
    (ContDiff.dense_compl_range_of_finrank_lt_finrank
      ((contDiff_fst.smul (L.contDiff_curve.comp contDiff_snd)).of_le (by simp))
      (by simp)).nonempty
  have hv0 : v ≠ 0 := fun h0 => hv ⟨(0, 0), by simp [h0]⟩
  set w : ℂ := ⟨v 2, v 1⟩ with hw
  obtain ⟨φ, hφ⟩ : ∃ φ, cos φ * v 1 - sin φ * v 2 = 0 := by
    rcases eq_or_ne w 0 with h0 | h0
    · exact ⟨0, by simpa [hw] using congrArg Complex.im h0⟩
    · exact ⟨w.arg, by rw [Complex.cos_arg h0, Complex.sin_arg, hw]; ring⟩
  set c := sin φ * v 1 + cos φ * v 2 with hc
  set z : ℂ := ⟨-c, v 0⟩ with hz
  have hz0 : z ≠ 0 := fun h0 => by
    have hc0 : c = 0 := by simpa [hz] using congrArg Complex.re h0
    have hv' : v 0 = 0 := by simpa [hz] using congrArg Complex.im h0
    refine hv0 ?_
    have e1 : v 1 = cos φ * (cos φ * v 1 - sin φ * v 2) + sin φ * c := by
      rw [hc]; linear_combination -(v 1) * sin_sq_add_cos_sq φ
    have e2 : v 2 = -sin φ * (cos φ * v 1 - sin φ * v 2) + cos φ * c := by
      rw [hc]; linear_combination -(v 2) * sin_sq_add_cos_sq φ
    rw [hφ, hc0] at e1 e2
    ext i; fin_cases i <;> simp_all
  set ψ := (CapMoves.rotate φ).trans (rollY z.arg) with hψdef
  have hψ : ∀ p, ψ.toFun 1 p = !₂[cos z.arg * p 0 + sin z.arg * (sin φ * p 1 + cos φ * p 2),
      cos φ * p 1 - sin φ * p 2,
      -(sin z.arg * p 0) + cos z.arg * (sin φ * p 1 + cos φ * p 2)] := fun p => by
    simp [hψdef, AmbientIsotopy.trans, rollY_apply, CapMoves.rotate_apply]
  have hψn : ∀ p, ‖ψ.toFun 1 p‖ = ‖p‖ := fun p => by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Tie.norm_sq_coords, Tie.norm_sq_coords, hψ]
    simp
    linear_combination
      ((p 0) ^ 2 + (sin φ * p 1 + cos φ * p 2) ^ 2) * sin_sq_add_cos_sq z.arg +
        ((p 1) ^ 2 + (p 2) ^ 2) * sin_sq_add_cos_sq φ
  have hψv : ∀ i : Fin 3, ψ.toFun 1 v i = (!₂[0, 0, -‖z‖] : E) i := fun i => by
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    have hsq : ‖z‖ ^ 2 = c ^ 2 + v 0 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz]; ring
    have hC : cos z.arg = -c / ‖z‖ := Complex.cos_arg hz0
    have hS : sin z.arg = v 0 / ‖z‖ := Complex.sin_arg z
    rw [hψ]
    fin_cases i <;> simp [hφ, ← hc, hC, hS] <;>
      field_simp <;> first | ring1 | linear_combination hsq
  set L' := L.move ψ with hL'
  have hnorm : ∀ t, ‖L'.curve t‖ = ‖L.curve t‖ := fun t => by
    rw [hL', move_curve_apply, hψn]
  have hpos : ∀ t, 0 < ‖L'.curve t‖ + L'.curve t 2 := fun t => by
    set p := L'.curve t with hp
    have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := Tie.norm_sq_coords p
    have habs : |p 2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 2
    refine lt_of_le_of_ne (by linarith [neg_abs_le (p 2)]) fun h0 => ?_
    have h01 : p 0 = 0 ∧ p 1 = 0 := by
      have e : ‖p‖ ^ 2 = p 2 ^ 2 := by rw [show ‖p‖ = -p 2 by linarith]; ring
      constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have heq : p = (‖p‖ / ‖z‖) • ψ.toFun 1 v := by
      ext i
      rw [PiLp.smul_apply, hψv]
      fin_cases i <;> simp [h01.1, h01.2]
      field_simp
      linarith
    have hlin : ∀ (r : ℝ) (x : E), ψ.toFun 1 (r • x) = r • ψ.toFun 1 x := fun r x => by
      rw [hψ, hψ]; ext i; fin_cases i <;> simp <;> ring
    rw [hp, hL', move_curve_apply, ← hlin] at heq
    have hr : ‖p‖ / ‖z‖ ≠ 0 := div_ne_zero (norm_ne_zero_iff.2 fun e => hL.ne_zero t
      (norm_eq_zero.1 (by rw [← hnorm, ← hp, e, norm_zero]))) hzpos.ne'
    refine hv ⟨((‖p‖ / ‖z‖)⁻¹, t), ?_⟩
    show (‖p‖ / ‖z‖)⁻¹ • L.curve t = v
    rw [show L.curve t = (‖p‖ / ‖z‖) • v from ψ.injective_at 1 (by
      rw [hp, hL', move_curve_apply]; exact heq), smul_smul, inv_mul_cancel₀ hr, one_smul]
  set N : Knot := Knot.ofCurve (fun t => polarInv (L'.curve t))
    (contDiff_iff_contDiffAt.2 fun t => (contDiffAt_polarInv (hpos t)).comp t
      L'.contDiff_curve.contDiffAt)
    (fun t => congrArg polarInv (L'.periodic_curve t))
    (fun t => Tie.deriv_comp_ne_zero (h := polar) (L'.contDiff_curve.differentiable (by simp) t)
      ((contDiffAt_polarInv (n := 1) (hpos t)).differentiableAt (by simp))
      (contDiff_polar.differentiable (by simp) _)
      (Eventually.of_forall fun s => polar_polarInv (hpos s)) (L'.deriv_curve_ne_zero t))
    (fun a b e => L'.coe_eq_of_curve_eq (by
      rw [← polar_polarInv (hpos a), ← polar_polarInv (hpos b)]; exact congrArg polar e))
    with hN
  have hNc : N.curve = fun t => polarInv (L'.curve t) := rfl
  have hNh : (fun t => N.curve t 2) = (fun r => log r / 2) ∘ fun t => ‖L.curve t‖ ^ 2 :=
    funext fun t => by simp [hNc, polarInv, hnorm, log_pow]
  obtain ⟨M, hM, ht⟩ := exists_polar N
  have hML : M.type = L'.type := Knot.type_eq_of_curve_eq <| by
    rw [hM]; funext t; exact polar_polarInv (hpos t)
  have hKN : K.1.IsIsotopic N.1 :=
    h.trans ((L.isIsotopic_move ψ).trans (Knot.type_eq_iff.1 (ht.trans hML).symm))
  have hr : ∀ t, 0 < ‖L.curve t‖ ^ 2 := fun t => by
    have := norm_pos_iff.2 (hL.ne_zero t); positivity
  have hNM : N.1.IsMorse := (isMorse_iff N).2 <| by
    rw [hNh]
    refine hL.simple.comp_left (L.contDiff_curve.norm_sq ℝ)
      (fun t => (contDiffAt_log.2 (hr t).ne').div_const 2) fun t => ?_
    rw [((hasDerivAt_log (hr t).ne').div_const 2).deriv]
    exact div_pos (inv_pos.2 (hr t)) two_pos
  refine (Nat.sInf_le ⟨N, hKN, hNM, rfl⟩ : K.bridgeNumber ≤ N.numMaxima).trans ?_
  rw [numMaxima_eq_ncard_peaks, hNh]
  refine (congrArg ncard ?_).le
  simp only [peaks]
  refine congrArg _ (Set.ext fun t => ⟨fun H => ?_, fun H => ?_⟩)
  · exact H.mono fun s hs =>
      (log_le_log_iff (hr s) (hr t)).1 (by simp only [Function.comp] at hs; linarith)
  · exact H.mono fun s hs => by
      have := log_le_log (hr s) hs
      simp only [Function.comp]; linarith

end Knot

end Canon
