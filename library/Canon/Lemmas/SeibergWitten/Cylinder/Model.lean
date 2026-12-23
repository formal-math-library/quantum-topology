/-
Monopoles on the flat cylinder over a torus with irrational direction.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAlgebra
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAnalysis
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# No flow lines on `T² × ℝ`

Lifted to three-space with the coordinate frame, the torus lies along the first two coordinates
and the perturbation is `r ⋆ dx₀` with `r > 0`.  The first field has irrational slope: the second
coordinates of the periods are dense.  A monopole tending to the constant solution at both ends is
then that solution up to gauge: `β = 0`, `α` is parallel of constant norm and the gauge field is
flat.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_constant`: the translation invariant solution.
* `SeibergWitten.Cylinder.betaSq_eq_zero`: `β = 0` by the maximum principle.
* `SeibergWitten.Cylinder.alphaSq_eq`: `|α|² = 4 r`.
* `SeibergWitten.Cylinder.monopole_eq_constant`: the absence of flow lines.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.Cylinder

/-- The coordinate `re` as a continuous linear map. -/
private def reCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1) 0 (-1))

/-- The coordinate `imI` as a continuous linear map. -/
private def imICLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1) 0 (-1))

/-- The coordinate `imJ` as a continuous linear map. -/
private def imJCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ (-1) 0 (-1))

/-- The coordinate `imK` as a continuous linear map. -/
private def imKCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (QuaternionAlgebra.imKₗ (-1) 0 (-1))

@[simp] private theorem reCLM_apply (q : ℍ[ℝ]) : reCLM q = q.re := rfl

@[simp] private theorem imICLM_apply (q : ℍ[ℝ]) : imICLM q = q.imI := rfl

@[simp] private theorem imJCLM_apply (q : ℍ[ℝ]) : imJCLM q = q.imJ := rfl

@[simp] private theorem imKCLM_apply (q : ℍ[ℝ]) : imKCLM q = q.imK := rfl


/-- The coordinate vectors of three-space. -/
abbrev coordVec (k : Fin 3) : Fin 3 → ℝ := Pi.single k 1

/-- The derivative along a line. -/
private theorem hasDerivAt_line {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : (Fin 3 → ℝ) → W} (hF : Differentiable ℝ F) (x e : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (x + s • e)) (fderiv ℝ F (x + t • e) e) t := by
  have := (hF (x + t • e)).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const e).const_add x)
  simpa [Function.comp_def] using this

variable {r R : ℝ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ : (Fin 3 → ℝ) → ℍ[ℝ]} {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- **The translation invariant solution**: the spinor `2 √r` with zero gauge field. -/
theorem seibergWittenAt_constant (hr : 0 ≤ r)
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * coordVec 0 k) (x : Fin 3 → ℝ) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0), fun _ => (0, 0)) = 0 := by
  refine (seibergWittenAt_flat_eq_zero_iff x (hη x) _ _ _ _).2 ⟨?_, ?_, ?_, ?_⟩
  · simp [covDeriv]
  · simp [mul_pow, Real.sq_sqrt hr]; ring
  · simp
  · simp

section

variable (ψ) in
/-- The first derivative along a coordinate. -/
private def d (k : Fin 3) (y : Fin 3 → ℝ) : ℍ[ℝ] := fderiv ℝ ψ y (coordVec k)

variable (ψ) in
/-- The second derivative along two coordinates. -/
private def S (y : Fin 3 → ℝ) (l k : Fin 3) : ℍ[ℝ] := fderiv ℝ (d ψ k) y (coordVec l)

variable (hψ : ContDiff ℝ 2 ψ)

include hψ

private theorem differentiable_d (k : Fin 3) : Differentiable ℝ (d ψ k) :=
  ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
    (differentiable_const _)

private theorem S_comm (y : Fin 3 → ℝ) (k l : Fin 3) : S ψ y k l = S ψ y l k := by
  have hD : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : ∀ u v : Fin 3 → ℝ,
      fderiv ℝ (fun z => fderiv ℝ ψ z u) y v = fderiv ℝ (fderiv ℝ ψ) y v u := fun u v => by
    rw [fderiv_clm_apply (hD y) (differentiableAt_const u)]
    simp
  simp only [S, show ∀ j, d ψ j = fun z => fderiv ℝ ψ z (coordVec j) from fun _ => rfl, h1]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem hasDerivAt_comp_line (P : ℍ[ℝ] →L[ℝ] ℝ) (y : Fin 3 → ℝ) (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P (ψ (y + s • coordVec k))) (P (d ψ k (y + t • coordVec k))) t :=
  P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line (hψ.differentiable (by norm_num)) y _ t)

private theorem hasDerivAt_d_line (P : ℍ[ℝ] →L[ℝ] ℝ) (y : Fin 3 → ℝ) (k j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P (d ψ j (y + s • coordVec k))) (P (S ψ (y + t • coordVec k) k j)) t :=
  P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line (differentiable_d hψ j) y _ t)

private theorem hasDerivAt_sq (P Q : ℍ[ℝ] →L[ℝ] ℝ) (y : Fin 3 → ℝ) (k : Fin 3) :
    (∀ t, HasDerivAt (fun s : ℝ => P (ψ (y + s • coordVec k)) ^ 2 + Q (ψ (y + s • coordVec k)) ^ 2)
      (2 * (P (ψ (y + t • coordVec k)) * P (d ψ k (y + t • coordVec k)) +
        Q (ψ (y + t • coordVec k)) * Q (d ψ k (y + t • coordVec k)))) t) ∧
    ∀ t, HasDerivAt (fun s : ℝ => 2 * (P (ψ (y + s • coordVec k)) * P (d ψ k (y + s • coordVec k)) +
        Q (ψ (y + s • coordVec k)) * Q (d ψ k (y + s • coordVec k))))
      (2 * (P (d ψ k (y + t • coordVec k)) ^ 2 + Q (d ψ k (y + t • coordVec k)) ^ 2 +
        P (ψ (y + t • coordVec k)) * P (S ψ (y + t • coordVec k) k k) +
        Q (ψ (y + t • coordVec k)) * Q (S ψ (y + t • coordVec k) k k))) t :=
  ⟨fun t => (((hasDerivAt_comp_line hψ P y k t).pow 2).add
      ((hasDerivAt_comp_line hψ Q y k t).pow 2)).congr_deriv (by push_cast; ring),
    fun t => ((((hasDerivAt_comp_line hψ P y k t).mul (hasDerivAt_d_line hψ P y k k t)).add
      ((hasDerivAt_comp_line hψ Q y k t).mul (hasDerivAt_d_line hψ Q y k k t))).const_mul
        2).congr_deriv (by ring)⟩

/-- Where `P² + Q²` is constant along a coordinate line, its second derivative is zero. -/
private theorem sq_deriv_eq_zero (P Q : ℍ[ℝ] →L[ℝ] ℝ) (y : Fin 3 → ℝ) (k : Fin 3) (c : ℝ)
    (hc : ∀ s : ℝ, P (ψ (y + s • coordVec k)) ^ 2 + Q (ψ (y + s • coordVec k)) ^ 2 = c) :
    P (d ψ k y) ^ 2 + Q (d ψ k y) ^ 2 + P (ψ y) * P (S ψ y k k) +
      Q (ψ y) * Q (S ψ y k k) = 0 := by
  have h1 : ∀ t, _ = (0 : ℝ) := fun t => ((hasDerivAt_sq hψ P Q y k).1 t).unique
    ((hasDerivAt_const t c).congr_of_eventuallyEq (Eventually.of_forall hc))
  have h2 := ((hasDerivAt_sq hψ P Q y k).2 0).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h1))
  simp only [zero_smul, add_zero] at h2
  linarith

variable (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * coordVec 0 k)
  (ha : ContDiff ℝ 1 a)
  (hsw : ∀ x, seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
    ((ψ x, a x), fun i => (fderiv ℝ ψ x (coordVec i), fderiv ℝ a x (coordVec i))) = 0)

include hη ha hsw

/-- The two Laplacians on a monopole. -/
private theorem laplacians (y : Fin 3 → ℝ) :
    ∑ k, ((d ψ k y).imJ ^ 2 + (d ψ k y).imK ^ 2 + (ψ y).imJ * (S ψ y k k).imJ +
        (ψ y).imK * (S ψ y k k).imK) =
      ∑ k, betaSq (covDeriv (a y k) (ψ y) (d ψ k y)) +
        (((ψ y).re ^ 2 + (ψ y).imI ^ 2 + (ψ y).imJ ^ 2 + (ψ y).imK ^ 2) / 8 + r / 2) *
          betaSq (ψ y) ∧
    ∑ k, ((d ψ k y).re ^ 2 + (d ψ k y).imI ^ 2 + (ψ y).re * (S ψ y k k).re +
        (ψ y).imI * (S ψ y k k).imI) =
      ∑ k, alphaSq (covDeriv (a y k) (ψ y) (d ψ k y)) +
        (((ψ y).re ^ 2 + (ψ y).imI ^ 2 + (ψ y).imJ ^ 2 + (ψ y).imK ^ 2) / 8 - r / 2) *
          alphaSq (ψ y) := by
  have heq := fun z => (seibergWittenAt_flat_eq_zero_iff z (hη z) (ψ z) (a z)
    (fun i => d ψ i z) fun i => fderiv ℝ a z (coordVec i)).1 (hsw z)
  refine beta_laplacian (r := r) (p := ψ y) (a := a y) (d := fun i => d ψ i y)
    (b := fun i => fderiv ℝ a y (coordVec i)) (S := S ψ y) (S_comm hψ y) (heq y).1.2.2.1
    (heq y).1.2.2.2 (heq y).1.1 (heq y).1.2.1 (fun l => ?_) (fun l => ?_) (fun l => ?_)
    (fun l => ?_) (heq y).2.1 (heq y).2.2.1 (heq y).2.2.2
  all_goals
    have hA := fun j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
      ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_line (ha.differentiable (by norm_num)) y (coordVec l) 0)).div_const (2 : ℝ)
    have hP := fun (P : ℍ[ℝ] →L[ℝ] ℝ) => hasDerivAt_comp_line hψ P y l 0
    have hD := fun (P : ℍ[ℝ] →L[ℝ] ℝ) j => hasDerivAt_d_line hψ P y l j 0
    have R₁ := fun j => (hD reCLM j).add ((hA j).mul (hP imICLM))
    have I₁ := fun j => (hD imICLM j).sub ((hA j).mul (hP reCLM))
    have J₁ := fun j => (hD imJCLM j).sub ((hA j).mul (hP imKCLM))
    have K₁ := fun j => (hD imKCLM j).add ((hA j).mul (hP imJCLM))
    have z := fun s : ℝ => (heq (y + s • coordVec l)).1
    have h0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have := (((I₁ 0).neg.sub (J₁ 1)).sub (K₁ 2)).unique
      (h0.congr_of_eventuallyEq (Eventually.of_forall fun s => (z s).1))
    simp at this
    linarith
  · have := (((R₁ 0).add (K₁ 1)).sub (J₁ 2)).unique
      (h0.congr_of_eventuallyEq (Eventually.of_forall fun s => (z s).2.1))
    simp at this
    linarith
  · have := (((K₁ 0).neg.add (R₁ 1)).add (I₁ 2)).unique
      (h0.congr_of_eventuallyEq (Eventually.of_forall fun s => (z s).2.2.1))
    simp at this
    linarith
  · have := (((J₁ 0).sub (I₁ 1)).add (R₁ 2)).unique
      (h0.congr_of_eventuallyEq (Eventually.of_forall fun s => (z s).2.2.2))
    simp at this
    linarith

variable (hr : 0 < r) (L : Set (Fin 3 → ℝ))
  (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
  (hperβ : ∀ l ∈ L, ∀ x, betaSq (ψ (x + l)) = betaSq (ψ x))
  (hendβ : ∀ ε > 0, ∃ T, ∀ x : Fin 3 → ℝ, T ≤ |x 2| → betaSq (ψ x) ≤ ε)

include hr hbox hperβ hendβ

/-- **The spinor has no part `β`.** -/
theorem betaSq_eq_zero (y : Fin 3 → ℝ) : betaSq (ψ y) = 0 := by
  refine le_antisymm (le_of_periodic (u := fun z => betaSq (ψ z))
    (((continuous_imJ.comp hψ.continuous).pow 2).add ((continuous_imK.comp hψ.continuous).pow 2))
    L hbox hperβ (fun ε hε => (hendβ ε hε).imp fun T hT y hy => by linarith [hT y hy])
    (fun z hz => ?_) y) (by unfold betaSq; positivity)
  by_contra hcon
  push Not at hcon
  have hk : ∀ k, (d ψ k z).imJ ^ 2 + (d ψ k z).imK ^ 2 + (ψ z).imJ * (S ψ z k k).imJ +
      (ψ z).imK * (S ψ z k k).imK ≤ 0 := fun k => by
    have := hcon k _ _ (hasDerivAt_sq hψ imJCLM imKCLM z k).1
      ((hasDerivAt_sq hψ imJCLM imKCLM z k).2 0)
    simp at this
    linarith
  have hsum := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hk k
  rw [(laplacians hψ hη ha hsw z).1] at hsum
  have h1 : 0 ≤ ∑ k, betaSq (covDeriv (a z k) (ψ z) (d ψ k z)) :=
    Finset.sum_nonneg fun k _ => by unfold betaSq; positivity
  have h2 : 0 < ((ψ z).re ^ 2 + (ψ z).imI ^ 2 + (ψ z).imJ ^ 2 + (ψ z).imK ^ 2) / 8 + r / 2 := by
    positivity
  nlinarith

/-- `β` and its derivatives are zero. -/
private theorem beta_zero (y : Fin 3 → ℝ) :
    (ψ y).imJ = 0 ∧ (ψ y).imK = 0 ∧ ∀ k, (d ψ k y).imJ = 0 ∧ (d ψ k y).imK = 0 := by
  have hJK : ∀ z, (ψ z).imJ = 0 ∧ (ψ z).imK = 0 := fun z => by
    have h := betaSq_eq_zero hψ hη ha hsw hr L hbox hperβ hendβ z
    unfold betaSq at h
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨(hJK y).1, (hJK y).2, fun k => ?_⟩
  have e := fun (P : ℍ[ℝ] →L[ℝ] ℝ) (hP : ∀ z, P (ψ z) = 0) =>
    (hasDerivAt_comp_line hψ P y k 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)
      ).congr_of_eventuallyEq (Eventually.of_forall fun s => hP _))
  have eJ := e imJCLM fun z => (hJK z).1
  have eK := e imKCLM fun z => (hJK z).2
  simp at eJ eK
  exact ⟨eJ, eK⟩

/-- The first-order equations on `α`. -/
private theorem alpha_equations (y : Fin 3 → ℝ) :
    (covDeriv (a y 0) (ψ y) (d ψ 0 y)).re = 0 ∧ (covDeriv (a y 0) (ψ y) (d ψ 0 y)).imI = 0 ∧
    (covDeriv (a y 1) (ψ y) (d ψ 1 y)).re = -(covDeriv (a y 2) (ψ y) (d ψ 2 y)).imI ∧
    (covDeriv (a y 1) (ψ y) (d ψ 1 y)).imI = (covDeriv (a y 2) (ψ y) (d ψ 2 y)).re := by
  obtain ⟨hJ, hK, hd⟩ := beta_zero hψ hη ha hsw hr L hbox hperβ hendβ y
  obtain ⟨e0, e1, e2, e3⟩ := ((seibergWittenAt_flat_eq_zero_iff y (hη y) (ψ y) (a y)
    (fun i => d ψ i y) fun i => fderiv ℝ a y (coordVec i)).1 (hsw y)).1
  simp only [covDeriv, hJ, hK, (hd _).1, (hd _).2] at e0 e1 e2 e3 ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' {l | l ∈ L ∧ l 2 = 0}))
  (hperα : ∀ l ∈ L, ∀ x, alphaSq (ψ (x + l)) = alphaSq (ψ x))

include hdense hperα

/-- `|α|²` depends only on the coordinate along the line. -/
private theorem alphaSq_slice (y : Fin 3 → ℝ) : alphaSq (ψ y) = alphaSq (ψ ![0, 0, y 2]) := by
  have hline0 : ∀ z (s : ℝ), alphaSq (ψ (z + s • coordVec 0)) = alphaSq (ψ z) := fun z s => by
    have hd0 : ∀ t, HasDerivAt (fun s : ℝ => alphaSq (ψ (z + s • coordVec 0))) 0 t := fun t =>
      ((hasDerivAt_sq hψ reCLM imICLM z 0).1 t).congr_deriv (by
        obtain ⟨e0, e1, -, -⟩ :=
          alpha_equations hψ hη ha hsw hr L hbox hperβ hendβ (z + t • coordVec 0)
        simp only [covDeriv] at e0 e1
        simp only [reCLM_apply, imICLM_apply]
        linear_combination 2 * (ψ (z + t • coordVec 0)).re * e0 +
          2 * (ψ (z + t • coordVec 0)).imI * e1)
    have := is_const_of_deriv_eq_zero (fun t => (hd0 t).differentiableAt)
      (fun t => (hd0 t).deriv) s 0
    simpa using this
  have hproj : ∀ z : Fin 3 → ℝ, alphaSq (ψ z) = alphaSq (ψ ![0, z 1, z 2]) := fun z => by
    rw [← hline0 z (-(z 0))]
    congr 2
    funext i
    fin_cases i <;> simp
  have hc : Continuous fun z => alphaSq (ψ z) :=
    ((continuous_re.comp hψ.continuous).pow 2).add ((continuous_imI.comp hψ.continuous).pow 2)
  have hg : (fun t : ℝ => alphaSq (ψ ![0, t, y 2])) = fun _ => alphaSq (ψ ![0, 0, y 2]) := by
    refine Continuous.ext_on hdense (hc.comp (by fun_prop)) continuous_const ?_
    rintro _ ⟨l, ⟨hl, hl2⟩, rfl⟩
    have h := hperα l hl ![0, 0, y 2]
    rw [hproj] at h
    simpa [hl2] using h
  rw [hproj y]
  exact congrFun hg (y 1)

variable (hendα : ∀ ε > 0, ∃ T, ∀ x : Fin 3 → ℝ, T ≤ |x 2| → |alphaSq (ψ x) - 4 * r| ≤ ε)

include hendα

/-- **The norm of `α` is constant.** -/
theorem alphaSq_eq (y : Fin 3 → ℝ) : alphaSq (ψ y) = 4 * r := by
  have hβ := fun z => beta_zero hψ hη ha hsw hr L hbox hperβ hendβ z
  have hle : ∀ z, alphaSq (ψ z) ≤ 4 * r := fun z => by
    refine le_of_periodic (u := fun z => alphaSq (ψ z))
      (((continuous_re.comp hψ.continuous).pow 2).add ((continuous_imI.comp hψ.continuous).pow 2))
      L hbox hperα
      (fun ε hε => (hendα ε hε).imp fun T hT y hy => by linarith [abs_le.1 (hT y hy)])
      (fun w hw => ?_) z
    by_contra hcon
    push Not at hcon
    have hk : ∀ k, (d ψ k w).re ^ 2 + (d ψ k w).imI ^ 2 + (ψ w).re * (S ψ w k k).re +
        (ψ w).imI * (S ψ w k k).imI ≤ 0 := fun k => by
      have := hcon k _ _ (hasDerivAt_sq hψ reCLM imICLM w k).1
        ((hasDerivAt_sq hψ reCLM imICLM w k).2 0)
      simp at this
      linarith
    have hsum := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hk k
    rw [(laplacians hψ hη ha hsw w).2, (hβ w).1, (hβ w).2.1] at hsum
    have h1 : 0 ≤ ∑ k, alphaSq (covDeriv (a w k) (ψ w) (d ψ k w)) :=
      Finset.sum_nonneg fun k _ => by unfold alphaSq; positivity
    unfold alphaSq at hw hsum h1
    nlinarith
  have hslice := alphaSq_slice hψ hη ha hsw hr L hbox hperβ hendβ hdense hperα
  set c : ℝ → Fin 3 → ℝ := fun t => (0 : Fin 3 → ℝ) + t • coordVec 2
  have hc : ∀ t, c t 2 = t := fun t => by simp [c]
  set f : ℝ → ℝ := fun t => alphaSq (ψ (c t)) with hf_def
  suffices h : ∀ t, f t = 4 * r by
    rw [hslice y]
    have := h (y 2)
    simp only [f] at this
    rwa [hslice, hc] at this
  have hside : ∀ z (k : Fin 3), k ≠ 2 →
      (d ψ k z).re ^ 2 + (d ψ k z).imI ^ 2 + (ψ z).re * (S ψ z k k).re +
        (ψ z).imI * (S ψ z k k).imI = 0 := fun z k hk => by
    have := sq_deriv_eq_zero hψ reCLM imICLM z k (alphaSq (ψ ![0, 0, z 2])) fun s => by
      have h := hslice (z + s • coordVec k)
      simpa [Pi.single_eq_of_ne hk.symm, alphaSq] using h
    simpa using this
  have horth : ∀ z, (ψ z).re * (d ψ 1 z).re + (ψ z).imI * (d ψ 1 z).imI = 0 := fun z => by
    have h := ((hasDerivAt_sq hψ reCLM imICLM z 1).1 0).unique
      ((hasDerivAt_const (0 : ℝ) (alphaSq (ψ ![0, 0, z 2]))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by
          have h := hslice (z + s • coordVec 1)
          simpa [alphaSq] using h))
    simp at h
    linarith
  refine eq_of_log_concave (g := fun t => 2 * ((ψ (c t)).re * (d ψ 2 (c t)).re +
      (ψ (c t)).imI * (d ψ 2 (c t)).imI))
    (G := fun t => 2 * ((d ψ 2 (c t)).re ^ 2 + (d ψ 2 (c t)).imI ^ 2 +
      (ψ (c t)).re * (S ψ (c t) 2 2).re + (ψ (c t)).imI * (S ψ (c t) 2 2).imI))
    (by norm_num : (0 : ℝ) < 4) hr ((hasDerivAt_sq hψ reCLM imICLM 0 2).1)
    ((hasDerivAt_sq hψ reCLM imICLM 0 2).2) (fun t => ?_)
    (fun t => by simp only [f, alphaSq]; positivity) (fun t => hle _) ?_ ?_
  · have h := (laplacians hψ hη ha hsw (c t)).2
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hside _ 0 (by decide), hside _ 1 (by decide)] at h
    have ho := horth (c t)
    obtain ⟨e0, e1, e2, e3⟩ := alpha_equations hψ hη ha hsw hr L hbox hperβ hendβ (c t)
    obtain ⟨hJ, hK, -⟩ := hβ (c t)
    simp only [f, alphaSq, covDeriv] at h e0 e1 e2 e3 ⊢
    rw [e0, e1, e2, e3, hJ, hK] at h
    linear_combination 2 * ((ψ (c t)).re ^ 2 + (ψ (c t)).imI ^ 2) * h +
      4 * ((ψ (c t)).imI * ((d ψ 2 (c t)).re + a (c t) 2 / 2 * (ψ (c t)).imI) -
        (ψ (c t)).re * ((d ψ 2 (c t)).imI - a (c t) 2 / 2 * (ψ (c t)).re)) *
          (ho - (ψ (c t)).re * e2 - (ψ (c t)).imI * e3)
  all_goals
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T, hT⟩ := hendα (ε / 2) (half_pos hε)
  · filter_upwards [eventually_ge_atTop (max T 0)] with t ht
    rw [Real.dist_eq]
    linarith [hT (c t) (by rw [hc]; exact (le_max_left _ _).trans (ht.trans (le_abs_self t)))]
  · filter_upwards [eventually_le_atBot (-max T 0)] with t ht
    rw [Real.dist_eq]
    linarith [hT (c t) (by rw [hc, abs_of_nonpos (by linarith [le_max_right T 0])]
                           linarith [le_max_left T 0])]

/-- **No flow lines on the cylinder**: a monopole tending to the constant solution at both ends
has `β = 0`, `α` parallel of norm `2 √r` and flat gauge field. -/
theorem monopole_eq_constant (x : Fin 3 → ℝ) :
    (ψ x).imJ = 0 ∧ (ψ x).imK = 0 ∧ alphaSq (ψ x) = 4 * r ∧
      (∀ k, covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (coordVec k)) = 0) ∧
      ∀ k l, fderiv ℝ a x (coordVec k) l = fderiv ℝ a x (coordVec l) k := by
  obtain ⟨hJ, hK, hd⟩ := beta_zero hψ hη ha hsw hr L hbox hperβ hendβ x
  have hα := alphaSq_eq hψ hη ha hsw hr L hbox hperβ hendβ hdense hperα hendα
  have h4 := hα x
  have hk : ∀ k, (d ψ k x).re ^ 2 + (d ψ k x).imI ^ 2 + (ψ x).re * (S ψ x k k).re +
      (ψ x).imI * (S ψ x k k).imI = 0 := fun k => by
    simpa using sq_deriv_eq_zero hψ reCLM imICLM x k (4 * r) fun s => hα _
  have h := (laplacians hψ hη ha hsw x).2
  unfold alphaSq at h4 h
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_const_zero, hJ, hK] at h
  have hsum : ∑ k, alphaSq (covDeriv (a x k) (ψ x) (d ψ k x)) = 0 := by
    unfold alphaSq
    nlinarith
  refine ⟨hJ, hK, hα x, fun k => ?_, fun k l => ?_⟩
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
      unfold alphaSq; positivity).1 hsum k (Finset.mem_univ k)
    unfold alphaSq at hz
    have hre := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hz
    ext
    · simpa [d] using hre.1
    · simpa [d] using hre.2
    · have := (hd k).1
      unfold d at this
      simp [covDeriv, hK, this]
    · have := (hd k).2
      unfold d at this
      simp [covDeriv, hJ, this]
  · obtain ⟨f0, f1, f2⟩ := ((seibergWittenAt_flat_eq_zero_iff x (hη x) (ψ x) (a x)
      (fun i => d ψ i x) fun i => fderiv ℝ a x (coordVec i)).1 (hsw x)).2
    rw [hJ, hK] at f0 f1 f2
    fin_cases k <;> fin_cases l <;> simp at * <;> linarith

end

end SeibergWitten.Cylinder
