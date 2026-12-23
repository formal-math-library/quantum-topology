/-
The linearised equations near a line of zeros for smooth families.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.Coercive

/-!
# The linearised equations of smooth families

We differentiate the linearised equations near a line of zeros in parameters, on which the solution
and the pair of functions depend. Real linear, they commute with complex multiplications only up to
conjugation, and they are symmetric.

## Main results

* `SeibergWitten.ZeroLine.contDiff_hessian_family`: families are smooth.
* `SeibergWitten.ZeroLine.fderiv_hessian_comp`: the derivative in the parameter.
* `SeibergWitten.ZeroLine.integral_inner_hessian`: the linearised equations are symmetric.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ}

section Parameters

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℂ → ℝ}
  {x y : P → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The linearised equations of a smooth family. -/
theorem contDiff_hessian_family (hg : ContDiff ℝ ∞ fun p : P × ℂ => g p.1 p.2)
    (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : P × ℂ => y p.1 p.2) :
    ContDiff ℝ ∞ fun p : P × ℂ => hessian κ m (g p.1) (x p.1) (y p.1) p.2 := by
  have ha {x : P → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2)
      (i : Fin 2) : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2 i :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hx
  have hX := ha hx
  have hY := ha hy
  have hp {a b : P × ℂ → ℂ} (h0 : ContDiff ℝ ∞ a) (h1 : ContDiff ℝ ∞ b) :
      ContDiff (F := EuclideanSpace ℂ (Fin 2)) ℝ ∞ fun p : P × ℂ => !₂[a p, b p] := by
    have h : ContDiff ℝ ∞ fun p : P × ℂ => (![a p, b p] : Fin 2 → ℂ) := by
      refine contDiff_pi.2 fun i => ?_
      fin_cases i
      · exact h0
      · exact h1
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff.comp h
  have hc {f : P × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p => conj (f p) :=
    conjCLE.contDiff.comp hf
  have hq : ContDiff ℝ ∞ fun p : P × ℂ => realConnection (g p.1) p.2 :=
    (contDiff_const.mul (contDiff_wirtinger_family (η := fun p w => (g p w : ℂ))
      (ofRealCLM.contDiff.comp hg)).2).neg
  have hα : ContDiff ℝ ∞ fun p : P × ℂ => profileSection (g p.1) p.2 :=
    contDiff_snd.mul (ofRealCLM.contDiff.comp hg.exp)
  have hβ : ContDiff ℝ ∞ fun p : P × ℂ => betaSection m (g p.1) p.2 :=
    contDiff_const.mul (ofRealCLM.contDiff.comp hg.neg.exp)
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).symm.contDiff.comp (ContDiff.prodMk ?_ ?_)
  · refine (hp ((contDiff_const.mul (contDiff_wirtinger_family
      (η := fun t z => y t z 0) (hY 0)).2).neg.add ((contDiff_const.mul (hc hα)).mul (hY 1)))
        (((contDiff_const.mul (contDiff_wirtinger_family (η := fun t z => y t z 1) (hY 1)).1).sub
          ((contDiff_const.mul (hc hq)).mul (hY 1))).neg.sub
            ((contDiff_const.mul hα).mul (hY 0)))).add
      (ContDiff.const_smul (√(2 * κ) : ℂ) (hp ?_ ?_))
    · exact (contDiff_const.mul (hc (hX 1))).mul hβ
    · exact ((contDiff_const.mul (hc (hX 0))).mul hβ).sub
        ((contDiff_const (c := I * 0)).mul (hX 1))
  · refine (hp ((contDiff_const.mul (contDiff_wirtinger_family
      (η := fun t z => x t z 0) (hX 0)).1).add ((contDiff_const.mul (hc hα)).mul (hX 1)))
        (((contDiff_const.mul (contDiff_wirtinger_family (η := fun t z => x t z 1) (hX 1)).2).sub
          ((contDiff_const.mul hq).mul (hX 1))).sub ((contDiff_const.mul hα).mul (hX 0)))).sub
      (ContDiff.const_smul (√(2 * κ) : ℂ) (hp ?_ ?_))
    · exact (contDiff_const.mul hβ).mul (hc (hY 1))
    · exact (contDiff_const.mul hβ).mul (hc (hY 0))

end Parameters

variable {g : ℂ → ℝ} {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem hasDerivAt_of_apply {f : ℝ → EuclideanSpace ℂ (Fin 2)}
    {f' : EuclideanSpace ℂ (Fin 2)} {t : ℝ} (h : ∀ i, HasDerivAt (fun t => f t i) (f' i) t) :
    HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)

/-- The linearised equations at one solution commute with the derivative in the time. -/
theorem hasDerivAt_hessian (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2)
    (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun t => hessian κ m g (x t) (y t) z)
      (hessian κ m g (fun w => deriv (fun t => x t w) t) (fun w => deriv (fun t => y t w) t) z)
        t := by
  have hc {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun t => conj (f t)) (conj f') t :=
    conjCLE.hasFDerivAt.comp_hasDerivAt t hf
  have hd {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2)
      (w : ℂ) (i : Fin 2) : HasDerivAt (fun t => x t w i) (deriv (fun t => x t w) t i) t :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time hx t w).differentiableAt.hasDerivAt
  have h0 := (hasDerivAt_wirtinger (η := fun t z => x t z 0) (contDiff_apply_family hx 0) t z).1
  have h1 := (hasDerivAt_wirtinger (η := fun t z => x t z 1) (contDiff_apply_family hx 1) t z).2
  simp only [fun i w => (hd hx w i).deriv] at h0 h1
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).symm.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk ?_ ?_)
  · refine (hasDerivAt_adjointLinearised hy t z).add (hasDerivAt_of_apply fun i => ?_)
    fin_cases i
    · exact (((hc (hd hx z 1)).const_mul I).mul_const _).const_mul _
    · exact ((((hc (hd hx z 0)).const_mul I).mul_const _).sub
        ((hd hx z 1).const_mul (I * 0))).const_mul _
  · refine hasDerivAt_of_apply fun i => ?_
    fin_cases i
    · exact ((h0.const_mul 2).add ((hd hx z 1).const_mul _)).sub
        (((hc (hd hy z 1)).const_mul _).const_mul _)
    · exact (((h1.const_mul 2).sub ((hd hx z 1).const_mul _)).sub ((hd hx z 0).const_mul _)).sub
        (((hc (hd hy z 0)).const_mul _).const_mul _)

section Base

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem fderiv_comp_prodMk {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : ℝ × P → W} (hH : Differentiable ℝ H) {c : P → ℝ} {p : P} (hc : DifferentiableAt ℝ c p)
    (v : P) : fderiv ℝ (fun q => H (c q, q)) p v =
      fderiv ℝ c p v • deriv (fun s => H (s, p)) (c p) + fderiv ℝ (fun q => H (c p, q)) p v := by
  have h1 := (hH (c p, p)).hasFDerivAt
  have h2 : HasFDerivAt (fun q => H (c q, q)) _ p :=
    HasFDerivAt.comp (f := fun q => (c q, q)) p h1 (hc.hasFDerivAt.prodMk (hasFDerivAt_id p))
  have h3 : HasFDerivAt (fun q => H (c p, q)) _ p :=
    HasFDerivAt.comp (f := fun q => (c p, q)) p h1 (hasFDerivAt_prodMk_right (c p) p)
  have h4 : HasDerivAt (fun s => H (s, p)) _ (c p) := HasFDerivAt.comp_hasDerivAt
    (f := fun s => (s, p)) (c p) h1 ((hasDerivAt_id (c p)).prodMk (hasDerivAt_const _ p))
  rw [h2.fderiv, h3.fderiv, h4.deriv]
  simp [← map_smul, ← map_add]

variable
  {x y : P → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2)
  (hy : ContDiff ℝ ∞ fun p : P × ℂ => y p.1 p.2)
include hx hy

/-- The linearised equations at one solution commute with derivatives in the parameter. -/
theorem fderiv_hessian (hg : ContDiff ℝ ∞ g) (p v : P) (z : ℂ) :
    fderiv ℝ (fun p => hessian κ m g (x p) (y p) z) p v =
      hessian κ m g (fun w => fderiv ℝ (fun p => x p w) p v)
        (fun w => fderiv ℝ (fun p => y p w) p v) z := by
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℂ => (p + q.1 • v, q.2) :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd
  have h1 := hasDerivAt_hessian (κ := κ) (m := m) (g := g) (x := fun t => x (p + t • v))
    (y := fun t => y (p + t • v)) (hx.comp hl) (hy.comp hl) 0 z
  have h2 {x : P → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2)
      (w : ℂ) : deriv (fun t : ℝ => x (p + t • v) w) 0 = fderiv ℝ (fun p => x p w) p v :=
    DifferentiableAt.lineDeriv_eq_fderiv ((hx.comp (contDiff_id.prodMk
      contDiff_const)).differentiable (by simp) p)
  simp only [h2 hx, h2 hy] at h1
  have h3 : ContDiff ℝ ∞ fun p : P × ℂ => hessian κ m g (x p.1) (y p.1) p.2 :=
    contDiff_hessian_family (g := fun _ => g) (hg.comp contDiff_snd) hx hy
  have h4 : DifferentiableAt ℝ (fun p => hessian κ m g (x p) (y p) z) p :=
    (h3.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p
  exact h4.lineDeriv_eq_fderiv.symm.trans (HasLineDerivAt.lineDeriv h1)

/-- **The chain rule** for the linearised equations at a family of solutions. -/
theorem fderiv_hessian_comp {G : ℝ → ℂ → ℝ} (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2)
    {c : P → ℝ} (hc : ContDiff ℝ ∞ c) (p v : P) (z : ℂ) :
    fderiv ℝ (fun p => hessian κ m (G (c p)) (x p) (y p) z) p v =
      fderiv ℝ c p v • deriv (fun s => hessian κ m (G s) (x p) (y p) z) (c p) +
        hessian κ m (G (c p)) (fun w => fderiv ℝ (fun p => x p w) p v)
          (fun w => fderiv ℝ (fun p => y p w) p v) z := by
  have hs : ContDiff ℝ ∞ fun q : (ℝ × P) × ℂ => (q.1.2, q.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hG' : ContDiff ℝ ∞ fun q : (ℝ × P) × ℂ => G q.1.1 q.2 :=
    hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hx' : ContDiff ℝ ∞ fun q : (ℝ × P) × ℂ => x q.1.2 q.2 := hx.comp hs
  have hy' : ContDiff ℝ ∞ fun q : (ℝ × P) × ℂ => y q.1.2 q.2 := hy.comp hs
  have h1 := contDiff_hessian_family (κ := κ) (m := m) (g := fun q : ℝ × P => G q.1)
    (x := fun q => x q.2) (y := fun q => y q.2) hG' hx' hy'
  have h2 : Differentiable ℝ fun q : ℝ × P => hessian κ m (G q.1) (x q.2) (y q.2) z :=
    (h1.comp (contDiff_id.prodMk (contDiff_const (c := z)))).differentiable (by simp)
  refine (fderiv_comp_prodMk h2 (hc.differentiable (by simp) p) v).trans (congrArg _ ?_)
  exact fderiv_hessian hx hy (hG.comp (contDiff_const.prodMk contDiff_id)) p v z

end Base

section Symmetry

variable {x y x' y' : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The linearised equations commute with multiplications up to conjugation. -/
theorem hessian_smul (g : ℂ → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (hy : DifferentiableAt ℝ y z) (σ : ℂ) :
    hessian κ m g (fun w => σ • x w) (fun w => conj σ • y w) z =
      WithLp.toLp 2 (conj σ • (hessian κ m g x y z).fst, σ • (hessian κ m g x y z).snd) := by
  have h {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : DifferentiableAt ℝ x z) (σ : ℂ) (i : Fin 2) :=
    wirtinger_const_mul σ (differentiableAt_apply hx i)
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;>
    simp [hessian, hessianFirst, hessianSecond, adjointLinearised, linearised, bracketFirst, dbar,
      del, h hx, h hy] <;> ring

/-- **The linearised equations are symmetric**, also after a multiplication. -/
theorem integral_inner_hessian {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hxc : HasCompactSupport x) (hyc : HasCompactSupport y)
    (hx' : ContDiff ℝ ∞ x') (hy' : ContDiff ℝ ∞ y') (hxc' : HasCompactSupport x')
    (hyc' : HasCompactSupport y') (σ : ℂ) :
    ∫ z, (inner ℂ (WithLp.toLp 2 (σ • x' z, conj σ • y' z)) (hessian κ m g x y z)).re =
      ∫ z, (inner ℂ (WithLp.toLp 2 (σ • x z, conj σ • y z)) (hessian κ m g x' y' z)).re := by
  set q := realConnection g with hq
  set α := profileSection g with hα
  have h1 (x y : EuclideanSpace ℂ (Fin 2)) (b : ℂ) :
      inner ℂ x (bracketFirst κ y !₂[0, b]) = inner ℂ y (bracketFirst κ x !₂[0, b]) := by
    simp [PiLp.inner_apply, bracketFirst]
    ring
  have h2 (x y : EuclideanSpace ℂ (Fin 2)) (b : ℂ) :
      inner ℂ x ((√(2 * κ) : ℂ) • !₂[I * b * conj (y 1), I * b * conj (y 0)]) =
        inner ℂ y ((√(2 * κ) : ℂ) • !₂[I * b * conj (x 1), I * b * conj (x 0)]) := by
    simp [PiLp.inner_apply]
    ring
  have key (z : ℂ) : (inner ℂ (WithLp.toLp 2 (σ • x' z, conj σ • y' z)) (hessian κ m g x y z)).re =
      (inner ℂ (WithLp.toLp 2 (σ • x z, conj σ • y z)) (hessian κ m g x' y' z)).re +
        (conj σ * ((inner ℂ (linearised κ q α x z) (y' z) -
          inner ℂ (x z) (adjointLinearised κ q α y' z)) -
            (inner ℂ (linearised κ q α x' z) (y z) -
              inner ℂ (x' z) (adjointLinearised κ q α y z)))).re := by
    simp only [WithLp.prod_inner_apply, hessian, hessianFirst, hessianSecond, inner_add_right,
      inner_sub_right, inner_smul_left, conj_conj, ← hq, ← hα]
    rw [h1 (x' z) (x z), h2 (y' z) (y z), ← inner_conj_symm (y' z) (linearised κ q α x z),
      ← inner_conj_symm (y z) (linearised κ q α x' z)]
    generalize inner ℂ (linearised κ q α x z) (y' z) = a
    generalize inner ℂ (linearised κ q α x' z) (y z) = b
    simp
    ring
  have hqs : ContDiff ℝ ∞ q :=
    (contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp hg)).2).neg
  have hαs : ContDiff ℝ ∞ α := contDiff_id.mul (ofRealCLM.contDiff.comp hg.exp)
  have hE {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
      (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) :
      Integrable (fun z => inner ℂ (linearised κ q α x z) (y z) -
          inner ℂ (x z) (adjointLinearised κ q α y z)) ∧
        ∫ z, (inner ℂ (linearised κ q α x z) (y z) -
          inner ℂ (x z) (adjointLinearised κ q α y z)) = 0 := by
    have h3 : Integrable fun z => inner ℂ (linearised κ q α x z) (y z) :=
      ((contDiff_linearised hqs hαs hx).continuous.inner
        hy.continuous).integrable_of_hasCompactSupport (hyc.mono fun z hz hz' => hz (by simp [hz']))
    have h4 : Integrable fun z => inner ℂ (x z) (adjointLinearised κ q α y z) :=
      (hx.continuous.inner
        (contDiff_adjointLinearised hqs hαs hy).continuous).integrable_of_hasCompactSupport
          (hxc.mono fun z hz hz' => hz (by simp [hz']))
    exact ⟨h3.sub h4, by rw [integral_sub h3 h4, integral_inner_linearised hqs hαs hx hy (.inl hxc),
      sub_self]⟩
  obtain ⟨h3, h4⟩ := hE hx hy' hxc hyc'
  obtain ⟨h5, h6⟩ := hE hx' hy hxc' hyc
  have h7 := (h3.sub h5).const_mul (conj σ)
  have h8 : Integrable fun z =>
      (inner ℂ (WithLp.toLp 2 (σ • x z, conj σ • y z)) (hessian κ m g x' y' z)).re := by
    refine (reCLM.continuous.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))).symm.continuous.comp ((hx.continuous.const_smul σ).prodMk
        (hy.continuous.const_smul (conj σ)))).inner (𝕜 := ℂ) (contDiff_hessian hg hx'
          hy').continuous)).integrable_of_hasCompactSupport ?_
    refine (hasCompactSupport_hessian (κ := κ) (m := m) (g := g) hxc' hyc').mono
      fun z hz hz' => hz ?_
    rw [Function.comp_apply, hz', inner_zero_right, map_zero]
  have h9 := integral_re h7
  rw [integral_const_mul, integral_sub' h3 h5, h4, h6, sub_zero, mul_zero, map_zero] at h9
  simp only [key]
  exact (integral_add h8 h7.re).trans ((congrArg _ h9).trans (add_zero _))

end Symmetry

end SeibergWitten.ZeroLine
