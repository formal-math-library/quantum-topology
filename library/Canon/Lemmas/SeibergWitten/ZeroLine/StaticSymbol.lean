/-
The symbol of the static equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Parity
import Canon.Lemmas.SeibergWitten.ZeroLine.Static

/-!
# The symbol of the static equations

The linearised static equations near a line of zeros are a system of Dirac type: in the directions
of the line and of the plane the derivatives enter with three constant coefficients, which satisfy
the relations of Clifford. The rest has no derivatives.

## Main definitions

* `SeibergWitten.ZeroLine.staticBasis`: the directions.
* `SeibergWitten.ZeroLine.staticSymbol`: the coefficients of the derivatives.
* `SeibergWitten.ZeroLine.staticMass`: the part without derivatives.
* `SeibergWitten.ZeroLine.halfTurn`: the half turn about the line, on the values of a pair.

## Main results

* `SeibergWitten.ZeroLine.staticHessian_eq`: the linearised static equations in these letters.
* `SeibergWitten.ZeroLine.norm_staticHessian_smul_sub_le`: the product rule.
* `SeibergWitten.ZeroLine.IsEquivariant.staticHessian`: the half turn.
-/

open Complex SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The directions of the line and of the plane. -/
def staticBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ) :=
  ((Module.Basis.singleton (Fin 1) ℝ).prod basisOneI).reindex finSumFinEquiv

theorem staticBasis_apply :
    staticBasis 0 = (1, 0) ∧ staticBasis 1 = (0, 1) ∧ staticBasis 2 = (0, I) := by
  have h0 : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = .inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = .inr 0 := rfl
  have h2 : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = .inr 1 := rfl
  simp [staticBasis, h0, h1, h2]

/-- Pairs are equal if their components are. -/
theorem ext_parts {a b : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (h : ∀ i, a.fst i = b.fst i) (h' : ∀ i, a.snd i = b.snd i) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext h) (PiLp.ext h'))

/-- The coefficients of the derivatives. -/
def staticSymbol (i : Fin 3) : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ![WithLp.toLp 2 (I • a.fst, -(I • a.snd)), WithLp.toLp 2 (-a.snd, a.fst),
        WithLp.toLp 2 (!₂[-(I * a.snd 0), I * a.snd 1], !₂[-(I * a.fst 0), I * a.fst 1])] i
      map_add' := fun a b => by
        fin_cases i <;> refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp <;>
          ring
      map_smul' := fun c a => by
        fin_cases i <;> refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp <;>
          ring }

/-- The part of the linearised equations without derivatives. -/
def staticMass (κ : ℝ) (m : ℂ) (g : ℂ → ℝ) (z : ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => hessian κ m g (fun _ => a.fst) (fun _ => a.snd) z
      map_add' := fun a b => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
          simp [hessian, hessianFirst, hessianSecond, adjointLinearised, linearised, bracketFirst,
            dbar, del, wirtinger, wirtingerBar] <;> ring
      map_smul' := fun c a => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
          simp [hessian, hessianFirst, hessianSecond, adjointLinearised, linearised, bracketFirst,
            dbar, del, wirtinger, wirtingerBar] <;> ring }

variable {κ : ℝ} {m : ℂ} {p : ℝ × ℂ}
  {V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}

/-- **The linearised static equations** as a system of Dirac type. -/
theorem staticHessian_eq (g : ℝ → ℂ → ℝ) (hV : DifferentiableAt ℝ V p) :
    staticHessian κ m g V p =
      ∑ i, staticSymbol i (fderiv ℝ V p (staticBasis i)) + staticMass κ m (g p.1) p.2 (V p) := by
  obtain ⟨h0, h1, h2⟩ := staticBasis_apply
  have h3 : HasFDerivAt (fun z => V (p.1, z)) _ p.2 :=
    HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 hV.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
  have h4 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ) (v : ℂ) :
      fderiv ℝ (fun z => L (V (p.1, z))) p.2 v = L (fderiv ℝ V p (0, v)) :=
    congrArg (· v) (L.hasFDerivAt.comp p.2 h3).fderiv
  have hf (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (V (p.1, z)).fst i) p.2 v = (fderiv ℝ V p (0, v)).fst i :=
    h4 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.fstL 2 ℝ _ _)) v
  have hs (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (V (p.1, z)).snd i) p.2 v = (fderiv ℝ V p (0, v)).snd i :=
    h4 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _)) v
  rw [Fin.sum_univ_three, h0, h1, h2]
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [staticHessian, staticMass, staticSymbol, hessian, hessianFirst, hessianSecond,
      adjointLinearised, linearised, bracketFirst, dbar, del, wirtinger, wirtingerBar, hf, hs] <;>
        ring

section Algebra

variable (a b : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))

/-- **The relations of Clifford**. -/
theorem staticSymbol_staticSymbol (i j : Fin 3) :
    staticSymbol i (staticSymbol j a) + staticSymbol j (staticSymbol i a) =
      if i = j then -(2 : ℝ) • a else 0 := by
  fin_cases i <;> fin_cases j <;> refine ext_parts (fun k => ?_) (fun k => ?_) <;> fin_cases k <;>
    simp [staticSymbol] <;> ring_nf <;> simp

theorem inner_staticSymbol (i : Fin 3) :
    inner ℝ (staticSymbol i a) b = -inner ℝ a (staticSymbol i b) := by
  fin_cases i <;>
    simp [staticSymbol, WithLp.prod_inner_apply, PiLp.inner_apply, Complex.inner] <;> ring

/-- The part without derivatives is symmetric. -/
theorem inner_staticMass (g : ℂ → ℝ) (z : ℂ) :
    inner ℝ (staticMass κ m g z a) b = inner ℝ a (staticMass κ m g z b) := by
  simp [staticMass, WithLp.prod_inner_apply, PiLp.inner_apply, Complex.inner, hessian, hessianFirst,
    hessianSecond, adjointLinearised, linearised, bracketFirst, dbar, del, wirtinger, wirtingerBar]
  ring

theorem norm_staticSymbol (i : Fin 3) : ‖staticSymbol i a‖ = ‖a‖ := by
  have h1 : staticSymbol i (staticSymbol i a) = -a := by
    have h2 := staticSymbol_staticSymbol a i i
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h2
    exact smul_right_injective _ (two_ne_zero' ℝ) h2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_staticSymbol, h1,
    inner_neg_right, neg_neg]

/-- The half turn about the line, on the values of a pair. -/
def halfTurn : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (-a.fst, a.snd)
      map_add' := fun a b => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> simp
        ring
      map_smul' := fun c a => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> simp }

theorem staticSymbol_halfTurn (i : Fin 3) : staticSymbol i (halfTurn a) =
    if i = 0 then halfTurn (staticSymbol i a) else -halfTurn (staticSymbol i a) := by
  fin_cases i <;> refine ext_parts (fun k => ?_) (fun k => ?_) <;> fin_cases k <;>
    simp [staticSymbol, halfTurn]

theorem staticMass_halfTurn {g : ℂ → ℝ} (hg : ∀ z, g (-z) = g z) (z : ℂ) :
    staticMass κ m g (-z) (halfTurn a) = halfTurn (staticMass κ m g z a) := by
  have h1 : realConnection g (-z) = -realConnection g z := by
    have h2 := (wirtinger_comp_neg (fun w => (g w : ℂ)) z).2
    simp only [hg] at h2
    rw [realConnection, realConnection, h2]
    ring
  have h2 : profileSection g (-z) = -profileSection g z := by simp [profileSection, hg]
  have h3 : betaSection m g (-z) = betaSection m g z := by simp [betaSection, hg]
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [staticMass, halfTurn, hessian, hessianFirst, hessianSecond, adjointLinearised, linearised,
      bracketFirst, dbar, del, wirtinger, wirtingerBar, h1, h2, h3] <;> ring

end Algebra

/-- **The product rule** for the linearised static equations. -/
theorem norm_staticHessian_smul_sub_le (g : ℝ → ℂ → ℝ) {φ : ℝ × ℂ → ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hV : DifferentiableAt ℝ V p) :
    ‖staticHessian κ m g (fun q => φ q • V q) p - φ p • staticHessian κ m g V p‖ ≤
      3 * ‖fderiv ℝ φ p‖ * ‖V p‖ := by
  obtain ⟨h0, h1, h2⟩ := staticBasis_apply
  have hb (i : Fin 3) : ‖staticBasis i‖ ≤ 1 := by
    fin_cases i <;> simp [h0, h1, h2]
  have h3 (i : Fin 3) : ‖fderiv ℝ φ p (staticBasis i) • staticSymbol i (V p)‖ ≤
      ‖fderiv ℝ φ p‖ * ‖V p‖ := by
    rw [norm_smul, norm_staticSymbol]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ φ p).le_of_opNorm_le_of_le le_rfl (hb i) |>.trans_eq
      (mul_one _)) (norm_nonneg _)
  have h4 : staticHessian κ m g (fun q => φ q • V q) p - φ p • staticHessian κ m g V p =
      ∑ i, fderiv ℝ φ p (staticBasis i) • staticSymbol i (V p) := by
    have h5 (v : ℝ × ℂ) : fderiv ℝ (fun q => φ q • V q) p v =
        φ p • fderiv ℝ V p v + fderiv ℝ φ p v • V p := by
      rw [fderiv_fun_smul hφ hV]
      simp
    rw [staticHessian_eq g (hφ.fun_smul hV), staticHessian_eq g hV]
    simp only [h5, map_add, map_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    abel
  rw [h4]
  refine (norm_sum_le_of_le _ fun i _ => h3 i).trans_eq ?_
  simp
  ring

/-- The linearised static equations do not change under the half turn. -/
theorem IsEquivariant.staticHessian {g : ℝ → ℂ → ℝ} (hg : ∀ t z, g t (-z) = g t z)
    (hV : Differentiable ℝ V) (h : IsEquivariant V) : IsEquivariant (staticHessian κ m g V) := by
  intro t z
  obtain ⟨h0, h1, h2⟩ := staticBasis_apply
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, -q.2)) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (-ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, z) := hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have h4 : HasFDerivAt (fun q : ℝ × ℂ => V (q.1, -q.2)) _ (t, z) :=
    HasFDerivAt.comp (f := fun q : ℝ × ℂ => (q.1, -q.2)) (t, z) (hV (t, -z)).hasFDerivAt h3
  have h5 : HasFDerivAt (fun q : ℝ × ℂ => V (q.1, -q.2)) (halfTurn.comp (fderiv ℝ V (t, z)))
      (t, z) := by
    rw [funext fun q : ℝ × ℂ => h q.1 q.2]
    exact halfTurn.hasFDerivAt.comp (t, z) (hV (t, z)).hasFDerivAt
  have h6 (a : ℝ) (b : ℂ) : fderiv ℝ V (t, -z) (a, -b) = halfTurn (fderiv ℝ V (t, z) (a, b)) :=
    congrArg (· (a, b)) (h4.unique h5)
  have h7 : fderiv ℝ V (t, -z) (1, 0) = halfTurn (fderiv ℝ V (t, z) (1, 0)) := by
    simpa using h6 1 0
  have h8 (b : ℂ) : fderiv ℝ V (t, -z) (0, b) = -halfTurn (fderiv ℝ V (t, z) (0, b)) := by
    rw [← map_neg, ← map_neg, Prod.neg_mk, neg_zero, ← h6, neg_neg]
  change _ = halfTurn _
  rw [staticHessian_eq g (hV (t, -z)), staticHessian_eq g (hV (t, z)), Fin.sum_univ_three,
    Fin.sum_univ_three, h0, h1, h2, h7, h8, h8, show V (t, -z) = halfTurn (V (t, z)) from h t z,
    staticMass_halfTurn _ (hg t), map_neg, map_neg]
  simp [staticSymbol_halfTurn]

end SeibergWitten.ZeroLine
