/-
A functional whose Laplacian is a multiple of its image under the de Rham operator of the boundary.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.DiscModel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage

/-!
# Linear functionals of a boundary field and pairs of residual coordinates

For a linear functional `φ` of the one-forms on the `A`-part of the boundary and numbers `κ r` the
Laplacian and the de Rham operator of the boundary take the functional
`φ(𝔸) + i ħ⁻¹ ∑ r, (-1) ^ (n deg r) κ r z⁺ r z r φ(d𝔸)` to multiples of `φ(d𝔸)`.

## Main definitions

* `BVBFV.LinearFunctional.mixed`: this functional.

## Main results

* `BVBFV.LinearFunctional.boundaryDeRhamOperator_mixed`: the de Rham operator.
* `BVBFV.LinearFunctional.residualLaplacian_mixed`: the Laplacian.
* `BVBFV.LinearFunctional.exists_derivative_ne_zero`: on the disc some `φ(d𝔸)` is not zero.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

namespace BVBFV.LinearFunctional

variable {n : ℕ} {P : PolarisedManifold n}

/-- The differential of a function on the `A`-part of the boundary. -/
def derivative (α : sideForms n P.N P.aPart 0) : sideForms n P.N P.aPart 1 :=
  ⟨Manifold.extDeriv (𝓡 n) α.1, extDeriv_mem_sideForms P.isClopen_aPart.1 α⟩

/-- On the disc not every function on the circle has differential zero. -/
theorem exists_derivative_ne_zero :
    ∃ (φ : sideForms 1 DiscModel.disc.N DiscModel.disc.aPart 1 →ₗ[ℝ] ℝ)
      (α : sideForms 1 DiscModel.disc.N DiscModel.disc.aPart 0), φ (derivative α) ≠ 0 := by
  by_contra! H
  let α : sideForms 1 DiscModel.disc.N DiscModel.disc.aPart 0 :=
    ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0)
        (DiscModel.height y),
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 DiscModel.contMDiff_height,
      fun _ hy => absurd (Set.mem_univ _) hy⟩
  have hd : Manifold.extDeriv (𝓡 1) α.1 = 0 := funext fun y =>
    ContinuousAlternatingMap.ext fun v => H
      { toFun := fun β => β.1 y v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } α
  have : PreconnectedSpace DiscModel.disc.N := inferInstanceAs (PreconnectedSpace Circle)
  have h : DiscModel.height (Circle.exp 0) = DiscModel.height (Circle.exp (Real.pi / 2)) :=
    Manifold.eq_of_extDeriv_eq_zero α.2.1 hd _ _
  rw [DiscModel.height_exp, DiscModel.height_exp, Real.sin_zero, Real.sin_pi_div_two] at h
  exact zero_ne_one h

variable {gf : GaugeFixing P} (c : ResidualBases gf) (φ : sideForms n P.N P.aPart 1 →ₗ[ℝ] ℝ)

/-- The value `φ(𝔸)` on a one-form `𝔸`. -/
def formValue : (c.gaugeData.variables Unit).Point → ℝ
  | ⟨Sum.inr (true, ⟨[_], _⟩, 1), α⟩ => φ α
  | _ => 0

/-- The value `φ(d𝔸)` on a function `𝔸`. -/
def functionValue : (c.gaugeData.variables Unit).Point → ℝ
  | ⟨Sum.inr (true, ⟨[_], _⟩, 0), α⟩ => φ (derivative α)
  | _ => 0

open Classical in
/-- The value `∑ r, κ r z⁺ r z r` on a pair of residual variables. -/
def pairValue (κ : c.gaugeData.Res → ℝ) : (c.gaugeData.variables Unit).Point →
    (c.gaugeData.variables Unit).Point → ℝ
  | ⟨Sum.inl (false, _, r), a⟩, ⟨Sum.inl (true, _, r'), b⟩ =>
      if r = r' then κ r * (show ℝ from a) * (show ℝ from b) else 0
  | _, _ => 0

/-- The functional `φ(𝔸) + i ħ⁻¹ ∑ r, (-1) ^ (n deg r) κ r z⁺ r z r φ(d𝔸)`. -/
def mixed (κ : c.gaugeData.Res → ℝ) : List (c.gaugeData.variables Unit).Point → StateRing
  | [x] => constantCoefficient (formValue c φ x : ℝ) 0
  | [x, y, z] => constantCoefficient (Complex.I * (pairValue c
      (fun r => (-1) ^ (n * c.gaugeData.deg r) * κ r) x y * functionValue c φ z : ℝ)) (-1)
  | _ => 0

/-- The functional `a ħᵉ φ(d𝔸)`. -/
def exact (a : ℂ) (e : ℤ) : List (c.gaugeData.variables Unit).Point → StateRing
  | [x] => constantCoefficient (a * functionValue c φ x) e
  | _ => 0

variable {c}

/-- Multiples of the functional. -/
theorem constantCoefficient_mul_exact (a b : ℂ) (d e : ℤ)
    (l : List (c.gaugeData.variables Unit).Point) :
    constantCoefficient a d * exact c φ b e l = exact c φ (a * b) (d + e) l := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact mul_zero _
  · exact (constantCoefficient_mul _ _ _ _).trans (congrArg (constantCoefficient · _)
      (mul_assoc _ _ _).symm)
  · exact mul_zero _

/-- Sums of multiples of the functional. -/
theorem exact_add (a b : ℂ) (e : ℤ) (l : List (c.gaugeData.variables Unit).Point) :
    exact c φ a e l + exact c φ b e l = exact c φ (a + b) e l := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact add_zero _
  · simp [exact, constantCoefficient, hbarMonomial, add_mul]
  · exact add_zero _

/-- The functional is zero exactly if its constant is or `φ` vanishes on exact forms. -/
theorem exact_eq_zero_iff (a : ℂ) (e : ℤ) :
    (∀ l, exact c φ a e l = 0) ↔ a = 0 ∨ ∀ α, φ (derivative α) = 0 := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun ha α => ?_, fun h l => ?_⟩
  · have h1 := congrArg (fun a => (PowerSeries.coeff 0 a).coeff e)
      (h [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩])
    rw [exact, coeff_coeff_constantCoefficient, if_pos ⟨rfl, rfl⟩, map_zero] at h1
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ha)
  · rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · rfl
    · have h1 : a * functionValue c φ x = 0 := by
        rcases h with rfl | h
        · exact zero_mul _
        · rcases x with ⟨i | ⟨_ | _, ⟨_ | ⟨i, _ | ⟨j, I⟩⟩, hI⟩, _ | q⟩, α⟩
          all_goals try exact mul_zero a
          exact mul_eq_zero_of_right a (Complex.ofReal_eq_zero.2 (h α))
      rw [exact, h1]
      simp [constantCoefficient, hbarMonomial]
    · rfl

/-- The differential of a field goes over to `φ`, with the sign of a field of degree one. -/
theorem sum_boundaryDifferential (x : (c.gaugeData.variables Unit).Point) :
    ((boundaryDifferential c.gaugeData x).map (formValue c φ)).sum = -functionValue c φ x := by
  rcases x with ⟨i | ⟨_ | _, ⟨_ | ⟨i, _ | ⟨j, I⟩⟩, hI⟩, _ | q⟩, α⟩
  all_goals try exact absurd rfl hI
  all_goals try (simp [boundaryDifferential, formValue, functionValue]; done)
  rw [boundaryDifferential, List.map_singleton, List.sum_singleton]
  refine (congrArg φ (a₂ := -derivative α) (Subtype.ext (funext fun y => ?_))).trans (map_neg φ _)
  refine (signedDerivative_apply (n := n) P.isClopen_aPart.1 _ _ y).trans ?_
  simp [compositeDegree, derivative]

variable (κ : c.gaugeData.Res → ℝ)

/-- Beside other fields the functional does not see a differential. -/
theorem boundaryDeRhamAux_mixed :
    ∀ (l pre : List (c.gaugeData.variables Unit).Point), pre.length + l.length ≠ 1 →
      boundaryDeRhamAux c.gaugeData (mixed c φ κ) pre l = 0
  | [], _, _ => rfl
  | x :: l, pre, h => by
    rw [boundaryDeRhamAux, boundaryDeRhamAux_mixed l (pre ++ [x]) (by
      simpa [add_assoc, add_comm 1] using h), add_zero]
    refine mul_eq_zero_of_right _ (List.sum_eq_zero fun t ht => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    have hy1 : functionValue c φ y = 0 ∧
        ∀ κ' z, pairValue c κ' y z = 0 ∧ pairValue c κ' z y = 0 := by
      rcases x with ⟨i | ⟨inA, I, q⟩, α⟩
      · exact absurd hy List.not_mem_nil
      · obtain rfl := List.mem_singleton.1 hy
        refine ⟨by simp [functionValue], fun κ' z => ⟨rfl, ?_⟩⟩
        rcases z with ⟨⟨_ | _, i⟩ | i, b⟩ <;> rfl
    rcases pre with _ | ⟨a, _ | ⟨b, _ | ⟨d, pre⟩⟩⟩ <;>
      rcases l with _ | ⟨a', _ | ⟨b', _ | ⟨d', l⟩⟩⟩ <;>
        simp [mixed, hy1, constantCoefficient, hbarMonomial] at h ⊢

/-- **The de Rham operator of the boundary** takes the functional to `(-1) ^ n i ħ φ(d𝔸)`. -/
theorem boundaryDeRhamOperator_mixed :
    boundaryDeRhamOperator c.gaugeData (mixed c φ κ) =
      exact c φ (-((-1) ^ (n + 1) * Complex.I)) 1 := by
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact mul_zero _
  · have hd : boundaryDeRhamAux c.gaugeData (mixed c φ κ) [] [x] =
        constantCoefficient (-functionValue c φ x : ℝ) 0 := by
      rw [boundaryDeRhamAux, boundaryDeRhamAux, add_zero, ← sum_boundaryDifferential]
      rcases x with ⟨i | c, α⟩
      · simp [boundaryDifferential, constantCoefficient, hbarMonomial]
      · simp [boundaryDifferential, mixed, koszulSign, GradedSpace.listDegree]
    rw [boundaryDeRhamOperator, hd, constantCoefficient_mul]
    simp [exact]
  · exact mul_eq_zero_of_right _ (boundaryDeRhamAux_mixed φ κ _ [] (by simp))

/-- **The Laplacian** takes the functional to `(-1) ^ (n + 1) i ħ⁻¹ (∑ r, κ r) φ(d𝔸)`. -/
theorem residualLaplacian_mixed :
    residualLaplacian c.gaugeData (mixed c φ κ) =
      exact c φ ((-1) ^ (n + 1) * Complex.I * (∑ r, κ r : ℝ)) (-1) := by
  funext l
  rw [residualLaplacian, Fintype.sum_unique]
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact Finset.sum_eq_zero fun r _ => mul_zero _
  · have key : ∀ r, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg r : ℤ))) *
        mixed c φ κ [residualPoint c.gaugeData false () r, residualPoint c.gaugeData true () r, x] =
          constantCoefficient ((-1) ^ (n + 1) * Complex.I * (κ r * functionValue c φ x : ℝ))
            (-1) := by
      intro r
      have hv : mixed c φ κ [residualPoint c.gaugeData false () r,
          residualPoint c.gaugeData true () r, x] = constantCoefficient (Complex.I *
            ((-1) ^ (n * c.gaugeData.deg r) * κ r * functionValue c φ x : ℝ)) (-1) := by
        simp [mixed, pairValue, residualPoint]
      rw [hv, koszulSign, one_mul, show (1 + (n : ℤ) * (1 - (c.gaugeData.deg r : ℤ))) =
        ((n + 1 : ℕ) : ℤ) - ((n * c.gaugeData.deg r : ℕ) : ℤ) by push_cast; ring,
        Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast]
      rcases Nat.even_or_odd (n * c.gaugeData.deg r) with h | h <;>
        rcases Nat.even_or_odd (n + 1) with h' | h' <;>
          simp [h.neg_one_pow, h'.neg_one_pow, constantCoefficient, hbarMonomial]
    refine (Finset.sum_congr rfl fun r _ => key r).trans ?_
    simp only [exact, constantCoefficient, ← map_sum, ← hbarMonomial_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  · exact Finset.sum_eq_zero fun r _ => mul_zero _

end BVBFV.LinearFunctional
