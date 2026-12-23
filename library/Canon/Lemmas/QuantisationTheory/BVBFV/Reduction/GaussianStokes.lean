/-
Integration by parts for Gaussian averages of formal series.
-/
import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Value
import Canon.Lemmas.LinearAlgebra.GradedInverse
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Order
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExponent

/-!
# Gaussian integration by parts

For a nondegenerate graded symmetric matrix `q` the truncated Gaussian average of the derivative
of `g` along a line plus the product of `g` with the derivative of the exponent is one term, the
last contraction of the derivative.  With `ħ` formal this is Stokes' theorem for fibre integrals.

## Main definitions

* `QuantisationTheory.BVBFV.truncatedExpectation`: the first terms of the Gaussian average.

## Main results

* `QuantisationTheory.BVBFV.truncatedExpectation_stokes`: integration by parts.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The coefficient of the `j`-fold contraction. -/
def wickCoefficient (j : ℕ) : StateRing :=
  constantCoefficient ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j

/-- `(i/ħ) 2 (j + 1)` times the coefficient of one contraction more is minus the coefficient. -/
theorem wickCoefficient_succ (j : ℕ) :
    wickCoefficient (j + 1) * ((2 * (j + 1) : ℕ) : StateRing) *
        constantCoefficient Complex.I (-1) = -wickCoefficient j := by
  have h : ((2 * (j + 1) : ℕ) : StateRing) = constantCoefficient ((2 * (j + 1) : ℕ) : ℂ) 0 := by
    rw [constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one, map_natCast,
      map_natCast]
  have hmul : ∀ (c d : ℂ) (x y : ℤ), constantCoefficient c x * constantCoefficient d y =
      constantCoefficient (c * d) (x + y) := fun c d x y => by
    simp only [constantCoefficient, hbarMonomial, ← map_mul, LaurentPolynomial.T_add]
    exact congrArg _ (by rw [mul_mul_mul_comm, ← map_mul])
  rw [h, wickCoefficient, wickCoefficient, hmul, hmul,
    show -constantCoefficient ((Complex.I / 2) ^ j / (j.factorial : ℂ)) (j : ℤ) =
      constantCoefficient (-((Complex.I / 2) ^ j / (j.factorial : ℂ))) j by
      simp [constantCoefficient, hbarMonomial]]
  refine congrArg₂ constantCoefficient ?_ (by push_cast; ring)
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination (Complex.I ^ j * (j.factorial : ℂ)⁻¹ * (1 / 2) ^ j) * Complex.I_mul_I

variable {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {G : GradedSpace.{0}}
  {g : List (G.prod (lineSpace de)).Point → StateRing}

/-- A line with the coefficient one. -/
abbrev unitLine (de : Fin m → ℤ) (G : GradedSpace.{0}) (r : Fin m) :
    (G.prod (lineSpace de)).Point :=
  ⟨Sum.inr r, (1 : ℝ)⟩

/-- A parameter as a vector of parameters and lines. -/
abbrev parameter (de : Fin m → ℤ) (G : GradedSpace.{0}) (x : G.Point) :
    (G.prod (lineSpace de)).Point :=
  ⟨Sum.inl x.1, x.2⟩

/-- The first `N` terms of the Gaussian average. -/
def truncatedExpectation (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (G : GradedSpace.{0})
    (N : ℕ) (g : List (G.prod (lineSpace de)).Point → StateRing) : List G.Point → StateRing :=
  fun l => ∑ j ∈ Finset.range N,
    wickCoefficient j * (seriesContraction de q G)^[j] g (l.map (parameter de G))

theorem seriesContraction_eq_sum :
    seriesContraction de q G g = ∑ r, ∑ s, algebraMap ℝ StateRing (q⁻¹ r s) •
      insertion (unitLine de G s) (insertion (unitLine de G r) g) := by
  funext l
  simp only [seriesContraction, Finset.sum_apply, Algebra.smul_def]
  rfl

/-- A contraction is linear. -/
theorem seriesContraction_add (g h : List (G.prod (lineSpace de)).Point → StateRing) :
    seriesContraction de q G (g + h) = seriesContraction de q G g + seriesContraction de q G h := by
  funext l
  simp only [seriesContraction, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem seriesContraction_smul (c : StateRing)
    (g : List (G.prod (lineSpace de)).Point → StateRing) :
    seriesContraction de q G (c • g) = c • seriesContraction de q G g := by
  funext l
  simp only [seriesContraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]

theorem iterate_seriesContraction_add (g h : List (G.prod (lineSpace de)).Point → StateRing)
    (j : ℕ) : (seriesContraction de q G)^[j] (g + h) =
      (seriesContraction de q G)^[j] g + (seriesContraction de q G)^[j] h := by
  induction j generalizing g h with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, seriesContraction_add, ih]

theorem iterate_seriesContraction_smul (c : StateRing)
    (g : List (G.prod (lineSpace de)).Point → StateRing) (j : ℕ) :
    (seriesContraction de q G)^[j] (c • g) = c • (seriesContraction de q G)^[j] g := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, seriesContraction_smul, ih]

/-- A contraction keeps the formal functionals. -/
theorem seriesContraction_mem
    (hg : g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) :
    seriesContraction de q G g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing := by
  rw [seriesContraction_eq_sum]
  exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (insertion_mem (insertion_mem hg _) _)

variable (hdet : q.det ≠ 0) (hdeg : ∀ r s, de r + de s ≠ 0 → q r s = 0)

include hdet hdeg in
/-- A derivative commutes with a contraction. -/
theorem seriesContraction_insertion
    (hg : g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) (x : (G.prod (lineSpace de)).Point) :
    seriesContraction de q G (insertion (x) g) =
      insertion (x) (seriesContraction de q G g) := by
  funext l
  simp only [seriesContraction, insertion]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : q⁻¹ r s = 0
  · rw [h, zero_smul, zero_smul]
  refine congrArg _ ?_
  have hrs : de r + de s = 0 :=
    degree_add_eq_zero_of_inv_ne_zero hdet (fun a b hab => by_contra fun h' => hab (hdeg a b h')) h
  rw [show g (unitLine de G r :: unitLine de G s :: x :: l) =
      koszulSign StateRing (de s) ((G.prod (lineSpace de)).degree x.1) *
        g (unitLine de G r :: x :: unitLine de G s :: l) from
      hg.2.2 [unitLine de G r] l (unitLine de G s) (x),
    show g (unitLine de G r :: x :: unitLine de G s :: l) =
      koszulSign StateRing (de r) ((G.prod (lineSpace de)).degree x.1) *
        g (x :: unitLine de G r :: unitLine de G s :: l) from
      hg.2.2 [] (unitLine de G s :: l) (unitLine de G r) (x),
    ← mul_assoc, ← koszulSign_add_left, add_comm, hrs, koszulSign_zero_left, one_mul]

include hdet hdeg in
theorem iterate_seriesContraction_insertion
    (hg : g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) (x : (G.prod (lineSpace de)).Point) (j : ℕ) :
    (seriesContraction de q G)^[j] (insertion (x) g) =
      insertion (x) ((seriesContraction de q G)^[j] g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, seriesContraction_insertion hdet hdeg hg,
      ih (seriesContraction_mem hg), Function.iterate_succ_apply]

/-- The derivative of the exponent along a line, on one vector. -/
theorem insertion_seriesQuadratic_line (r a : Fin m) :
    insertion (unitLine de G r) (seriesQuadratic de q G) [unitLine de G a] =
      algebraMap ℝ StateRing (q r a) * constantCoefficient Complex.I (-1) := by
  have h : algebraMap ℝ StateRing (q r a) = constantCoefficient (q r a : ℂ) 0 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ StateRing, PowerSeries.algebraMap_apply,
      constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one]
    rfl
  rw [h, constantCoefficient, constantCoefficient, ← map_mul]
  show PowerSeries.C _ = _
  refine congrArg _ ?_
  rw [hbarMonomial, hbarMonomial, hbarMonomial, mul_mul_mul_comm, ← map_mul,
    ← LaurentPolynomial.T_add, zero_add]
  congr 2
  simp [mul_comm]

/-- The derivative of the exponent is linear. -/
theorem insertion_insertion_seriesQuadratic (r : Fin m) (x : (G.prod (lineSpace de)).Point) :
    insertion x (insertion (unitLine de G r) (seriesQuadratic de q G)) =
      insertion (unitLine de G r) (seriesQuadratic de q G) [x] • one := by
  funext l
  rcases l with _ | ⟨y, l⟩
  · simp [insertion, one]
  · refine Eq.trans ?_ (smul_zero (insertion (unitLine de G r) (seriesQuadratic de q G) [x])).symm
    obtain ⟨x | x, v⟩ := x <;> rfl

variable (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r)

/-- The product with the derivative of the exponent on two lines of opposite degrees. -/
theorem mul_derivative_pair (r a b : Fin m) (hd : de b + de a = 0)
    (l : List (G.prod (lineSpace de)).Point) :
    mul (insertion (unitLine de G r) (seriesQuadratic de q G)) g
        (unitLine de G a :: unitLine de G b :: l) =
      algebraMap ℝ StateRing (q r a) * constantCoefficient Complex.I (-1) *
          g (unitLine de G b :: l) +
        (algebraMap ℝ StateRing (koszulSign ℝ (de a) (de b)) *
            (algebraMap ℝ StateRing (q r b) * constantCoefficient Complex.I (-1)) *
            g (unitLine de G a :: l) +
          mul (insertion (unitLine de G r) (seriesQuadratic de q G))
            (fun k => g (unitLine de G a :: unitLine de G b :: k)) l) := by
  rw [mul_cons, insertion_insertion_seriesQuadratic, BVBFV.smul_mul', one_mul', mul_cons,
    insertion_twist, insertion_insertion_seriesQuadratic, twist_twist]
  show _ + (mul (koszulSign StateRing (de a) (de b) • twist (de a) _) _ l + _) = _
  rw [show (G.prod (lineSpace de)).degree (unitLine de G b).1 +
    (G.prod (lineSpace de)).degree (unitLine de G a).1 = 0 from hd, twist_zero]
  rw [insertion_seriesQuadratic_line, insertion_seriesQuadratic_line, BVBFV.smul_mul']
  have ht : twist (de a) ((algebraMap ℝ StateRing (q r b) * constantCoefficient Complex.I (-1)) •
      (one : List (G.prod (lineSpace de)).Point → StateRing)) = (algebraMap ℝ StateRing (q r b) * constantCoefficient Complex.I (-1)) • one := by
    funext k
    rcases k with _ | ⟨y, k⟩ <;> simp [twist, one, GradedSpace.listDegree]
  rw [ht, BVBFV.smul_mul', one_mul', show koszulSign StateRing (de a) (de b) = algebraMap ℝ StateRing (koszulSign ℝ (de a) (de b))
    by rw [koszulSign, koszulSign, map_intCast]]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show insertion (unitLine de G b) (insertion (unitLine de G a) g) =
    fun k => g (unitLine de G a :: unitLine de G b :: k) from rfl]
  simp only [insertion, mul_assoc]

include hdet hdeg hsymm in
/-- **One contraction of a product with the derivative of the exponent.** -/
theorem seriesContraction_mul_derivative (r : Fin m) :
    seriesContraction de q G
        (mul (insertion (unitLine de G r) (seriesQuadratic de q G)) g) =
      (2 * constantCoefficient Complex.I (-1)) • insertion (unitLine de G r) g +
        mul (insertion (unitLine de G r) (seriesQuadratic de q G))
          (seriesContraction de q G g) := by
  set ψ := insertion (unitLine de G r) (seriesQuadratic de q G) with hψ
  set u := constantCoefficient Complex.I (-1) with hu
  set L := algebraMap ℝ StateRing
  have hz : ∀ a b, q⁻¹ a b ≠ 0 → de a + de b = 0 := fun a b h =>
    degree_add_eq_zero_of_inv_ne_zero hdet (fun a b hab => by_contra fun h' => hab (hdeg a b h')) h
  have hsum : ∀ b, ∑ a, q r a * q⁻¹ a b = if r = b then 1 else 0 := fun b => by
    rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv q (Ne.isUnit hdet), Matrix.mul_apply]
  have hflip : ∀ a b, koszulSign ℝ (de a) (de b) * q⁻¹ a b = q⁻¹ b a := fun a b =>
    (inv_apply_symm hdet (fun c d hcd => by
      rw [show de c + de d = 0 from by_contra fun h' => hcd (hdeg c d h')]; exact Even.zero)
      hsymm a b).symm
  funext l
  have hterm : ∀ a b, q⁻¹ a b • mul ψ g (unitLine de G a :: unitLine de G b :: l) =
      (L (q r a * q⁻¹ a b) * u * g (unitLine de G b :: l) +
        L (q r b * q⁻¹ b a) * u * g (unitLine de G a :: l)) +
        L (q⁻¹ a b) * mul ψ (fun k => g (unitLine de G a :: unitLine de G b :: k)) l := by
    intro a b
    rw [Algebra.smul_def]
    by_cases hab : q⁻¹ a b = 0
    · have hba : q⁻¹ b a = 0 := by rw [← hflip a b, hab, mul_zero]
      simp only [hab, hba, mul_zero, map_zero, zero_mul, add_zero, L]
    rw [hψ, hu, mul_derivative_pair r a b (by rw [add_comm]; exact hz a b hab) l, ← hflip a b,
      map_mul, map_mul, map_mul]
    ring
  show ∑ a, ∑ b, q⁻¹ a b • mul ψ g (unitLine de G a :: unitLine de G b :: l) = _
  simp only [hterm, Finset.sum_add_distrib]
  have hfirst : ∑ a, ∑ b, L (q r a * q⁻¹ a b) * u * g (unitLine de G b :: l) =
      u * g (unitLine de G r :: l) := by
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.sum_mul, ← map_sum, hsum]
    rw [Finset.sum_eq_single r (fun b _ hb => by rw [if_neg (Ne.symm hb), map_zero, zero_mul])
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl, map_one, one_mul]
  rw [Finset.sum_comm (f := fun a b => L (q r b * q⁻¹ b a) * u * g (unitLine de G a :: l)),
    hfirst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, seriesContraction_eq_sum]
  simp only [mul_finset_sum', BVBFV.mul_smul', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [two_mul, add_mul]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => rfl)

include hdet hdeg hsymm in
theorem iterate_seriesContraction_mul_derivative
    (hg : g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) (r : Fin m) (j : ℕ) :
    (seriesContraction de q G)^[j + 1]
        (mul (insertion (unitLine de G r) (seriesQuadratic de q G)) g) =
      (((2 * (j + 1) : ℕ) : StateRing) * constantCoefficient Complex.I (-1)) •
          (seriesContraction de q G)^[j] (insertion (unitLine de G r) g) +
        mul (insertion (unitLine de G r) (seriesQuadratic de q G))
          ((seriesContraction de q G)^[j + 1] g) := by
  induction j generalizing g with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id,
      seriesContraction_mul_derivative hdet hdeg hsymm, mul_one, Nat.cast_ofNat]
  | succ j ih =>
    rw [Function.iterate_succ_apply, seriesContraction_mul_derivative hdet hdeg hsymm,
      iterate_seriesContraction_add, iterate_seriesContraction_smul, ih (seriesContraction_mem hg),
      ← seriesContraction_insertion hdet hdeg hg, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply, ← add_assoc, ← add_smul]
    congr 2
    push_cast; ring

include hdet hdeg hsymm in
/-- **Integration by parts**: only the last contraction remains. -/
theorem truncatedExpectation_stokes
    (hg : g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) (r : Fin m) (N : ℕ)
    (l : List G.Point) :
    truncatedExpectation de q G (N + 1) (insertion (unitLine de G r) g +
        mul (insertion (unitLine de G r) (seriesQuadratic de q G)) g) l =
      wickCoefficient N *
        (seriesContraction de q G)^[N] (insertion (unitLine de G r) g)
          (l.map (parameter de G)) := by
  have hψ : ∀ h : List (G.prod (lineSpace de)).Point → StateRing,
      mul (insertion (unitLine de G r) (seriesQuadratic de q G)) h (l.map (parameter de G)) = 0 := by
    intro h
    rw [mul_comp_map (parameter de G) (fun _ => rfl),
      show (fun k : List G.Point => insertion (unitLine de G r) (seriesQuadratic de q G)
        (k.map (parameter de G))) = 0 from funext fun k => by
          rcases k with _ | ⟨x, _ | ⟨y, k⟩⟩ <;> rfl, zero_mul']
    rfl
  induction N with
  | zero =>
    simp [truncatedExpectation, hψ]
  | succ N ih =>
    rw [truncatedExpectation, Finset.sum_range_succ]
    refine (congrArg (· + _) ih).trans ?_
    rw [iterate_seriesContraction_add, iterate_seriesContraction_mul_derivative hdet hdeg hsymm hg,
      Pi.add_apply, Pi.add_apply, Pi.smul_apply, hψ, add_zero, smul_eq_mul, mul_add,
      ← mul_assoc, ← mul_assoc, wickCoefficient_succ]
    ring

end QuantisationTheory.BVBFV
