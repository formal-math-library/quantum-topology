/-
The commutators of bilinear series in the two logarithms with the currents.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.JetShift
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PolyJet
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepPair

/-!
# Bilinear series in the two logarithms and the currents

A finite sum `∑ κ_{m,q} t_{i,m} t'_{j,q}` of products of the coefficients of the two logarithms has
commutators with the coefficients of a current given by the Taylor coefficients of the polynomial
`∑ κ_{m,q} c_m(z) t'_{j,q}`; this passes to locally uniform limits.
-/

noncomputable section

open Filter Topology Finset Polynomial

namespace QuantumGroup.GTL

section Limit

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {B : Type*} [NormedCommRing B]
  [NormedAlgebra ℂ B] [CompleteSpace B] [FiniteDimensional ℂ B] {ι : B →ₐ[ℂ] A} {x : ℕ → A}
  {K : ℕ} {p : ℂ}

/-- Commutators given by Taylor coefficients pass to locally uniform limits. -/
theorem commutator_of_tendsto {Λ : ℕ → B} {Λ₀ : B} {h : ℕ → ℂ → B} {h₀ : ℂ → B} {U : Set ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hh : ∀ N, ∀ z ∈ U, AnalyticAt ℂ (h N) z)
    (hlim : TendstoLocallyUniformlyOn h h₀ atTop U) (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    (hc : ∀ N l, ι (Λ N) * x l = x l * ι (Λ N) + ∑ n ∈ range K, x (l + n) * ι (jet (h N) p n))
    (l : ℕ) : ι Λ₀ * x l = x l * ι Λ₀ + ∑ n ∈ range K, x (l + n) * ι (jet h₀ p n) := by
  have hι : Continuous ι := ι.toLinearMap.continuous_of_finiteDimensional
  refine tendsto_nhds_unique (((hι.tendsto _).comp hΛ).mul_const (x l)) ?_
  refine Tendsto.congr (fun N => (hc N l).symm) ?_
  exact (((hι.tendsto _).comp hΛ).const_mul (x l)).add (tendsto_finsetSum _ fun n _ =>
    ((hι.tendsto _).comp (tendsto_jet hU hlim hh hp n)).const_mul (x (l + n)))

end Limit

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ}

/-- **The commutator of a finite bilinear sum** with the coefficients of a current. -/
theorem RepPair.sum_log_commutator {b : Bool} (hb : IsPoleBound (π.rep b) (P b) K) (ε : Bool)
    (i j k : I) {p : ℂ} (hp : p ∈ P b k) (S : Finset (ℕ × ℕ)) (κ : ℕ × ℕ → ℂ) (l : ℕ) :
    π.cartan.val (∑ x ∈ S, κ x • (π.log b i x.1 * π.log (!b) j x.2)) *
        xPart (π.rep b) (P b) K ε k p l =
      xPart (π.rep b) (P b) K ε k p l *
          π.cartan.val (∑ x ∈ S, κ x • (π.log b i x.1 * π.log (!b) j x.2)) +
        ∑ n ∈ range K, xPart (π.rep b) (P b) K ε k p (l + n) *
          π.cartan.val (jet (fun z => ∑ x ∈ S,
            (κ x * (cPoly (Yangian.sgn ε * shift C ħ i k) x.1).eval z) • π.log (!b) j x.2) p n) := by
  have hjet : ∀ n, jet (fun z => ∑ x ∈ S,
      (κ x * (cPoly (Yangian.sgn ε * shift C ħ i k) x.1).eval z) • π.log (!b) j x.2) p n =
        ∑ x ∈ S, (κ x * (taylor p (cPoly (Yangian.sgn ε * shift C ħ i k) x.1)).coeff n) •
          π.log (!b) j x.2 := by
    intro n
    have ha : ∀ (f : ℂ[X]) (v : π.cartan), AnalyticAt ℂ (fun z => f.eval z • v) p := fun f v =>
      f.differentiable.analyticAt p |>.fun_smul analyticAt_const
    simp only [mul_smul]
    rw [jet_sum _ fun x _ => (ha _ _).fun_const_smul]
    exact sum_congr rfl fun x _ => by rw [jet_smul (ha _ _), jet_eval_smul]
  simp only [hjet, map_sum, map_smul, map_mul, Subalgebra.coe_val, sum_mul, mul_sum,
    smul_mul_assoc, mul_smul_comm]
  rw [sum_comm (s := range K), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hcross := π.log_commute (!b) ε j k x.2 (interp (P b k) K p l)
  simp only [Bool.not_not] at hcross
  change Commute _ (xPart (π.rep b) (P b) K ε k p l) at hcross
  rw [mul_assoc, hcross.eq, ← mul_assoc]
  simp only [xPart, part]
  rw [π.log_commutator, (hb ε k).evalSeq_mul_interp hp]
  simp only [add_mul, sum_mul, mul_assoc, smul_add, smul_sum, smul_mul_assoc, smul_smul, part]

end QuantumGroup.GTL
