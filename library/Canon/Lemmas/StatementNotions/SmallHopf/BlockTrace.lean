/-
The integral of the small quantum group on the block of a projective object.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular
import Mathlib.LinearAlgebra.Trace

/-!
# The integral on a block

A linear functional on the endomorphisms of a vector space that does not see the order of a product
is a multiple of the trace.  So an integral on the small quantum group is, on a block that is a
matrix algebra, the trace twisted by the square of the antipode.

## Main results

* `StatementNotions.SmallHopf.exists_apply_mul_eq_trace`
-/

open TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

/-- A functional that does not see the order of a product is a multiple of the trace. -/
theorem exists_eq_smul_trace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (φ : Module.End k V →ₗ[k] k) (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    ∃ c : k, φ = c • LinearMap.trace k V := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · exact ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hv
  refine ⟨φ (ψ.smulRight v), LinearMap.ext fun f => ?_⟩
  let b := Module.finBasis k V
  have h1 : f = ∑ i, (b.coord i).smulRight (f (b i)) := LinearMap.ext fun w => by
    conv_lhs => rw [← b.sum_repr w, map_sum]
    simp only [LinearMap.sum_apply, map_smul]
    rfl
  have h2 (χ : Module.Dual k V) (u : V) : φ (χ.smulRight u) = φ (ψ.smulRight v) * χ u := by
    have h3 : χ.smulRight u = ψ.smulRight u * χ.smulRight v := LinearMap.ext fun w => by
      simp [hψ]
    have h4 : χ.smulRight v * ψ.smulRight u = χ u • ψ.smulRight v := LinearMap.ext fun w => by
      simp [smul_smul, mul_comm]
    rw [h3, hφ, h4, map_smul, smul_eq_mul, mul_comm]
  rw [h1, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [h2, LinearMap.smul_apply, LinearMap.trace_smulRight, smul_eq_mul]

/-- **The integral on a block** of a Hopf algebra is the trace twisted by the square of the
antipode, if that is the conjugation by an element `g`. -/
theorem exists_apply_mul_eq_trace_of_conj {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] [AddCommGroup V] [Module k V] [Module.Finite k V] [Nontrivial V]
    {l : H →ₗ[k] k} (hl0 : l ≠ 0) (hl : Hopf.IsRightIntegralOn k l) {g g' : H} (hg : g * g' = 1)
    (hg' : g' * g = 1) (hl' : ∀ a b, l (a * b) = l (g * b * g' * a)) {ρ : H →ₐ[k] Module.End k V}
    (hρ : Function.Surjective ρ) {b : H} (hb : ∀ h, b * h = h * b) (hb1 : ρ b = 1)
    (hb0 : ∀ a, ρ a = 0 → b * a = 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ a, l (b * a) = c * LinearMap.trace k V (ρ (g' * a)) := by
  obtain ⟨s, hs⟩ := ρ.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hρ)
  have hs (f : Module.End k V) : ρ (s f) = f := LinearMap.congr_fun hs f
  let φ : Module.End k V →ₗ[k] k := l ∘ₗ LinearMap.mulLeft k (b * g) ∘ₗ s
  have hφ (a : H) : φ (ρ a) = l (b * g * a) := by
    refine congrArg l (sub_eq_zero.1 ?_)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_sub, hb, mul_assoc,
      hb0 _ (by rw [map_sub, hs, sub_self]), mul_zero]
  obtain ⟨c, hc⟩ := exists_eq_smul_trace φ fun x y => by
    obtain ⟨x, rfl⟩ := hρ x
    obtain ⟨y, rfl⟩ := hρ y
    rw [← map_mul, ← map_mul, hφ, hφ, ← mul_assoc, hl', mul_assoc b, hb, mul_assoc b, hb]
    simp only [mul_assoc]
    rw [← mul_assoc g', hg', one_mul]
  have h1 (a : H) : l (b * a) = c * LinearMap.trace k V (ρ (g' * a)) := by
    refine Eq.trans ?_ (LinearMap.congr_fun hc (ρ (g' * a)))
    rw [hφ, mul_assoc, ← mul_assoc g, hg, one_mul]
  refine ⟨c, ?_, h1⟩
  rintro rfl
  have h2 : b = 0 := (Hopf.mulLeft_apply_bijective hl0 hl).1 (LinearMap.ext fun a => by
    simpa using h1 a)
  rw [h2, map_zero] at hb1
  exact zero_ne_one hb1

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The integral on the block** is the trace twisted by the square of the antipode. -/
theorem exists_apply_mul_eq_trace {l : SmallHopf G q →ₗ[ℂ] ℂ} (hl0 : l ≠ 0)
    (hl : Hopf.IsRightIntegralOn ℂ l)
    (hl' : ∀ a b, l (a * b) = l (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ b) * a))
    {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q, HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) =
      K G q μ * h * K G q (-μ)) {L : FreeLusztigRep G ℂ q} [Nontrivial L.obj.V]
    (hL : Function.Surjective (rep L)) {b : SmallHopf G q} (hb : ∀ h, b * h = h * b)
    (hb1 : rep L b = 1) (hb0 : ∀ a, rep L a = 0 → b * a = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, l (b * a) = c * LinearMap.trace ℂ _ (rep L (K G q (-μ) * a)) :=
  exists_apply_mul_eq_trace_of_conj hl0 hl (K_mul_K_neg μ)
    (by simpa only [neg_neg] using K_mul_K_neg (G := G) (q := q) (-μ))
    (fun a b => by rw [hl', hμ]) hL hb hb1 hb0

end StatementNotions.SmallHopf

end
