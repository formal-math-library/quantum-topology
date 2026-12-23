/-
The SO(3) quantum representations at the parameters `A` and `-A`.
-/
import Canon.Lemmas.WRT.SignedSpace
import Canon.WRT.SO3Representation

/-!
# The `SO(3)` quantum representations at `A` and `-A`

The spaces of a Heegaard splitting at `A` and at `-A` are isomorphic so that the operators of links
correspond up to signs (`WRT.HeegaardSplitting.exists_linearEquiv_neg`).  The Chebyshev polynomials
`S_n` with even `n` are even, so the operators of the curves with even colours correspond, and with
them the `SO(3)` quantum representations.

## Main results

* `WRT.exists_linearEquiv_carriesColouredCurves_neg`: the automorphisms that carry coloured curves
  as `f` does correspond.
* `WRT.IsSO3Representation.eq`: there is at most one quantum representation.
* `WRT.IsSO3Representation.exists_neg`: one at `A` gives one at `-A`.
-/

open Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- Chebyshev polynomials of even index are even. -/
private theorem aeval_neg_chebyshevS {B : Type*} [Ring B] [Algebra ℂ B] (x : B) {n : ℕ}
    (hn : Even n) : aeval (-x) (Chebyshev.S ℂ n) = aeval x (Chebyshev.S ℂ n) := by
  have h : ∀ n : ℕ, (Chebyshev.S ℂ n).comp (-X) = (-1) ^ n * Chebyshev.S ℂ n := fun n => by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih₁ ih₂ =>
      push_cast at ih₁ ih₂ ⊢
      rw [Chebyshev.S_add_two, sub_comp, mul_comp, X_comp, ih₂, ih₁]
      ring
  have h' := congrArg (aeval x) (h n)
  rwa [hn.neg_one_pow, one_mul, aeval_comp, map_neg, aeval_X] at h'

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- The space of a splitting at `A` is isomorphic to the one at `-A` so that the vectors of links
correspond up to signs, and the automorphisms that carry coloured curves as `f` does correspond. -/
theorem exists_linearEquiv_carriesColouredCurves_neg (A : ℂˣ) :
    ∃ σ : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ (-A),
      (∀ L, ∃ u : ℤˣ, σ (BHMVSpace.ofLink s ℂ A L) =
        ((u : ℤ) : ℂ) • BHMVSpace.ofLink s ℂ (-A) L) ∧
      ∀ f T, CarriesColouredCurves s (-A) f ((σ.symm.trans T).trans σ) ↔
        CarriesColouredCurves s A f T := by
  obtain ⟨σ, ε₀, ε, hL, hσ⟩ := s.exists_linearEquiv_neg ℂ A
  have h (C : Set F) {n : ℕ} (hn : Even n) :
      aeval (skeinOperator s ℂ (-A) (curveClass oF ℂ (-A) C)) (Chebyshev.S ℂ n) =
        σ.conj (aeval (skeinOperator s ℂ A (curveClass oF ℂ A C)) (Chebyshev.S ℂ n)) := by
    have h' : σ.conjAlgEquiv ℂ (skeinOperator s ℂ A (curveClass oF ℂ A C)) =
      _ • skeinOperator s ℂ (-A) (curveClass oF ℂ (-A) C) := hσ _
    refine Eq.trans ?_ (aeval_algHom_apply (σ.conjAlgEquiv ℂ)
      (skeinOperator s ℂ A (curveClass oF ℂ A C)) (Chebyshev.S ℂ n))
    rw [h']
    rcases Int.units_eq_one_or (ε _) with h | h <;> rw [h]
    · simp
    · simp [aeval_neg_chebyshevS _ hn]
  refine ⟨σ, fun L => ⟨ε₀ L, hL L⟩, fun f T => forall₄_congr fun γ _ n hn => ?_⟩
  rw [h γ hn, h _ hn, ← σ.conj.injective.eq_iff]
  refine Eq.congr_left (LinearMap.ext fun v => ?_)
  simp [LinearEquiv.conj_apply]

variable {s} {r : ℕ} {A : ℂˣ}
  {ρ ρ' : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
    Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- There is at most one `SO(3)` quantum representation. -/
theorem IsSO3Representation.eq (h : IsSO3Representation s r A ρ)
    (h' : IsSO3Representation s r A ρ') : ρ = ρ' := by
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  exact hT.symm.trans ((h'.2.2.2 f T).2 ((h.2.2.2 f T).1 hT))

/-- The `SO(3)` quantum representation at `A` gives the one at `-A`. -/
theorem IsSO3Representation.exists_neg (h : IsSO3Representation s r A ρ) :
    ∃ ρ', IsSO3Representation s r (-A) ρ' := by
  obtain ⟨σ, -, hσ⟩ := exists_linearEquiv_carriesColouredCurves_neg s A
  let e : (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ≃*
      (BHMVSpace s ℂ (-A) ≃ₗ[ℂ] BHMVSpace s ℂ (-A)) :=
    { toFun T := (σ.symm.trans T).trans σ
      invFun T := (σ.trans T).trans σ.symm
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp
      map_mul' _ _ := by ext; simp }
  have he : (Subgroup.center _).map e.toMonoidHom = Subgroup.center _ :=
    Subgroup.ext fun T => Subgroup.mem_map_equiv.trans (MulEquivClass.apply_mem_center_iff e.symm)
  refine ⟨(QuotientGroup.congr _ _ e he).toMonoidHom.comp ρ, h.1, h.2.1,
    by rw [neg_sq]; exact h.2.2.1, fun f T => ?_⟩
  obtain ⟨T, rfl⟩ := e.surjective T
  exact (QuotientGroup.congr _ _ e he).injective.eq_iff.trans ((h.2.2.2 f T).trans (hσ f T).symm)

end WRT

end
