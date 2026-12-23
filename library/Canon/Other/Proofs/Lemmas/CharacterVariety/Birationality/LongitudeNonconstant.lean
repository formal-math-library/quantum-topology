import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.APolynomial
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.NearHolonomy

/-!
# The longitude on a curve of characters through a parabolic representation

A null-homologous longitude is trivial in the abelianised group. Near a representation
that is parabolic of non-zero shape on the peripheral pair its eigenvalue is not one, so neither
is it on a curve of representations that carries those nearby.

## Main results

* `Canon.IsSeifertFramed.abelianization_longitudeClass_eq_one`
* `Canon.CharacterVariety.exists_longitude_ne_one`
-/

noncomputable section

open Complex Matrix Filter Topology Polynomial
open scoped MatrixGroups Manifold

namespace Canon

/-- In a Seifert-framed tube the longitude is trivial in the abelianised group. -/
theorem IsSeifertFramed.abelianization_longitudeClass_eq_one {τ : SolidTorus → SphereThree}
    (hS : IsSeifertFramed τ) (hτ : IsTube τ) : Abelianization.of hτ.longitudeClass = 1 := by
  obtain ⟨_, hnull⟩ := hS
  exact hnull

namespace CharacterVariety

variable {G : Type*} [Group G] {μ lam : G}

/-- On a curve that carries the irreducible representations near a parabolic one of non-zero shape
the eigenvalue of the longitude is somewhere not one. -/
theorem exists_longitude_ne_one {P : ℂ[X][X]} {S : Finset ℂ} {ρ : ℂ × ℂ → G →* SL(2, ℂ)}
    {ell : ℂ × ℂ → ℂ}
    (hpt : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      (ρ x μ).1 = !![x.2, 1; 0, x.2⁻¹] ∧ (ρ x lam).1 *ᵥ ![1, 0] = ell x • ![1, 0] ∧
        IsIrreducible (ρ x))
    (hall : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ (v : Fin 2 → ℂ) (m : ℂ), v ≠ 0 → m ∉ S →
      (σ μ).1 *ᵥ v = m • v → ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 = m ∧ ∃ A : SL(2, ℂ),
        (∃ c : ℂ, A.1 *ᵥ ![1, 0] = c • v) ∧ ∀ g, σ g = A * ρ x g * A⁻¹)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {ρ₀ : ℂ → G →* SL(2, ℂ)} {L : ℂ → ℂ}
    (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ₀ u g).1 i j) U) (hL : AnalyticOnNhd ℂ L U)
    (hm : ∀ u ∈ U, (ρ₀ u μ).1 = !![Complex.exp (u / 2), 1; 0, Complex.exp (-(u / 2))])
    (hl : ∀ u ∈ U, (ρ₀ u lam).1 *ᵥ ![1, 0] = L u • ![1, 0])
    (hirr : ∀ u ∈ U, IsIrreducible (ρ₀ u)) (hml : Commute μ lam)
    (hs : (ρ₀ 0 lam).1 0 1 / L 0 ≠ 0) :
    ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S ∧ ell x ≠ 1 := by
  have halg : ∀ u ∈ U, L u ≠ 0 ∧
      L u - (L u)⁻¹ = (ρ₀ u lam).1 0 1 * (Complex.exp (u / 2) - Complex.exp (-(u / 2))) :=
    fun u hu => eigenvalue_sub_inv_of_commute (hml.map (ρ₀ u)) (hm u hu) (hl u hu)
  obtain ⟨hq, -⟩ := deriv_div_self_eq_of_sub_inv_eq (hL 0 h0).differentiableAt
    (han lam 0 1 0 h0).differentiableAt (halg 0 h0).1
    ((hU.eventually_mem h0).mono fun u hu => (halg u hu).2)
  have hL' : deriv L 0 ≠ 0 := fun e => hs (by linear_combination (-2 : ℂ) * hq + 2 * e / L 0)
  have hexp : HasDerivAt (fun u : ℂ => Complex.exp (u / 2)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).div_const 2).cexp
  obtain ⟨u, hu, huS, huL⟩ := (((hU.eventually_mem h0).filter_mono nhdsWithin_le_nhds).and
    (((Filter.eventually_all_finset S).2 fun s _ => hexp.eventually_ne (c := s) (by norm_num)).and
      ((hL 0 h0).differentiableAt.hasDerivAt.eventually_ne (c := 1) hL'))).exists
  have hv : (ρ₀ u μ).1 *ᵥ ![1, 0] = Complex.exp (u / 2) • ![1, 0] := by
    rw [hm u hu]
    ext i
    fin_cases i <;> simp
  by_contra h
  push Not at h
  obtain ⟨l, hl', hl1⟩ := exists_longitude_eigenvalue (Q := X - 1) hpt hall
    (fun x hx hxS => by simp [h x hx hxS]) (hirr u hu) (v := ![1, 0]) (by simp)
    (fun hm' => huS _ hm' rfl) hv
  obtain rfl : L u = l := smul_left_injective ℂ (by simp) ((hl u hu).symm.trans hl')
  exact huL (by simpa [sub_eq_zero] using hl1)

end CharacterVariety

end Canon

end
