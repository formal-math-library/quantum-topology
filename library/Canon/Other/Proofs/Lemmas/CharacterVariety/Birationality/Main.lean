import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.CharacterVariety.NonabelianPart
import Canon.Other.Proofs.CharacterVariety.Representation
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.CurveModel
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.Separation
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.KnotExistence
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Conjugation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.CurveVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.FillingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.HolonomyFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.PeripheralChain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.PeripheralStabilizer
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Birationality of the restriction to the peripheral group

For a hyperbolic knot with one abelian and one non-abelian component of characters, an irreducible
character is determined, off finitely many eigenvalues of the meridian, by the eigenvalues of the
meridian and longitude at a common eigenvector. On a curve of representations the eigenvalue of
the longitude either separates the points of almost every fibre or none of them; at the fillings
near the complete structure equal volumes make it separate one.

## Main results

* `Canon.CharacterVariety.exists_finset_character_eq_of_curve`
* `Canon.IsCuspData.exists_finset_character_eq`
* `Canon.IsTube.exists_finset_character_eq`
-/

noncomputable section

open Complex Matrix Filter Topology
open Polynomial (X)
open scoped MatrixGroups Polynomial

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- A conjugating matrix carries eigenvalues along with eigenvectors. -/
theorem eigenvalue_eq_of_conj {ρ σ : G →* SL(2, ℂ)} {A : SL(2, ℂ)}
    (h : ∀ g, σ g = A * ρ g * A⁻¹) {v w : Fin 2 → ℂ} {k a b : ℂ} (hk : k ≠ 0) (hw : w ≠ 0)
    (hA : A.1 *ᵥ v = k • w) {g : G} (hρ : (ρ g).1 *ᵥ v = a • v) (hσ : (σ g).1 *ᵥ w = b • w) :
    a = b := by
  have h1 : (σ g).1 *ᵥ (A.1 *ᵥ v) = a • (A.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, h, inv_mul_cancel_right,
      SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hρ, mulVec_smul]
  rw [hA, mulVec_smul, hσ, smul_smul, smul_smul, mul_comm a k] at h1
  exact mul_left_cancel₀ hk (smul_left_injective ℂ hw h1).symm

/-- A representation given by conjugation has the character of the original. -/
theorem character_eq_of_conj {ρ σ : G →* SL(2, ℂ)} {A : SL(2, ℂ)}
    (h : ∀ g, σ g = A * ρ g * A⁻¹) : character σ = character ρ := by
  funext g
  rw [character, character, h, SpecialLinearGroup.coe_mul, trace_mul_comm,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- On a curve of representations that contains, up to conjugation, all irreducible ones off
finitely many eigenvalues of `μ`, let the volume depend on the eigenvalues of `μ` and `lam` alone
and let a family through infinitely many values near `0` be determined by eigenvalues and volume.
Then irreducible characters are determined by the two eigenvalues off finitely many values. -/
theorem exists_finset_character_eq_of_curve {μ lam : G} (c : (Fin 4 → G) →₀ ℤ) {P : ℂ[X][X]}
    (hP : Irreducible P) (hd : 0 < P.natDegree) {S S₁ : Finset ℂ} (hSS₁ : S ⊆ S₁)
    {ρ : ℂ × ℂ → G →* SL(2, ℂ)} {ell : ℂ × ℂ → ℂ}
    (hreg : ∀ g i j, ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ (ρ x g).1 i j = q.evalEval x.2 x.1 / r.eval x.2)
    (hcurve : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      (ρ x μ).1 *ᵥ ![1, 0] = x.2 • ![1, 0] ∧ (ρ x lam).1 *ᵥ ![1, 0] = ell x • ![1, 0] ∧
      ∀ y : ℂ × ℂ, P.evalEval y.2 y.1 = 0 → y.2 = x.2 →
        character (ρ y) = character (ρ x) → y = x)
    (hall : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ (v : Fin 2 → ℂ) (m : ℂ), v ≠ 0 → m ∉ S →
      (σ μ).1 *ᵥ v = m • v →
      ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 = m ∧ ∃ A : SL(2, ℂ),
        (∃ k : ℂ, A.1 *ᵥ ![1, 0] = k • v) ∧ ∀ g, σ g = A * ρ x g * A⁻¹)
    (hvol : ∀ x y : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → P.evalEval y.2 y.1 = 0 → x.2 ∉ S₁ →
      x.2 = y.2 → ell x = ell y →
        chainVolume c (ρ x) ![1, 0] = chainVolume c (ρ y) ![1, 0])
    {ρ₀ : ℂ → G →* SL(2, ℂ)} {L : ℂ → ℂ}
    (hfill : ∃ᶠ u in 𝓝[≠] (0 : ℂ), IsIrreducible (ρ₀ u) ∧
      (ρ₀ u μ).1 *ᵥ ![1, 0] = exp (u / 2) • ![1, 0] ∧ (ρ₀ u lam).1 *ᵥ ![1, 0] = L u • ![1, 0] ∧
      ∀ (σ : G →* SL(2, ℂ)) (v : Fin 2 → ℂ), v ≠ 0 → (σ μ).1 *ᵥ v = exp (u / 2) • v →
        (σ lam).1 *ᵥ v = L u • v →
        chainVolume c σ v = chainVolume c (ρ₀ u) ![1, 0] → character σ = character (ρ₀ u)) :
    ∃ T : Finset ℂ, ∀ σ₁ σ₂ : G →* SL(2, ℂ), IsIrreducible σ₁ → IsIrreducible σ₂ →
      ∀ v₁ v₂ : Fin 2 → ℂ, v₁ ≠ 0 → v₂ ≠ 0 → ∀ m ∉ T, ∀ l : ℂ,
        (σ₁ μ).1 *ᵥ v₁ = m • v₁ → (σ₁ lam).1 *ᵥ v₁ = l • v₁ →
        (σ₂ μ).1 *ᵥ v₂ = m • v₂ → (σ₂ lam).1 *ᵥ v₂ = l • v₂ →
        character σ₁ = character σ₂ := by
  classical
  have he : ![(1 : ℂ), 0] ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  -- the point of the curve of a representation
  have hpoint : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ (v : Fin 2 → ℂ) (m l : ℂ), v ≠ 0 →
      m ∉ S → (σ μ).1 *ᵥ v = m • v → (σ lam).1 *ᵥ v = l • v →
      ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 = m ∧ ell x = l ∧
        character σ = character (ρ x) ∧
        chainVolume c σ v = chainVolume c (ρ x) ![1, 0] := by
    intro σ hσ v m l hv hm hμ hlam
    obtain ⟨x, hx, hxm, A, ⟨k, hk⟩, hA⟩ := hall σ hσ v m hv hm hμ
    have hk0 : k ≠ 0 := fun h => he <| by
      rw [← one_mulVec ![(1 : ℂ), 0], ← SpecialLinearGroup.coe_one, ← inv_mul_cancel A,
        SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hk, h, zero_smul, mulVec_zero]
    exact ⟨x, hx, hxm, eigenvalue_eq_of_conj hA hk0 hv hk (hcurve x hx (hxm ▸ hm)).2.1 hlam,
      character_eq_of_conj hA, chainVolume_eq_of_conj c hA hk0 hk⟩
  obtain ⟨q, r, hqr⟩ := hreg lam 0 0
  have hell : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ ell x = q.evalEval x.2 x.1 / r.eval x.2 := fun x hx hxS => by
    refine ⟨(hqr x hx hxS).1, ?_⟩
    rw [← (hqr x hx hxS).2]
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using
      (congrFun (hcurve x hx hxS).2.1 0).symm
  obtain ⟨S₂, hinj | hnot⟩ := PlaneCurve.exists_finset_injOn_or_exists_ne hP hd q
  · refine ⟨S ∪ S₂, fun σ₁ σ₂ h₁ h₂ v₁ v₂ hv₁ hv₂ m hm l hμ₁ hl₁ hμ₂ hl₂ => ?_⟩
    rw [Finset.mem_union, not_or] at hm
    obtain ⟨⟨a, n⟩, ha, hna, hla, hca, -⟩ := hpoint σ₁ h₁ v₁ m l hv₁ hm.1 hμ₁ hl₁
    obtain ⟨⟨b, n'⟩, hb, hnb, hlb, hcb, -⟩ := hpoint σ₂ h₂ v₂ m l hv₂ hm.1 hμ₂ hl₂
    obtain rfl : n = m := hna
    obtain rfl : n' = n := hnb
    obtain ⟨hr, hla'⟩ := hell _ ha hm.1
    obtain ⟨-, hlb'⟩ := hell _ hb hm.1
    rw [hla', ← hlb, hlb', div_left_inj' hr] at hla
    rw [hca, hcb, hinj _ hm.2 a b ha hb hla]
  · -- a filling near the complete structure has no companion
    exfalso
    have hexp : HasDerivAt (fun u : ℂ => exp (u / 2)) (exp (0 / 2) * (1 / 2)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).div_const 2).cexp
    have hgood : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ∀ a ∈ S₁ ∪ S₂, exp (u / 2) ≠ a :=
      (eventually_all_finset _).2 fun a _ => hexp.eventually_ne (by simp)
    obtain ⟨u, ⟨hirr, hμ, hlam, hrig⟩, hu⟩ := (hfill.and_eventually hgood).exists
    have hu₁ : exp (u / 2) ∉ S₁ := fun h => hu _ (Finset.mem_union_left _ h) rfl
    have hu₂ : exp (u / 2) ∉ S₂ := fun h => hu _ (Finset.mem_union_right _ h) rfl
    obtain ⟨⟨a, m⟩, ha, hm, hla, hca, hVa⟩ :=
      hpoint (ρ₀ u) hirr ![1, 0] _ _ he (fun h => hu₁ (hSS₁ h)) hμ hlam
    obtain rfl : m = _ := hm
    obtain ⟨b, hb, hne, hqb⟩ := hnot _ hu₂ a ha
    have huS : exp (u / 2) ∉ S := fun h => hu₁ (hSS₁ h)
    have hlb : ell (b, exp (u / 2)) = ell (a, exp (u / 2)) := by
      rw [(hell _ hb huS).2, (hell _ ha huS).2]
      simp only [hqb]
    obtain ⟨hμb, hlamb, -⟩ := hcurve (b, exp (u / 2)) hb huS
    refine hne (congrArg Prod.fst ((hcurve (a, exp (u / 2)) ha huS).2.2 (b, exp (u / 2)) hb rfl
      ((hrig _ _ he hμb (by rw [hlamb, hlb, hla]) ?_).trans hca)))
    rw [hVa, hvol (b, _) (a, _) hb ha hu₁ rfl hlb]

end Canon.CharacterVariety

namespace Canon.IsCuspData

open UpperHalfSpace3 IdealTetrahedron CharacterVariety

variable {G : Type*} [Group G] [Group.FG G] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {Φ : G ≃* Γ} {μ lam : G} {h : ℝ} {s : ℂ}

/-- Let a group with one abelian and one non-abelian component of characters be that of a cusp,
with an analytic family of deformations through its holonomy and with a peripheral chain, and let
the meridian generate its abelianisation. Then an irreducible character is determined, off
finitely many eigenvalues of the meridian, by the eigenvalues of meridian and longitude at a
common eigenvector. -/
theorem exists_finset_character_eq
    (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ μ)
      (fun _ => Φ lam) (fun _ => s))
    {c : (Fin 4 → G) →₀ ℤ} {N : ℕ} (hc : IsPeripheralChain μ lam c N) (hN : 0 < N)
    (hab : Subgroup.zpowers (Abelianization.of μ) = ⊤) (hG : HasAbelianAndNonabelianComponent G)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {ρ₀ : ℂ → G →* SL(2, ℂ)} {L : ℂ → ℂ}
    (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ₀ u g).1 i j) U) (hL : AnalyticOnNhd ℂ L U)
    (hnorm : ∀ u ∈ U, (ρ₀ u μ).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))] ∧
      (ρ₀ u lam).1 *ᵥ ![1, 0] = L u • ![1, 0] ∧ CharacterVariety.IsIrreducible (ρ₀ u))
    (heven : ∀ u ∈ U, -u ∈ U ∧ ∀ g, (ρ₀ (-u) g).1.trace = (ρ₀ u g).1.trace)
    (hρ0 : ∀ g, (Φ g).1 = toIsometryEquiv (ρ₀ 0 g))
    (hsep : ∀ g, vecDet ![1, 0] ((ρ₀ 0 g).1 *ᵥ ![1, 0]) = 0 ↔ g ∈ Subgroup.closure {μ, lam})
    (hnear : ∃ T : Finset G, ∀ V ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ σ : G →* SL(2, ℂ),
      (∀ g ∈ T, ‖(σ g).1.trace - (ρ₀ 0 g).1.trace‖ < ε) →
        ∃ u ∈ V, u ∈ U ∧ ∃ A : SL(2, ℂ), ∀ g, σ g = A * ρ₀ u g * A⁻¹) :
    ∃ S : Finset ℂ, ∀ ρ₁ ρ₂ : G →* SL(2, ℂ),
      CharacterVariety.IsIrreducible ρ₁ → CharacterVariety.IsIrreducible ρ₂ →
      ∀ v₁ v₂ : Fin 2 → ℂ, v₁ ≠ 0 → v₂ ≠ 0 → ∀ m ∉ S, ∀ l : ℂ,
        (ρ₁ μ).1 *ᵥ v₁ = m • v₁ → (ρ₁ lam).1 *ᵥ v₁ = l • v₁ →
        (ρ₂ μ).1 *ᵥ v₂ = m • v₂ → (ρ₂ lam).1 *ᵥ v₂ = l • v₂ →
        character ρ₁ = character ρ₂ := by
  classical
  have hml : Commute μ lam := Φ.injective <| by
    rw [map_mul, map_mul]
    exact hD.commute_meridian_longitude ()
  let F := ((c.support ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4))).image
    fun w => (w.1 w.2.1)⁻¹ * w.1 w.2.2).filter fun g => g ∉ Subgroup.closure {μ, lam}
  have hF : ∀ g ∈ F, (ρ₀ 0 g).1 1 0 ≠ 0 := fun g hg h => by
    refine (Finset.mem_filter.1 hg).2 ((hsep g).1 ?_)
    simpa [vecDet, mulVec, dotProduct, Fin.sum_univ_two] using h
  obtain ⟨P, S, ρ, ell, hP, hd, -, -, -, hreg, hcurve, hall⟩ := exists_curveModel hml hG hU h0 han
    (fun u hu => (hnorm u hu).1) (hnorm 0 h0).2.2 heven hnear F hF
  have hcurveμ : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      (ρ x μ).1 *ᵥ ![1, 0] = x.2 • ![1, 0] := fun x hx hxS => by
    ext i
    fin_cases i <;> simp [(hcurve x hx hxS).1, mulVec, dotProduct]
  obtain ⟨S₁, hS₁, hvol⟩ := exists_finset_chainVolume_eq hc hP hd hreg hcurveμ
    (fun x hx hxS => (hcurve x hx hxS).2.1)
    (fun x hx hxS w hw i j hij => (hcurve x hx hxS).2.2.2.2.1 _ <| Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨(w, i, j), by simp [hw], rfl⟩, hij⟩)
  refine exists_finset_character_eq_of_curve c hP hd hS₁ hreg (fun x hx hxS => ⟨hcurveμ x hx hxS,
    (hcurve x hx hxS).2.1, (hcurve x hx hxS).2.2.2.2.2⟩) hall hvol (ρ₀ := ρ₀) (L := L) ?_
  refine (hD.frequently_character_eq_of_chainVolume_eq hc hN hml hab hU h0 han hL
    (fun u hu => (hnorm u hu).1) (fun u hu => (hnorm u hu).2.1) hρ0
    fun g => (hsep g).1).mono fun u hu => ⟨(hnorm u hu.1).2.2, ?_, (hnorm u hu.1).2.1, hu.2⟩
  ext i
  fin_cases i <;> simp [(hnorm u hu.1).1, mulVec, dotProduct]

end Canon.IsCuspData

namespace Canon

open CharacterVariety

/-- For a hyperbolic knot with one abelian and one non-abelian component of characters, an
irreducible character is determined, off finitely many eigenvalues of the meridian, by the
eigenvalues of the meridian and longitude at a common eigenvector. -/
theorem IsTube.exists_finset_character_eq {K : Knot} (hK : IsHyperbolicKnot K.1.sphereImage)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hcore : tubeCore τ = K.1.sphereImage)
    (hG : HasAbelianAndNonabelianComponent
      (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)))) :
    ∃ S : Finset ℂ,
      ∀ ρ₁ ρ₂ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
      CharacterVariety.IsIrreducible ρ₁ → CharacterVariety.IsIrreducible ρ₂ →
      ∀ v₁ v₂ : Fin 2 → ℂ, v₁ ≠ 0 → v₂ ≠ 0 → ∀ m ∉ S, ∀ l : ℂ,
        (ρ₁ hτ.meridianClass).1 *ᵥ v₁ = m • v₁ → (ρ₁ hτ.longitudeClass).1 *ᵥ v₁ = l • v₁ →
        (ρ₂ hτ.meridianClass).1 *ᵥ v₂ = m • v₂ → (ρ₂ hτ.longitudeClass).1 *ᵥ v₂ = l • v₂ →
        character ρ₁ = character ρ₂ := by
  obtain ⟨U, ρ₀, L, Γ, Φ, h, s, hU, h0, han, hL, hnorm, heven, -, hΦ, -, hD, hsep, hnear⟩ :=
    exists_holonomyFamily hK hτ hcore
  have := fg_fundamentalGroup_compl_tubeCore hτ (hτ.torusToCompl (1, 1))
  obtain ⟨c, hc⟩ := hτ.exists_isPeripheralChain
  exact hD.exists_finset_character_eq hc one_pos hτ.zpowers_meridianClass hG hU h0 han hL hnorm
    heven hΦ hsep hnear

end Canon

end
