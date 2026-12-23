/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingRest
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingStages
import Canon.Lemmas.OblomkovRozansky.Markov.Induction

/-!
# The step of a crossing

A crossing of rank `n` and the crossing of rank `n + 1` one strand further agree on three copies:
each leaves the other factors on its graph, where the torsor of the moved crossing identifies
them, and the two twist the weights by the same character of the last bottom.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.agree_of_isNegativeCrossing`,
  `OblomkovRozansky.Markov.agree_of_isPositiveCrossing`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (tensorObj ofPotentialEqObj)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- The torus of the first and middle frames in rank `n`. -/
theorem dropHom_midPair_torusIncl (t : ScaledTorus (n + 1) 3) :
    (dropHom (GL (Fin n) ℂ) n 2).comp (midPair n).groupHom (torusIncl _ (n + 1) 3 t) =
      strongIncl _ n 2 ((midPair n).groupPart (torusIncl _ (n + 1) 3 t),
        fun k a => t.1 (![0, 1] k) a.succ, t.2) :=
  Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> exact borelDropFirst_borelDiag _) rfl)

theorem threePair_torusIncl (t : ScaledTorus (n + 1) 3) :
    (threePair n ![1, 0]).groupHom (torusIncl _ (n + 1) 3 t) =
      strongIncl _ (n + 1) 2 (1, fun k => t.1 (![1, 0] k), t.2) :=
  rfl

/-- Equal weights have the same Čech homology. -/
theorem nonempty_homology_congr {N ℓ : ℕ} {G₁ : Type} [Group G₁] {R₁ : Subalgebra ℂ (G₁ → ℂ)}
    {S : BorelSpace G₁ R₁ N ℓ} (P : MixedFactorization S (0 : S.Point → ℂ)) {κ : Type}
    [Fintype κ] [LinearOrder κ] (φ : S.CoverFamily κ)
    {w w' : ScaledTorus N ℓ × ℤˣ →* ℂˣ} (h : w = w') :
    Nonempty ((P.cechModule φ).Homology Finset.univ w ≃ₗ[ℂ]
      (P.cechModule φ).Homology Finset.univ w') := by
  subst h
  exact ⟨LinearEquiv.refl _ _⟩

/-- Isomorphisms to and from the Čech homology of one factorisation of zero compose, however
its potential is written. -/
theorem nonempty_trans_ofPotentialEqObj {N ℓ : ℕ} {G₁ : Type} [Group G₁]
    {R₁ : Subalgebra ℂ (G₁ → ℂ)} {S : BorelSpace G₁ R₁ N ℓ} {F₁ F₂ : S.Point → ℂ}
    {h₁ : ∀ z, F₁ z = (0 : S.Point → ℂ) z} {h₂ : ∀ z, F₂ z = (0 : S.Point → ℂ) z}
    {X₁ : MixedFactorization S F₁} {X₂ : MixedFactorization S F₂} {κ : Type}
    [Fintype κ] [LinearOrder κ] {φ : S.CoverFamily κ} {w : ScaledTorus N ℓ × ℤˣ →* ℂˣ}
    {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (e : M ≃ₗ[ℂ] ((ofPotentialEqObj h₁ X₁).cechModule φ).Homology Finset.univ w)
    (e' : ((ofPotentialEqObj h₂ X₂).cechModule φ).Homology Finset.univ w ≃ₗ[ℂ] M')
    (hF : F₁ = F₂) (hX : X₁ ≍ X₂) : Nonempty (M ≃ₗ[ℂ] M') := by
  subst hF
  obtain rfl := eq_of_heq hX
  exact ⟨e.trans e'⟩

section
variable {i : Fin (n - 1)}
  {G : MixedFactorization (configurationSpace n 2) (potential n)}
  {G' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}

/-- Crossings leaving the same character agree. -/
theorem agree_of_isSplitBasis
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ} {e : Module.Basis (Finset (Root n 2)) ℂ G.carrier}
    (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ (lowerCount n + 1)
      (crossingRoots i) (X := G) e)
    {χ₁ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ}
    {e' : Module.Basis (Finset (Root (n + 1) 2)) ℂ G'.carrier}
    (hS' : IsSplitBasis (crossingRow (n := n + 1) (nextCrossing i))
      (crossingRowWeight (n := n + 1) (nextCrossing i)) χ₁ (lowerCount (n + 1) + 1)
      (crossingRoots (n := n + 1) (nextCrossing i)) (X := G') e')
    (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) (hχ₀' : ∀ g t, χ₀ (g, t) = χ₀ (1, t))
    (hχ₁ : ∀ g, χ₁ (g, 1, 1) = 1) (hχ₁' : ∀ g t, χ₁ (g, t) = χ₁ (1, t))
    (htop : ∀ u : ScaledTorus (n + 1) 2, crossingTop (n := n + 1) (nextCrossing i) χ₁ u =
      crossingTop i χ₀ (fun k a => u.1 k a.succ, u.2)) : Agree G G' := by
  intro X E q t ε
  have hG := hS.leftTrivial (crossingRowWeight_left i) hχ₀
  obtain ⟨e₁⟩ := nonempty_blockMid_factors X E hG (cochainDegree (n + 1) 3 q t ε)
  obtain ⟨cM, hcM, ⟨e₂⟩⟩ := exists_nonempty_homology_midGraph i hS hχ₀ (midRest X E)
    potential_midFactor (fun p => potential_midRest p.2) (midCover n)
    (cochainDegree (n + 1) 3 q t ε)
  obtain ⟨cL, hcL, ⟨e₄⟩⟩ := exists_nonempty_homology_threeGraph (nextCrossing i) hS' hχ₁
    (threeRest X E) potential_threeFactor (fun z => potential_threeRest z.2) (threeCover n)
    (cochainDegree (n + 1) 3 q t ε)
  have hM : ∀ u, cM (torusIncl _ (n + 1) 3 u) =
      (crossingTop i χ₀ (fun k a => u.1 (![0, 1] k) a.succ, u.2))⁻¹ := fun u =>
    coe_character_eq_crossingTop hS hχ₀' (dropHom_midPair_torusIncl u) (hcM _)
  have hL : ∀ u, cL (torusIncl _ (n + 1) 3 u) =
      (crossingTop (n := n + 1) (nextCrossing i) χ₁ (fun k => u.1 (![1, 0] k), u.2))⁻¹ := fun u =>
    coe_character_eq_crossingTop hS' hχ₁' (threePair_torusIncl u) (hcL _)
  have htw : ∀ (c : ScaledTorus (n + 1) 3 →* ℂˣ) x, twistCharacter c 0 x = c x.1 := fun c x => by
    show c x.1 * _ ^ 0 = _
    rw [pow_zero, mul_one]
  have hw : ∀ u, (cochainDegree (n + 1) 3 q t ε *
      twistCharacter (cM.comp (torusIncl _ (n + 1) 3)) 0) (rowTorus 1 u, 1) = 1 := fun u => by
    have h₁ : crossingTop i χ₀ 1 = 1 := by
      rw [crossingTop, Finset.prod_eq_one fun a _ =>
        show crossingRowWeight i a (1, (1 : ScaledTorus n 2)) = 1 from
          crossingRowWeight_left i a 1, mul_one]
      exact hχ₀ 1
    rw [MonoidHom.mul_apply, cochainDegree_rowTorus, htw, one_mul, MonoidHom.comp_apply, hM,
      inv_eq_one, ← h₁]
    congr 1
    refine Prod.ext (funext fun k => funext fun a => ?_) rfl
    fin_cases k <;> simp [rowTorus]
  obtain ⟨e₃⟩ := nonempty_cech_rest X E i _ hw
  have hchar : (cochainDegree (n + 1) 3 q t ε *
      twistCharacter (cM.comp (torusIncl _ (n + 1) 3)) 0).comp
        (signedTorusMap (crossingTorsor i).torusHom) =
      cochainDegree (n + 1) 3 q t ε * twistCharacter (cL.comp (torusIncl _ (n + 1) 3)) 0 := by
    rw [MonoidHom.mul_comp, cochainDegree_signedTorusMap (θ := (crossingTorsor i).torusHom)
      (fun _ => rfl)]
    congr 1
    refine MonoidHom.ext fun x => ?_
    show twistCharacter (cM.comp (torusIncl _ (n + 1) 3)) 0
      ((crossingTorsor i).torusHom x.1, x.2) = twistCharacter (cL.comp (torusIncl _ (n + 1) 3)) 0 x
    rw [htw, htw, MonoidHom.comp_apply, MonoidHom.comp_apply, hM, hL, htop]
    congr 2
    refine Prod.ext (funext fun k => funext fun a => ?_) rfl
    fin_cases k <;> rfl
  obtain ⟨e₅⟩ := nonempty_blockThree_factors X E G' (cochainDegree (n + 1) 3 q t ε)
  obtain ⟨e₃'⟩ := nonempty_homology_congr (threeRestGraph X E i) (threeGraphCover i) hchar

  obtain ⟨f₁⟩ := nonempty_trans_ofPotentialEqObj e₁ e₂ rfl HEq.rfl

  obtain ⟨f₂⟩ := nonempty_trans_ofPotentialEqObj f₁ (e₃.trans e₃') rfl HEq.rfl

  obtain ⟨f₃⟩ := nonempty_trans_ofPotentialEqObj f₂ e₄.symm rfl HEq.rfl

  exact nonempty_trans_ofPotentialEqObj f₃ e₅.symm rfl HEq.rfl

/-- **A negative crossing moved one strand.** -/
theorem agree_of_isNegativeCrossing (hG : IsNegativeCrossing i G)
    (hG' : IsNegativeCrossing (n := n + 1) (nextCrossing i) G') : Agree G G' := by
  obtain ⟨e, hS⟩ := hG.exists_isSplitBasis
  obtain ⟨e', hS'⟩ := IsNegativeCrossing.exists_isSplitBasis (n := n + 1) hG'
  refine agree_of_isSplitBasis hS hS' (fun g => ?_) (fun _ _ => rfl) (fun g => ?_)
    (fun _ _ => rfl) fun u => ?_
  · simp [crossingBottom, unitBottom]
  · simp [crossingBottom, unitBottom]
  · rw [crossingTop_crossingBottom, crossingTop_crossingBottom]

/-- **A positive crossing moved one strand.** -/
theorem agree_of_isPositiveCrossing (hG : IsPositiveCrossing i G)
    (hG' : IsPositiveCrossing (n := n + 1) (nextCrossing i) G') : Agree G G' := by
  obtain ⟨e, hS⟩ := hG.exists_isSplitBasis
  obtain ⟨e', hS'⟩ := IsPositiveCrossing.exists_isSplitBasis (n := n + 1) hG'
  refine agree_of_isSplitBasis hS hS' (fun g => ?_) (fun _ _ => rfl) (fun g => ?_)
    (fun _ _ => rfl) fun u => ?_
  · simp [positiveBottom, crossingBottom, unitBottom]
  · simp [positiveBottom, crossingBottom, unitBottom]
  · rw [crossingTop_positiveBottom, crossingTop_positiveBottom, leftStrand_nextCrossing,
      rightStrand_nextCrossing]

end

end OblomkovRozansky.Markov
