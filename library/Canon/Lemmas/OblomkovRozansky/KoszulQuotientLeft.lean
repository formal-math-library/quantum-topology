/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.KoszulColumns
import Canon.Lemmas.OblomkovRozansky.KoszulQuotientTensor

/-!
# A quotient by a Koszul complex beside a further factor

A tensor product whose left factor has a quotient by a Koszul complex, of even parity, has the
tensor product of the quotient with what the right factor is on the image of the map as such a
quotient.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.IsKoszulQuotient.exists_tensorLeft`.
-/

noncomputable section

open TensorProduct
open OblomkovRozansky (componentAt monomialAt koszulCoeff)

namespace MatrixFactorization.IsKoszulQuotient

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S S' : BorelSpace G R₀ n ℓ} {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type*} [AddCommGroup V]
  [Module ℂ V] {F FA : S.Point → ℂ} {F' FA' : S'.Point → ℂ}
  {P : MixedFactorization S F} {Q : MixedFactorization S' F'}
  {A : MixedFactorization S FA} {A' : MixedFactorization S' FA'}
  {j : S'.Point → S.Point} {Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V)} {row : ι → S.leftInvariants}
  {π : P.carrier →ₗ[ℂ] Q.carrier} {c : EquivGroup G n ℓ →* ℂˣ}

/-- The powers of a map preserving the degree preserve it. -/
theorem componentAt_pow {L : P.carrier →ₗ[ℂ] P.carrier}
    (hL : ∀ B B' : Finset ι, B.card ≠ B'.card → ∀ v,
      componentAt Φ B' (L (monomialAt Φ B v)) = 0) (k : ℕ) :
    ∀ B B' : Finset ι, B.card ≠ B'.card → ∀ v,
      componentAt Φ B' ((L ^ k) (monomialAt Φ B v)) = 0 := by
  induction k with
  | zero =>
    intro B B' hB v
    rw [pow_zero, Module.End.one_apply, OblomkovRozansky.componentAt_monomialAt_of_ne Φ]
    rintro rfl
    exact hB rfl
  | succ k ih =>
    intro B B' hB v
    rw [pow_succ', Module.End.mul_apply,
      ← OblomkovRozansky.sum_monomialAt_componentAt Φ ((L ^ k) (monomialAt Φ B v)), map_sum, map_sum]
    refine Finset.sum_eq_zero fun C _ => ?_
    by_cases hC : B.card = C.card
    · exact hL C B' (hC ▸ hB) _
    · simp [ih B C hC v]

/-- **The quotient beside a right factor.** -/
theorem exists_tensorLeft (hQ : IsKoszulQuotient j Φ row π c 0)
    (hF : ∀ z, (F + FA) z = (0 : S.Point → ℂ) z) (hF' : ∀ z, (F' + FA') z = (0 : S'.Point → ℂ) z)
    (L : A.carrier ≃ₗ[ℂ] A'.carrier) (hLrep : ∀ h v, A'.rep h (L v) = L (A.rep h v))
    (hLsign : ∀ v, A'.sign (L v) = L (A.sign v))
    (hLdiff : ∀ T z v, A'.diff T z (L v) = L (A.diff T (j z) v)) :
    ∃ π' : P.carrier ⊗[ℂ] A.carrier →ₗ[ℂ] Q.carrier ⊗[ℂ] A'.carrier,
      IsKoszulQuotient
        (P := EquivariantFactorization.ofPotentialEqObj hF
          (EquivariantFactorization.tensorObj P A))
        (Q := EquivariantFactorization.ofPotentialEqObj hF'
          (EquivariantFactorization.tensorObj Q A'))
        j (tensorSplitLeft A.carrier Φ) row π' c 0 := by
  have hσ : ∀ w, π (monomialAt Φ ∅ (componentAt Φ ∅ w)) = π w := fun w => by
    rw [← sub_eq_zero, ← map_sub, hQ.ker, map_sub,
      OblomkovRozansky.componentAt_monomialAt_self, sub_self]
  let σ : V ≃ₗ[ℂ] Q.carrier := LinearEquiv.ofBijective (π ∘ₗ monomialAt Φ ∅)
    ⟨(injective_iff_map_eq_zero _).2 fun v hv => by
      have := (hQ.ker _).1 hv
      rwa [OblomkovRozansky.componentAt_monomialAt_self] at this,
    fun q => by
      obtain ⟨w, rfl⟩ := hQ.surjective q
      exact ⟨componentAt Φ ∅ w, hσ w⟩⟩
  let π' : P.carrier ⊗[ℂ] A.carrier →ₗ[ℂ] Q.carrier ⊗[ℂ] A'.carrier :=
    (TensorProduct.congr σ L).toLinearMap ∘ₗ componentAt (tensorSplitLeft A.carrier Φ) ∅
  have hπ : ∀ u v, π' (u ⊗ₜ v) = π u ⊗ₜ L v := fun u v => by
    simp only [π', LinearMap.comp_apply, componentAt_tensorSplitLeft,
      LinearEquiv.coe_coe, congr_tmul]
    exact congrArg (· ⊗ₜ L v) (hσ u)
  have hD : ∀ T z (u : P.carrier) (v : A.carrier),
      EquivariantFactorization.tensorDiff P A T z (u ⊗ₜ v) =
        P.diff T z u ⊗ₜ v + (P.sign ^ ((1 : ℤ) + T.card).natAbs) u ⊗ₜ A.diff T z v :=
    fun T z u v => rfl
  have hD' : ∀ T z (u : Q.carrier) (v : A'.carrier),
      EquivariantFactorization.tensorDiff Q A' T z (u ⊗ₜ v) =
        Q.diff T z u ⊗ₜ v + (Q.sign ^ ((1 : ℤ) + T.card).natAbs) u ⊗ₜ A'.diff T z v :=
    fun T z u v => rfl
  have hsign : ∀ u, Q.sign (π u) = π (P.sign u) := fun u => by simpa using hQ.sign u
  have hpow : ∀ (k : ℕ) u, π ((P.sign ^ k) u) = (Q.sign ^ k) (π u) := fun k => by
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← hsign, ih]
  have hkeyD : ∀ T z (B B' : Finset ι), B.card ≠ B'.card → ∀ x : V ⊗[ℂ] A.carrier,
      componentAt (tensorSplitLeft A.carrier Φ) B' (EquivariantFactorization.tensorDiff P A T z
        (monomialAt (tensorSplitLeft A.carrier Φ) B x)) =
        (componentAt Φ B' ∘ₗ P.diff T z ∘ₗ monomialAt Φ B).rTensor A.carrier x :=
      fun T z B B' hB x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v a =>
      rw [monomialAt_tensorSplitLeft, hD, map_add,
        componentAt_tensorSplitLeft, componentAt_tensorSplitLeft,
        componentAt_pow hQ.graded_sign _ B B' hB, zero_tmul, add_zero]
      rfl
  have hmap : ∀ (f : P.carrier →ₗ[ℂ] P.carrier) (g : A.carrier →ₗ[ℂ] A.carrier) (B B' : Finset ι),
      (∀ v, componentAt Φ B' (f (monomialAt Φ B v)) = 0) → ∀ x : V ⊗[ℂ] A.carrier,
      componentAt (tensorSplitLeft A.carrier Φ) B'
        (TensorProduct.map f g (monomialAt (tensorSplitLeft A.carrier Φ) B x)) = 0 :=
      fun f g B B' hf x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul v a =>
      rw [monomialAt_tensorSplitLeft, map_tmul, componentAt_tensorSplitLeft, hf, zero_tmul]
  have hrep : ∀ h (w : P.carrier ⊗[ℂ] A.carrier), TensorProduct.map (Q.rep h) (A'.rep h) (π' w) =
      (c h : ℂ) • π' (TensorProduct.map (P.rep h) (A.rep h) w) := fun h w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul u v => rw [map_tmul, hπ, hπ, map_tmul, hQ.rep, hLrep, smul_tmul']
  have hsgn : ∀ (w : P.carrier ⊗[ℂ] A.carrier), TensorProduct.map Q.sign A'.sign (π' w) =
      (-1 : ℂ) ^ 0 • π' (TensorProduct.map P.sign A.sign w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul u v => rw [map_tmul, hπ, hπ, map_tmul, hsign, hLsign, pow_zero, one_smul]
  have hdiff : ∀ T z (w : P.carrier ⊗[ℂ] A.carrier),
      π' (EquivariantFactorization.tensorDiff P A T (j z) w) =
        EquivariantFactorization.tensorDiff Q A' T z (π' w) := fun T z w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u v => rw [hD, map_add, hπ, hπ, hπ, hD', hQ.diff, hpow, hLdiff]
  have hlow : ∀ T z (B B' : Finset ι), B'.card < B.card → (T ≠ ∅ ∨ B'.card + 1 < B.card) →
      ∀ x : V ⊗[ℂ] A.carrier, componentAt (tensorSplitLeft A.carrier Φ) B'
        (EquivariantFactorization.tensorDiff P A T z
          (monomialAt (tensorSplitLeft A.carrier Φ) B x)) = 0 := fun T z B B' hB hor x => by
    rw [hkeyD T z B B' (by omega) x, show componentAt Φ B' ∘ₗ P.diff T z ∘ₗ monomialAt Φ B = 0 from
      LinearMap.ext fun v => hQ.low T z B B' hB hor v]
    simp
  have hlead : ∀ z (B B' : Finset ι), B'.card + 1 = B.card → ∀ x : V ⊗[ℂ] A.carrier,
      componentAt (tensorSplitLeft A.carrier Φ) B'
        (EquivariantFactorization.tensorDiff P A ∅ z
          (monomialAt (tensorSplitLeft A.carrier Φ) B x)) =
        koszulCoeff (fun a => (row a : S.Point → ℂ)) z B B' • x := fun z B B' hB x => by
    rw [hkeyD ∅ z B B' (by omega) x, show componentAt Φ B' ∘ₗ P.diff ∅ z ∘ₗ monomialAt Φ B =
        koszulCoeff (fun a => (row a : S.Point → ℂ)) z B B' • LinearMap.id from
      LinearMap.ext fun v => hQ.lead z B B' hB v]
    simp
  have hsurj : Function.Surjective π' := fun q =>
    ⟨monomialAt (tensorSplitLeft A.carrier Φ) ∅ ((TensorProduct.congr σ L).symm q), by
      show TensorProduct.congr σ L _ = q
      rw [OblomkovRozansky.componentAt_monomialAt_self, LinearEquiv.apply_symm_apply]⟩
  have hker : ∀ w, π' w = 0 ↔ componentAt (tensorSplitLeft A.carrier Φ) ∅ w = 0 := fun w =>
    LinearEquiv.map_eq_zero_iff (TensorProduct.congr σ L)
  exact ⟨π',
    { equivariant := hQ.equivariant
      regular := hQ.regular
      lift := hQ.lift
      graded := fun h B B' hB => hmap _ _ B B' (hQ.graded h B B' hB)
      graded_sign := fun B B' hB => hmap _ _ B B' (hQ.graded_sign B B' hB)
      low := hlow
      lead := hlead
      surjective := hsurj
      ker := hker
      left := hQ.left
      rep := hrep
      sign := hsgn
      diff := hdiff }⟩

/-- The homology of a tensor product whose left factor has a quotient on an invariant subset, by
a complex that does not shift weights. -/
theorem nonempty_homology_tensorLeft {Z : SubMulAction (EquivGroup G n ℓ) S.Point}
    [Fact (S.IsClosedLocus Z)] {FQ : (S.restrictSpace Z).Point → ℂ} {Q₁ : MixedFactorization (S.restrictSpace Z) FQ}
    {π₁ : P.carrier →ₗ[ℂ] Q₁.carrier}
    (hQ : IsKoszulQuotient (fun z : Z => z.1) Φ row π₁ 1 0)
    (hF : ∀ z, (F + FA) z = (0 : S.Point → ℂ) z)
    (hF' : ∀ z : Z, (FQ + fun z : Z => FA z.1) z = (0 : (S.restrictSpace Z).Point → ℂ) z)
    (γ : StrongSection S) (hP : IsRelativePresentation S ⊤ Z row) {κ : Type} [Fintype κ]
    [LinearOrder κ] (φ : S.CoverFamily κ) (d : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((((EquivariantFactorization.ofPotentialEqObj hF
        (EquivariantFactorization.tensorObj P A)).cechModule φ).Homology Finset.univ d) ≃ₗ[ℂ]
      ((EquivariantFactorization.ofPotentialEqObj hF'
          (EquivariantFactorization.tensorObj Q₁ (A.restrict Z))).cechModule
        (φ.along (fun z : Z => z.1) (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩)).Homology
          Finset.univ d) := by
  have h := hQ.exists_tensorLeft (A := A) (A' := A.restrict Z) hF hF'
    (LinearEquiv.refl ℂ A.carrier)
  have h' := h fun _ _ => rfl
  have h'' := h' fun _ => rfl
  have h₃ := h'' fun T z v => show A.diff T z.1 v = A.diff T z.1 v from rfl
  obtain ⟨π', hQ'⟩ := h₃
  have g₀ : ∀ z ∈ Z, ∃ z' : Z, (fun z : Z => z.1) z' = z := fun z hz => ⟨⟨z, hz⟩, rfl⟩
  have g₁ := IsKoszulQuotient.nonempty_homology (ι := ι) (S' := S.restrictSpace Z)
    (j := fun z : Z => z.1) (c := 1) (p := 0) γ hP g₀
    (P := EquivariantFactorization.ofPotentialEqObj hF (EquivariantFactorization.tensorObj P A))
    (Q := EquivariantFactorization.ofPotentialEqObj hF'
      (EquivariantFactorization.tensorObj Q₁ (A.restrict Z)))
    (Φ := tensorSplitLeft A.carrier Φ) (π := π') hQ' φ d
  obtain ⟨e⟩ := g₁
  have ht : d * twistCharacter ((1 : EquivGroup G n ℓ →* ℂˣ).comp (torusIncl G n ℓ)) 0 = d :=
    MonoidHom.ext fun x => by simp [twistCharacter]
  suffices H : ∀ d', d * twistCharacter ((1 : EquivGroup G n ℓ →* ℂˣ).comp (torusIncl G n ℓ)) 0 = d' →
      Nonempty ((((EquivariantFactorization.ofPotentialEqObj hF
          (EquivariantFactorization.tensorObj P A)).cechModule φ).Homology Finset.univ d) ≃ₗ[ℂ]
        ((EquivariantFactorization.ofPotentialEqObj hF'
            (EquivariantFactorization.tensorObj Q₁ (A.restrict Z))).cechModule
          (φ.along (fun z : Z => z.1) (fun _ _ => rfl) fun a ha => ⟨a, ha, rfl⟩)).Homology
            Finset.univ d') from H d ht
  rintro d' rfl
  exact ⟨e⟩

end MatrixFactorization.IsKoszulQuotient
