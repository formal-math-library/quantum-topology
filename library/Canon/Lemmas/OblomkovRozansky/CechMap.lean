/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationCech

/-!
# Maps of Čech complexes of factorisations

An injective map of the fixed cochains of two factorisations on spaces with covers by semi-invariant
functions, commuting with the functions, the total operators and, through a surjection of the tori
and up to a character, the tori and the parities, identifies their Čech homologies in corresponding
weights as soon as it reaches the weight vectors concerned.

## Main results

* `MatrixFactorization.EquivariantFactorization.nonempty_cechHomology_equiv`.
-/

noncomputable section

open LocalizedCech MvPolynomial

namespace MatrixFactorization

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)}

/-- A homomorphism of tori with the parity left alone. -/
abbrev signedTorusMap (θ : ScaledTorus n ℓ' →* ScaledTorus n ℓ) :
    ScaledTorus n ℓ' × ℤˣ →* ScaledTorus n ℓ × ℤˣ :=
  θ.prodMap (MonoidHom.id ℤˣ)

/-- A character of the torus times a power of the parity. -/
def twistCharacter (χ : ScaledTorus n ℓ →* ℂˣ) (e : ℕ) : ScaledTorus n ℓ × ℤˣ →* ℂˣ where
  toFun x := χ x.1 * Units.map (Int.castRingHom ℂ).toMonoidHom x.2 ^ e
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_pow]
    ac_rfl

theorem twistCharacter_apply (χ : ScaledTorus n ℓ →* ℂˣ) (e : ℕ) (s : ScaledTorus n ℓ) (u : ℤˣ) :
    (twistCharacter χ e (s, u) : ℂ) = (χ s : ℂ) * ((u : ℤ) : ℂ) ^ e := by
  simp [twistCharacter]

/-- The degree character of one torus is that of another along a map fixing the scaling. -/
theorem degreeCharacter_signedTorusMap {θ : ScaledTorus n ℓ' →* ScaledTorus n ℓ}
    (hθ : ∀ s, (θ s).2 = s.2) (d : ℤ) (x : ScaledTorus n ℓ' × ℤˣ) :
    degreeCharacter n ℓ d (signedTorusMap θ x) = degreeCharacter n ℓ' d x := by
  simp [degreeCharacter, hθ]

/-- The weight of a degree pulls back to that of the degree. -/
theorem cochainDegree_signedTorusMap {θ : ScaledTorus n ℓ' →* ScaledTorus n ℓ}
    (hθ : ∀ s, (θ s).2 = s.2) (q t : ℤ) (ε : ZMod 2) :
    (cochainDegree n ℓ q t ε).comp (signedTorusMap θ) = cochainDegree n ℓ' q t ε :=
  MonoidHom.ext fun x => by simp [cochainDegree, hθ]

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {S' : BorelSpace G' R₀' n ℓ'}
  {F' : S'.Point → ℂ} (P : MixedFactorization S F) (Q : MixedFactorization S' F')
  {ι : Type}

theorem cechModule_smul_X (φ : S.CoverFamily ι) (i : ι) (m : (P.cechModule φ).carrier) :
    ((X i : MvPolynomial ι ℂ) • m).1 = S.potentialMul (φ.fn i : S.Point → ℂ) m.1 :=
  funext fun T => funext fun z => by
    show (φ.eval (X i) : S.Point → ℂ) z • m.1 T z = _
    rw [show φ.eval (X i) = φ.fn i from aeval_X _ _]
    rfl

/-- **An injective map of fixed cochains identifies the Čech homologies.** -/
theorem nonempty_cechHomology_equiv [Fintype ι] [LinearOrder ι] (φ : S.CoverFamily ι)
    (φ' : S'.CoverFamily ι) (θ : ScaledTorus n ℓ' →* ScaledTorus n ℓ)
    (hθ : Function.Surjective θ) (hθ2 : ∀ s, (θ s).2 = s.2)
    (hweight : ∀ i s, φ'.weight i s = φ.weight i (θ s))
    (Φ : S.fixedCochains P.rep →ₗ[ℂ] S'.fixedCochains Q.rep) (hinj : Function.Injective Φ)
    (hscal : ∀ i (m m' : S.fixedCochains P.rep),
      m'.1 = S.potentialMul (φ.fn i : S.Point → ℂ) m.1 →
        (Φ m').1 = S'.potentialMul (φ'.fn i : S'.Point → ℂ) (Φ m).1)
    (htotal : ∀ m m' : S.fixedCochains P.rep, m'.1 = P.total m.1 → (Φ m').1 = Q.total (Φ m).1)
    (χ : ScaledTorus n ℓ' →* ℂˣ) (e : ℕ)
    (haction : ∀ (s : ScaledTorus n ℓ') (m m' : S.fixedCochains P.rep),
      m'.1 = formsAction S P.rep (θ s) m.1 →
        formsAction S' Q.rep s (Φ m).1 = (χ s : ℂ) • (Φ m').1)
    (hsign : ∀ m m' : S.fixedCochains P.rep, m'.1 = Forms.totalSign P.sign m.1 →
      Forms.totalSign Q.sign (Φ m).1 = (-1 : ℂ) ^ e • (Φ m').1)
    (hsurj : ∀ (w : ScaledTorus n ℓ × ℤˣ →* ℂˣ),
      ∀ m' ∈ (Q.cechModule φ').weightSpace (w.comp (signedTorusMap θ) * twistCharacter χ e),
        ∃ m : S.fixedCochains P.rep, Φ m = m')
    (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ] (Q.cechModule φ').Homology Finset.univ
      (c.comp (signedTorusMap θ) * twistCharacter χ e)) := by
  let g : (P.cechModule φ).carrier → (Q.cechModule φ').carrier := fun m => Φ m
  have hX : ∀ (i : ι) (m : (P.cechModule φ).carrier),
      g ((X i : MvPolynomial ι ℂ) • m) = (X i : MvPolynomial ι ℂ) • g m := fun i m =>
    Subtype.ext ((hscal i m _ (P.cechModule_smul_X φ i m)).trans
      (Q.cechModule_smul_X φ' i (Φ m)).symm)
  let f : (P.cechModule φ).carrier →ₗ[MvPolynomial ι ℂ] (Q.cechModule φ').carrier :=
    { toFun := g
      map_add' := fun m m' => map_add Φ m m'
      map_smul' := fun p m => by
        show g (p • m) = p • g m
        induction p using MvPolynomial.induction_on generalizing m with
        | C a =>
          rw [show (C a : MvPolynomial ι ℂ) = algebraMap ℂ _ a from rfl, algebraMap_smul,
            algebraMap_smul]
          exact map_smul Φ a m
        | add p q hp hq => rw [add_smul, add_smul, ← hp, ← hq]; exact map_add Φ _ _
        | mul_X p i hp => rw [mul_smul, mul_smul, hp, hX] }
  have hf : ∀ m, f ((P.cechModule φ).differential m) = (Q.cechModule φ').differential (f m) :=
    fun m => Subtype.ext (htotal m _ rfl)
  have hact : ∀ (x : ScaledTorus n ℓ' × ℤˣ) (m : (P.cechModule φ).carrier),
      (Q.cechModule φ').action x (f m) =
        (twistCharacter χ e x : ℂ) • f ((P.cechModule φ).action (signedTorusMap θ x) m) := by
    rintro ⟨s, u⟩ m
    refine Subtype.ext ?_
    show (Q.fixedAction (s, u) (Φ m)).1 = _ • (Φ (P.fixedAction (θ s, u) m)).1
    rw [twistCharacter_apply]
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [Q.fixedAction_one_right, haction s m _ (P.fixedAction_one_right _ m)]
      simp
    · have h1 := hsign m ⟨_, P.totalSign_mem_fixedCochains m.2⟩ rfl
      rw [Q.fixedAction_neg_one, h1, map_smul,
        haction s ⟨_, P.totalSign_mem_fixedCochains m.2⟩ _ (P.fixedAction_neg_one _ m), smul_smul]
      simp [mul_comm]
  have hbij : ∀ w : ScaledTorus n ℓ × ℤˣ →* ℂˣ,
      Set.BijOn f ((P.cechModule φ).weightSpace w)
        ((Q.cechModule φ').weightSpace (w.comp (signedTorusMap θ) * twistCharacter χ e)) := by
    intro w
    refine ⟨fun m hm x => ?_, hinj.injOn, fun m' hm' => ?_⟩
    · rw [hact, hm (signedTorusMap θ x), LinearMap.map_smul_of_tower, smul_smul, mul_comm]
      rfl
    · obtain ⟨m₀, rfl⟩ := hsurj w m' hm'
      obtain ⟨m, rfl⟩ : ∃ m : (P.cechModule φ).carrier, m = m₀ := ⟨m₀, rfl⟩
      refine ⟨m, fun y => hinj ?_, rfl⟩
      obtain ⟨s, hs⟩ := hθ y.1
      have hy : signedTorusMap θ (s, y.2) = y := Prod.ext hs rfl
      have h := hm' (s, y.2)
      rw [show (Q.cechModule φ').action (s, y.2) (Φ m) = _ from hact (s, y.2) m, hy] at h
      have hne : (twistCharacter χ e (s, y.2) : ℂ) ≠ 0 := Units.ne_zero _
      refine smul_right_injective _ hne ?_
      show _ • f _ = _ • f _
      refine h.trans ?_
      show ((((w.comp (signedTorusMap θ) * twistCharacter χ e) (s, y.2) : ℂˣ)) : ℂ) • f m =
        (twistCharacter χ e (s, y.2) : ℂ) • f ((w y : ℂ) • m)
      rw [LinearMap.map_smul_of_tower, smul_smul, MonoidHom.mul_apply, MonoidHom.comp_apply, hy,
        Units.val_mul, mul_comm]
  refine ⟨WeightedModule.homologyEquiv hf fun j J _ k => ?_⟩
  have hprod : ∀ x, WeightedModule.weightProd φ'.signedWeight J x =
      WeightedModule.weightProd φ.signedWeight J (signedTorusMap θ x) := fun x => by
    simp [WeightedModule.weightProd, CoverFamily.signedWeight, hweight]
  convert hbij (c * degreeCharacter n ℓ (-1) ^ j * degreeCharacter n ℓ (-1) ^ J.card *
    WeightedModule.weightProd φ.signedWeight J ^ k) using 2
  refine congrArg (Q.cechModule φ').weightSpace (MonoidHom.ext fun x => ?_)
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.zpow_apply, MonoidHom.pow_apply,
    degreeCharacter_signedTorusMap hθ2, hprod]
  ac_rfl

end EquivariantFactorization

end MatrixFactorization
