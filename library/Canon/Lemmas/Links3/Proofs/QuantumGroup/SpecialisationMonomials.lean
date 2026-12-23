/-
The monomials of the specialised form in the proofs and the official ones.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVectorScale
import Canon.Lemmas.QuantumGroup.DCK.KoszulInstance
import Canon.Lemmas.QuantumGroup.DCK.LCenterCoordinates
import Canon.Published3.QuantumGroup.SpecialisationPBW

/-!
# Monomials of the specialised form

The proofs about the specialised De Concini–Kac form `U_ζ` take the images `ω(E_β)` of the positive
root vectors under the Chevalley involution as negative root vectors.  The official ones are
multiples of them, with the factors `Published3.Links.RootVectorScale.scale`.  So are the monomials
of the bases in these proofs, and the coordinates of the `l`-centre, where the factors are signs.

## Main results

* `Published3.Links.SpecialisationMonomials.specPos_eq`: the positive parts agree.
* `Published3.Links.SpecialisationMonomials.pbwMonomial_eq_smul_basis`: the official monomials as
  multiples of the leading basis over the torus.
* `Published3.Links.SpecialisationMonomials.lCenterCoordinates_eq`: the coordinates of the
  `l`-centre agree up to the signs of the `F_β ^ l`.
-/

namespace Published3.Links.SpecialisationMonomials

open QuantumGroup QuantumGroup.Uq RootVectorScale

/-- **The positive parts of the specialised form agree.** -/
theorem specPos_eq {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ) :
    Uq.specPos k C ζ = Published3.deConciniKacSpecialization.posPart k C ζ :=
  rfl

/-- An ordered product of multiples. -/
theorem prod_ofFn_smul {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ} (c : Fin n → k)
    (x : Fin n → A) : (List.ofFn fun r => c r • x r).prod = (∏ r, c r) • (List.ofFn x).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, Fin.prod_univ_succ,
      smul_mul_smul_comm]

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {w : List I}

/-- The official monomials are multiples of the monomials in the `ω(E_β)`, the `K_μ` and the
`E_β`. -/
theorem pbwMonomial_eq_smul (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ) (hw : C.IsLongestWord w)
    (m n : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    Published3.deConciniKacSpecialization.pbwMonomial k C ζ w m μ n =
      (∏ r, (scale ζ C w r : k) ^ m r) • specMonomial hC hζ hw (m, μ, n) := by
  rw [specMonomial_eq_mul hC hζ hw, map_list_prod, List.map_ofFn, ← smul_mul_assoc,
    ← smul_mul_assoc, ← prod_ofFn_smul, Published3.deConciniKacSpecialization.pbwMonomial]
  simp only [spec_negRootVector_eq hC hζ, smul_pow, Function.comp_apply, map_pow]

/-- **The coordinates of the `l`-centre agree with the official ones** up to the signs
`(-1) ^ (ht β - 1)` of the `F_β ^ l`. -/
theorem lCenterCoordinates_eq {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    (s : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (a : k) :
    Published3.deConciniKacSpecialization.lCenterCoordinates k C ζ w l (.single s a) =
      Uq.lCenterEquiv hC hl hodd hd hζ hw
        (.single s ((∏ r, ((-1) ^ (∑ i, C.wordRoot w r i - 1)) ^ s.1 r) * a)) := by
  have h1 : Published3.deConciniKacSpecialization.lCenterCoordinates k C ζ w l (.single s a) =
      a • Published3.deConciniKacSpecialization.pbwMonomial k C ζ w (l • s.1) (l • s.2.1)
        (l • s.2.2) := Finsupp.linearCombination_single k a s
  have h2 : ∀ r, (scale ζ C w r : k) ^ l = (-1) ^ (∑ i, C.wordRoot w r i - 1) := fun r => by
    rw [← Units.val_pow_eq_pow_val, scale_pow hodd (Units.ext hζ.pow_eq_one),
      Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]
  rw [h1, pbwMonomial_eq_smul hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw,
    coe_lCenterEquiv_single, smul_smul, mul_comm a]
  simp only [Pi.smul_apply, smul_eq_mul, pow_mul, h2]
  rfl

/-- **The official monomials are multiples of the leading basis over the torus.** -/
theorem pbwMonomial_eq_smul_basis {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k]
    {C : CartanDatum I} {ζ : kˣ} {w : List I} (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
    (hw : C.IsLongestWord w) (m n : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    Published3.deConciniKacSpecialization.pbwMonomial k C ζ w m μ n =
      ((∏ r, (scale ζ C w r : k) ^ m r) *
          ((ζ ^ C.latticeForm (C.wordWeight w n) μ : kˣ) : k)) •
        (Uq.specLeadingPBW hC hζ hw).basis (Fin.append m n, ⇑μ) := by
  have hindex : koszulIndex w (Fin.append m n) = (m, (0 : I →₀ ℤ), n) :=
    Prod.ext (funext fun r => Fin.append_left _ _ r)
      (Prod.ext rfl (funext fun r => Fin.append_right _ _ r))
  have hx : (Uq.specLeadingPBW hC hζ hw).x (Fin.append m n) = specMonomial hC hζ hw (m, 0, n) :=
    congrArg (specMonomial hC hζ hw) hindex
  have hK : (Uq.specLeadingPBW hC hζ hw).K (.ofAdd ⇑μ) = deConciniKacSpecialization.K k C ζ μ :=
    congrArg (deConciniKacSpecialization.K k C ζ) (Finsupp.equivFunOnFinite.symm_apply_apply μ)
  have hb := (Uq.specLeadingPBW hC hζ hw).basis_apply (Fin.append m n, ⇑μ)
  rw [hx, hK, specMonomial_mul_K hC hζ hw, zero_add] at hb
  rw [pbwMonomial_eq_smul hC hζ hw, hb, smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, mul_one]

end Published3.Links.SpecialisationMonomials
