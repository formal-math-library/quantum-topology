import Canon.Lemmas.Links3.Proofs.QuantumGroup.GenericSpecialisation
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.FormStar
import Canon.Published3.QuantumGroup.StarStructure

/-!
# The star structures of a quantum group

The proofs have a star on the quantum group of a root datum over `ℚ(q)`, on its Lusztig form over
`ℚ[q, q⁻¹]` and on the specialisation of this form at a complex number `ζ` with `|ζ| = 1`. They are
the official star structures.

## Main results

* `quantumGroupEquiv_starHom`: the quantum group over `ℚ(q)`.
* `star_smul_ofIntegral`: the Lusztig form. The official one is over `ℤ[q, q⁻¹]`, and it spans the
  one of the proofs (`span_range_ofIntegral`).
* `otherEquiv_star`: the specialisation.
-/

noncomputable section

namespace Published3.Links.QuantumGroupStar

open _root_.QuantumGroup RootDatum
open scoped ComplexConjugate

/-- The official star structure of the quantum group over `ℚ(q)` is the star map. -/
private theorem star_eq {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (L : LatticeDatum C Λ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) L) :
    (QuantumGroup.starStructure L ratFuncBar ratFuncBar_ratFuncBar
      StarStructure.units_map_ratFuncBar).star x =
        StarStructure.starMap L ratFuncBar StarStructure.units_map_ratFuncBar x :=
  StarStructure.star_eq_starMap L ratFuncBar _ (StarStructure.existsUnique_starRing L ratFuncBar
    StarStructure.units_map_ratFuncBar ratFuncBar_ratFuncBar).choose_spec.1 x

/-- The isomorphism of the quantum groups over `ℚ(q)` carries the star of the proofs to the official
one. -/
theorem quantumGroupEquiv_starHom {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I}
    (R : Canon.RootDatum D X) (x : Canon.QuantumGroup R Canon.qVar) :
    quantumGroupEquiv R Canon.qVar (Canon.QuantumGroup.starHom R x).unop =
      (QuantumGroup.starStructure (latticeDatum R) ratFuncBar ratFuncBar_ratFuncBar
        StarStructure.units_map_ratFuncBar).star (quantumGroupEquiv R Canon.qVar x) := by
  refine Eq.trans ?_ (star_eq (latticeDatum R) (quantumGroupEquiv R Canon.qVar x)).symm
  let e : Canon.QuantumGroup R Canon.qVar ≃ₐ[RatFunc ℚ]
    Uq (RatFunc ℚ) (genericParameter ℚ) (latticeDatum R) := quantumGroupEquiv R Canon.qVar
  have hE : ∀ i, e (Canon.QuantumGroup.E i) = Uq.E _ _ _ i := quantumGroupEquiv_E R Canon.qVar
  have hF : ∀ i, e (Canon.QuantumGroup.F i) = Uq.F _ _ _ i := quantumGroupEquiv_F R Canon.qVar
  have hK : ∀ γ, e (Canon.QuantumGroup.K γ) = Uq.K _ _ _ γ := quantumGroupEquiv_K R Canon.qVar
  change e (Canon.QuantumGroup.starHom R x).unop = StarStructure.starMap _ _ _ (e x)
  induction x using Canon.QuantumGroup.induction_generators with
  | algebraMap r =>
    rw [Canon.QuantumGroup.starHom_algebraMap, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      AlgEquiv.commutes, AlgEquiv.commutes, StarStructure.starMap_algebraMap]
    rfl
  | E i => rw [Canon.QuantumGroup.starHom_E, hE, StarStructure.starMap_E, MulOpposite.unop_op, hF]
  | F i => rw [Canon.QuantumGroup.starHom_F, hF, StarStructure.starMap_F, MulOpposite.unop_op, hE]
  | K γ => rw [Canon.QuantumGroup.starHom_K, hK, StarStructure.starMap_K, MulOpposite.unop_op, hK]
  | mul a b ha hb =>
    rw [map_mul, MulOpposite.unop_mul, map_mul, ha, hb, map_mul, StarStructure.starMap_mul]
  | add a b ha hb => rw [map_add, MulOpposite.unop_add, map_add, ha, hb, map_add, map_add]

variable {I : Type*} (C : CartanDatum I)

/-- On the root lattice the isomorphism `Uq.genericEquiv` carries the official star to the star of
the proofs. -/
private theorem genericEquiv_starMap
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    Uq.genericEquiv C (StarStructure.starMap (RootDatum.rootLattice C) ratFuncBar
      StarStructure.units_map_ratFuncBar x) =
      (Canon.QuantumGroup.starHom C.toOther.rootLattice (Uq.genericEquiv C x)).unop := by
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [StarStructure.starMap_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes]
    exact (congrArg MulOpposite.unop (Canon.QuantumGroup.starHom_algebraMap r)).symm
  | E i =>
    rw [StarStructure.starMap_E, Uq.genericEquiv_E, Uq.genericEquiv_F,
      Canon.QuantumGroup.starHom_E, MulOpposite.unop_op]
  | F i =>
    rw [StarStructure.starMap_F, Uq.genericEquiv_E, Uq.genericEquiv_F,
      Canon.QuantumGroup.starHom_F, MulOpposite.unop_op]
  | K μ =>
    rw [StarStructure.starMap_K, Uq.genericEquiv_K, Uq.genericEquiv_K,
      Canon.QuantumGroup.starHom_K, MulOpposite.unop_op]
  | add x y hx hy => simp only [map_add, hx, hy, MulOpposite.unop_add]
  | mul x y hx hy =>
    simp only [map_mul, StarStructure.starMap_mul, hx, hy, MulOpposite.unop_mul]

/-- The Lusztig form over `ℤ[q, q⁻¹]` inside the one of the proofs over `ℚ[q, q⁻¹]`. -/
def ofIntegral : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) →+* Canon.lusztigForm C.toOther where
  toFun x := Uq.lusztigFormOtherEquiv C ⟨x.1, Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2⟩
  map_one' := Subtype.ext (map_one (Uq.genericEquiv C))
  map_mul' x y := Subtype.ext (map_mul (Uq.genericEquiv C) x.1 y.1)
  map_zero' := Subtype.ext (map_zero (Uq.genericEquiv C))
  map_add' x y := Subtype.ext (map_add (Uq.genericEquiv C) x.1 y.1)

/-- The embedding of the form over `ℤ[q, q⁻¹]` is the isomorphism of the quantum groups. -/
theorem coe_ofIntegral (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    (ofIntegral C x : Canon.GenericQuantumGroup C.toOther) = Uq.genericEquiv C x.1 :=
  rfl

/-- The form over `ℤ[q, q⁻¹]` spans the form of the proofs over `ℚ[q, q⁻¹]`. -/
theorem span_range_ofIntegral :
    Submodule.span (LaurentPolynomial ℚ) (Set.range (ofIntegral C)) = ⊤ := by
  let S : Submodule (LaurentPolynomial ℚ) (Canon.lusztigForm C.toOther) :=
    Submodule.span (LaurentPolynomial ℚ) (Set.range (ofIntegral C))
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha b hb
    refine (Submodule.span_mul_span _ (Set.range (ofIntegral C)) _).trans_le
      (Submodule.span_mono ?_) (Submodule.mul_mem_mul ha hb)
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u * v, map_mul _ u v⟩
  refine Submodule.eq_top_iff'.2 ?_
  rintro ⟨y, hy⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    refine Submodule.subset_span ?_
    rcases hy with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
    · exact ⟨⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩,
        Subtype.ext (Uq.genericEquiv_dividedPower_E C i n)⟩
    · exact ⟨⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩,
        Subtype.ext (Uq.genericEquiv_dividedPower_F C i n)⟩
    · exact ⟨⟨_, Uq.K_mem_lusztigForm μ⟩, Subtype.ext (Uq.genericEquiv_K C μ)⟩
  | algebraMap c =>
    have h := S.smul_mem c (Submodule.subset_span ⟨1, map_one (ofIntegral C)⟩)
    rwa [← Algebra.algebraMap_eq_smul_one] at h
  | add a b ha hb h₁ h₂ => exact S.add_mem h₁ h₂
  | mul a b ha hb h₁ h₂ => exact hmul _ h₁ _ h₂

/-- The official star on the form over `ℤ[q, q⁻¹]` is the star map. -/
private theorem star_eq_integralStarMap {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (L : LatticeDatum C Λ) (x : Uq.lusztigForm ℤ ℚ L) :
    (QuantumGroup.lusztigStarStructure L).star x = StarStructure.integralStarMap L x :=
  Subtype.ext (((StarStructure.existsUnique_integral_starRing L _
    (StarStructure.existsUnique_starRing L ratFuncBar StarStructure.units_map_ratFuncBar
      ratFuncBar_ratFuncBar).choose_spec.1).choose_spec.1 x).trans (star_eq L x.1))

/-- **The Lusztig form.** The star of the proofs on the form over `ℚ[q, q⁻¹]` is the antilinear
extension of the official star on the form over `ℤ[q, q⁻¹]`. -/
theorem star_smul_ofIntegral (c : LaurentPolynomial ℚ)
    (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    Canon.lusztigForm.star C.toOther (c • ofIntegral C x) =
      LaurentPolynomial.invert c •
        ofIntegral C ((QuantumGroup.lusztigStarStructure (RootDatum.rootLattice C)).star x) := by
  rw [Canon.lusztigForm.star_smul, star_eq_integralStarMap]
  exact congrArg _ (Subtype.ext (genericEquiv_starMap C x.1).symm)

/-- **The specialisation.** At a complex number `ζ` with `|ζ| = 1` the isomorphism of the
specialisations carries the official star to the star of the proofs. -/
theorem otherEquiv_star {I : Type} (C : CartanDatum I) {ζ : ℂˣ}
    (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) (x : RestrictedUq (RootDatum.rootLattice C) ℂ ζ) :
    RestrictedUq.otherEquiv C ℂ ζ ((QuantumGroup.specialisedStarStructure (RootDatum.rootLattice C)
      (starRingEnd ℂ) Complex.conj_conj (Units.ext hζ)).star x) =
      Canon.LusztigSpecialisation.star hζ (RestrictedUq.otherEquiv C ℂ ζ x) := by
  refine (congrArg _ (StarStructure.star_eq_specialisationStarMap _ ζ (starRingEnd ℂ)
    (Units.ext hζ) (StarStructure.existsUnique_specialisation_starRing (RootDatum.rootLattice C) ζ
      (starRingEnd ℂ) (Units.ext hζ) Complex.conj_conj).choose_spec.1 x)).trans ?_
  induction x using StarStructure.induction_smul with
  | hs b u =>
    have h := star_smul_ofIntegral C 1 u
    rw [map_one, one_smul, one_smul, star_eq_integralStarMap] at h
    rw [StarStructure.specialisationStarMap_smul_of, map_smul, map_smul,
      Canon.LusztigSpecialisation.star_smul, RestrictedUq.otherEquiv_ofLusztigForm,
      RestrictedUq.otherEquiv_ofLusztigForm, Canon.LusztigSpecialisation.star_ofForm]
    exact congrArg (conj b • Canon.LusztigSpecialisation.ofForm C.toOther ζ ·) h.symm
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Published3.Links.QuantumGroupStar
