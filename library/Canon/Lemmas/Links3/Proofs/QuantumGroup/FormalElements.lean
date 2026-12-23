import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.SharedLemmasB.Proofs.DrinfeldJimbo
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Lemmas.QuantumGroup.OfUq.FieldChange
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.UhComp.FormParameter
import Canon.Lemmas.QuantumGroup.UhIntegral.Transcendental
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LegAdjoint
import Canon.QuantumGroup.UhCompHopf
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# Elements and the antipode of the formal quantum group

`Canon.FormalQuantumGroup` of a Cartan datum is the official quantum group at `q = e^{ℏ / 2}`
(`Published3.Links.FormalQuantumGroup.equiv`).  The elements `kElement` are the official `K_i` and
their inverses, also when these are taken in the quantum group over the field of rational functions
in `v`, and the antipodes agree.

## Main results

* `exists_ringHom_uqRoot`: the elements `K` of the quantum group over `k(v)`.
* `existsUnique_equiv_antipode`: the antipode.
* `fallingSeries_eq_qFallingProd`: the products `(Q ^ u - 1) (Q ^ (u - 1) - 1) ⋯`.
-/

noncomputable section

open PowerSeries TensorProduct QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

namespace Published3.Links.FormalQuantumGroup

variable {I : Type*} {C : CartanDatum I}

section Elements

variable {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i)

/-- The element `kElement` with the sign `+` goes to the official `K_i`. -/
theorem equiv_kElement_true (i : I) :
    equiv C d hd (kElement C.toOther.a d i true) = UhB.K k C (halfParameter k) i :=
  equiv_kSeries hd i

/-- The element `kElement` with the sign `-` goes to the inverse of the official `K_i`. -/
theorem equiv_kElement_false (i : I) :
    equiv C d hd (kElement C.toOther.a d i false) =
      ((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) := by
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  rw [← equiv_kElement_true hd, ← map_mul, kElement, kElement, ← map_mul]
  simp only [if_true, Bool.false_eq_true, if_false, kSeries, smul_neg]
  rw [expSeries_mul_neg, map_one, map_one]

end Elements

section Rational

variable {k : Type*} [Field k] [Algebra ℚ k] {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i)

variable (k) in
/-- The constant coefficient of `1 / 2`. -/
theorem constantCoeff_halfParameter_ne_zero : constantCoeff (halfParameter k) ≠ 0 := by
  have := algebraRat.charZero k
  simp [halfParameter]

variable (k) in
/-- The field of rational functions in `v` as a subfield of the field of Laurent series, with
`v = e^{ℏ / 2}`. -/
theorem exists_ringHom_ratFunc : ∃ σ : RatFunc k →+* FractionRing k⟦X⟧,
    Units.map (σ : RatFunc k →* FractionRing k⟦X⟧) (ratParam k) =
      UhB.qFrac k (halfParameter k) := by
  have := algebraRat.charZero k
  have h : Transcendental k ((UhB.qFrac k (halfParameter k) : (FractionRing k⟦X⟧)ˣ) :
      FractionRing k⟦X⟧) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧))).2
      (PowerSeries.transcendental_of_coeff_one_ne_zero _
        (by rw [UhB.q_coeff_one]; exact constantCoeff_halfParameter_ne_zero k))
  have hσ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
    (Polynomial.aeval _).toRingHom (transcendental_iff_injective.1 h)
  refine ⟨RatFunc.liftRingHom _ hσ, Units.ext ?_⟩
  have hX : (RatFunc.X : RatFunc k) = algebraMap (Polynomial k) (RatFunc k) Polynomial.X /
      algebraMap (Polynomial k) (RatFunc k) 1 := by simp
  refine (congrArg (RatFunc.liftRingHom _ hσ) hX).trans ?_
  rw [RatFunc.liftRingHom_apply_div]
  simp

variable [Fintype I] [DecidableEq I]

include hd in
/-- **The elements `K` of the rational form.**  The quantum group over the field of rational
functions in `v`, with its torus on the root lattice, maps to the formal quantum group with Laurent
series as scalars, by `v ↦ e^{ℏ / 2}`; in finite type this is an embedding.  The official elements
`K` of a simple root and of its negative go to the two elements `kElement`. -/
theorem exists_ringHom_uqRoot :
    ∃ (σ : RatFunc k →+* FractionRing k⟦X⟧)
      (φ : UqRoot k (SharedLemmasB.DrinfeldJimbo.gram C.toOther) →+*
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] Canon.FormalQuantumGroup C.toOther.a d),
      σ RatFunc.X = algebraMap k⟦X⟧ _ (UhB.q k (halfParameter k)) ∧
      (∀ c x, φ (c • x) = σ c • φ x) ∧ (C.IsFiniteType → Function.Injective φ) ∧
      (∀ i, φ (DrinfeldJimbo.E i) = 1 ⊗ₜ E C.toOther.a d i) ∧
      (∀ i, φ (DrinfeldJimbo.F i) = 1 ⊗ₜ F C.toOther.a d i) ∧
      (∀ i, φ (DrinfeldJimbo.K (Pi.single i 1)) = 1 ⊗ₜ kElement C.toOther.a d i true) ∧
      ∀ i, φ (DrinfeldJimbo.K (-Pi.single i 1)) = 1 ⊗ₜ kElement C.toOther.a d i false := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_ratFunc k
  obtain ⟨e, hE, hF, hK⟩ := SharedLemmasB.DrinfeldJimbo.exists_equiv_uqRoot C.toOther k
  have ht := constantCoeff_halfParameter_ne_zero k
  let ε := e.trans (Uq.otherEquiv C (ratParam k)).symm
  let ψ : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C (halfParameter k) ≃ₐ[FractionRing k⟦X⟧]
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] Canon.FormalQuantumGroup C.toOther.a d :=
    Algebra.TensorProduct.congr AlgEquiv.refl (equiv C d hd).symm
  let χ := (UhB.ofUq k C _ ht).toRingHom.comp (Uq.fieldChange σ (ratParam k) _ _ hσ)
  have key : ∀ x y z u, e x = Uq.otherEquiv C (ratParam k) y →
      χ y = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] z → equiv C d hd u = z →
      ψ (χ (ε x)) = 1 ⊗ₜ u := by
    rintro x y _ u hx hy rfl
    rw [show ε x = (Uq.otherEquiv C (ratParam k)).symm (e x) from rfl, hx,
      AlgEquiv.symm_apply_apply, hy]
    exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans
      (congrArg _ ((equiv C d hd).symm_apply_apply u))
  refine ⟨σ, ((ψ : _ →+* _).comp χ).comp (ε : _ →+* _), congrArg Units.val hσ, fun c x => ?_,
    fun hC => ?_, fun i => key _ _ _ _ ((hE i).trans (Uq.otherEquiv_E C _ i).symm)
      (UhB.ofUq_comp_fieldChange_E hσ ht i) (equiv_E hd i),
    fun i => key _ _ _ _ ((hF i).trans (Uq.otherEquiv_F C _ i).symm)
      (UhB.ofUq_comp_fieldChange_F hσ ht i) (equiv_F hd i),
    fun i => key _ _ _ _ ((hK _).trans ?_) (UhB.ofUq_comp_fieldChange_K_single hσ ht i)
        (equiv_kElement_true hd i),
    fun i => key _ _ _ _ ((hK _).trans ?_) (UhB.ofUq_comp_fieldChange_K_single_neg hσ ht i)
        (equiv_kElement_false hd i)⟩
  · change ψ (χ (ε (c • x))) = σ c • ψ (χ (ε x))
    rw [map_smul, UhB.ofUq_comp_fieldChange_smul, map_smul]
  · exact ψ.injective.comp ((UhB.ofUq_comp_fieldChange_injective hσ hC ht).comp ε.injective)
  · rw [Uq.otherEquiv_K]
    simp [Pi.single_apply, ite_smul]
  · rw [Uq.otherEquiv_K]
    simp [Pi.single_apply, ite_smul]

end Rational

section Antipode

variable {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ} {w : List I}
  (h : IsStandardData C.toOther d w)
include h

/-- The isomorphism with the official quantum group keeps the antipode. -/
theorem equiv_antipode (x : Canon.FormalQuantumGroup C.toOther.a d) :
    equiv C d h.coe_scaling (h.antipode x).unop =
      UhB.antipode k C (halfParameter k) (equiv C d h.coe_scaling x) := by
  let e := equiv C d h.coe_scaling
  suffices (AlgHom.op e.toAlgHom).comp (h.antipode.comp e.symm.toAlgHom) =
      UhB.antipodeHom k C (halfParameter k) by
    have := congrArg MulOpposite.unop (DFunLike.congr_fun this (e x))
    refine Eq.trans ?_ this
    change _ = e (h.antipode (e.symm (e x))).unop
    rw [e.symm_apply_apply]
  have key : ∀ y z, e y = z → e (h.antipode y).unop = UhB.antipode k C (halfParameter k) z →
      (AlgHom.op e.toAlgHom).comp (h.antipode.comp e.symm.toAlgHom) z =
        UhB.antipodeHom k C (halfParameter k) z := by
    rintro y _ rfl hy
    refine MulOpposite.unop_injective (Eq.trans ?_ hy)
    change e (h.antipode (e.symm (e y))).unop = _
    rw [e.symm_apply_apply]
  refine UhB.hom_ext (fun i => key _ _ (equiv_E h.coe_scaling i) ?_)
    (fun i => key _ _ (equiv_F h.coe_scaling i) ?_) fun i => key _ _ (equiv_H h.coe_scaling i) ?_
  · rw [IsStandardData.antipode, antipodeHom_E, UhB.antipode_E, map_neg, map_mul]
    exact congrArg Neg.neg (congrArg₂ (· * ·) (equiv_kElement_false h.coe_scaling i)
      (equiv_E h.coe_scaling i))
  · rw [IsStandardData.antipode, antipodeHom_F, UhB.antipode_F, map_neg, map_mul]
    exact congrArg Neg.neg (congrArg₂ (· * ·) (equiv_F h.coe_scaling i)
      (equiv_kElement_true h.coe_scaling i))
  · rw [IsStandardData.antipode, antipodeHom_H, UhB.antipode_H, map_neg]
    exact congrArg Neg.neg (equiv_H h.coe_scaling i)

omit h in
/-- The constants of the form with `B i i = 2 d_i` are all `1 / 2`. -/
theorem formConstant_eq (B : C.InvariantForm k) (hB : ∀ i, B.1 i i = 2 * C.d i) :
    C.formConstant k B = fun _ => halfParameter k := by
  refine funext fun κ => ?_
  induction κ using Quot.ind with | mk i => ?_
  change PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))) = _
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  rw [hB, halfParameter, ← map_natCast (algebraMap ℚ k), ← map_ofNat (algebraMap ℚ k), ← map_mul,
    ← map_mul]
  congr 2
  field_simp
  norm_num

/-- The isomorphism with the official quantum group, for a family of parameters equal to `1 / 2`. -/
theorem existsUnique_equiv_ofSeries {t : C.Component → k⟦X⟧} (ht : t = fun _ => halfParameter k) :
    ∃! e : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k⟦X⟧] UhComp.ofSeries k C t,
      (∀ i, e (E C.toOther.a d i) = UhComp.ofSeries.E k C t i) ∧
      (∀ i, e (F C.toOther.a d i) = UhComp.ofSeries.F k C t i) ∧
      (∀ i, e (H C.toOther.a d i) = UhComp.ofSeries.H k C t i) ∧
      ∀ x, e (h.antipode x).unop = UhComp.ofSeries.antipode k C t (e x) := by
  have hC := h.coe_scaling
  subst ht
  refine ⟨equiv C d hC, ⟨equiv_E hC, equiv_F hC, equiv_H hC, equiv_antipode h⟩,
    fun e ⟨hE, hF, hH, _⟩ => AlgEquiv.ext fun x => ?_⟩
  have key : ∀ {y z}, equiv C d hC y = z → e y = z → e ((equiv C d hC).symm z) = z := by
    rintro y _ rfl hy
    rw [AlgEquiv.symm_apply_apply, hy]
  have := DFunLike.congr_fun (UhB.hom_ext (φ := e.toAlgHom.comp (equiv C d hC).symm.toAlgHom)
    (ψ := AlgHom.id k⟦X⟧ (UhB k C (halfParameter k))) (fun i => key (equiv_E hC i) (hE i))
    (fun i => key (equiv_F hC i) (hF i)) fun i => key (equiv_H hC i) (hH i)) (equiv C d hC x)
  exact (congrArg e ((equiv C d hC).symm_apply_apply x).symm).trans this

/-- **The antipode.**  For the invariant inner product with `(α_i, α_i) = 2 d_i` exactly one
isomorphism with the official quantum group keeps the generators and the antipode. -/
theorem existsUnique_equiv_antipode (B : C.InvariantForm k) (hB : ∀ i, B.1 i i = 2 * C.d i) :
    ∃! e : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k⟦X⟧] UhComp k C B,
      (∀ i, e (E C.toOther.a d i) = UhComp.genE k C B i) ∧
      (∀ i, e (F C.toOther.a d i) = UhComp.genF k C B i) ∧
      (∀ i, e (H C.toOther.a d i) = UhComp.genH k C B i) ∧
      ∀ x, e (h.antipode x).unop = UhComp.antipode k C B (e x) :=
  existsUnique_equiv_ofSeries h (formConstant_eq B hB)

end Antipode

/-- **The falling products.**  The product of the factors `Q ^ (u - j) - 1`, `j < n`, at the power
series `Q = exp (m ℏ)` is the official falling product at the unit `Q`. -/
theorem fallingSeries_eq_qFallingProd (m n : ℕ) (u : ℤ) :
    fallingSeries m n u = qFallingProd (Canon.QuantumGroup.formalExp (m : ℂ)) u n := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [qNum, ← Canon.QuantumGroup.formalExp_intCast_mul, qPower]
  congr 3
  push_cast
  ring

end Published3.Links.FormalQuantumGroup
