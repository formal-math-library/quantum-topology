import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftFibreChart

/-!
# The transfer bimodules in coordinates

In coordinates of the target the sections of `D_{Y→Z}` are polynomials in the derivations, on which
the derivations of `Z` act from the right by multiplication and the coordinates by differentiation.
The same holds for the left action on `D_{Z←Y}`, up to the sign of the derivative.

## Main results

* `ClassicalLanglands.transferPrecompose_op`, `ClassicalLanglands.transferPrecompose_coord`: the
  operators of the target on `D_{Y→Z}`.
* `ClassicalLanglands.formPrecompose_op`, `ClassicalLanglands.formPrecompose_coord`: the same on
  `D_{Z←Y}`.
* `ClassicalLanglands.exists_deltaEquiv_of_bijective`: where the functions on `Y` are constants the
  sections of `D_{Z←Y}` are the derivatives of the delta function.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry MvPolynomial TopologicalSpace

attribute [local instance] sectionsAlgebra

section Functions

variable {k : Type u} [Field k] [CharZero k] {Y Z : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z)
  {V : Z.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Z.left, V) (Fin n)) {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)

theorem transferPrecompose_op_transferMonomial (j : Fin n) (m : Fin n →₀ ℕ) :
    transferPrecompose f h ((differentialFrameOn Z hV c).op j) (transferMonomial f hV c W h m) =
      transferMonomial f hV c W h (m + Finsupp.single j 1) := by
  refine (transferPrecompose_mul f h _ _ _).symm.trans ?_
  rw [← DifferentialFrame.opMonomial_single, ← DifferentialFrame.opMonomial_add]
  rfl

theorem transferPrecompose_op_monomial (j : Fin n) (m : Fin n →₀ ℕ) (b : Γ(Y.left, W)) :
    transferPrecompose f h ((differentialFrameOn Z hV c).op j)
        (transferSection f hV c W h (monomial m b)) =
      transferSection f hV c W h (monomial m b * X j) := by
  rw [X, monomial_mul, mul_one, transferSection_monomial, transferSection_monomial]
  exact (transferPrecompose_transferLeftAction h _ _ _).trans
    (congrArg (transferLeftAction f W (mulOn Y W b))
      (transferPrecompose_op_transferMonomial f hV c h j m))

/-- The coordinate derivations of `Z` multiply the symbols of sections of `D_{Y→Z}`. -/
theorem transferPrecompose_op (j : Fin n) (q : MvPolynomial (Fin n) Γ(Y.left, W)) :
    transferPrecompose f h ((differentialFrameOn Z hV c).op j) (transferSection f hV c W h q) =
      transferSection f hV c W h (q * X j) := by
  let F : MvPolynomial (Fin n) Γ(Y.left, W) →+ (functionSetting f).operators W :=
    (transferPrecompose f h ((differentialFrameOn Z hV c).op j)).comp (transferSection f hV c W h)
  let G : MvPolynomial (Fin n) Γ(Y.left, W) →+ (functionSetting f).operators W :=
    (transferSection f hV c W h).comp (AddMonoidHom.mulRight (X j))
  change F q = G q
  induction q using MvPolynomial.induction_on' with
  | monomial m b => exact transferPrecompose_op_monomial f hV c h j m b
  | add p q hp hq => rw [map_add, map_add, hp, hq]

theorem transferMonomial_zero : transferMonomial f hV c W h 0 = pullbackOperator f W := by
  rw [transferMonomial, DifferentialFrame.opMonomial_zero]
  exact transferPrecompose_one f h _

theorem transferSection_C (b : Γ(Y.left, W)) : transferSection f hV c W h (C b) =
    transferLeftAction f W (mulOn Y W b) (pullbackOperator f W) := by
  rw [C_apply, transferSection_monomial, transferMonomial_zero]

/-- Functions multiply the pullback of functions by their pullbacks. -/
theorem transferPrecompose_mulOn (a : Γ(Z.left, V)) (b : Γ(Y.left, W)) :
    transferPrecompose f h (mulOn Z V a) (transferSection f hV c W h (C b)) =
      transferSection f hV c W h (C (pullbackSections f h a * b)) := by
  rw [transferSection_C, transferSection_C]
  refine OperatorSetting.operators_ext fun p (m : Γ(Z.left, p.1.1)) => ?_
  change restrictSections Y p.2.1 b * pullbackSections f _
      (restrictSections Z (inf_le_right : p.1.1 ⊓ V ≤ V) a *
        restrictSections Z (inf_le_left : p.1.1 ⊓ V ≤ p.1.1) m) =
    restrictSections Y p.2.1 (pullbackSections f h a * b) * pullbackSections f p.2.2 m
  rw [map_mul, map_mul, ← pullbackSections_restrict f _ inf_le_left,
    ← pullbackSections_restrict f _ inf_le_right, restrict_pullbackSections]
  ring

/-- The coordinates of `Z` differentiate the symbols of sections of `D_{Y→Z}`. -/
theorem transferPrecompose_coord (j : Fin n) (q : MvPolynomial (Fin n) Γ(Y.left, W)) :
    transferPrecompose f h (mulOn Z V (c.coord j)) (transferSection f hV c W h q) =
      transferSection f hV c W h (C (pullbackSections f h (c.coord j)) * q + pderiv j q) := by
  let Φ := differentialFrameOn Z hV c
  have hM : mulOn Z V (c.coord j) = Φ.coeff (c.coord j) :=
    (coe_differentialFrameOn_coeff Z hV c _).symm
  let δ : MvPolynomial (Fin n) Γ(Y.left, W) →+ MvPolynomial (Fin n) Γ(Y.left, W) :=
    AddMonoidHom.mulLeft (C (pullbackSections f h (c.coord j))) +
      (pderiv j).toLinearMap.toAddMonoidHom
  have hδ (b) : δ (C b) = C (pullbackSections f h (c.coord j) * b) := by
    change C _ * C b + pderiv j (C b) = _
    rw [pderiv_C, add_zero, ← C_mul]
  let F : MvPolynomial (Fin n) Γ(Y.left, W) →+ (functionSetting f).operators W :=
    (transferPrecompose f h (mulOn Z V (c.coord j))).comp (transferSection f hV c W h)
  let G : MvPolynomial (Fin n) Γ(Y.left, W) →+ (functionSetting f).operators W :=
    (transferSection f hV c W h).comp δ
  change F q = G q
  induction q using MvPolynomial.induction_on with
  | C b =>
    have e : F (C b) = transferSection f hV c W h (C (pullbackSections f h (c.coord j) * b)) :=
      transferPrecompose_mulOn f hV c h (c.coord j) b
    exact e.trans (congrArg (transferSection f hV c W h) (hδ b).symm)
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X q i hq =>
    have hc : Φ.op i * mulOn Z V (c.coord j) =
        mulOn Z V (c.coord j) * Φ.op i + if i = j then 1 else 0 := by
      rw [hM]
      refine (Φ.op_coeff i _).trans (congrArg (Φ.coeff (c.coord j) * Φ.op i + ·) ?_)
      refine (congrArg Φ.coeff (c.deriv_coord i j)).trans ?_
      split_ifs
      · exact map_one _
      · exact map_zero _
    have e : F (q * X i) = transferPrecompose f h (Φ.op i * mulOn Z V (c.coord j))
        (transferSection f hV c W h q) :=
      (congrArg (transferPrecompose f h (mulOn Z V (c.coord j)))
        (transferPrecompose_op f hV c h i q).symm).trans (transferPrecompose_mul f h _ _ _).symm
    have e' : transferPrecompose f h (mulOn Z V (c.coord j) * Φ.op i)
        (transferSection f hV c W h q) = transferSection f hV c W h (δ q * X i) :=
      (transferPrecompose_mul f h _ _ _).trans
        ((congrArg (transferPrecompose f h (Φ.op i)) hq).trans (transferPrecompose_op f hV c h i _))
    have hq' : δ (q * X i) = δ q * X i + if i = j then q else 0 := by
      change C _ * (q * X i) + pderiv j (q * X i) = (C _ * q + pderiv j q) * X i + _
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
      split_ifs with hij
      · rw [hij, Pi.single_eq_same]
        ring
      · rw [Pi.single_eq_of_ne hij]
        ring
    refine e.trans (Eq.trans ?_ (congrArg (transferSection f hV c W h) hq').symm)
    rw [hc]
    split_ifs
    · exact ((transferPrecompose_add h _ _ _).trans (congrArg₂ (· + ·) e'
        (transferPrecompose_one f h _))).trans ((transferSection f hV c W h).map_add _ _).symm
    · exact (congrArg (fun P => transferPrecompose f h P (transferSection f hV c W h q))
        (add_zero (mulOn Z V (c.coord j) * Φ.op i))).trans
          (e'.trans (congrArg (transferSection f hV c W h) (add_zero _).symm))

end Functions

section Forms

/-- Changing the signs of the variables. -/
def signEquiv (A : Type*) [CommRing A] (n : ℕ) :
    MvPolynomial (Fin n) A ≃ₐ[A] MvPolynomial (Fin n) A :=
  .ofAlgHom (aeval fun j => -X j) (aeval fun j => -X j) (by ext; simp) (by ext; simp)

theorem pderiv_signEquiv {A : Type*} [CommRing A] {n : ℕ} (j : Fin n)
    (q : MvPolynomial (Fin n) A) : pderiv j (signEquiv A n q) = -signEquiv A n (pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [signEquiv]
  | add p q hp hq => simp [hp, hq, add_comm]
  | mul_X q i hq =>
    have hX (i : Fin n) : signEquiv A n (X i) = -X i := by simp [signEquiv]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hX, map_neg, hq, pderiv_X]
    obtain rfl | hij := eq_or_ne i j
    · simp [hX]
      ring
    · simp [hX, Pi.single_eq_of_ne hij]

variable {k : Type u} [Field k] [CharZero k] {Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Z.hom] (f : Y ⟶ Z) {W : Y.left.Opens} (hW : IsAffineOpen W) {m : ℕ}
  (b : CoordinateSystem k Γ(Y.left, W) (Fin m)) (hm : W ≤ dimensionLocus Y m)
  {V : Z.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Z.left, V) (Fin n)) (hn : V ≤ dimensionLocus Z n)
  (h : W ≤ f.left ⁻¹ᵁ V)

/-- In coordinates the sections of `D_{Z←Y}` are polynomials in the derivations of `Z`. -/
def formSectionEquiv : MvPolynomial (Fin n) Γ(Y.left, W) ≃+ (formSetting f).operators W :=
  ((signEquiv Γ(Y.left, W) n).toAddEquiv.trans
    (AddEquiv.ofBijective _ (transferSection_bijective f hV c h hW.isCompact))).trans
      (transferFormEquiv f hW b hm hV c hn le_rfl h).symm

theorem formPrecompose_formSectionEquiv (P : differentialOperatorsOn Z V)
    (q : MvPolynomial (Fin n) Γ(Y.left, W)) :
    transferFormEquiv f hW b hm hV c hn le_rfl h
        (formPrecompose f h P (formSectionEquiv f hW b hm hV c hn h q)) =
      transferPrecompose f h ((differentialFrameOn Z hV c).transposeEquiv P).unop
        (transferSection f hV c W h (signEquiv Γ(Y.left, W) n q)) :=
  (transferFormEquiv_formPrecompose f hW b hm hV c hn le_rfl h P _).trans
    (congrArg _ ((transferFormEquiv f hW b hm hV c hn le_rfl h).apply_symm_apply _))

/-- The derivations of `Z` multiply the symbols of sections of `D_{Z←Y}`. -/
theorem formPrecompose_op (j : Fin n) (q : MvPolynomial (Fin n) Γ(Y.left, W)) :
    formPrecompose f h ((differentialFrameOn Z hV c).op j)
        (formSectionEquiv f hW b hm hV c hn h q) =
      formSectionEquiv f hW b hm hV c hn h (q * X j) := by
  apply (transferFormEquiv f hW b hm hV c hn le_rfl h).injective
  refine (formPrecompose_formSectionEquiv f hW b hm hV c hn h _ q).trans ?_
  refine Eq.trans ?_ ((transferFormEquiv f hW b hm hV c hn le_rfl h).apply_symm_apply _).symm
  refine (congrArg (fun P => transferPrecompose f h P (transferSection f hV c W h _))
    (congrArg MulOpposite.unop (DifferentialFrame.transposeEquiv_op _ j))).trans ?_
  refine (transferPrecompose_neg h _ _).trans ?_
  refine (congrArg Neg.neg (transferPrecompose_op f hV c h j _)).trans ?_
  refine ((transferSection f hV c W h).map_neg _).symm.trans
    (congrArg (transferSection f hV c W h) ?_)
  simp [signEquiv]

omit [Smooth Z.hom] in
theorem unop_transposeEquiv_mulOn (a : Γ(Z.left, V)) :
    ((differentialFrameOn Z hV c).transposeEquiv (mulOn Z V a)).unop = mulOn Z V a := by
  rw [← coe_differentialFrameOn_coeff Z hV c, DifferentialFrame.transposeEquiv_coeff,
    MulOpposite.unop_op]

/-- Functions of `Z` act on the sections of degree zero through their pullbacks. -/
theorem formPrecompose_mulOn (a : Γ(Z.left, V)) (s : Γ(Y.left, W)) :
    formPrecompose f h (mulOn Z V a) (formSectionEquiv f hW b hm hV c hn h (C s)) =
      formSectionEquiv f hW b hm hV c hn h (C (pullbackSections f h a * s)) := by
  apply (transferFormEquiv f hW b hm hV c hn le_rfl h).injective
  refine (formPrecompose_formSectionEquiv f hW b hm hV c hn h _ _).trans ?_
  refine Eq.trans ?_ ((transferFormEquiv f hW b hm hV c hn le_rfl h).apply_symm_apply _).symm
  refine (congrArg (fun P => transferPrecompose f h P (transferSection f hV c W h _))
    (unop_transposeEquiv_mulOn hV c a)).trans ?_
  have hC (s : Γ(Y.left, W)) : signEquiv Γ(Y.left, W) n (C s) = C s := by simp [signEquiv]
  exact (congrArg (fun q => transferPrecompose f h _ (transferSection f hV c W h q)) (hC s)).trans
    ((transferPrecompose_mulOn f hV c h a s).trans
      (congrArg (transferSection f hV c W h) (hC _).symm))

/-- The coordinates of `Z` differentiate the symbols of sections of `D_{Z←Y}`, up to sign. -/
theorem formPrecompose_coord (j : Fin n) (q : MvPolynomial (Fin n) Γ(Y.left, W)) :
    formPrecompose f h (mulOn Z V (c.coord j)) (formSectionEquiv f hW b hm hV c hn h q) =
      formSectionEquiv f hW b hm hV c hn h
        (C (pullbackSections f h (c.coord j)) * q - pderiv j q) := by
  apply (transferFormEquiv f hW b hm hV c hn le_rfl h).injective
  refine (formPrecompose_formSectionEquiv f hW b hm hV c hn h _ _).trans ?_
  refine Eq.trans ?_ ((transferFormEquiv f hW b hm hV c hn le_rfl h).apply_symm_apply _).symm
  refine (congrArg (fun P => transferPrecompose f h P (transferSection f hV c W h _))
    (unop_transposeEquiv_mulOn hV c _)).trans ?_
  refine (transferPrecompose_coord f hV c h j _).trans
    (congrArg (transferSection f hV c W h) ?_)
  rw [pderiv_signEquiv]
  simp [signEquiv, sub_eq_add_neg]

include hW b hm hn in
/-- Where the functions on the source are the constants, the sections of `D_{Z←Y}` are the
derivatives of the delta function. -/
theorem exists_deltaEquiv_of_bijective
    (hk : Function.Bijective (algebraMap k Γ(Y.left, W))) :
    ∃ e : MvPolynomial (Fin n) k ≃+ (formSetting f).operators W,
      (∀ j q, formPrecompose f h ((differentialFrameOn Z hV c).op j) (e q) = e (q * X j)) ∧
      (∀ (a : Γ(Z.left, V)) (r : k), pullbackSections f h a = algebraMap k _ r →
        formPrecompose f h (mulOn Z V a) (e 1) = e (C r)) ∧
      ∀ (j : Fin n) (r : k), pullbackSections f h (c.coord j) = algebraMap k _ r →
        ∀ q, formPrecompose f h (mulOn Z V (c.coord j)) (e q) = e (C r * q - pderiv j q) := by
  let ι : k ≃+* Γ(Y.left, W) := RingEquiv.ofBijective (algebraMap k Γ(Y.left, W)) hk
  let E := formSectionEquiv f hW b hm hV c hn h
  have hι (q : MvPolynomial (Fin n) k) : mapEquiv (Fin n) ι q = map (algebraMap k _) q := rfl
  refine ⟨(mapEquiv (Fin n) ι).toAddEquiv.trans E, fun j q => ?_, fun a r hr => ?_,
    fun j r hr q => ?_⟩
  · refine (formPrecompose_op f hW b hm hV c hn h j _).trans (congrArg E ?_)
    change mapEquiv (Fin n) ι q * X j = mapEquiv (Fin n) ι (q * X j)
    rw [hι, hι, map_mul, map_X]
  · have h1 : mapEquiv (Fin n) ι 1 = C 1 := map_one (mapEquiv (Fin n) ι)
    refine (congrArg (fun q => formPrecompose f h (mulOn Z V a) (E q)) h1).trans ?_
    refine (formPrecompose_mulOn f hW b hm hV c hn h a 1).trans (congrArg E ?_)
    change _ = mapEquiv (Fin n) ι (C r)
    rw [hι, map_C, mul_one, hr]
  · refine (formPrecompose_coord f hW b hm hV c hn h j _).trans (congrArg E ?_)
    change C _ * mapEquiv (Fin n) ι q - pderiv j (mapEquiv (Fin n) ι q) =
      mapEquiv (Fin n) ι (C r * q - pderiv j q)
    rw [hι, hι, map_sub, map_mul, map_C, pderiv_map, hr]

end Forms

/-- The empty coordinates where all functions are constants. -/
def emptyCoordinates {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (hA : Function.Surjective (algebraMap k A)) : CoordinateSystem k A (Fin 0) :=
  have := KaehlerDifferential.subsingleton_of_surjective k A hA
  { coord := Fin.elim0
    basis := Module.Basis.empty _
    basis_apply := fun i => i.elim0 }

end ClassicalLanglands
