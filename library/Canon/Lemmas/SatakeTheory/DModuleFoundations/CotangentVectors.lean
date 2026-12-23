import Canon.Lemmas.ClassicalLanglands.DModule.SymbolLocalization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Symbols
import Canon.Lemmas.SatakeTheory.DModuleFoundations.VectorFields
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The points of the cotangent bundle

On an affine open with coordinates the symbol of a vector field is the combination of the symbols
of the coordinate derivations with the derivatives of the coordinates as coefficients. The points
of the cotangent bundle over a rational point, with values in the base field, are the cotangent
vectors `𝔪 / 𝔪²` at the point.

## Main results

* `ClassicalLanglands.vectorSymbol_eq_sum`: the symbols of vector fields in coordinates.
* `ClassicalLanglands.covectorEquiv`: the points over a rational point are its cotangent vectors.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry MvPolynomial TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

theorem vectorField_mem_orderFiltration (θ : vectorFields X U) : θ.1 ∈ orderFiltration X U 1 :=
  (mem_vectorFields_iff.1 θ.2).1

theorem principalSymbol_add {p : ℕ} {P Q : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) (hQ : Q ∈ orderFiltration X U p) :
    principalSymbol (P + Q) (add_mem hP hQ) = principalSymbol P hP + principalSymbol Q hQ :=
  (gradedClass_add orderFiltration_isCommutatorFiltration hP hQ).symm

variable (X U) in
/-- The symbol of a vector field, in degree one. -/
def vectorSymbol : vectorFields X U →+ SymbolRing X U :=
  AddMonoidHom.mk' (fun θ => principalSymbol θ.1 (vectorField_mem_orderFiltration θ))
    fun θ ψ => principalSymbol_add (vectorField_mem_orderFiltration θ)
      (vectorField_mem_orderFiltration ψ)

theorem vectorSymbol_apply (θ : vectorFields X U) :
    vectorSymbol X U θ = principalSymbol θ.1 (vectorField_mem_orderFiltration θ) :=
  rfl

theorem vectorSymbol_smul (a : Γ(X.left, U)) (θ : vectorFields X U) :
    vectorSymbol X U (a • θ) = functionSymbol X U a * vectorSymbol X U θ :=
  (functionSymbol_mul_principalSymbol a (vectorField_mem_orderFiltration θ)).symm

theorem restrictSymbols_vectorSymbol {V : X.left.Opens} (h : V ≤ U) (θ : vectorFields X U) :
    restrictSymbols X h (vectorSymbol X U θ) = vectorSymbol X V (restrictVectorField h θ) :=
  restrictSymbols_principalSymbol h _

theorem toDerivation_apply (θ : vectorFields X U) (a : Γ(X.left, U)) :
    toDerivation U θ a = vectorFieldApply θ a :=
  rfl

/-- **Vector fields in coordinates**: the symbol of a vector field is the combination of the
symbols of the coordinate derivations with the derivatives of the coordinates as coefficients. -/
theorem vectorSymbol_eq_sum (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (θ : vectorFields X U) :
    vectorSymbol X U θ = ∑ i, functionSymbol X U (vectorFieldApply θ (c.coord i)) *
      vectorSymbol X U ((vectorFieldsEquivDerivation hU).symm (c.deriv i)) := by
  have h : θ = ∑ i, vectorFieldApply θ (c.coord i) •
      (vectorFieldsEquivDerivation hU).symm (c.deriv i) := by
    apply (vectorFieldsEquivDerivation hU).injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    exact c.derivation_eq_sum _
  conv_lhs => rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => vectorSymbol_smul _ _

/-- For two coordinates with `x y = 1` the symbols of the derivations are related by
`∂/∂y = -x² ∂/∂x`. -/
theorem vectorSymbol_of_mul_eq_one (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) {y : Γ(X.left, U)} (hy : c.coord 0 * y = 1)
    {θ ψ : vectorFields X U} (hθ : vectorFieldApply θ (c.coord 0) = 1)
    (hψ : vectorFieldApply ψ y = 1) :
    vectorSymbol X U ψ = functionSymbol X U (-c.coord 0 ^ 2) * vectorSymbol X U θ := by
  have h1 : vectorFieldApply ψ (c.coord 0) = -c.coord 0 ^ 2 := by
    have h := vectorFieldApply_mul ψ (c.coord 0) y
    rw [hy, hψ, show vectorFieldApply ψ 1 = 0 from (toDerivation U ψ).map_one_eq_zero] at h
    linear_combination -c.coord 0 * h - vectorFieldApply ψ (c.coord 0) * hy
  have h2 : (vectorFieldsEquivDerivation hU).symm (c.deriv 0) = θ := by
    have h : c.deriv 0 = toDerivation U θ := c.derivation_ext fun i => by
      rw [Subsingleton.elim i 0, toDerivation_apply, c.deriv_coord, if_pos rfl, hθ]
    exact (LinearEquiv.symm_apply_eq _).2 h
  exact (vectorSymbol_eq_sum hU c ψ).trans ((Fin.sum_univ_one _).trans
    (congrArg₂ (· * ·) (congrArg _ h1) (congrArg _ h2)))

end Ring

section Covectors

/-- The differential at a rational point of an algebra, with values in `𝔪 / 𝔪²`. -/
def pointDifferential {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (φ : A →ₐ[k] k) :
    Derivation k A (RingHom.ker φ).Cotangent :=
  Derivation.mk'
    ((RingHom.ker φ).toCotangent.restrictScalars k ∘ₗ
      LinearMap.codRestrict ((RingHom.ker φ).restrictScalars k)
        (LinearMap.id - Algebra.linearMap k A ∘ₗ φ.toLinearMap) fun a => by
          change φ (a - algebraMap k A (φ a)) = 0
          simp)
    fun a b => by
      have h (a : A) : a - algebraMap k A (φ a) ∈ RingHom.ker φ := by simp [RingHom.mem_ker]
      change (RingHom.ker φ).toCotangent ⟨a * b - algebraMap k A (φ (a * b)), h _⟩ =
        a • (RingHom.ker φ).toCotangent ⟨b - algebraMap k A (φ b), h b⟩ +
          b • (RingHom.ker φ).toCotangent ⟨a - algebraMap k A (φ a), h a⟩
      rw [← map_smul, ← map_smul, ← map_add, ← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]
      have := neg_mem (Ideal.mul_mem_mul (h a) (h b))
      rw [← pow_two] at this
      convert this using 1
      simp only [map_mul, AddSubgroupClass.coe_sub, Submodule.coe_add, Submodule.coe_smul,
        smul_eq_mul]
      ring

theorem pointDifferential_apply {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] k) (f : RingHom.ker φ) :
    pointDifferential φ f = (RingHom.ker φ).toCotangent f := by
  refine congrArg (RingHom.ker φ).toCotangent (Subtype.ext ?_)
  change (f : A) - algebraMap k A (φ f) = f
  rw [(RingHom.mem_ker).1 f.2, map_zero, sub_zero]

theorem apply_derivation_of_mem_sq {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] k) (θ : Derivation k A A) {g : A} (hg : g ∈ RingHom.ker φ ^ 2) : φ (θ g) = 0 := by
  rw [pow_two] at hg
  induction hg using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      RingHom.mem_ker.1 ha, RingHom.mem_ker.1 hb, zero_mul, zero_mul, add_zero]
  | add a _ b _ ha hb => rw [map_add, map_add, ha, hb, add_zero]

theorem smul_cotangent_eq {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (φ : A →ₐ[k] k)
    (a : A) (v : (RingHom.ker φ).Cotangent) : a • v = φ a • v := by
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ v
  have h : a - algebraMap k A (φ a) ∈ RingHom.ker φ := by simp [RingHom.mem_ker]
  rw [← algebraMap_smul A (φ a), ← sub_eq_zero, ← sub_smul, ← map_smul, Ideal.toCotangent_eq_zero,
    pow_two]
  exact Ideal.mul_mem_mul h f.2

/-- The differentials of the coordinates are a basis of the cotangent vectors at a rational point,
the coefficients being the values of the derivatives. -/
theorem sum_pointDifferential_eq_iff {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] k) {n : ℕ} (c : CoordinateSystem k A (Fin n)) (t : Fin n → k)
    (f : RingHom.ker φ) : ∑ i, t i • pointDifferential φ (c.coord i) =
      (RingHom.ker φ).toCotangent f ↔ ∀ i, t i = φ (c.deriv i f) := by
  classical
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · have hx (i : Fin n) : c.coord i - algebraMap k A (φ (c.coord i)) ∈ RingHom.ker φ := by
      simp [RingHom.mem_ker]
    let g : RingHom.ker φ := ∑ i, algebraMap k A (t i) • ⟨_, hx i⟩
    have hg : (RingHom.ker φ).toCotangent g = (RingHom.ker φ).toCotangent f := by
      rw [← h, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (algebraMap_smul A (t i) _)
    have hj := apply_derivation_of_mem_sq φ (c.deriv j) ((Ideal.toCotangent_eq _).1 hg)
    rw [map_sub, map_sub, sub_eq_zero] at hj
    rw [← hj]
    simp [g]
  · have key : pointDifferential φ (f : A) =
        ∑ i, c.deriv i f • pointDifferential φ (c.coord i) := by
      rw [← Derivation.liftKaehlerDifferential_comp_D,
        ← c.basis.sum_repr (KaehlerDifferential.D k A f), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, c.basis_apply, Derivation.liftKaehlerDifferential_comp_D, c.deriv_apply]
    rw [← pointDifferential_apply, key]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_cotangent_eq, h i]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (φ : Γ(X.left, U) →ₐ[k] k)

theorem coe_vectorField_deriv (i : Fin n) :
    ((vectorFieldsEquivDerivation hU).symm (c.deriv i)).1 = (differentialFrameOn X hU c).op i :=
  evalOperators_injective X hU (Subtype.ext (LinearMap.ext fun a =>
    (DFunLike.congr_fun ((vectorFieldsEquivDerivation hU).apply_symm_apply (c.deriv i)) a).trans
      (differentialFrameOn_op_apply X hU c i a).symm))

theorem symbolHom_X (i : Fin n) : symbolHom hU c (MvPolynomial.X i) =
    vectorSymbol X U ((vectorFieldsEquivDerivation hU).symm (c.deriv i)) :=
  (eval₂Hom_X' _ _ _).trans (principalSymbol_congr rfl _ _ (coe_vectorField_deriv hU c i).symm)

/-- The value of a point over `φ` on the symbol of a vector field. -/
theorem apply_vectorSymbol_eq_sum {ψ : SymbolRing X U →+* k}
    (hψ : ψ.comp (functionSymbol X U) = φ) (θ : vectorFields X U) :
    ψ (vectorSymbol X U θ) = ∑ i, φ (vectorFieldApply θ (c.coord i)) *
      ψ (symbolHom hU c (MvPolynomial.X i)) := by
  refine (congrArg ψ (vectorSymbol_eq_sum hU c θ)).trans ((map_sum ψ _ _).trans
    (Finset.sum_congr rfl fun i _ => (map_mul ψ _ _).trans ?_))
  exact congrArg₂ (· * ·) (RingHom.congr_fun hψ _) (congrArg ψ (symbolHom_X hU c i).symm)

omit [CharZero k] in
theorem vectorFieldApply_eq_sum (θ : vectorFields X U) (f : Γ(X.left, U)) :
    vectorFieldApply θ f = ∑ i, vectorFieldApply θ (c.coord i) * c.deriv i f := by
  refine (DFunLike.congr_fun (c.derivation_eq_sum (toDerivation U θ)) f).trans ?_
  change Derivation.coeFnAddMonoidHom (∑ i, _) f = _
  simp only [Derivation.coeFnAddMonoidHom, map_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finset.sum_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- A point over `φ` takes on the symbol of a vector field the value at `φ` of the derivative of
`f` exactly when it does so for the coordinate derivations. -/
theorem forall_vectorSymbol_iff {ψ : SymbolRing X U →+* k} (hψ : ψ.comp (functionSymbol X U) = φ)
    (f : Γ(X.left, U)) :
    (∀ θ : vectorFields X U, ψ (vectorSymbol X U θ) = φ (vectorFieldApply θ f)) ↔
      ∀ i, ψ (symbolHom hU c (MvPolynomial.X i)) = φ (c.deriv i f) := by
  refine ⟨fun h i => ?_, fun h θ => ?_⟩
  · rw [symbolHom_X, h]
    exact congrArg φ (DFunLike.congr_fun
      ((vectorFieldsEquivDerivation hU).apply_symm_apply (c.deriv i)) f)
  · rw [apply_vectorSymbol_eq_sum hU c φ hψ, vectorFieldApply_eq_sum c, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, h i]

include hU c in
/-- A function gives the point over `φ` whose values on the symbols of vector fields are the
derivatives of the function at `φ`. -/
theorem exists_covector (f : Γ(X.left, U)) : ∃ ψ : SymbolRing X U →+* k,
    ψ.comp (functionSymbol X U) = φ ∧
      ∀ θ : vectorFields X U, ψ (vectorSymbol X U θ) = φ (vectorFieldApply θ f) := by
  let e := RingEquiv.ofBijective _ (symbolHom_bijective hU c)
  let ψ : SymbolRing X U →+* k :=
    (eval₂Hom φ.toRingHom fun i => φ (c.deriv i f)).comp e.symm.toRingHom
  have h : ψ.comp (symbolHom hU c) = eval₂Hom φ.toRingHom fun i => φ (c.deriv i f) :=
    RingHom.ext fun p => congrArg (eval₂Hom φ.toRingHom fun i => φ (c.deriv i f))
      (e.symm_apply_apply p)
  have h0 : ψ.comp (functionSymbol X U) = φ := RingHom.ext fun a =>
    (congrArg ψ (eval₂Hom_C (functionSymbol X U) _ a).symm).trans
      ((RingHom.congr_fun h (C a)).trans (eval₂Hom_C _ _ a))
  exact ⟨ψ, h0, (forall_vectorSymbol_iff hU c φ h0 f).2 fun i =>
    (RingHom.congr_fun h (MvPolynomial.X i)).trans (eval₂Hom_X' _ _ i)⟩

include hU c in
/-- A point over `φ` is determined by its values on the symbols of vector fields. -/
theorem covector_ext {ψ ψ' : SymbolRing X U →+* k} (h : ψ.comp (functionSymbol X U) = φ)
    (h' : ψ'.comp (functionSymbol X U) = φ)
    (hv : ∀ θ, ψ (vectorSymbol X U θ) = ψ' (vectorSymbol X U θ)) : ψ = ψ' := by
  have e : ψ.comp (symbolHom hU c) = ψ'.comp (symbolHom hU c) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · exact (congrArg ψ (eval₂Hom_C (functionSymbol X U) _ a)).trans
        ((RingHom.congr_fun (h.trans h'.symm) a).trans
          (congrArg ψ' (eval₂Hom_C (functionSymbol X U) _ a).symm))
    · exact (congrArg ψ (symbolHom_X hU c i)).trans
        ((hv _).trans (congrArg ψ' (symbolHom_X hU c i).symm))
  exact RingHom.cancel_right (symbolHom_bijective hU c).surjective |>.1 e

/-- The cotangent vector of a point over `φ`. -/
def toCovector (ψ : SymbolRing X U →+* k) : (RingHom.ker φ).Cotangent :=
  ∑ i, ψ (symbolHom hU c (MvPolynomial.X i)) • pointDifferential φ (c.coord i)

/-- The cotangent vector of a point is the class of `f` exactly when the values of the point on
the symbols of vector fields are the derivatives of `f` at `φ`. -/
theorem toCovector_eq_iff {ψ : SymbolRing X U →+* k} (hψ : ψ.comp (functionSymbol X U) = φ)
    (f : RingHom.ker φ) : toCovector hU c φ ψ = (RingHom.ker φ).toCotangent f ↔
      ∀ θ : vectorFields X U, ψ (vectorSymbol X U θ) = φ (vectorFieldApply θ f) :=
  (sum_pointDifferential_eq_iff φ c _ f).trans (forall_vectorSymbol_iff hU c φ hψ _).symm

theorem toCovector_injective {ψ ψ' : SymbolRing X U →+* k}
    (h : ψ.comp (functionSymbol X U) = φ) (h' : ψ'.comp (functionSymbol X U) = φ)
    (e : toCovector hU c φ ψ = toCovector hU c φ ψ') : ψ = ψ' := by
  obtain ⟨f, hf⟩ := Ideal.toCotangent_surjective _ (toCovector hU c φ ψ)
  have h1 := (toCovector_eq_iff hU c φ h f).1 hf.symm
  have h2 := (toCovector_eq_iff hU c φ h' f).1 (e.symm.trans hf.symm)
  exact covector_ext hU c φ h h' fun θ => (h1 θ).trans (h2 θ).symm

/-- **The fibre of the cotangent bundle**: the points over a rational point `φ` with values in the
base field are the cotangent vectors `𝔪 / 𝔪²` at `φ`. -/
def covectorEquiv : {ψ : SymbolRing X U →+* k // ψ.comp (functionSymbol X U) = φ} ≃
    (RingHom.ker φ).Cotangent :=
  Equiv.ofBijective (fun ψ => toCovector hU c φ ψ.1)
    ⟨fun ψ ψ' h => Subtype.ext (toCovector_injective hU c φ ψ.2 ψ'.2 h), fun v => by
      obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ v
      obtain ⟨ψ, hψ, h⟩ := exists_covector hU c φ (f : Γ(X.left, U))
      exact ⟨⟨ψ, hψ⟩, (toCovector_eq_iff hU c φ hψ f).2 h⟩⟩

/-- The cotangent vector of a point is the one whose pairings with vector fields are the values of
the point on their symbols. -/
theorem covectorEquiv_eq_iff (ψ : {ψ : SymbolRing X U →+* k // ψ.comp (functionSymbol X U) = φ})
    (f : RingHom.ker φ) : covectorEquiv hU c φ ψ = (RingHom.ker φ).toCotangent f ↔
      ∀ θ : vectorFields X U, ψ.1 (vectorSymbol X U θ) = φ (vectorFieldApply θ f) :=
  toCovector_eq_iff hU c φ ψ.2 f

end Covectors

end ClassicalLanglands
