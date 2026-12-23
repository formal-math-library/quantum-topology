import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.MapFunctions
import Canon.Lemmas.ClassicalLanglands.LineModule.VanishingAtInfinity
import Canon.Lemmas.ClassicalLanglands.LineModule.FieldPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.BaseModule

/-!
# Covectors of the cohomology along a line

Let a module on the product of a base with the projective line vanish at infinity.  The covectors of
its cohomology along the line are those that are constant along the line and belong to the module.

## Main results

* `DerivedGeometry.CoordinateSystem.IsLocalized.exists_isCharacteristic_of_injective`,
  `DerivedGeometry.CoordinateSystem.IsLocalized.exists_isCharacteristic_of_surjective`: the
  covectors of the cohomology come from the module.
* `DerivedGeometry.CoordinateSystem.IsLocalized.isCharacteristic_of_exact`: the converse.
-/

noncomputable section

universe u

open CategoryTheory DifferentialFrame Polynomial TensorProduct
open scoped ModuleCat

section Polynomial

variable (k R A : Type u) [Field k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]

/-- Polynomials with coefficients in a tensor product. -/
def polynomialTensorEquiv : A ⊗[k] R[X] ≃+* (A ⊗[k] R)[X] :=
  .ofRingHom (Algebra.TensorProduct.lift (CAlgHom.comp Algebra.TensorProduct.includeLeft)
      (mapAlgHom Algebra.TensorProduct.includeRight) fun _ _ => .all _ _ :
        A ⊗[k] R[X] →ₐ[k] (A ⊗[k] R)[X]).toRingHom
    (eval₂RingHom (Algebra.TensorProduct.map (AlgHom.id k A) CAlgHom).toRingHom (1 ⊗ₜ X))
    (by
      refine ringHom_ext (fun r => ?_) (by simp [← Algebra.TensorProduct.one_def])
      induction r with
      | zero => simp
      | add r r' h h' => simp only [map_add] at h h' ⊢; rw [h, h']
      | tmul a r => simp [← C_mul])
    (by
      refine RingHom.ext fun p => ?_
      induction p with
      | zero => simp
      | add r r' h h' => simp only [map_add] at h h' ⊢; rw [h, h']
      | tmul a p =>
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [tmul_add, map_add, map_add, hp, hq]
        | monomial i r => simp [C_mul_X_pow_eq_monomial])

/-- Functions of the base on the product with the line. -/
abbrev DerivedGeometry.CoordinateSystem.lineInclusion : A ⊗[k] R →+* A ⊗[k] R[X] :=
  (Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k R R[X])).toRingHom

variable {k R A}

theorem polynomialTensorEquiv_symm_C (x : A ⊗[k] R) :
    (polynomialTensorEquiv k R A).symm (C x) =
      DerivedGeometry.CoordinateSystem.lineInclusion k R A x :=
  eval₂_C _ _

theorem polynomialTensorEquiv_lineInclusion (x : A ⊗[k] R) :
    polynomialTensorEquiv k R A (DerivedGeometry.CoordinateSystem.lineInclusion k R A x) = C x :=
  (polynomialTensorEquiv k R A).eq_symm_apply.1 (polynomialTensorEquiv_symm_C x).symm

theorem polynomialTensorEquiv_symm_X :
    (polynomialTensorEquiv k R A).symm X = 1 ⊗ₜ X :=
  eval₂_X _ _

end Polynomial

namespace DerivedGeometry.CoordinateSystem

attribute [local instance] TensorProduct.Algebra.module

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] {n : ℕ} (c : CoordinateSystem k R (Fin n))

variable (A) in
/-- The frame of the operators with coefficients. -/
abbrev coefficientFrame : DifferentialFrame (A ⊗[k] R) (A ⊗[k] differentialOperators k R) n :=
  c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap A

/-- The operators of the base on the product with the line, with coefficients. -/
def constantAlgHom : differentialOperators k R →ₐ[k] differentialOperators k R[X] :=
  { c.constantOperators with
    commutes' := fun a => by
      change c.constantOperators (algebraMap k _ a) = algebraMap k _ a
      rw [← (mulOperator (k := k) (A := R)).commutes, ← (mulOperator (k := k) (A := R[X])).commutes]
      exact c.constantOperators_mulOperator _ }

/-- A module over the operators of the product with the line, with coefficients, in the chart with
the coordinate of the line. -/
theorem isLineChart {M : Type*} [AddCommGroup M] [Module (A ⊗[k] differentialOperators k R) M]
    [Module (A ⊗[k] differentialOperators k R[X]) M]
    (hM : ∀ P (x : M), P • x = Algebra.TensorProduct.map (AlgHom.id k A) c.constantAlgHom P • x)
    {t d : Module.End (A ⊗[k] differentialOperators k R) M}
    (ht : ∀ x, t x = (1 ⊗ₜ mulOperator X : A ⊗[k] differentialOperators k R[X]) • x)
    (hd : ∀ x, d x =
      (1 ⊗ₜ c.line.derivOperator (Fin.last n) : A ⊗[k] differentialOperators k R[X]) • x) :
    IsLineChart (c.coefficientFrame A)
      ((c.line.coefficientFrame A).mapFunctions (polynomialTensorEquiv k R A)) t d where
  der_last_C r := by
    have h : (c.line.coefficientFrame A).der (Fin.last n) (lineInclusion k R A r) = 0 := by
      induction r with
      | zero => simp
      | add r r' h h' => rw [map_add, map_add, h, h', add_zero]
      | tmul a r =>
        exact (congrArg (a ⊗ₜ ·) ((c.line_deriv_last (C r)).trans derivative_C)).trans
          (tmul_zero _ _)
    refine (congrArg (polynomialTensorEquiv k R A) ?_).trans (map_zero _)
    exact (congrArg ((c.line.coefficientFrame A).der (Fin.last n))
      (polynomialTensorEquiv_symm_C r)).trans h
  der_last_X := by
    refine (congrArg (polynomialTensorEquiv k R A) ?_).trans (map_one _)
    refine (congrArg ((c.line.coefficientFrame A).der (Fin.last n))
      polynomialTensorEquiv_symm_X).trans ?_
    exact congrArg (1 ⊗ₜ ·) ((c.line_deriv_last X).trans derivative_X)
  coeff_C_smul r x := by
    have h : (c.line.coefficientFrame A).coeff (lineInclusion k R A r) =
        Algebra.TensorProduct.map (AlgHom.id k A) c.constantAlgHom
          ((c.coefficientFrame A).coeff r) := by
      induction r with
      | zero => simp
      | add r r' h h' => simp only [map_add, h, h']
      | tmul a r => exact congrArg (a ⊗ₜ ·) (c.constantOperators_mulOperator r).symm
    rw [hM, ← h]
    exact congrArg (· • x)
      (congrArg (c.line.coefficientFrame A).coeff (polynomialTensorEquiv_symm_C r))
  coeff_X_smul x := by
    rw [ht]
    refine congrArg (· • x) ?_
    exact (congrArg (c.line.coefficientFrame A).coeff polynomialTensorEquiv_symm_X).trans rfl
  op_smul i x := by
    rw [hM]
    exact congrArg (fun P => (1 ⊗ₜ P : A ⊗[k] differentialOperators k R[X]) • x)
      (c.constantOperators_derivOperator i).symm
  op_last_smul x := (hd x).symm

/-- The action of an algebra on a module over the operators of the product, over those of the
base. -/
def baseAction {M : ModuleCat.{u} (differentialOperators k R[X])} (μ : A →ₐ[k] End M) :
    A →ₐ[k] End (c.baseModule.obj M) where
  toFun a := c.baseModule.map (μ a)
  map_one' := by rw [map_one]; exact c.baseModule.map_id M
  map_mul' a b := by rw [map_mul]; exact c.baseModule.map_comp _ _
  map_zero' := by rw [map_zero]; exact c.baseModule.map_zero _ _
  map_add' a b := by rw [map_add]; exact c.baseModule.map_add
  commutes' r := by
    rw [AlgHom.commutes]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (fun P : differentialOperators k R[X] => P • (show M from x))
      (c.constantAlgHom.commutes r).symm

open MvPolynomial (eval₂Hom)

/-- A covector on the product with the line that is constant along the line and lies over a given
one has a property, for values in some larger field. -/
private def ExistsOver {K : Type u} [Field K] (q : A ⊗[k] R →+* K) (η : Fin n → K)
    (p : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (A ⊗[k] R[X])) → Prop) : Prop :=
  ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
    q'.comp (lineInclusion k R A) = τ.comp q ∧
      p (PrimeSpectrum.comap (eval₂Hom q' (Fin.snoc (τ ∘ η) 0)) ⊥)

omit [CharZero k] in
private theorem existsOver_iff {K : Type u} [Field K] {q : A ⊗[k] R →+* K} {η : Fin n → K}
    {p : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (A ⊗[k] R[X])) → Prop} :
    (∃ P : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (A ⊗[k] R)[X]),
      p (P.comap (MvPolynomial.map (polynomialTensorEquiv k R A).toRingHom)) ∧
        MvPolynomial.X (Fin.last n) ∈ P.asIdeal ∧ P.comap (lineSymbol (A ⊗[k] R) n) =
          PrimeSpectrum.comap (eval₂Hom q η) ⊥) ↔ ExistsOver q η p := by
  constructor
  · rintro ⟨P, hp, hX, hP⟩
    obtain ⟨L, _, τ, q', h, rfl⟩ := exists_comap_eval₂Hom_snoc_eq hX hP
    refine ⟨L, inferInstance, τ, q'.comp (polynomialTensorEquiv k R A).toRingHom, ?_, ?_⟩
    · refine RingHom.ext fun x => ?_
      exact (congrArg q' (polynomialTensorEquiv_lineInclusion x)).trans (DFunLike.congr_fun h x)
    · rw [← PrimeSpectrum.comap_comp_apply] at hp
      convert hp using 2
      exact MvPolynomial.ringHom_ext (by simp) (by simp)
  · rintro ⟨L, _, τ, q', hq, hp⟩
    have h1 := comap_comap_eval₂Hom_snoc (q := q) (η := η) (τ := τ)
      (q' := q'.comp (polynomialTensorEquiv k R A).symm.toRingHom) (RingHom.ext fun x => by
        rw [← hq]
        exact congrArg q' (polynomialTensorEquiv_symm_C x))
    refine ⟨PrimeSpectrum.comap (eval₂Hom (q'.comp (polynomialTensorEquiv k R A).symm.toRingHom)
      (Fin.snoc (τ ∘ η) 0)) ⊥, ?_, h1⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    convert hp using 2
    exact MvPolynomial.ringHom_ext (by simp) (by simp)

/-- A module on which an algebra acts, over the operators with coefficients. -/
@[reducible]
def coefficientModule {D : Type u} [Ring D] [Algebra k D] {M : ModuleCat.{u} D}
    (α : A →ₐ[k] End M) : Module (A ⊗[k] D) M :=
  letI := ModuleCat.actionModule α
  haveI := ModuleCat.isScalarTower_actionModule α
  haveI := ModuleCat.smulCommClass_actionModule α
  inferInstance

/-- A map that commutes with the action of an algebra is linear over the operators with
coefficients. -/
def coefficientMap {D : Type u} [Ring D] [Algebra k D] {M N : ModuleCat.{u} D}
    {α : A →ₐ[k] End M} {β : A →ₐ[k] End N} (f : M ⟶ N) (hf : ∀ a, α a ≫ f = f ≫ β a) :
    letI := coefficientModule α
    letI := coefficientModule β
    M →ₗ[A ⊗[k] D] N :=
  letI := ModuleCat.actionModule α
  haveI := ModuleCat.isScalarTower_actionModule α
  haveI := ModuleCat.smulCommClass_actionModule α
  letI := ModuleCat.actionModule β
  haveI := ModuleCat.isScalarTower_actionModule β
  haveI := ModuleCat.smulCommClass_actionModule β
  { f.hom with
    map_smul' := f.hom.map_tensor_smul fun a x => ConcreteCategory.congr_hom (hf a) x }

variable {M M' : ModuleCat.{u} (differentialOperators k R[X])}
  {ρ : c.baseModule.obj M ⟶ c.baseModule.obj M'} {μ : A →ₐ[k] End M} {μ' : A →ₐ[k] End M'}

/-- A natural map of modules over the operators of the base. -/
private abbrev naturalEnd (f : c.baseModule ⟶ c.baseModule) (μ : A →ₐ[k] End M) :
    letI := coefficientModule (c.baseAction μ)
    Module.End (A ⊗[k] differentialOperators k R) (c.baseModule.obj M) :=
  coefficientMap (f.app M) fun a => f.naturality (μ a)

private theorem isLineChart_action (μ : A →ₐ[k] End M) :
    letI := coefficientModule (c.baseAction μ)
    letI : Module (A ⊗[k] differentialOperators k R[X]) (c.baseModule.obj M) := coefficientModule μ
    IsLineChart (c.coefficientFrame A)
      ((c.line.coefficientFrame A).mapFunctions (polynomialTensorEquiv k R A))
      (c.naturalEnd c.lineCoordinate μ) (c.naturalEnd c.lineDerivation μ) := by
  let _ := coefficientModule (c.baseAction μ)
  let _ : Module (A ⊗[k] differentialOperators k R[X]) (c.baseModule.obj M) := coefficientModule μ
  refine c.isLineChart (fun P x => ?_) (fun x => ?_) (fun x => ?_)
  · induction P with
    | zero => rw [map_zero, zero_smul, zero_smul]
    | add P Q hP hQ => rw [map_add, add_smul, add_smul, hP, hQ]
    | tmul a P => rfl
  · exact (ConcreteCategory.congr_hom (map_one μ) _).symm
  · exact (ConcreteCategory.congr_hom (map_one μ) _).symm

private theorem pow_lineCoordinate_apply (μ : A →ₐ[k] End M) (i : ℕ) (x : c.baseModule.obj M) :
    letI := coefficientModule (c.baseAction μ)
    (c.naturalEnd c.lineCoordinate μ ^ i) x =
      (mulOperator (X ^ i) : differentialOperators k R[X]) • (show M from x) := by
  let _ := coefficientModule (c.baseAction μ)
  induction i with
  | zero =>
    rw [pow_zero, pow_zero, map_one]
    exact (one_smul (differentialOperators k R[X]) (show M from x)).symm
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', map_mul, mul_smul]
    rfl

/-- The covectors of the kernel and the cokernel of the derivation. -/
private theorem existsOver_or_existsOver [Algebra.Smooth k R] [IsNoetherianRing A]
    (hρ : c.IsLocalized ρ) (hμ : ∀ a, c.baseModule.map (μ a) ≫ ρ = ρ ≫ c.baseModule.map (μ' a))
    {K : Type u} [Field K] (q : A ⊗[k] R →+* K) (η : Fin n → K) :
    letI := coefficientModule (c.baseAction μ)
    letI := coefficientModule μ
    letI := coefficientModule μ'
    let Φ := c.coefficientFrame A
    let Ψ := c.line.coefficientFrame A
    let d := c.naturalEnd c.lineDerivation μ
    let P := PrimeSpectrum.comap (eval₂Hom q η) ⊥
    (P ∈ Φ.characteristicPrimes (LinearMap.ker d) ∨
      P ∈ Φ.characteristicPrimes (c.baseModule.obj M ⧸ LinearMap.range d) →
      ExistsOver q η (· ∈ Ψ.characteristicPrimes M) ∨
        ExistsOver q η (· ∈ Ψ.characteristicPrimes M')) ∧
    (ExistsOver q η (· ∉ Ψ.characteristicPrimes M) →
      ExistsOver q η (· ∉ Ψ.characteristicPrimes M') →
      ExistsOver q η (· ∈ Ψ.characteristicPrimes M) ∨
        ExistsOver q η (· ∈ Ψ.characteristicPrimes M') →
      P ∈ Φ.characteristicPrimes (c.baseModule.obj M ⧸ LinearMap.range d)) := by
  let _ := coefficientModule (c.baseAction μ)
  let _ := coefficientModule (c.baseAction μ')
  let i := coefficientModule μ
  let i' := coefficientModule μ'
  let _ : Module (A ⊗[k] differentialOperators k R[X]) (c.baseModule.obj M) := i
  let _ : Module (A ⊗[k] differentialOperators k R[X]) (c.baseModule.obj M') := i'
  let f : c.baseModule.obj M →ₗ[A ⊗[k] differentialOperators k R] c.baseModule.obj M' :=
    coefficientMap ρ hμ
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing A _
  let _ : Algebra ℚ (A ⊗[k] R) := ((algebraMap k (A ⊗[k] R)).comp (algebraMap ℚ k)).toAlgebra
  have h₁ := fun x => ConcreteCategory.congr_hom hρ.coordinate x
  have h₂ := fun x => ConcreteCategory.congr_hom hρ.derivation x
  have h₃ (x) (hx : ρ x = 0) : ∃ i : ℕ, (c.naturalEnd c.lineCoordinate μ ^ i) x = 0 := by
    obtain ⟨i, hi⟩ := hρ.exists_eq_zero x hx
    exact ⟨i, (c.pow_lineCoordinate_apply μ i x).trans hi⟩
  have h₄ (y) : ∃ (i : ℕ) (x : c.baseModule.obj M),
      (c.naturalEnd c.lineCoordinate μ' ^ i) (ρ x) = y := by
    obtain ⟨i, x, hx⟩ := hρ.exists_eq y
    exact ⟨i, x, (c.pow_lineCoordinate_apply μ' i _).trans hx⟩
  simp only [← existsOver_iff, ← mem_characteristicPrimes_mapFunctions_iff]
  refine ⟨(c.isLineChart_action μ).exists_mem_characteristicPrimes (c.isLineChart_action μ')
    hρ.bijective (ρ := f) h₁ h₂ h₃ h₄, fun h₅ h₆ => ?_⟩
  exact ((c.isLineChart_action μ).mem_characteristicPrimes_coker_iff (c.isLineChart_action μ')
    hρ.bijective (ρ := f) h₁ h₂ h₃ h₄ h₅ h₆).2

namespace IsLocalized

variable [Algebra.Smooth k R] [IsNoetherianRing A] {c} (hρ : c.IsLocalized ρ)
  (hμ : ∀ a, c.baseModule.map (μ a) ≫ ρ = ρ ≫ c.baseModule.map (μ' a))
  {H : ModuleCat.{u} (differentialOperators k R)} {α : A →ₐ[k] End H} {K : Type u} [Field K]
  {q : A ⊗[k] R →+* K} {η : Fin n → K}

include hρ hμ

/-- **Covectors of the elements that are killed by the derivation.** -/
theorem exists_isCharacteristic_of_injective {u : H ⟶ c.baseModule.obj M}
    (hu : Function.Injective u) (hu' : u ≫ c.lineDerivation.app M = 0)
    (hα : ∀ a, α a ≫ u = u ≫ c.baseModule.map (μ a)) (h : c.IsCharacteristic α q η) :
    ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (lineInclusion k R A) = τ.comp q ∧
        (c.line.IsCharacteristic μ q' (Fin.snoc (τ ∘ η) 0) ∨
          c.line.IsCharacteristic μ' q' (Fin.snoc (τ ∘ η) 0)) := by
  let _ := coefficientModule α
  let _ := coefficientModule (c.baseAction μ)
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing A _
  let g := (coefficientMap (β := c.baseAction μ) u hα).codRestrict
    (LinearMap.ker (c.naturalEnd c.lineDerivation μ)) fun x => ConcreteCategory.congr_hom hu' x
  have hg : Function.Injective g := fun x y hxy => hu (congrArg Subtype.val hxy)
  obtain ⟨L, _, τ, q', h1, h2⟩ | ⟨L, _, τ, q', h1, h2⟩ := (c.existsOver_or_existsOver hρ hμ q η).1
    (.inl (characteristicPrimes_subset_of_injective g hg h))
  · exact ⟨L, _, τ, q', h1, .inl h2⟩
  · exact ⟨L, _, τ, q', h1, .inr h2⟩

/-- **Covectors of the cokernel of the derivation.** -/
theorem exists_isCharacteristic_of_surjective {w : c.baseModule.obj M ⟶ H}
    (hw : Function.Surjective w) (hw' : c.lineDerivation.app M ≫ w = 0)
    (hα : ∀ a, w ≫ α a = c.baseModule.map (μ a) ≫ w) (h : c.IsCharacteristic α q η) :
    ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (lineInclusion k R A) = τ.comp q ∧
        (c.line.IsCharacteristic μ q' (Fin.snoc (τ ∘ η) 0) ∨
          c.line.IsCharacteristic μ' q' (Fin.snoc (τ ∘ η) 0)) := by
  let _ := coefficientModule α
  let _ := coefficientModule (c.baseAction μ)
  let g := (LinearMap.range (c.naturalEnd c.lineDerivation μ)).liftQ
    (coefficientMap (α := c.baseAction μ) w fun a => (hα a).symm)
    (by rintro _ ⟨x, rfl⟩; exact ConcreteCategory.congr_hom hw' x)
  have hg : Function.Surjective g := fun y => by
    obtain ⟨x, rfl⟩ := hw y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  obtain ⟨L, _, τ, q', h1, h2⟩ | ⟨L, _, τ, q', h1, h2⟩ := (c.existsOver_or_existsOver hρ hμ q η).1
    (.inr (characteristicPrimes_subset_of_surjective g hg h))
  · exact ⟨L, _, τ, q', h1, .inl h2⟩
  · exact ⟨L, _, τ, q', h1, .inr h2⟩

/-- **Constant covectors** of the module that are not so everywhere belong to the cokernel of the
derivation. -/
theorem isCharacteristic_of_exact {w : c.baseModule.obj M ⟶ H}
    (hw : Function.Exact (c.lineDerivation.app M) w)
    (hα : ∀ a, w ≫ α a = c.baseModule.map (μ a) ≫ w)
    (h₀ : ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (lineInclusion k R A) = τ.comp q ∧
        ¬ c.line.IsCharacteristic μ q' (Fin.snoc (τ ∘ η) 0))
    (h₁ : ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (lineInclusion k R A) = τ.comp q ∧
        ¬ c.line.IsCharacteristic μ' q' (Fin.snoc (τ ∘ η) 0))
    (h : ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (lineInclusion k R A) = τ.comp q ∧
        (c.line.IsCharacteristic μ q' (Fin.snoc (τ ∘ η) 0) ∨
          c.line.IsCharacteristic μ' q' (Fin.snoc (τ ∘ η) 0))) :
    c.IsCharacteristic α q η := by
  let _ := coefficientModule α
  let _ := coefficientModule (c.baseAction μ)
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing A _
  let g := (LinearMap.range (c.naturalEnd c.lineDerivation μ)).liftQ
    (coefficientMap (α := c.baseAction μ) w fun a => (hα a).symm) fun x hx => (hw x).2 hx
  have hg : Function.Injective g :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => (hw x).1 hx)
  refine characteristicPrimes_subset_of_injective g hg
    ((c.existsOver_or_existsOver hρ hμ q η).2 h₀ h₁ ?_)
  obtain ⟨L, _, τ, q', h1, h2 | h2⟩ := h
  · exact .inl ⟨L, _, τ, q', h1, h2⟩
  · exact .inr ⟨L, _, τ, q', h1, h2⟩

end IsLocalized

end DerivedGeometry.CoordinateSystem
