import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.EigenvalueCurve
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Field

/-!
# Eigenvalue pairs that are not dense

For two elements on which every two-cocycle with values in an abelian group is symmetric, some
non-zero polynomial vanishes on the eigenvalue pairs. Otherwise a representation over a field
would have algebraically independent eigenvalues `m`, `l` on a common eigenvector, and for two
derivations with `D₁ m = D₂ l = 1`, `D₁ l = D₂ m = 0` the cocycle
`(g, h) ↦ tr (g⁻¹ D₁ g D₂ h h⁻¹)` would not be symmetric on them.
-/

noncomputable section

open Polynomial
open scoped MatrixGroups TensorProduct

namespace Canon.CharacterVariety

/-- Algebraically independent elements of a finitely generated extension of `ℂ` have dual
derivations. -/
theorem exists_derivation_dual {F : Type*} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
    {ι : Type*} [DecidableEq ι] {x : ι → F} (hx : AlgebraicIndependent ℂ x) :
    ∃ D : ι → Derivation ℂ F F, ∀ i j, D i (x j) = if i = j then 1 else 0 := by
  let A := MvPolynomial ι ℂ
  let : Algebra A F := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower ℂ A F := .of_algebraMap_eq fun c => (AlgHom.commutes _ c).symm
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 hx
  let K := FractionRing A
  let : Algebra K F := FractionRing.liftAlgebra A F
  have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.of_comp ℂ A F
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp A K F
  have : Algebra.FormallySmooth A K := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth A F := .comp A K F
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange ℂ A F) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange ℂ A F z).1 hz
    rw [Subsingleton.elim z 0, map_zero]
  obtain ⟨r, hr⟩ := (KaehlerDifferential.mapBaseChange ℂ A F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let b := (KaehlerDifferential.mvPolynomialBasis ℂ ι).baseChange F
  refine ⟨fun i => ((b.coord i).comp r).compDer (KaehlerDifferential.D ℂ F), fun i j => ?_⟩
  have h1 : KaehlerDifferential.mapBaseChange ℂ A F
      (1 ⊗ₜ KaehlerDifferential.D ℂ A (MvPolynomial.X j)) = KaehlerDifferential.D ℂ F (x j) := by
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    exact congrArg _ (MvPolynomial.aeval_X x j)
  show b.coord i (r (KaehlerDifferential.D ℂ F (x j))) = _
  rw [← h1, show r (KaehlerDifferential.mapBaseChange ℂ A F _) = _ from LinearMap.congr_fun hr _,
    LinearMap.id_apply, Module.Basis.coord_apply,
    show b = (KaehlerDifferential.mvPolynomialBasis ℂ ι).baseChange F from rfl,
    Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  simp [Finsupp.single_apply, eq_comm]

section Cocycle

variable {F : Type*} [Field F] {G : Type*} [Group G] {k : Type*} [CommRing k] [Algebra k F]

/-- Entrywise, a derivation obeys the Leibniz rule for products of matrices. -/
theorem map_derivation_mul (D : Derivation k F F) (g h : Matrix (Fin 2) (Fin 2) F) :
    (g * h).map D = g.map D * h + g * h.map D := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The two-cocycle of a representation and two derivations. -/
theorem trace_cocycle (ρ : G →* SL(2, F)) (D E : Derivation k F F) (g h l : G) :
    let f := fun a b => ((ρ a⁻¹).1 * (ρ a).1.map D * ((ρ b).1.map E * (ρ b⁻¹).1)).trace
    f h l - f (g * h) l + f g (h * l) - f g h = 0 := by
  intro f
  have hmul : ∀ a b, (ρ (a * b)).1 = (ρ a).1 * (ρ b).1 := fun a b => by
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
  have hinv : ∀ a, (ρ a⁻¹).1 * (ρ a).1 = 1 := fun a => by
    rw [← hmul, inv_mul_cancel, map_one, Matrix.SpecialLinearGroup.coe_one]
  have hinv' : ∀ a, (ρ a).1 * (ρ a⁻¹).1 = 1 := fun a => by
    rw [← hmul, mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one]
  set α := fun a => (ρ a⁻¹).1 * (ρ a).1.map D with hα
  set β := fun b => (ρ b).1.map E * (ρ b⁻¹).1 with hβ
  have hA : α (g * h) = (ρ h⁻¹).1 * α g * (ρ h).1 + α h := by
    simp only [hα, mul_inv_rev, hmul, map_derivation_mul, mul_add, mul_assoc]
    rw [← mul_assoc (ρ g⁻¹).1 (ρ g).1, hinv, one_mul]
  have hB : β (h * l) = β h + (ρ h).1 * β l * (ρ h⁻¹).1 := by
    simp only [hβ, mul_inv_rev, hmul, map_derivation_mul, add_mul, mul_assoc]
    rw [← mul_assoc (ρ l).1 (ρ l⁻¹).1, hinv', one_mul]
  show (α h * β l).trace - (α (g * h) * β l).trace + (α g * β (h * l)).trace -
    (α g * β h).trace = 0
  have hcyc : ((ρ h⁻¹).1 * α g * (ρ h).1 * β l).trace =
      (α g * ((ρ h).1 * β l * (ρ h⁻¹).1)).trace := by
    simp only [hα, mul_assoc]
    rw [Matrix.trace_mul_comm, mul_assoc, mul_assoc, mul_assoc]
  rw [hA, hB, add_mul, mul_add, Matrix.trace_add, Matrix.trace_add, hcyc]
  ring

/-- On upper triangular matrices the cocycle sees only the diagonal. -/
theorem trace_cocycle_of_triangular {g h : SL(2, F)} (hg : g.1 1 0 = 0) (hh : h.1 1 0 = 0)
    (D E : Derivation k F F) :
    ((g⁻¹).1 * g.1.map D * (h.1.map E * (h⁻¹).1)).trace =
      2 * (D (g.1 0 0) * E (h.1 0 0)) / (g.1 0 0 * h.1 0 0) := by
  have hdg : g.1 0 0 * g.1 1 1 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at this
    exact this
  have hdh : h.1 0 0 * h.1 1 1 = 1 := by
    have := h.2
    rw [Matrix.det_fin_two, hh, mul_zero, sub_zero] at this
    exact this
  have hg0 : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdg
  have hh0 : h.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdh
  obtain ⟨a, x, ha⟩ : ∃ a x, g.1 = !![a, x; 0, a⁻¹] :=
    ⟨_, g.1 0 1, by rw [← eq_inv_of_mul_eq_one_right hdg, ← hg, ← Matrix.eta_fin_two]⟩
  obtain ⟨b, y, hb⟩ : ∃ b y, h.1 = !![b, y; 0, b⁻¹] :=
    ⟨_, h.1 0 1, by rw [← eq_inv_of_mul_eq_one_right hdh, ← hh, ← Matrix.eta_fin_two]⟩
  have ha0 : a ≠ 0 := by simpa [ha] using hg0
  have hb0 : b ≠ 0 := by simpa [hb] using hh0
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, ha, hb,
    Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  simp [Derivation.leibniz_inv]
  field_simp
  ring

end Cocycle

variable {G : Type} [Group G] [Group.FG G] {μ lam : G}

/-- If every two-cocycle is symmetric on `μ` and `lam`, a non-zero polynomial vanishes on their
eigenvalue pairs. -/
theorem planeVanishingIdeal_eigenvalueSet_ne_bot
    (h : ∀ (A : Type) [AddCommGroup A] (f : G → G → A),
      (∀ a b c, f b c - f (a * b) c + f a (b * c) - f a b = 0) → f μ lam = f lam μ) :
    planeVanishingIdeal (eigenvalueSet μ lam) ≠ ⊥ := by
  intro hbot
  have : Algebra.FiniteType ℂ (representationRing G) := finiteType_representationRing_of_fg
  set φ := eigenMap (universalMatrix G lam) (universalMatrix G μ)
  have : Algebra.FiniteType ℂ (eigenRing (universalMatrix G lam) (universalMatrix G μ)) :=
    Algebra.FiniteType.trans (S := representationRing G) ‹_› inferInstance
  have hker : (⊥ : Ideal (eigenRing (universalMatrix G lam) (universalMatrix G μ))).comap φ =
      ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf => (Submodule.eq_bot_iff _).1 hbot f ?_
    rintro x ⟨ρ, v, hv, hl, hm⟩
    obtain ⟨χ, hχ⟩ := exists_algHom_eigenMap (a := universalMatrix G lam) (b := universalMatrix G μ)
      (evalRepresentation ρ) hv (l := x.1) (m := x.2)
      (by convert hl using 2; ext i j; exact evalRepresentation_universalMatrix ρ lam i j)
      (by convert hm using 2; ext i j; exact evalRepresentation_universalMatrix ρ μ i j)
    rw [← hχ, show φ f = 0 from hf, map_zero]
  obtain ⟨P, hP, -, hPc⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes φ.toRingHom
    (I := ⊥) ⊥ (by
      show _ ∈ ((⊥ : Ideal _).comap φ).minimalPrimes
      rw [hker]
      exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ => bot_le⟩)
  let F := P.ResidueField
  have : Algebra.EssFiniteType ℂ F :=
    .comp ℂ (eigenRing (universalMatrix G lam) (universalMatrix G μ)) F
  let χ : eigenRing (universalMatrix G lam) (universalMatrix G μ) →ₐ[ℂ] F :=
    IsScalarTower.toAlgHom ℂ _ F
  let x : Fin 2 → F := ![χ (eigenCoord _ _ 1), χ (eigenCoord _ _ 0)]
  have hx : AlgebraicIndependent ℂ x := by
    have hcomp : χ.comp φ =
        (MvPolynomial.aeval x).comp (Bivariate.equivMvPolynomial ℂ).toAlgHom := by
      refine Polynomial.algHom_ext' (Polynomial.algHom_ext ?_) ?_ <;>
        simp [φ, eigenMap, x, Bivariate.equivMvPolynomial_C_X, Bivariate.equivMvPolynomial_X]
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ℂ) x)).2 fun p hp => ?_
    obtain ⟨f, rfl⟩ := (Bivariate.equivMvPolynomial ℂ).surjective p
    have hf : f ∈ P.comap φ.toRingHom :=
      show φ f ∈ P from Ideal.algebraMap_residueField_eq_zero.1
        ((DFunLike.congr_fun hcomp f).trans hp : χ (φ f) = 0)
    rw [hPc, Ideal.mem_bot] at hf
    rw [hf, map_zero]
  obtain ⟨D, hD⟩ := exists_derivation_dual hx
  obtain ⟨v, hv, hlv, hmv⟩ := eigenvector_of_hom χ.toRingHom
  let ρ₀ : G →* SL(2, F) := (Matrix.SpecialLinearGroup.map
    (χ.toRingHom.comp (algebraMap (representationRing G) _))).comp (universalRepresentation G)
  obtain ⟨P', hP'⟩ : ∃ Q : SL(2, F), Q.1 0 0 = v 0 ∧ Q.1 1 0 = v 1 := by
    rcases eq_or_ne (v 0) 0 with h0 | h0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨⟨!![v 0, -(v 1)⁻¹; v 1, 0], by
        rw [Matrix.det_fin_two_of, h0, zero_mul, zero_sub, neg_mul,
            neg_neg]; exact inv_mul_cancel₀ h1⟩,
        rfl, rfl⟩
    · exact ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by
        rw [Matrix.det_fin_two_of]; simpa using mul_inv_cancel₀ h0⟩, rfl, rfl⟩
  let ρ : G →* SL(2, F) := (MulAut.conj P'⁻¹).toMonoidHom.comp ρ₀
  have hfirst : ∀ (g : G) (a : F), (ρ₀ g).1.mulVec v = a • v →
      (ρ g).1 0 0 = a ∧ (ρ g).1 1 0 = 0 := by
    intro g a hg
    have hcol : P'.1.mulVec ![1, 0] = v := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP']
    have hmv : (ρ g).1.mulVec ![1, 0] = a • ![1, 0] := by
      show (P'⁻¹ * ρ₀ g * P'⁻¹⁻¹).1.mulVec _ = _
      rw [inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, hcol, ← Matrix.mulVec_mulVec, hg, Matrix.mulVec_smul, ← hcol,
        Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have e0 := congrFun hmv 0
    have e1 := congrFun hmv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    exact ⟨e0, e1⟩
  obtain ⟨hl0, hl1⟩ := hfirst lam _ hlv
  obtain ⟨hm0, hm1⟩ := hfirst μ _ hmv
  have key := h F _ (trace_cocycle ρ (D 0) (D 1))
  simp only [map_inv] at key
  rw [trace_cocycle_of_triangular hm1 hl1, trace_cocycle_of_triangular hl1 hm1, hl0, hm0] at key
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have e : ∀ i j, D i (x j) = if i = j then 1 else 0 := hD
  have hne : ∀ i, x i ≠ 0 := fun i => hx.ne_zero i
  have hD00 := e 0 0
  have hD01 := e 0 1
  have hD10 := e 1 0
  have hD11 := e 1 1
  simp [x] at hD00 hD01 hD10 hD11
  simp [hD00, hD01, hD10, hD11] at key
  have h0 := hne 0
  have h1 := hne 1
  simp [x] at h0 h1
  simp [h0, h1] at key

end Canon.CharacterVariety
