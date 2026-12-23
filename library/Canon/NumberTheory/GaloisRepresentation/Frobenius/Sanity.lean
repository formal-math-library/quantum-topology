import Canon.NumberTheory.GaloisRepresentation.Basic
import Canon.NumberTheory.GaloisRepresentation.Frobenius
import Canon.NumberTheory.GaloisRepresentation.Unramified
import Canon.NumberTheory.LocalField.Inertia
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.Basic

open NumberField IsDedekindDomain
open scoped PowerSeries.WithPiTopology

noncomputable section

/-- The arithmetic Frobenius `x ↦ x ^ #K` generates `Gal(L/K)` for every finite extension `L` of a
finite field `K` (a finite-level form of the statement that Frobenius generates the Galois group).
Catalogue: nt-def-arithmetic-frobenius-element. -/
theorem frobenius_zpowers_eq_top (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    [Finite L] : Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 f
  exact Subgroup.mem_zpowers_iff.2 ⟨n.1, by simpa using hn⟩

/-- The Frobenius is the *arithmetic* one, `x ↦ x ^ #K` (not its inverse, the geometric
Frobenius).
Catalogue: nt-def-arithmetic-frobenius-element. -/
theorem frobeniusAlgEquivOfAlgebraic_apply_eq_pow (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) :
    FiniteField.frobeniusAlgEquivOfAlgebraic K L x = x ^ Fintype.card K :=
  rfl

/-- The zero module is a finite `Γ`-module for every topological group `Γ`.
Catalogue: nt-def-finite-galois-module. -/
theorem isFiniteGaloisModule_punit (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    IsFiniteGaloisModule Γ PUnit :=
  ⟨inferInstance, fun m => by
    convert isOpen_univ
    ext g
    simp [Subsingleton.elim (g • m) m]⟩

/-- `ℤ`, with `ℤˣ` acting by `±1`, is not a finite `ℤˣ`-module: it is infinite.
Catalogue: nt-def-finite-galois-module. -/
theorem not_isFiniteGaloisModule_int : ¬ IsFiniteGaloisModule ℤˣ ℤ :=
  fun h => not_finite_iff_infinite.2 inferInstance h.1

/-- `ℤ/3` with `ℤˣ` acting by `±1` is a finite `ℤˣ`-module for the discrete topology on `ℤˣ`.
Catalogue: nt-def-finite-galois-module. -/
theorem isFiniteGaloisModule_discrete : @IsFiniteGaloisModule ℤˣ (ZMod 3) _ ⊥ _ _ :=
  ⟨inferInstance, fun _ => by
    let _ : TopologicalSpace ℤˣ := ⊥
    have : DiscreteTopology ℤˣ := ⟨rfl⟩
    exact isOpen_discrete _⟩

/-- The same action is not a finite `ℤˣ`-module for the indiscrete topology on `ℤˣ`: the stabiliser
`{1}` of `1 ∈ ℤ/3` is not open (the action is not continuous).
Catalogue: nt-def-finite-galois-module. -/
theorem not_isFiniteGaloisModule_indiscrete : ¬ @IsFiniteGaloisModule ℤˣ (ZMod 3) _ ⊤ _ _ := by
  rintro ⟨-, h⟩
  rcases (TopologicalSpace.isOpen_top_iff _).1 (h 1) with h' | h'
  · exact (Set.eq_empty_iff_forall_notMem.1 h') 1 (MulAction.mem_stabilizer_iff.2 (one_smul _ _))
  · have hm : (-1 : ℤˣ) ∈ (MulAction.stabilizer ℤˣ (1 : ZMod 3) : Set ℤˣ) := h' ▸ Set.mem_univ _
    have hs := MulAction.mem_stabilizer_iff.1 hm
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hs
    exact absurd hs (by decide)

/-- A `ℤ_p`-module of finite length is finite: its simple subquotients are `ℤ_p / (p) ≅ 𝔽_p`. -/
theorem finite_of_isFiniteLength_padicInt {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (h : IsFiniteLength ℤ_[p] M) : Finite M := by
  induction h with
  | of_subsingleton => exact Finite.of_subsingleton
  | @of_simple_quotient M _ _ N hs _ ih =>
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 hs
    obtain rfl := IsLocalRing.eq_maximalIdeal hI
    have : Finite (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) :=
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      Finite.of_equiv (ZMod p) PadicInt.residueField.symm.toEquiv
    have : Finite (M ⧸ N.toAddSubgroup) := Finite.of_equiv _ e.symm.toEquiv
    exact Finite.of_addSubgroup_quotient N.toAddSubgroup

/-- For a `ℤ_p`-module `M` (a `p`-group once finite) with the discrete topology and `Γ` a
topological group, `M` is a finite `Γ`-module iff it is an object of finite `ℤ_p`-length of
`Rep_{ℤ_p}(Γ)`, i.e. of finite length with a continuous `Γ`-action.
Catalogue: nt-def-finite-galois-module. -/
theorem isFiniteGaloisModule_iff_isFiniteLength (Γ M : Type*) [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [AddCommGroup M] [DistribMulAction Γ M] (p : ℕ) [Fact p.Prime]
    [Module ℤ_[p] M] [TopologicalSpace M] [DiscreteTopology M] :
    IsFiniteGaloisModule Γ M ↔ IsFiniteLength ℤ_[p] M ∧ ContinuousSMul Γ M := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  refine and_congr ⟨fun _ => ?_, finite_of_isFiniteLength_padicInt⟩ Iff.rfl
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_of_finite _ _, isArtinian_of_finite⟩

/-- The tautological action of `Aut(ℤ × ℤ)` on `ℤ × ℤ` is unramified at the zero ideal, whose
inertia group is trivial (the decomposition group of `⊥` is everything).
Catalogue: nt-def-unramified-galois-module. -/
theorem isUnramifiedAt_bot_id :
    (MonoidHom.id (RingAut (ℤ × ℤ))).IsUnramifiedAtIdeal (⊥ : Ideal (ℤ × ℤ)) := by
  intro σ hσ
  rw [MonoidHom.mem_ker, MonoidHom.id_apply]
  refine RingEquiv.ext fun x => ?_
  have h := (AddSubgroup.mem_inertia.1 hσ) x
  rw [Submodule.mem_toAddSubgroup, Ideal.mem_bot, sub_eq_zero, RingAut.smul_def] at h
  exact h

/-- The tautological action of `Aut(ℤ × ℤ)` is ramified at `⊤`, whose inertia group is all of `G`:
the swap `(a, b) ↦ (b, a)` acts nontrivially.
Catalogue: nt-def-unramified-galois-module. -/
theorem not_isUnramifiedAt_top_id :
    ¬ (MonoidHom.id (RingAut (ℤ × ℤ))).IsUnramifiedAtIdeal (⊤ : Ideal (ℤ × ℤ)) := by
  intro h
  have h1 := MonoidHom.mem_ker.1 (@h RingEquiv.prodComm (AddSubgroup.mem_inertia.2 fun _ => by
    simp))
  have h2 : ((0 : ℤ), (1 : ℤ)) = (1, 0) := congrArg (fun e : RingAut (ℤ × ℤ) => e (1, 0)) h1
  simp at h2

/-- The trivial representation is unramified at every prime (the trivial `G`-module `ℤ` is
unramified).
Catalogue: nt-def-unramified-galois-module. -/
theorem isUnramifiedAt_one {G M B : Type*} [Group G] [MulOneClass M] [CommRing B]
    [MulSemiringAction G B] (P : Ideal B) : (1 : G →* M).IsUnramifiedAtIdeal P :=
  fun _ _ => MonoidHom.mem_ker.2 rfl

/-- Agreement with `GaloisRepresentation.IsUnramifiedAt` (`Canon.NumberTheory.GaloisRepresentation.
Unramified`): a representation of `G_ℚ` is unramified at `p` iff `p` is prime and it is unramified
at some prime of `𝓞 ℚ̄` over `p`.
Catalogue: nt-def-unramified-galois-module. -/
theorem galoisRepresentation_isUnramifiedAt_iff (k : Type*) [Field k] [TopologicalSpace k] (n : ℕ)
    (ρ : GaloisRepresentation k n) (p : ℕ) :
    ρ.IsUnramifiedAt p ↔ p.Prime ∧ ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧
      P.under ℤ = Ideal.span {(p : ℤ)} ∧ ρ.toMonoidHom.IsUnramifiedAtIdeal P :=
  Iff.rfl

/-- The tautological representation of `Gal(L/K)` on `L` is faithful, so its splitting field is `L`.
Catalogue: nt-def-splitting-field-of-a-galois-representation. -/
theorem splittingField_tautological (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (Representation.ofDistribMulAction K Gal(L/K) L).splittingField = ⊤ := by
  have hk : MonoidHom.ker (Representation.ofDistribMulAction K Gal(L/K) L) = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => AlgEquiv.ext fun x =>
      LinearMap.congr_fun (MonoidHom.mem_ker.1 hσ) x
  rw [Representation.splittingField, hk, IntermediateField.fixedField_bot]

/-- The trivial representation of `Gal(L/K)`, `L/K` Galois, has splitting field `K`.
Catalogue: nt-def-splitting-field-of-a-galois-representation. -/
theorem splittingField_trivial (R K L V : Type*) [CommSemiring R] [Field K] [Field L]
    [Algebra K L] [IsGalois K L] [AddCommMonoid V] [Module R V] :
    (Representation.trivial R Gal(L/K) V).splittingField = ⊥ := by
  have hk : MonoidHom.ker (Representation.trivial R Gal(L/K) V) = ⊤ :=
    eq_top_iff.2 fun _ _ => MonoidHom.mem_ker.2 rfl
  rw [Representation.splittingField, hk, InfiniteGalois.fixedField_bot]

/-- Agreement with `PadicIntRep.fixedFieldTowerLimit` (`Canon.NumberTheory.GaloisRepresentation.
Basic`): the top `K_∞` of the tower of a `ℤ_ℓ`-representation is its splitting field.
Catalogue: nt-def-splitting-field-of-a-galois-representation. -/
theorem fixedFieldTowerLimit_eq_splittingField {ℓ : ℕ} [Fact ℓ.Prime] {K Ks : Type*} [Field K]
    [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    (T : PadicIntRep ℓ (Field.absoluteGaloisGroupOf K Ks)) :
    T.fixedFieldTowerLimit = Representation.splittingField T.obj.ρ :=
  rfl

/-- The nodal cubic `y² + xy = x³`. -/
def nodal (K : Type*) [Field K] : WeierstrassCurve K := ⟨1, 0, 0, 0, 0⟩

theorem nodal_Δ (K : Type*) [Field K] : (nodal K).Δ = 0 := by
  simp [nodal, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

/-- A minimal model whose change of variables has good reduction has good reduction. -/
theorem hasGoodReduction_of_smul {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    {M : WeierstrassCurve L} [hM : M.IsMinimal R] (C : WeierstrassCurve.VariableChange L)
    [hC : (C • M).HasGoodReduction R] : M.HasGoodReduction R := by
  have hj : (WeierstrassCurve.valuation_Δ_aux R (C • M) : WithZero (Multiplicative ℤ)) = 1 := by
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]; exact hC.goodReduction
  have key : WeierstrassCurve.valuation_Δ_aux R (C • M) ≤
      WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange L) • M) :=
    hM.val_Δ_maximal.2 (show (C • M).IsIntegral R from inferInstance) (by
    show WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange L) • M) ≤
      WeierstrassCurve.valuation_Δ_aux R (C • M)
    rw [← Subtype.coe_le_coe, hj]; exact (WeierstrassCurve.valuation_Δ_aux R _).2)
  rw [← Subtype.coe_le_coe, hj, one_smul] at key
  have h1 := le_antisymm (WeierstrassCurve.valuation_Δ_aux R M).2 key
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at h1
  constructor
  exact h1

/-- A singular curve has good reduction nowhere: the nodal cubic over a number field has good
reduction at no prime (every model has `Δ = 0`; its reduction is multiplicative).
Catalogue: nt-def-good-reduction. -/
theorem not_hasGoodReductionAt_nodal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ¬ (nodal K).HasGoodReductionAt v := by
  intro h
  unfold WeierstrassCurve.HasGoodReductionAt at h
  have h1 := h.goodReduction
  simp only [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, nodal_Δ, map_zero, mul_zero] at h1
  exact zero_ne_one h1

/-- Good reduction does not depend on the model: if some change of variables of `W` over `K_v` is
a minimal model with good reduction, `W` has good reduction at `v`.
Catalogue: nt-def-good-reduction. -/
theorem hasGoodReductionAt_of_model {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) (C : WeierstrassCurve.VariableChange (v.adicCompletion K))
    [(C • W.baseChange (v.adicCompletion K)).HasGoodReduction (v.adicCompletionIntegers K)] :
    W.HasGoodReductionAt v := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, (W.baseChange (v.adicCompletion K)).minimal
      (v.adicCompletionIntegers K) = C₀ • W.baseChange (v.adicCompletion K) := ⟨_, rfl⟩
  unfold WeierstrassCurve.HasGoodReductionAt
  have : ((C * C₀⁻¹) • (W.baseChange (v.adicCompletion K)).minimal
      (v.adicCompletionIntegers K)).HasGoodReduction (v.adicCompletionIntegers K) := by
    rw [hC₀, smul_smul, inv_mul_cancel_right]; infer_instance
  exact hasGoodReduction_of_smul (C * C₀⁻¹)

/-- The good-prime L-function of the nodal cubic is `1`: no prime is good (Mathlib's full
`LFunction` of it has the multiplicative factors `(1 ∓ q^{-s})⁻¹`).
Catalogue: nt-def-hasse-weil-l-function. -/
theorem goodLFunction_nodal {K : Type*} [Field K] [NumberField K] :
    (nodal K).goodLFunction = 1 := by
  rw [WeierstrassCurve.goodLFunction]
  simp only [not_hasGoodReductionAt_nodal, if_false]
  ext n
  obtain ⟨s, hs⟩ := (ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo
    (fun _ : HeightOneSpectrum (𝓞 K) => (1 : ArithmeticFunction ℤ))
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) n).exists
  rw [← hs, Finset.prod_const_one]

/-- For a curve with good reduction at every prime the good-prime L-function is Mathlib's
`WeierstrassCurve.LFunction`.
Catalogue: nt-def-hasse-weil-l-function. -/
theorem goodLFunction_eq_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (h : ∀ v, W.HasGoodReductionAt v) : W.goodLFunction = W.LFunction := by
  rw [WeierstrassCurve.goodLFunction, WeierstrassCurve.LFunction]
  simp only [h, if_true]

/-- `ℚ/ℤ`. -/
abbrev QmodZ : Type := ℚ ⧸ (Int.castAddHom ℚ).range

/-- The Tate module of the torsion-free group `ℚ` is zero.
Catalogue: nt-con-tate-module. -/
theorem tateModule_rat (p : ℕ) [Fact p.Prime] : AddCommGroup.tateModule ℚ (p : ℤ) = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => funext fun n => ?_
  have h := hx.1 n
  rw [zsmul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left (by
    rw [Int.cast_pow, Int.cast_natCast]
    exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

/-- The compatible system `(1/p^n mod ℤ)_n` lies in `T_p(ℚ/ℤ)` (a generator of `T_p(ℚ/ℤ) ≅ ℤ_p`).
Catalogue: nt-con-tate-module. -/
theorem mem_tateModule_QmodZ (p : ℕ) [Fact p.Prime] :
    (fun n : ℕ => (QuotientAddGroup.mk ((p : ℚ) ^ n)⁻¹ : QmodZ)) ∈
      AddCommGroup.tateModule QmodZ (p : ℤ) := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨fun n => ?_, fun n => ?_⟩
  · beta_reduce
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast,
      mul_inv_cancel₀ (pow_ne_zero n hp)]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨1, Int.cast_one⟩)
  · beta_reduce
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast, pow_succ, mul_inv,
      mul_left_comm, mul_inv_cancel₀ hp, mul_one]

/-- Multiplication by `p ∈ ℤ_p` on `T_p(A)` is the transition map: `(p • x)_{n+1} = x_n`.
Catalogue: nt-con-tate-module. -/
theorem natCast_smul_tateModule {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime]
    (x : AddCommGroup.tateModule A (p : ℤ)) (n : ℕ) : ((p : ℤ_[p]) • x).1 (n + 1) = x.1 n := by
  show (PadicInt.toZModPow (n + 1) (p : ℤ_[p])).val • x.1 (n + 1) = x.1 n
  rw [map_natCast, ZMod.val_natCast]
  rcases n with _ | n
  · have h0 := x.2.1 0
    rw [pow_zero, one_smul] at h0
    rw [pow_one, Nat.mod_self, zero_smul, h0]
  · rw [Nat.mod_eq_of_lt, ← natCast_zsmul, x.2.2]
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ (n + 1 + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)

open Classical in
/-- `σ ∈ G_F` fixes `x ∈ T_p(E)` exactly when it fixes every point `x_n ∈ E(F̄)[p^n]`.
Catalogue: nt-con-tate-module. -/
theorem tateModuleRep_fixed_iff {F : Type*} [Field F] (E : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (σ : Gal(AlgebraicClosure F/F))
    (x : AddCommGroup.tateModule (E.toAffine.baseChange (AlgebraicClosure F)).Point (p : ℤ)) :
    E.tateModuleRep p σ x = x ↔
      ∀ n, WeierstrassCurve.Affine.Point.map σ.toAlgHom (x.1 n) = x.1 n :=
  ⟨fun h n => congrFun (congrArg Subtype.val h) n, fun h => Subtype.ext (funext h)⟩

open Classical in
/-- A compatible system of `F`-rational points is fixed by `G_F`.
Catalogue: nt-con-tate-module. -/
theorem tateModuleRep_rational {F : Type*} [Field F] (E : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (σ : Gal(AlgebraicClosure F/F))
    (x : AddCommGroup.tateModule (E.toAffine.baseChange (AlgebraicClosure F)).Point (p : ℤ))
    (hx : ∀ n, ∃ P : (E.toAffine.baseChange F).Point,
      WeierstrassCurve.Affine.Point.map (Algebra.ofId F (AlgebraicClosure F)) P = x.1 n) :
    E.tateModuleRep p σ x = x := by
  refine (tateModuleRep_fixed_iff E p σ x).2 fun n => ?_
  obtain ⟨P, hP⟩ := hx n
  rw [← hP, WeierstrassCurve.Affine.Point.map_map,
    show σ.toAlgHom.comp (Algebra.ofId F (AlgebraicClosure F)) = Algebra.ofId F _ from
      AlgHom.ext fun a => σ.commutes a]

/-- A representation ramified at finitely many primes deforms trivially: `ρ` followed by
`ℤ_p → ℤ_p⟦x⟧` is a deformation of `ρ`.
Catalogue: nt-def-deformation-of-a-galois-representation. -/
theorem exists_constant_deformation {F : Type*} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (ρ : ContinuousMonoidHom Gal(AlgebraicClosure F/F) (GL (Fin n) ℤ_[p]))
    (hρ : {℘ : Ideal (𝓞 F) | ∃ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime ∧
      P.under (𝓞 F) = ℘ ∧ ¬ ρ.toMonoidHom.IsUnramifiedAtIdeal P}.Finite) :
    ∃ D : GaloisDeformation F p n ρ, D.toHom.toMonoidHom =
      (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := ℤ_[p]))).comp ρ.toMonoidHom := by
  refine ⟨⟨⟨(Matrix.GeneralLinearGroup.map PowerSeries.C).comp ρ.toMonoidHom, ?_⟩, ?_, ?_⟩,
    rfl⟩
  · exact (Continuous.units_map (RingHom.mapMatrix (PowerSeries.C (R := ℤ_[p]))).toMonoidHom
      (continuous_id.matrix_map
      PowerSeries.WithPiTopology.continuous_C)).comp (map_continuous ρ)
  · ext σ i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  · refine hρ.subset fun ℘ ⟨P, hP, hu, hr⟩ => ⟨P, hP, hu, fun h => hr fun σ hσ =>
      MonoidHom.mem_ker.2 ?_⟩
    exact (congrArg (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := ℤ_[p])))
      (MonoidHom.mem_ker.1 (h hσ))).trans (map_one _)

/-- A deformation determines the representation it deforms.
Catalogue: nt-def-deformation-of-a-galois-representation. -/
theorem eq_of_galoisDeformation {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {n : ℕ} {ρ₁ ρ₂ : ContinuousMonoidHom Gal(AlgebraicClosure F/F) (GL (Fin n) ℤ_[p])}
    (D₁ : GaloisDeformation F p n ρ₁) (D₂ : GaloisDeformation F p n ρ₂)
    (h : D₁.toHom = D₂.toHom) : ρ₁ = ρ₂ := by
  have h1 := D₁.constantCoeff_comp
  rw [h, D₂.constantCoeff_comp] at h1
  exact ContinuousMonoidHom.ext fun σ => (DFunLike.congr_fun h1 σ).symm

/-- In degree `0` a representation has at most one deformation.
Catalogue: nt-def-deformation-of-a-galois-representation. -/
theorem subsingleton_galoisDeformation_zero {F : Type*} [Field F] [NumberField F] (p : ℕ)
    [Fact p.Prime] (ρ : ContinuousMonoidHom Gal(AlgebraicClosure F/F) (GL (Fin 0) ℤ_[p])) :
    Subsingleton (GaloisDeformation F p 0 ρ) := ⟨fun D₁ D₂ => by
  cases D₁; cases D₂; congr; ext σ i; exact i.elim0⟩

namespace QuadCharPrep

/-- The Galois group `G_ℚ = Gal(ℚ̄/ℚ)`. -/
abbrev GQ : Type := Gal(AlgebraicClosure ℚ/ℚ)

/-- A square root `i` of `-1` in `ℚ̄`. -/
def sqrtNegOne : AlgebraicClosure ℚ :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose

theorem sqrtNegOne_sq : sqrtNegOne ^ 2 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose_spec

theorem sqrtNegOne_ne_zero : sqrtNegOne ≠ 0 := fun h => by
  have := sqrtNegOne_sq
  rw [h] at this
  norm_num at this

theorem sqrtNegOne_ne_neg : sqrtNegOne ≠ -sqrtNegOne := fun h => by
  have h2 : (2 : AlgebraicClosure ℚ) * sqrtNegOne = 0 := by linear_combination h
  exact sqrtNegOne_ne_zero ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Every `σ ∈ G_ℚ` sends `i` to `i` or to `-i`. -/
theorem galois_sqrtNegOne (σ : GQ) : σ sqrtNegOne = sqrtNegOne ∨ σ sqrtNegOne = -sqrtNegOne := by
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  rw [← map_pow, sqrtNegOne_sq, map_neg, map_one]

open Classical in
/-- The quadratic character of `ℚ(i)/ℚ` with values in `ℤˣ`. -/
def quadSign : GQ →* ℤˣ where
  toFun σ := if σ sqrtNegOne = sqrtNegOne then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hn := sqrtNegOne_ne_neg
    have hn' : -sqrtNegOne ≠ sqrtNegOne := fun h => hn h.symm
    show (if σ (τ sqrtNegOne) = _ then _ else _) = _
    rcases galois_sqrtNegOne τ with h | h <;> rcases galois_sqrtNegOne σ with h' | h' <;>
      simp [h, h', map_neg, hn']

theorem quadSign_eq_one {σ : GQ} (h : σ sqrtNegOne = sqrtNegOne) : quadSign σ = 1 := by
  simp [quadSign, h]

/-- The character `χ : G_ℚ → GL_1(ℤ_3)` of `ℚ(i)/ℚ`, as a homomorphism. -/
def quadCharHom : GQ →* GL (Fin 1) ℤ_[3] :=
  (Units.map (Int.castRingHom (Matrix (Fin 1) (Fin 1) ℤ_[3])).toMonoidHom).comp quadSign

theorem monic_X_sq_add_one (R : Type*) [CommRing R] [Nontrivial R] :
    (Polynomial.X ^ 2 + 1 : Polynomial R).Monic := by
  simpa using Polynomial.monic_X_pow_add_C (1 : R) two_ne_zero

/-- `i` is integral over `ℤ`: a root of `X² + 1`. -/
theorem sqrtNegOne_isIntegral_int : IsIntegral ℤ sqrtNegOne :=
  ⟨Polynomial.X ^ 2 + 1, monic_X_sq_add_one ℤ, by
    simp [sqrtNegOne_sq]⟩

theorem sqrtNegOne_isIntegral : IsIntegral ℚ sqrtNegOne :=
  sqrtNegOne_isIntegral_int.tower_top

/-- `χ` is continuous: it is trivial on the open subgroup `Gal(ℚ̄/ℚ(i))`. -/
theorem continuous_quadCharHom : Continuous quadCharHom := by
  refine continuous_of_continuousAt_one quadCharHom ?_
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {sqrtNegOne}) :=
    IntermediateField.adjoin.finiteDimensional sqrtNegOne_isIntegral
  have hU := (IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin ℚ {sqrtNegOne})).mem_nhds
    (Subgroup.one_mem _)
  refine (continuousAt_const (y := (1 : GL (Fin 1) ℤ_[3]))).congr
    (Filter.eventually_of_mem hU fun σ hσ => ?_)
  have h : σ sqrtNegOne = sqrtNegOne :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.mem_adjoin_simple_self ℚ sqrtNegOne)
  show 1 = quadCharHom σ
  simp [quadCharHom, quadSign_eq_one h]

/-- The continuous character `χ : G_ℚ → GL_1(ℤ_3)` of `ℚ(i)/ℚ`. -/
def quadChar : ContinuousMonoidHom GQ (GL (Fin 1) ℤ_[3]) :=
  ⟨quadCharHom, continuous_quadCharHom⟩

theorem quadChar_apply (σ : GQ) : quadChar σ =
    Units.map (Int.castRingHom (Matrix (Fin 1) (Fin 1) ℤ_[3])).toMonoidHom (quadSign σ) :=
  rfl

/-- `ℚ̄` is normal over `ℚ` (transported along the equality of the two `ℚ`-algebra structures
on `AlgebraicClosure ℚ`). -/
theorem normal_algebraicClosure_rat : Normal ℚ (AlgebraicClosure ℚ) := by
  have h : (DivisionRing.toRatAlgebra : Algebra ℚ (AlgebraicClosure ℚ)) =
      AlgebraicClosure.instAlgebra ℚ (R := ℚ) := Subsingleton.elim _ _
  have hN : @Normal ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ (R := ℚ)) := by
    letI := AlgebraicClosure.instAlgebra ℚ (R := ℚ)
    exact IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  exact h ▸ hN

/-- `X² + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_sq_add_one : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
    rw [h]; norm_num
  · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    nlinarith [sq_nonneg x]

theorem minpoly_sqrtNegOne : minpoly ℚ sqrtNegOne = Polynomial.X ^ 2 + 1 :=
  (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one (by simp [sqrtNegOne_sq])
    (monic_X_sq_add_one ℚ)).symm

/-- Some `σ ∈ G_ℚ` sends `i` to `-i`. -/
theorem exists_galois_neg : ∃ σ : GQ, σ sqrtNegOne = -sqrtNegOne := by
  have := normal_algebraicClosure_rat
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' sqrtNegOne_isIntegral.isAlgebraic
    (x := -sqrtNegOne) (by simp [minpoly_sqrtNegOne, sqrtNegOne_sq])
  exact ⟨σ, hσ⟩

/-- `χ` is not the trivial representation. -/
theorem quadChar_ne_one : quadChar ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_galois_neg
  have hn : -sqrtNegOne ≠ sqrtNegOne := fun h => sqrtNegOne_ne_neg h.symm
  have h2 : quadSign σ = -1 := by simp [quadSign, hσ, hn]
  intro h
  have h1 := congrArg (fun g : GL (Fin 1) ℤ_[3] => (g : Matrix (Fin 1) (Fin 1) ℤ_[3]) 0 0)
    (DFunLike.congr_fun h σ)
  simp [quadChar_apply, h2] at h1
  norm_num at h1

/-- `i` as an element of `𝓞 ℚ̄`. -/
def sqrtNegOneInt : 𝓞 (AlgebraicClosure ℚ) := ⟨sqrtNegOne, sqrtNegOne_isIntegral_int⟩

/-- Finitely many ideals of `𝓞 ℚ` contain `2`. -/
theorem finite_ideals_two : {℘ : Ideal (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ ℘}.Finite := by
  set J : Ideal (𝓞 ℚ) := Ideal.span {2}
  have hJ : J ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero
  have := Ideal.finiteQuotientOfFreeOfNeBot J hJ
  refine Set.Finite.of_finite_image (f := fun ℘ => ((℘.map (Ideal.Quotient.mk J) : Ideal _) :
    Set (𝓞 ℚ ⧸ J))) (Set.toFinite _) fun ℘₁ h₁ ℘₂ h₂ he => ?_
  have hle₁ : J ≤ ℘₁ := (Ideal.span_singleton_le_iff_mem _).2 h₁
  have hle₂ : J ≤ ℘₂ := (Ideal.span_singleton_le_iff_mem _).2 h₂
  rw [← Ideal.comap_map_mk hle₁, ← Ideal.comap_map_mk hle₂, SetLike.coe_injective he]

end QuadCharPrep

namespace QuadCharPrep

/-- `χ` is unramified at every prime of `𝓞 ℚ̄` not containing `2`.
Catalogue: nt-def-deformation-of-a-galois-representation. -/
theorem two_mem_of_ramified (P : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (h : ¬ quadChar.toMonoidHom.IsUnramifiedAtIdeal P) : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ P := by
  obtain ⟨σ, hσ, hk⟩ := Set.not_subset.1 h
  have hne : σ sqrtNegOne ≠ sqrtNegOne := fun he => hk (MonoidHom.mem_ker.2 (by
    show quadChar σ = 1
    rw [quadChar_apply, quadSign_eq_one he, map_one]))
  have hneg := (galois_sqrtNegOne σ).resolve_left hne
  have hmem := (AddSubgroup.mem_inertia.1 hσ) sqrtNegOneInt
  have he : (σ • sqrtNegOneInt - sqrtNegOneInt) * sqrtNegOneInt = 2 := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_sub, map_ofNat]
    show (σ sqrtNegOne - sqrtNegOne) * sqrtNegOne = 2
    rw [hneg]; linear_combination (-2 : AlgebraicClosure ℚ) * sqrtNegOne_sq
  rw [← he]
  exact P.mul_mem_right _ hmem

/-- `χ` is ramified at finitely many primes of `ℚ` (only above `2`).
Catalogue: nt-def-deformation-of-a-galois-representation. -/
theorem finite_ramified_quadChar : {℘ : Ideal (𝓞 ℚ) | ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)),
    P.IsPrime ∧ P.under (𝓞 ℚ) = ℘ ∧ ¬ quadChar.toMonoidHom.IsUnramifiedAtIdeal P}.Finite := by
  refine finite_ideals_two.subset fun ℘ ⟨P, _, hu, hr⟩ => ?_
  have h2 := two_mem_of_ramified P hr
  show (2 : 𝓞 ℚ) ∈ ℘
  rw [← hu, Ideal.under, Ideal.mem_comap, map_ofNat]
  exact h2

/-- **Example.** The constant deformation `χ̃ : G_ℚ → GL_1(ℤ_3⟦x⟧)` of the quadratic
character `χ` of `ℚ(i)/ℚ`, `χ̃(σ) = χ(σ) ∈ ℤ_3 ⊂ ℤ_3⟦x⟧`.
Catalogue: nt-def-deformation-of-a-galois-representation. -/
def quadCharDeformation_prepWitness : GaloisDeformation ℚ 3 1 quadChar :=
  (exists_constant_deformation 3 1 quadChar finite_ramified_quadChar).choose

/-- The lift of `quadCharDeformation_prepWitness` is `χ` followed by `ℤ_3 → ℤ_3⟦x⟧`.
Catalogue: nt-def-deformation-of-a-galois-representation. -/
theorem quadCharDeformation_prepWitness_toHom : quadCharDeformation_prepWitness.toHom.toMonoidHom =
    (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := ℤ_[3]))).comp quadChar.toMonoidHom :=
  (exists_constant_deformation 3 1 quadChar finite_ramified_quadChar).choose_spec

/-- Non-degeneracy: the lift `χ̃` of the witness is not the trivial representation (it recovers
`χ ≠ 1` at `x = 0`).
Catalogue: nt-def-deformation-of-a-galois-representation. -/
theorem quadCharDeformation_prepWitness_toHom_ne_one :
    quadCharDeformation_prepWitness.toHom ≠ 1 := by
  intro h
  refine quadChar_ne_one (ContinuousMonoidHom.ext fun σ => ?_)
  have h1 := DFunLike.congr_fun quadCharDeformation_prepWitness.constantCoeff_comp σ
  rw [h] at h1
  exact h1.symm.trans
    (map_one (Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := ℤ_[3]))))

end QuadCharPrep

/-- Agreement: Mathlib's `FiniteField.frobeniusAlgEquivOfAlgebraic K L` is
the source's arithmetic Frobenius, the unique element of `Gal(L/K)` acting by `x ↦ x ^ q`,
`q = #K`.
Catalogue: nt-def-arithmetic-frobenius-element. -/
theorem frobeniusAlgEquivOfAlgebraic_agreement (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) :
    FiniteField.frobeniusAlgEquivOfAlgebraic K L = σ ↔ ∀ x : L, σ x = x ^ Fintype.card K :=
  ⟨by rintro rfl x; rfl, fun h => AlgEquiv.ext fun x => (h x).symm⟩

open scoped Pointwise in
/-- Agreement: `Rat.decompositionGroup p ι`
(`Canon.NumberTheory.LocalField.Inertia`) is the source's decomposition group at the place of `ℚ̄`
above `p` chosen by `ι : ℚ̄ ↪ ℚ̄_p`, the stabiliser of that place: `σ` preserves its valuation ring
`{x | ‖ι x‖ ≤ 1}`.
Catalogue: nt-def-decomposition-group. -/
theorem decompositionGroup_agreement (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    σ ∈ Rat.decompositionGroup p ι ↔ ∀ x, (‖ι (σ x)‖ ≤ 1 ↔ ‖ι x‖ ≤ 1) := by
  have hA (x : AlgebraicClosure ℚ) :
      x ∈ (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring.comap ι.toRingHom ↔
        ‖ι x‖ ≤ 1 := by
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
    show ‖ι x‖₊ ≤ 1 ↔ _
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  rw [Rat.decompositionGroup, MulAction.mem_stabilizer_iff]
  constructor
  · intro h y
    rw [← hA, ← hA, ← AlgEquiv.smul_def]
    conv_lhs => rw [← h]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  · intro h
    ext y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, hA, hA,
      ← h (σ⁻¹ y), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end
