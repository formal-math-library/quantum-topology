/-
The box lemma: indecomposable tilting modules of highest weight outside the box are negligible.
-/
import Canon.Lemmas.Tilting.AdditiveSpherical
import Canon.Lemmas.Tilting.Character.Evaluation
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.General.FiltrationTrace
import Canon.Lemmas.Tilting.General.GreatestSummand
import Canon.Lemmas.Tilting.General.HighestWeightDominant
import Canon.Lemmas.Tilting.General.QuotientSemisimple
import Canon.Lemmas.Tilting.General.RadicalNegligible
import Canon.Lemmas.Tilting.General.SummandNegligible
import Canon.Lemmas.Tilting.Linkage.Principle
import Canon.Lemmas.Tilting.Linkage.Wall
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Quantum dimensions on the walls and the box lemma

Let `C` be a Cartan datum of finite type and `ζ` a unit of a field such that the order `ℓ` of
`ζ ^ 2` is at least the Coxeter number and prime to the symmetrizers.  The quantum dimension of
a module of type 1 is the trace of `K_{2ρ}`, the value of its formal character at
`e^μ ↦ ζ ^ (2ρ, μ)`.

* `Tilting.trace_K_twoRho_weylModule_eq_zero_of_dvd`: the quantum dimension of the Weyl module
  of a dominant highest weight `y` on a wall, `ℓ ∣ ⟨y + ρ, β^∨⟩` for a root `β`, is zero.
* `Tilting.trace_K_twoRho_eq_zero_of_hasFiltration_isLinkedAt`: so is the quantum dimension of
  a module with a filtration by Weyl modules whose highest weights are dominant and linked to a
  weight `x` with `ℓ ∣ x i + 1` for some `i`.
* `Tilting.id_mem_negligible_of_trace_K_twoRho_eq_zero`: over an algebraically closed field, the
  identity of an indecomposable tilting module of quantum dimension zero is negligible.
* `Tilting.trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_dvd`: an indecomposable tilting
  module whose highest weight `x` has `ℓ ∣ x i + 1` for some `i` has quantum dimension zero, by
  the linkage principle.
* `Tilting.id_mem_negligible_of_le_apply`: the box lemma.  The identity of an indecomposable
  tilting module whose highest weight `x` has `ℓ - 1 ≤ x i` for some `i` is negligible.
* `Tilting.finite_survivingWeights`: the indecomposable tilting modules whose identity is not
  negligible have finitely many highest weights.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (ζ : kˣ)

/-- The quantum dimension of a Weyl module on a wall is zero.  For a Cartan datum of finite
type, at a unit `ζ` such that the order `ℓ` of `ζ ^ 2` is at least the Coxeter number and prime
to the symmetrizers: if `ℓ ∣ ⟨y + ρ, β^∨⟩` for a dominant weight `y` and a root `β`, then the
trace of `K_{2ρ}` on the Weyl module of highest weight `y` is zero.  By Weyl's character
formula the trace is a quotient of two values of Weyl alternants; the numerator vanishes on
the wall and the denominator does not vanish. -/
theorem trace_K_twoRho_weylModule_eq_zero_of_dvd (hC : C.IsFiniteType)
    (hh : C.maxCoxeterNumber ≤ orderOf (ζ ^ 2))
    (hd : ∀ i, (orderOf (ζ ^ 2)).Coprime (C.d i)) {y β : I → ℤ} (hy : C.IsDominant y)
    (hβ : β ∈ C.roots) (h : (orderOf (ζ ^ 2) : ℤ) ∣ C.corootPairing β (y + C.rho)) :
    LinearMap.trace k (WeylModule C k ζ y)
      (WeylModule.action C k ζ y (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) = 0 := by
  have hfin : Module.Finite k (WeylModule C k ζ y) := finite_weylModule C hC ζ hy
  have hnum : expEval ζ (C.weightPairing C.twoRho) (C.weylAlternant (y + C.rho)) = 0 := by
    have := hC.finite_weylGroup
    have := Fintype.ofFinite C.weylGroup
    rw [expEval_weylAlternant, ← finsum_eq_sum_of_fintype]
    exact C.finsum_weylGroup_det_mul_zpow_weight_twoRho_eq_zero ζ hC hβ h
  rw [RestrictedUq.trace_K_eq_expEval_character _ (WeylModule.isTypeOne C k ζ y),
    character_weylModule C ζ hC hy]
  have hmul := congrArg (expEval ζ (C.weightPairing C.twoRho))
    (hC.weylAlternant_rho_mul_weylCharacter y)
  rw [map_mul, hnum] at hmul
  exact (mul_eq_zero.1 hmul).resolve_left
    (hC.expEval_weylAlternant_rho_ne_zero_of_maxCoxeterNumber_le ζ hh hd)

/-- A module linked to a wall has quantum dimension zero.  For a Cartan datum of finite type,
at a unit `ζ` such that the order `ℓ` of `ζ ^ 2` is at least the Coxeter number and prime to the
symmetrizers: a finite-dimensional module with a filtration by Weyl modules whose highest
weights are dominant and linked to a weight `x` with `ℓ ∣ x i + 1` for some `i` has quantum
dimension zero, since each of these highest weights lies on a wall. -/
theorem trace_K_twoRho_eq_zero_of_hasFiltration_isLinkedAt (hC : C.IsFiniteType)
    (hh : C.maxCoxeterNumber ≤ orderOf (ζ ^ 2))
    (hd : ∀ i, (orderOf (ζ ^ 2)).Coprime (C.d i)) {x : I → ℤ} {i : I}
    (hx : (orderOf (ζ ^ 2) : ℤ) ∣ x i + 1)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hM : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun y : {y : I → ℤ // C.IsDominant y ∧ C.IsLinkedAt (orderOf (ζ ^ 2)) x y} =>
          WeylModule C k ζ y.1) M.V) :
    LinearMap.trace k M.V
      (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) = 0 := by
  have hfin : ∀ y : {y : I → ℤ // C.IsDominant y ∧ C.IsLinkedAt (orderOf (ζ ^ 2)) x y},
      Module.Finite k (WeylModule C k ζ y.1) := fun y => finite_weylModule C hC ζ y.2.1
  refine trace_K_eq_zero_of_hasFiltration C ζ _ C.twoRho (fun y => ?_) M hM
  obtain ⟨β, hβ, hdvd⟩ := y.2.2.exists_dvd_corootPairing C (hd i) hx
  exact trace_K_twoRho_weylModule_eq_zero_of_dvd C ζ hC hh hd y.2.1 hβ hdvd

omit [DecidableEq I] in
/-- Over an algebraically closed field, the identity of an indecomposable tilting module of
quantum dimension zero, that is, on which the trace of `K_{2ρ}` is zero, is negligible. -/
theorem id_mem_negligible_of_trace_K_twoRho_eq_zero [Algebra ℚ k] [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]
    [IsSpherical (isTilting C ζ).FullSubcategory] [IsAlgClosed k]
    {T : (isTilting C ζ).FullSubcategory} {x : I → ℤ}
    (hT : IsIndecomposableTilting C ζ x T.obj)
    (h : LinearMap.trace k T.obj.V
      (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) = 0) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T := by
  rw [id_mem_negligible_iff_dim_eq_zero C ζ hT, PivotalCategoryB.dim,
    IsSpherical.leftTrace_eq_rightTrace, RestrictedUq.rightTrace_eq_smul]
  have h1 : Hopf.quantumTraceB T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)
      (𝟙 T.obj : T.obj ⟶ T.obj).1 = 0 := (congrArg _ (LinearMap.comp_id _)).trans h
  exact (congrArg (fun c : k => c • 𝟙 (𝟙_ (isTilting C ζ).FullSubcategory)) h1).trans
    (zero_smul _ _)

end Tilting

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (ζ : kˣ)

/-- An indecomposable tilting module whose highest weight lies on a wall of the box has
quantum dimension zero.  For a Cartan datum of finite type, at `ζ = s ^ D` with `D` the
determinant of the Cartan matrix, such that the order `ℓ` of `ζ ^ 2` is at least the Coxeter
number and prime to the symmetrizers: if `ℓ ∣ x i + 1` for some `i`, the trace of `K_{2ρ}` on
an indecomposable tilting module of highest weight `x` is zero.  By the linkage principle its
Weyl factors have highest weights linked to `x`. -/
theorem trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_dvd (hC : C.IsFiniteType)
    (hs : ∃ s : kˣ, s ^ C.index = ζ) (hh : C.maxCoxeterNumber ≤ orderOf (ζ ^ 2))
    (hd : ∀ i, (orderOf (ζ ^ 2)).Coprime (C.d i)) {x : I → ℤ} {i : I}
    (hx : (orderOf (ζ ^ 2) : ℤ) ∣ x i + 1)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : IsIndecomposableTilting C ζ x M) :
    LinearMap.trace k M.V
      (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) = 0 := by
  obtain ⟨s, rfl⟩ := hs
  exact trace_K_twoRho_eq_zero_of_hasFiltration_isLinkedAt C _ hC hh hd hx M
    (hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting C s hC hM)

variable [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal] [IsSpherical (isTilting C ζ).FullSubcategory] [IsAlgClosed k]

/-- **The box lemma.**  For a Cartan datum of finite type, at a root of unity `ζ = s ^ D`, `D`
the determinant of the Cartan matrix, such that the order `ℓ` of `ζ ^ 2` is at least the
Coxeter number and prime to the symmetrizers, over an algebraically closed field: the identity
of an indecomposable tilting module whose highest weight `x` has `ℓ - 1 ≤ x i` for some `i` is
negligible.  Indeed `x = (ℓ - 1) ϖ_i + x'` with `x'` dominant, the module is a direct summand
of the tensor product of the indecomposable tilting modules of highest weights `(ℓ - 1) ϖ_i`
and `x'`, and the former has quantum dimension zero. -/
theorem id_mem_negligible_of_le_apply (hs : ∃ s : kˣ, s ^ C.index = ζ)
    (hζ : IsOfFinOrder ζ) (hh : C.maxCoxeterNumber ≤ orderOf (ζ ^ 2))
    (hd : ∀ i, (orderOf (ζ ^ 2)).Coprime (C.d i)) {T : (isTilting C ζ).FullSubcategory}
    {x : I → ℤ} (hT : IsIndecomposableTilting C ζ x T.obj) {i : I}
    (hx : (orderOf (ζ ^ 2) : ℤ) - 1 ≤ x i) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T := by
  have hC : C.IsFiniteType := Fact.out
  have hℓ : 0 < orderOf (ζ ^ 2) := hζ.pow.orderOf_pos
  have hdom : C.IsDominant x := isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC hT
  -- `x = a + (x - a)` with `a = (ℓ - 1) ϖ_i`, both dominant
  have ha : C.IsDominant (Pi.single i ((orderOf (ζ ^ 2) : ℤ) - 1)) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hj]
  have hxa : C.IsDominant (x - Pi.single i ((orderOf (ζ ^ 2) : ℤ) - 1)) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.sub_apply, Pi.single_eq_same]; omega
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact hdom j
  obtain ⟨M, hM⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC ha
  obtain ⟨N, hN⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC hxa
  obtain ⟨R, ⟨e⟩⟩ := exists_iso_prod_of_isIndecomposableTilting_add C ζ hC hM hN
    (T := T.obj) (by rwa [add_sub_cancel])
  -- the quantum dimension of `M` is zero since `ℓ ∣ a i + 1`
  exact id_mem_negligible_of_iso_prod C ζ (M := ⟨M, hM.1⟩) (N := ⟨N, hN.1⟩) e
    (id_mem_negligible_of_trace_K_twoRho_eq_zero C ζ (T := ⟨M, hM.1⟩) hM
      (trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_dvd C ζ hC hs hh hd
        (x := Pi.single i ((orderOf (ζ ^ 2) : ℤ) - 1)) (i := i)
        (by rw [Pi.single_eq_same]; simp) hM))

/-- The highest weights of the indecomposable tilting modules that survive in the quotient by
the negligible morphisms are finitely many: by the box lemma they lie in the box
`0 ≤ x i ≤ ℓ - 2`. -/
theorem finite_survivingWeights (hs : ∃ s : kˣ, s ^ C.index = ζ) (hζ : IsOfFinOrder ζ)
    (hd : ∀ i, (orderOf (ζ ^ 2)).Coprime (C.d i))
    (hh : C.maxCoxeterNumber ≤ orderOf (ζ ^ 2)) : (survivingWeights C ζ).Finite :=
  finite_survivingWeights_of C ζ (orderOf (ζ ^ 2)) fun _ _ _ hT hx =>
    id_mem_negligible_of_le_apply C ζ hs hζ hh hd hT hx

end Tilting
