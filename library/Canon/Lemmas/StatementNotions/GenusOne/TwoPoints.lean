/-
Two independent points of an affine domain over one point of a subring.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommutingDimension

/-!
# Two points over one point

An affine domain over a field of characteristic zero has two points, in an algebraically closed
field, that agree on a given subring and are independent otherwise.

## Main result

* `StatementNotions.GenusOne.exists_two_points`
-/

open Function Module TensorProduct

universe u

noncomputable section

namespace StatementNotions.GenusOne

/-- A point of a transcendence basis gives a point of the ring. -/
private theorem exists_ringHom {S A E ι : Type u} [CommRing S] [Nontrivial S] [CommRing A]
    [IsDomain A] [Algebra S A] [Field E] [IsAlgClosed E] {x : ι → A}
    (hx : IsTranscendenceBasis S x) {f : MvPolynomial ι S →+* E} (hf : Injective f) :
    ∃ ψ : A →+* E, ∀ p, ψ (MvPolynomial.aeval x p) = f p := by
  let R := Algebra.adjoin S (Set.range x)
  let g : R →+* E := f.comp (hx.1.aevalEquiv.symm : R →+* MvPolynomial ι S)
  have hg : Injective g := hf.comp hx.1.aevalEquiv.symm.injective
  let _ : Algebra R E := g.toAlgebra
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have : Algebra.IsAlgebraic R A := hx.isAlgebraic
  let ψ : A →ₐ[R] E := IsAlgClosed.lift
  refine ⟨ψ, fun p => ?_⟩
  have h1 := ψ.commutes (hx.1.aevalEquiv p)
  refine Eq.trans (congrArg ψ ?_) (h1.trans ?_)
  · exact (hx.1.algebraMap_aevalEquiv p).symm
  · change f (hx.1.aevalEquiv.symm (hx.1.aevalEquiv p)) = f p
    rw [AlgEquiv.symm_apply_apply]

variable {k : Type u} [Field k] [CharZero k]

/-- If the derivations of a field that kill a domain vanish, then there are no more of them than the
dimension of the domain. -/
private theorem finrank_derivation_le {A E : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field E] [Algebra k E] {φ : A →ₐ[k] E} (hφ : Injective φ)
    (h : ∀ d : Derivation k E E, (∀ a, d (φ a) = 0) → d = 0) :
    finrank E (Derivation k E E) ≤ ringKrullDim A := by
  let _ : Algebra A E := φ.toRingHom.toAlgebra
  have : IsScalarTower k A E := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  let K := FractionRing A
  let _ : Algebra K E := FractionRing.liftAlgebra A E
  have : IsScalarTower A K E := FractionRing.isScalarTower_liftAlgebra A E
  have : IsScalarTower k K E := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k A K, ← IsScalarTower.algebraMap_apply A K E,
      ← IsScalarTower.algebraMap_apply k A E]
  have : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType k K := .comp k A K
  have h1 : (KaehlerDifferential.mapBaseChange k K E).range = ⊤ := by
    by_contra h2
    obtain ⟨f, hf, h3⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h2)
    refine hf ((LinearEquiv.map_eq_zero_iff (KaehlerDifferential.linearMapEquivDerivation k E)).1
      (h _ fun a => h3 ⟨1 ⊗ₜ[K] KaehlerDifferential.D k K (algebraMap A K a), ?_⟩))
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
      ← IsScalarTower.algebraMap_apply A K E]
    rfl
  rw [Algebra.FiniteType.natCast_finrank_kaehlerDifferential k,
    ← (KaehlerDifferential.linearMapEquivDerivation k E).finrank_eq, Subspace.dual_finrank_eq,
    ← Module.finrank_baseChange (R := E) (M' := Ω[K⁄k])]
  exact_mod_cast LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.1 h1)

/-- **Two points** of an affine domain that agree on a subring and are independent otherwise. -/
theorem exists_two_points {S A : Type u} [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (j : S →ₐ[k] A) (hj : Function.Injective j) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : IsAlgClosed E) (φ φ' : A →ₐ[k] E),
      (∀ s, φ (j s) = φ' (j s)) ∧
      2 * ringKrullDim A ≤ ringKrullDim S + finrank E (Derivation k E E) ∧
      (∀ d : Derivation k E E, (∀ a, d (φ a) = 0) → (∀ a, d (φ' a) = 0) → d = 0) ∧
      ((∀ d : Derivation k E E, (∀ s, d (φ (j s)) = 0) → ∀ a, d (φ a) = 0) →
        ringKrullDim A ≤ ringKrullDim S) := by
  let _ : Algebra S A := j.toRingHom.toAlgebra
  have : IsScalarTower k S A := .of_algebraMap_eq' j.comp_algebraMap.symm
  have : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective _ _).2 hj
  have : Algebra.FiniteType S A := .of_restrictScalars_finiteType k S A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis S (A := A)
  have h1 : Algebra.trdeg S A = Cardinal.mk s := hs.cardinalMk_eq_trdeg.symm
  have : Finite s := Cardinal.lt_aleph0_iff_finite.1 (h1 ▸ trdeg_lt_aleph0_of_finiteType)
  obtain ⟨m, h2, h3⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := S)
  obtain ⟨n, h4, h5⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  have h6 : m + Nat.card s = n := by
    have h6 := trdeg_add_eq k S (A := A)
    rw [h1, h2, h4, ← Nat.cast_card] at h6
    exact_mod_cast h6
  let C := MvPolynomial s A
  let E := AlgebraicClosure (FractionRing C)
  have hE : Injective (algebraMap C E) := by
    rw [IsScalarTower.algebraMap_eq C (FractionRing C) E]
    exact (algebraMap (FractionRing C) E).injective.comp (IsFractionRing.injective C _)
  have h7 : finrank E (Derivation k E E) = n + Nat.card s := by
    have h7 := ringKrullDim_eq_finrank_derivation k C
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, h5] at h7
    exact_mod_cast h7.symm
  obtain ⟨ψ, hψ⟩ := exists_ringHom hs (f := (algebraMap C E).comp
    (MvPolynomial.map (algebraMap S A))) (hE.comp (MvPolynomial.map_injective _ hj))
  have hC (r : S) : ψ (j r) = algebraMap C E (MvPolynomial.C (j r)) := by
    have h8 := hψ (MvPolynomial.C r)
    rwa [MvPolynomial.aeval_C, RingHom.comp_apply, MvPolynomial.map_C] at h8
  have hX (b : s) : ψ b = algebraMap C E (MvPolynomial.X b) := by
    have h8 := hψ (MvPolynomial.X b)
    rwa [MvPolynomial.aeval_X, RingHom.comp_apply, MvPolynomial.map_X] at h8
  let φ : A →ₐ[k] E := { ψ with
    commutes' := fun r => by
      have h8 := hC (algebraMap k S r)
      rw [AlgHom.commutes] at h8
      refine h8.trans ?_
      rw [IsScalarTower.algebraMap_apply k C E]
      rfl }
  let φ' : A →ₐ[k] E := (IsScalarTower.toAlgHom k C E).comp (IsScalarTower.toAlgHom k A C)
  have h8 (d : Derivation k E E) (h : ∀ a, d (φ a) = 0) (h' : ∀ a, d (φ' a) = 0) : d = 0 := by
    refine derivation_eq_zero_of_forall (B := C) fun p => ?_
    induction p using MvPolynomial.induction_on with
    | C a => exact h' a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p b hp =>
      have h9 : d (algebraMap C E (MvPolynomial.X b)) = 0 := hX b ▸ h b
      rw [map_mul, d.leibniz, hp, h9, smul_zero, smul_zero, add_zero]
  refine ⟨E, inferInstance, inferInstance, inferInstance, φ, φ', hC, ?_, h8, fun h => ?_⟩
  · rw [h3, h5, h7]
    norm_cast
    omega
  · have h9 := finrank_derivation_le (φ := φ') (hE.comp (MvPolynomial.C_injective s A)) fun d hd =>
      h8 d (h d fun r => (congrArg d (hC r)).trans (hd (j r))) hd
    rw [h7, h5] at h9
    rw [h3, h5]
    norm_cast at h9 ⊢
    omega

end StatementNotions.GenusOne
