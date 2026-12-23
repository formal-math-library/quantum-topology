/-
Lusztig's form of the quantum group at `q = 1` maps to the enveloping algebra.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.KillsSmall
import Canon.Lemmas.Checks.QuantumGroup.LocallyFiniteModules
import Canon.Lemmas.QuantumGroup.FrobeniusPullback
import Canon.Lemmas.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence

/-!
# The quantum Frobenius homomorphism at `q = 1`

At `q = 1` the divided powers in Lusztig's form of the quantum group are the powers divided by the
factorial.  The highest weight module of weight `2 ρ` is a representation in which every `K_μ` is
the identity and on which the Lie algebra acts faithfully, so that the `E_i^(n)`, `F_i^(n)` go to
the divided powers of the Chevalley generators by a homomorphism of Hopf algebras.

* `QuantumGroup.ReductiveDatum.isQuantumFrobenius_one`: the quantum Frobenius homomorphism has its
  two laws at `q = 1`.
* `QuantumGroup.ReductiveDatum.kBinomial_apply_of_mem_weightSpace_one`: on a representation of the
  enveloping algebra the binomial elements act on a weight space through the weight.
-/

noncomputable section

namespace QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open CartanMatrix TensorProduct

namespace RestrictedUq

section AtOne

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {A : Type*} [Ring A] [Algebra ℂ A]
  {φ : RestrictedUq R ℂ 1 →ₐ[ℂ] A}

/-- The binomial coefficient `[m choose 1]` at `1` is `m`. -/
theorem qBinomialInt_one_unit_one (m : ℤ) : qBinomialInt (1 : ℂˣ) m 1 = m := by
  rw [qBinomialInt]
  split_ifs with h
  · rw [qBinomial_one_unit, Nat.choose_one_right, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  · rw [qBinomial_one_unit, show (-m).toNat + 1 - 1 = (-m).toNat by omega, Nat.choose_one_right,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring

/-- At `q = 1` the divided powers are those of `E_i`. -/
theorem E_one_eq (i : I) (n : ℕ) :
    E R ℂ 1 i n = (n.factorial : ℂ)⁻¹ • E R ℂ 1 i 1 ^ n := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [E_one_pow, one_pow, qFactorial_one_unit, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- At `q = 1` the divided powers are those of `F_i`. -/
theorem F_one_eq (i : I) (n : ℕ) :
    F R ℂ 1 i n = (n.factorial : ℂ)⁻¹ • F R ℂ 1 i 1 ^ n := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [F_one_pow, one_pow, qFactorial_one_unit, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- At `q = 1` algebra maps that agree on the `E_i`, `F_i` and `K_μ` are equal. -/
theorem algHom_ext_one {φ ψ : RestrictedUq R ℂ 1 →ₐ[ℂ] A}
    (hE : ∀ i, φ (E R ℂ 1 i 1) = ψ (E R ℂ 1 i 1)) (hF : ∀ i, φ (F R ℂ 1 i 1) = ψ (F R ℂ 1 i 1))
    (hK : ∀ μ, φ (K R ℂ 1 μ) = ψ (K R ℂ 1 μ)) : φ = ψ :=
  algHom_ext R ℂ 1
    (fun i n => by rw [E_one_eq, map_smul, map_smul, map_pow, map_pow, hE])
    (fun i n => by rw [F_one_eq, map_smul, map_smul, map_pow, map_pow, hF]) hK

/-- `E_i F_i - F_i E_i = [K_i; 0 choose 1]`. -/
theorem E_mul_F_sub_one (i : I) :
    E R ℂ 1 i 1 * F R ℂ 1 i 1 - F R ℂ 1 i 1 * E R ℂ 1 i 1 = kBinomial R ℂ 1 i 0 1 := by
  rw [E_mul_F, min_self, Finset.sum_range_succ, Finset.sum_range_one]
  simp [E_zero, F_zero, kBinomial_zero]

variable (hK : ∀ μ, φ (K R ℂ 1 μ) = 1)
include hK

/-- `φ [K_i; a choose 1] = h_i + a`. -/
theorem map_kBinomial_one (i : I) (a : ℤ) :
    φ (kBinomial R ℂ 1 i a 1) = φ (kBinomial R ℂ 1 i 0 1) + algebraMap ℂ A (a : ℂ) := by
  rw [kBinomial_eq_sum, map_sum, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : ∀ m : ℤ, qBinomialInt (1 : ℂˣ) m 1 = m := qBinomialInt_one_unit_one
  simp only [one_pow, inv_one, Units.val_one, one_zpow, map_smul, map_mul, map_pow, hK, one_mul,
    Nat.sub_zero, Nat.sub_self, kBinomial_zero, map_one, h1, Algebra.algebraMap_eq_smul_one,
    qBinomialInt_zero_right, one_smul]

/-- `h_i e_j = e_j (h_i + a_ij)`. -/
theorem map_kBinomial_mul_E (i j : I) :
    φ (kBinomial R ℂ 1 i 0 1) * φ (E R ℂ 1 j 1) =
      φ (E R ℂ 1 j 1) * (φ (kBinomial R ℂ 1 i 0 1) + algebraMap ℂ A (C.cartan i j : ℂ)) := by
  rw [← map_mul, kBinomial_mul_E_of, map_mul, zero_add, Nat.cast_one, mul_one,
    map_kBinomial_one hK]

/-- `h_i f_j = f_j (h_i - a_ij)`. -/
theorem map_kBinomial_mul_F (i j : I) :
    φ (kBinomial R ℂ 1 i 0 1) * φ (F R ℂ 1 j 1) =
      φ (F R ℂ 1 j 1) * (φ (kBinomial R ℂ 1 i 0 1) - algebraMap ℂ A (C.cartan i j : ℂ)) := by
  rw [← map_mul, kBinomial_mul_F_of, map_mul, zero_sub, Nat.cast_one, mul_one,
    map_kBinomial_one hK, Int.cast_neg, map_neg, sub_eq_add_neg]

/-- The `h_i` commute with each other. -/
theorem commute_map_kBinomial (i j : I) :
    Commute (φ (kBinomial R ℂ 1 i 0 1)) (φ (kBinomial R ℂ 1 j 0 1)) := by
  have h1 : Commute (φ (kBinomial R ℂ 1 i 0 1)) (φ (E R ℂ 1 j 1) * φ (F R ℂ 1 j 1)) := by
    rw [Commute, SemiconjBy, ← mul_assoc, map_kBinomial_mul_E hK, mul_assoc, add_mul,
      map_kBinomial_mul_F hK, Algebra.commutes (C.cartan i j : ℂ) (φ (F R ℂ 1 j 1)), ← mul_add,
      sub_add_cancel, ← mul_assoc]
  have h2 : Commute (φ (kBinomial R ℂ 1 i 0 1)) (φ (F R ℂ 1 j 1) * φ (E R ℂ 1 j 1)) := by
    rw [Commute, SemiconjBy, ← mul_assoc, map_kBinomial_mul_F hK, mul_assoc, sub_mul,
      map_kBinomial_mul_E hK, Algebra.commutes (C.cartan i j : ℂ) (φ (E R ℂ 1 j 1)), ← mul_sub,
      add_sub_cancel_right, ← mul_assoc]
  have h3 := h1.sub_right h2
  rwa [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub_one] at h3

/-- The images of `E_i`, `F_i` and `[K_i; 0 choose 1]` are a Chevalley family. -/
theorem isChevalleyFamily_one [DecidableEq I] :
    Classical.IsChevalleyFamily ℂ C (fun i => φ (E R ℂ 1 i 1)) (fun i => φ (F R ℂ 1 i 1))
      (fun i => φ (kBinomial R ℂ 1 i 0 1)) where
  h_mul_h i j := (commute_map_kBinomial hK i j).eq
  h_mul_e i j := by
    rw [map_kBinomial_mul_E hK, mul_add, add_sub_cancel_left, ← Algebra.commutes,
      ← Algebra.smul_def, Int.cast_smul_eq_zsmul]
  h_mul_f i j := by
    rw [map_kBinomial_mul_F hK, mul_sub, sub_sub_cancel_left, ← Algebra.commutes,
      ← Algebra.smul_def, Int.cast_smul_eq_zsmul]
  e_mul_f i := by rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub_one]
  e_mul_f_of_ne i j hij := by rw [← map_mul, E_mul_F_comm R ℂ 1 hij, map_mul]
  serre_e i j hij := by
    have h := congrArg φ (qSerre_E R ℂ 1 hij)
    rwa [map_qSerre, map_zero, one_pow] at h
  serre_f i j hij := by
    have h := congrArg φ (qSerre_F R ℂ 1 hij)
    rwa [map_qSerre, map_zero, one_pow] at h

end AtOne

end RestrictedUq

namespace CartanDatum

open RestrictedUq UniversalEnvelopingAlgebra

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {l : ℕ}
  {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}
  {A : Type*} [Ring A] [Algebra ℂ A] {φ : RestrictedUq R ℂ q →ₐ[ℂ] A} {σ₀ : C.SerreLie →ₗ⁅ℂ⁆ A}
  (hσ : ∀ z ∈ C.frobeniusPairs q l R, lift ℂ σ₀ z.2 = φ z.1)
  (π : A →ₗ[ℂ] C.SerreLie) (hπ1 : π 1 = 0) (hπ : ∀ y, π (σ₀ y) = y) (hl : 0 < l) (hq : q ^ l = 1)
include hσ hπ1 hπ hl hq

omit hσ hπ1 hπ hl hq in
/-- For `l = 1` the prescribed values are the divided powers. -/
theorem frobeniusValue_one (x : C.SerreEnveloping) (n : ℕ) :
    C.frobeniusValue 1 x n = (n.factorial : ℂ)⁻¹ • x ^ n := by
  rw [frobeniusValue, if_pos (one_dvd n), Nat.div_one]

/-- The prescribed pairs are single valued as soon as a representation that is compatible with
them is faithful on the Lie algebra. -/
theorem eq_zero_of_lift_eq {a : C.SerreEnveloping}
    (ha : ((0 : RestrictedUq R ℂ q), a) ∈ C.frobeniusPairs q l R) : a = 0 := by
  let σ : C.SerreEnveloping →ₐ[ℂ] A := UniversalEnvelopingAlgebra.lift ℂ σ₀
  let D : Submodule ℂ C.SerreEnveloping :=
    (Subalgebra.toSubmodule (C.frobeniusPairs q l R)).comap
      (LinearMap.inr ℂ (RestrictedUq R ℂ q) C.SerreEnveloping)
  have hD : D = ⊥ := by
    refine eq_bot_of_contraction_mem (π ∘ₗ σ.toLinearMap) ((congrArg π (map_one σ)).trans hπ1)
      (fun y => (congrArg π (lift_ι_apply ℂ σ₀ y)).trans (hπ y)) D (fun c hc => ?_)
      fun u hu ψ => ?_
    · have h := counit_eq_of_mem hl (z := (0, algebraMap ℂ C.SerreEnveloping c)) hc
      rwa [map_zero, AlgHom.commutes, eq_comm] at h
    · obtain ⟨T, hT⟩ := exists_pairsTensor_eq hl hq (z := (0, u)) hu
      let ω : C.frobeniusPairs q l R →ₗ[ℂ] ℂ :=
        ψ ∘ₗ π ∘ₗ σ.toLinearMap ∘ₗ
          ((AlgHom.snd ℂ _ _).comp (C.frobeniusPairs q l R).val).toLinearMap
      let Φ : C.frobeniusPairs q l R ⊗[ℂ] C.frobeniusPairs q l R →ₗ[ℂ] C.frobeniusPairs q l R :=
        (TensorProduct.lid ℂ _).toLinearMap ∘ₗ ω.rTensor _
      have key : ∀ S : C.frobeniusPairs q l R ⊗[ℂ] C.frobeniusPairs q l R,
          (Φ S : RestrictedUq R ℂ q × C.SerreEnveloping) =
            (TensorProduct.lid ℂ _ ((ψ ∘ₗ π ∘ₗ φ.toLinearMap).rTensor _ (pairsTensor C q l R S).1),
              TensorProduct.lid ℂ _
                ((ψ ∘ₗ π ∘ₗ σ.toLinearMap).rTensor _ (pairsTensor C q l R S).2)) := by
        intro S
        induction S using TensorProduct.induction_on with
        | zero => simp only [map_zero, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero]; rfl
        | tmul s t =>
          refine Prod.ext ?_ ?_
          · simp [Φ, ω, pairsTensor, σ, hσ s s.2]
          · simp [Φ, ω, pairsTensor]
        | add S S' hS hS' => simp [map_add, hS, hS']
      have h := key T
      rw [hT] at h
      simp only [map_zero] at h
      exact (h ▸ (Φ T).2 : _)
  exact (Submodule.eq_bot_iff D).1 hD a ha

/-- There is then a homomorphism of algebras with the prescribed values; it respects the
coproducts and the counits. -/
theorem exists_algHom_of_lift_eq :
    ∃ Fr : RestrictedUq R ℂ q →ₐ[ℂ] C.SerreEnveloping,
      (∀ z ∈ C.frobeniusPairs q l R, Fr z.1 = z.2) ∧
        (∀ u, hopfAlgebra.counit ℂ C.SerreLie (Fr u) = Coalgebra.counit (R := ℂ) u) ∧
        ∀ u, hopfAlgebra.comul ℂ C.SerreLie (Fr u) =
          Algebra.TensorProduct.map Fr Fr (Coalgebra.comul (R := ℂ) u) := by
  let p₁ : C.frobeniusPairs q l R →ₐ[ℂ] RestrictedUq R ℂ q :=
    (AlgHom.fst ℂ _ _).comp (C.frobeniusPairs q l R).val
  let p₂ : C.frobeniusPairs q l R →ₐ[ℂ] C.SerreEnveloping :=
    (AlgHom.snd ℂ _ _).comp (C.frobeniusPairs q l R).val
  have hbij : Function.Bijective p₁ := by
    refine ⟨(injective_iff_map_eq_zero p₁).2 ?_, fun u => ?_⟩
    · rintro ⟨⟨u, a⟩, hua⟩ (h : u = 0)
      subst h
      exact Subtype.ext (Prod.ext rfl (eq_zero_of_lift_eq hσ π hπ1 hπ hl hq hua))
    · suffices h : (⊤ : Subalgebra ℂ (RestrictedUq R ℂ q)) ≤ p₁.range from h Algebra.mem_top
      rw [← RestrictedUq.adjoin_generators R ℂ q]
      refine Algebra.adjoin_le ?_
      rintro x ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
      · exact ⟨⟨_, frobeniusPairE_mem p.1 p.2⟩, rfl⟩
      · exact ⟨⟨_, frobeniusPairF_mem p.1 p.2⟩, rfl⟩
      · exact ⟨⟨_, frobeniusPairK_mem μ⟩, rfl⟩
  let F : RestrictedUq R ℂ q →ₐ[ℂ] C.SerreEnveloping :=
    p₂.comp (AlgEquiv.ofBijective p₁ hbij).symm.toAlgHom
  have hF : F.comp p₁ = p₂ :=
    AlgHom.ext fun z => congrArg p₂ ((AlgEquiv.ofBijective p₁ hbij).symm_apply_apply z)
  refine ⟨F, fun z hz => AlgHom.congr_fun hF ⟨z, hz⟩, fun u => ?_, fun u => ?_⟩
  · obtain ⟨z, rfl⟩ := hbij.2 u
    exact (congrArg (hopfAlgebra.counit ℂ C.SerreLie) (AlgHom.congr_fun hF z)).trans
      (counit_eq_of_mem hl z.2).symm
  · obtain ⟨z, rfl⟩ := hbij.2 u
    obtain ⟨T, hT⟩ := exists_pairsTensor_eq hl hq z.2
    refine (congrArg (hopfAlgebra.comul ℂ C.SerreLie) (AlgHom.congr_fun hF z)).trans ?_
    refine (congrArg Prod.snd hT).symm.trans (Eq.trans ?_
      (congrArg (fun x => Algebra.TensorProduct.map F F x.1) hT))
    change Algebra.TensorProduct.map p₂ p₂ T =
      Algebra.TensorProduct.map F F (Algebra.TensorProduct.map p₁ p₁ T)
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hF]

end CartanDatum

namespace ReductiveDatum

open RestrictedUq ChainFactorization HighestModule Tilting
open Checks.LocallyFiniteModules (finite_setOf_apply_ne_zero injective_nsmul_root)

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- A representation at `q = 1` on which every `K_μ` is the identity and no `[K_i; 0 choose 1]`
is zero: the highest weight module of the weight `2 ρ`. -/
theorem exists_map_K_eq_one (G : ReductiveDatum I Λ) :
    ∃ (m : ℕ) (φ : RestrictedUq G.latticeDatum ℂ 1 →ₐ[ℂ] Module.End ℂ (Fin m → ℂ))
      (w : Fin m → ℂ), (∀ μ, φ (K G.latticeDatum ℂ 1 μ) = 1) ∧ w ≠ 0 ∧
        ∀ i, φ (kBinomial G.latticeDatum ℂ 1 i 0 1) w = (2 : ℂ) • w := by
  classical
  let f : (Λ →+ ℤ) →+ ℤ := AddMonoidHom.eval (∑ i, G.cartan.twoRho i • G.root i)
  have hx : G.cartan.IsDominant fun _ => 2 := fun _ => by norm_num
  have hf : ∀ i, f (G.latticeDatum.root i) = (G.cartan.d i : ℤ) * 2 := fun i => by
    rw [AddMonoidHom.eval_apply_apply, ReductiveDatum.latticeDatum_root, AddMonoidHom.smul_apply,
      G.coroot_sum_twoRho_smul_root i, smul_eq_mul]
  obtain ⟨g, -, hgs, -⟩ := exists_surjective_weylModule (k := ℂ) (ζ := 1) (R := G.latticeDatum)
    G.isFiniteType hx hf
  have := finite_weylModule G.cartan G.isFiniteType (1 : ℂˣ) hx
  have : Module.Finite ℂ (HighestModule G.latticeDatum f ℂ 1) := Module.Finite.of_surjective g hgs
  let τ := action G.latticeDatum f ℂ 1
  have hK : ∀ μ, τ (K G.latticeDatum ℂ 1 μ) = 1 := fun μ => LinearMap.ext fun z => by
    have hcomm : ∀ u w, K G.latticeDatum ℂ 1 μ * u = u * K G.latticeDatum ℂ 1 μ →
        w ∈ LinearMap.eqLocus (τ (K G.latticeDatum ℂ 1 μ)) 1 →
        τ u w ∈ LinearMap.eqLocus (τ (K G.latticeDatum ℂ 1 μ)) 1 := fun u w h hw => by
      rw [LinearMap.mem_eqLocus, Module.End.one_apply] at hw ⊢
      rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, hw]
    obtain ⟨u, rfl⟩ := exists_ofRootLattice_apply_vac G.latticeDatum f ℂ 1 hf z
    refine map_mem_of_generators G.latticeDatum ℂ 1 τ
      (LinearMap.eqLocus (τ (K G.latticeDatum ℂ 1 μ)) 1)
      (fun i n w hw => hcomm _ w ?_ hw) (fun i n w hw => hcomm _ w ?_ hw)
      (fun ν w hw => hcomm _ w ?_ hw) _ ?_
    · rw [K_mul_E, one_zpow, Units.val_one, one_pow, one_smul]
    · rw [K_mul_F, one_zpow, Units.val_one, one_pow, one_smul]
    · rw [K_mul_K, add_comm, ← K_mul_K]
    · rw [LinearMap.mem_eqLocus, action_K_vac, one_zpow, Units.val_one, one_smul,
        Module.End.one_apply]
  let e := (Module.finBasis ℂ (HighestModule G.latticeDatum f ℂ 1)).equivFun
  refine ⟨_, (e.conjAlgEquiv ℂ).toAlgHom.comp τ, e (vac G.latticeDatum f ℂ 1), fun μ => ?_,
    fun h => vac_ne_zero G.latticeDatum f ℂ 1 hf (e.map_eq_zero_iff.1 h), fun i => ?_⟩
  · rw [AlgHom.comp_apply, hK, map_one]
  · have h : τ (kBinomial G.latticeDatum ℂ 1 i 0 1) (vac G.latticeDatum f ℂ 1) =
        (2 : ℂ) • vac G.latticeDatum f ℂ 1 := by
      rw [action_kBinomial_vac G.latticeDatum f ℂ 1 i (hf i), one_pow, qBinomialInt_one_unit_one]
      norm_num
    simp [h]

/-- At `q = 1` there is a homomorphism of Hopf algebras from the divided power quantum group to
the enveloping algebra that sends the divided powers of the `E_i`, `F_i` to those of the Chevalley
generators. -/
theorem exists_isQuantumFrobenius_one (G : ReductiveDatum I Λ) :
    ∃ Fr : G.HopfHom 1, G.IsQuantumFrobenius 1 Fr := by
  classical
  obtain ⟨m, φ, w, hK, hw0, hw⟩ := exists_map_K_eq_one G
  obtain ⟨ψ, hH, hE, hF⟩ :=
    CartanDatum.Enveloping.exists_lift_of_isChevalleyFamily (isChevalleyFamily_one hK)
  let σ : G.cartan.SerreLie →ₗ⁅ℂ⁆ Module.End ℂ (Fin m → ℂ) :=
    (AlgHom.toLieHom ψ).comp (UniversalEnvelopingAlgebra.ι ℂ : G.cartan.SerreLie →ₗ⁅ℂ⁆ _)
  have hσE : ∀ i, σ (serreE G.cartan.cartan i) = φ (E G.latticeDatum ℂ 1 i 1) := hE
  have hσF : ∀ i, σ (serreF G.cartan.cartan i) = φ (F G.latticeDatum ℂ 1 i 1) := hF
  have hσH : ∀ i, σ (serreH G.cartan.cartan i) = φ (kBinomial G.latticeDatum ℂ 1 i 0 1) := hH
  have hh : ∀ i, σ (serreH G.cartan.cartan i) ≠ 0 := fun i h0 => by
    have h := hw i
    rw [← hσH i, h0, LinearMap.zero_apply] at h
    exact hw0 ((smul_eq_zero.1 h.symm).resolve_left (by norm_num))
  obtain ⟨π, hπ1, hπ⟩ := CartanDatum.exists_leftInverse_apply_one_eq_zero σ
    (CartanDatum.injective_of_serreE_ne_zero G.isFiniteType σ fun i h0 => hh i (by
      have := congrArg σ (serre_lie_E_F G.cartan.cartan i i)
      rwa [if_pos rfl, LieHom.map_lie, h0, zero_lie, eq_comm] at this))
    fun h0 => hw0 (by subst h0; exact Subsingleton.elim _ _)
  have hσ : ∀ z ∈ G.cartan.frobeniusPairs 1 1 G.latticeDatum,
      UniversalEnvelopingAlgebra.lift ℂ σ z.2 = φ z.1 := by
    have hv : ∀ (x : G.cartan.SerreLie) (n : ℕ), UniversalEnvelopingAlgebra.lift ℂ σ
        (G.cartan.frobeniusValue 1 (UniversalEnvelopingAlgebra.ι ℂ x) n) =
          (n.factorial : ℂ)⁻¹ • σ x ^ n := fun x n => by
      rw [CartanDatum.frobeniusValue_one, map_smul, map_pow,
        UniversalEnvelopingAlgebra.lift_ι_apply]
    refine fun z hz => (Algebra.adjoin_le (S := AlgHom.equalizer
      ((UniversalEnvelopingAlgebra.lift ℂ σ).comp (AlgHom.snd ℂ _ _))
      (φ.comp (AlgHom.fst ℂ _ _))) ?_ : G.cartan.frobeniusPairs 1 1 G.latticeDatum ≤ _) hz
    rintro z ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
    · exact (hv _ n).trans (by rw [hσE, ← map_pow, ← map_smul, ← E_one_eq]; rfl)
    · exact (hv _ n).trans (by rw [hσF, ← map_pow, ← map_smul, ← F_one_eq]; rfl)
    · exact (map_one (UniversalEnvelopingAlgebra.lift ℂ σ)).trans (hK μ).symm
  obtain ⟨Fr, hFr, hε, hΔ⟩ := CartanDatum.exists_algHom_of_lift_eq hσ π hπ1 hπ one_pos (one_pow 1)
  obtain ⟨η, hηE, hηF, hηε, hηΔ⟩ := exists_serreEnveloping_hom (G := G)
  refine ⟨BialgHom.ofAlgHom (η.comp Fr) (AlgHom.ext fun u => (hηε (Fr u)).trans (hε u))
    (AlgHom.ext fun u => ?_), fun i n => ?_, fun i n => ?_⟩
  · change Algebra.TensorProduct.map (η.comp Fr) (η.comp Fr) (Coalgebra.comul (R := ℂ) u) = _
    rw [Algebra.TensorProduct.map_comp, AlgHom.comp_apply, ← hΔ u]
    exact (hηΔ (Fr u)).symm
  · rw [orderOf_one, if_pos (one_dvd n), Nat.div_one]
    refine (congrArg η (hFr _ (CartanDatum.frobeniusPairE_mem i n))).trans ?_
    rw [CartanDatum.frobeniusPairE, CartanDatum.frobeniusValue_one, map_smul, map_pow, hηE]
    rfl
  · rw [orderOf_one, if_pos (one_dvd n), Nat.div_one]
    refine (congrArg η (hFr _ (CartanDatum.frobeniusPairF_mem i n))).trans ?_
    rw [CartanDatum.frobeniusPairF, CartanDatum.frobeniusValue_one, map_smul, map_pow, hηF]
    rfl

/-- At `q = 1` the quantum Frobenius homomorphism has its laws. -/
theorem isLusztigFrobenius_one (G : ReductiveDatum I Λ) :
    G.IsLusztigFrobenius 1 (G.lusztigFrobenius 1) :=
  (exists_isQuantumFrobenius_one G).elim fun _ h =>
    h.isLusztigFrobenius (by rw [orderOf_one]; exact odd_one) fun i => by
      rw [orderOf_one]
      exact Nat.coprime_one_left _

/-- At `q = 1` the restriction of the quantum Frobenius homomorphism has its two laws. -/
theorem isQuantumFrobenius_one (G : ReductiveDatum I Λ) :
    G.IsQuantumFrobenius 1 (G.quantumFrobenius 1) :=
  (isLusztigFrobenius_one G).isQuantumFrobenius

/-- At `q = 1` the quantum Frobenius homomorphism sends `E_i^(n)` to `e_i ^ n / n!`. -/
theorem quantumFrobenius_one_E (i : I) (n : ℕ) :
    G.quantumFrobenius 1 (E G.latticeDatum ℂ 1 i n) = envelopingAlgebra.E G ℂ i n := by
  rw [(isQuantumFrobenius_one G).1, orderOf_one, if_pos (one_dvd n), Nat.div_one]

/-- At `q = 1` the quantum Frobenius homomorphism sends `F_i^(n)` to `f_i ^ n / n!`. -/
theorem quantumFrobenius_one_F (i : I) (n : ℕ) :
    G.quantumFrobenius 1 (F G.latticeDatum ℂ 1 i n) = envelopingAlgebra.F G ℂ i n := by
  rw [(isQuantumFrobenius_one G).2, orderOf_one, if_pos (one_dvd n), Nat.div_one]

/-- At `q = 1` the quantum Frobenius homomorphism sends `[K_i; 0 choose 1]` to the coroot. -/
theorem quantumFrobenius_one_kBinomial (i : I) :
    G.quantumFrobenius 1 (kBinomial G.latticeDatum ℂ 1 i 0 1) =
      envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (G.coroot i)) := by
  rw [← E_mul_F_sub_one, map_sub, map_mul, map_mul, quantumFrobenius_one_E,
    quantumFrobenius_one_F, envelopingAlgebra.E_one, envelopingAlgebra.F_one,
    ← lieAlgebra.lie_e_f G ℂ i, envelopingAlgebra.ι_lie]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V)

/-- On a vector of weight `y` the binomial element `[K_i; c choose t]` at `q = 1` acts by the
binomial coefficient `[⟨y, α_i^∨⟩ + c choose t]`. -/
theorem kBinomial_apply_of_mem_weightSpace_one {y : Λ} {v : V}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y) (i : I) (c : ℤ) (t : ℕ) :
    ρ (G.quantumFrobenius 1 (kBinomial G.latticeDatum ℂ 1 i c t)) v =
      qBinomialInt ((1 : ℂˣ) ^ G.cartan.d i) (G.coroot i y + c) t • v := by
  let τ : RestrictedUq G.latticeDatum ℂ 1 →ₐ[ℂ] Module.End ℂ V :=
    ρ.comp (G.quantumFrobenius 1 : RestrictedUq G.latticeDatum ℂ 1 →ₐ[ℂ] G.envelopingAlgebra ℂ)
  have hK : ∀ μ, τ (K G.latticeDatum ℂ 1 μ) = 1 := fun μ =>
    (congrArg ρ (map_K_eq_one (G.quantumFrobenius 1) μ)).trans (map_one ρ)
  have h1 : τ (kBinomial G.latticeDatum ℂ 1 i 0 1) v = (G.coroot i y : ℂ) • v :=
    (congrArg (fun a => ρ a v) (quantumFrobenius_one_kBinomial i)).trans
      (envelopingAlgebra.mem_weightSpace.1 hv _)
  refine kBinomial_apply_of_zero τ i (G.coroot i y) (by rw [hK, one_pow, one_zpow]; simp)
    (fun t => ?_) c t
  induction t with
  | zero => rw [kBinomial_zero, map_one, Module.End.one_apply, qBinomialInt_zero_right, one_smul]
  | succ t ih =>
    have h := congrArg (fun a => τ a v) (kBinomial_mul_kBinomial G.latticeDatum ℂ 1 i 0 t 1)
    have hne : qBinomial ((1 : ℂˣ) ^ G.cartan.d i) (t + 1) t ≠ 0 := by
      rw [one_pow, qBinomial_one_unit, Nat.choose_succ_self_right]
      exact Nat.cast_ne_zero.2 t.succ_ne_zero
    have h2 : τ (kBinomial G.latticeDatum ℂ 1 i (0 - t) 1) v =
        ((G.coroot i y - t : ℤ) : ℂ) • v := by
      rw [map_kBinomial_one hK i (0 - t), LinearMap.add_apply, h1, Module.algebraMap_end_apply,
        ← add_smul]
      push_cast
      ring_nf
    simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, h2, ih, smul_smul]
      at h
    refine smul_right_injective V hne (h.symm.trans ?_)
    change _ = qBinomial ((1 : ℂˣ) ^ G.cartan.d i) (t + 1) t • _ • v
    rw [smul_smul, qBinomial_mul_qBinomialInt, one_pow, qBinomialInt_one_unit_one, mul_comm]

/-- `E_i^(r)` raises the weight by `r α_i`. -/
theorem E_mem_weightSpace_one (i : I) (r : ℕ) {y : Λ} {v : V}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y) :
    ρ (G.quantumFrobenius 1 (E G.latticeDatum ℂ 1 i r)) v ∈
      envelopingAlgebra.weightSpace G ℂ ρ (y + r • G.root i) := by
  rw [quantumFrobenius_one_E]
  exact IsQuantumFrobenius.ι_e_pow_mem_weightSpace ρ i r hv

/-- `F_i^(r)` lowers the weight by `r α_i`. -/
theorem F_mem_weightSpace_one (i : I) (r : ℕ) {y : Λ} {v : V}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y) :
    ρ (G.quantumFrobenius 1 (F G.latticeDatum ℂ 1 i r)) v ∈
      envelopingAlgebra.weightSpace G ℂ ρ (y - r • G.root i) := by
  rw [quantumFrobenius_one_F]
  exact IsQuantumFrobenius.ι_f_pow_mem_weightSpace ρ i r hv

section LocallyFinite

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V)
  (hfin : ∀ v : V, ∃ N : Submodule ℂ V, v ∈ N ∧ Module.Finite ℂ N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N)
  (htop : ⨆ y, envelopingAlgebra.weightSpace G ℂ ρ y = ⊤)
include hfin htop

/-- In a locally finite-dimensional module spanned by weight vectors only finitely many `E_i^(r)` do
not kill a given vector. -/
theorem finite_E_one (i : I) (v : V) :
    {r : ℕ | ρ (G.quantumFrobenius 1 (E G.latticeDatum ℂ 1 i r)) v ≠ 0}.Finite :=
  finite_setOf_apply_ne_zero (ρ := ρ.comp (G.quantumFrobenius 1 :
      RestrictedUq G.latticeDatum ℂ 1 →ₐ[ℂ] G.envelopingAlgebra ℂ))
    (envelopingAlgebra.iSupIndep_weightSpace ρ) htop
    (fun v => (hfin v).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩) (injective_nsmul_root i)
    (fun r _ _ hv => E_mem_weightSpace_one ρ i r hv) v

/-- In a locally finite-dimensional module spanned by weight vectors only finitely many `F_i^(r)` do
not kill a given vector. -/
theorem finite_F_one (i : I) (v : V) :
    {r : ℕ | ρ (G.quantumFrobenius 1 (F G.latticeDatum ℂ 1 i r)) v ≠ 0}.Finite :=
  finite_setOf_apply_ne_zero (ρ := ρ.comp (G.quantumFrobenius 1 :
      RestrictedUq G.latticeDatum ℂ 1 →ₐ[ℂ] G.envelopingAlgebra ℂ))
    (envelopingAlgebra.iSupIndep_weightSpace ρ) htop
    (fun v => (hfin v).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩)
    (neg_injective.comp (injective_nsmul_root i))
    (fun r _ _ hv => (sub_eq_add_neg (G := Λ) _ _) ▸ F_mem_weightSpace_one ρ i r hv) v

end LocallyFinite

/-- Submodules of the weight spaces that span the module are the weight spaces. -/
theorem eq_weightSpace_of_le {W : Λ → Submodule ℂ V}
    (hW : ∀ x, W x ≤ envelopingAlgebra.weightSpace G ℂ ρ x) (htop : ⨆ x, W x = ⊤) (x : Λ) :
    W x = envelopingAlgebra.weightSpace G ℂ ρ x := by
  refine le_antisymm (hW x) ?_
  have hd : envelopingAlgebra.weightSpace G ℂ ρ x ⊓ ⨆ (y) (_ : y ≠ x), W y = ⊥ :=
    ((envelopingAlgebra.iSupIndep_weightSpace ρ x).mono_right
      (iSup₂_mono fun y _ => hW y)).eq_bot
  have hs : W x ⊔ ⨆ (y) (_ : y ≠ x), W y = ⊤ := by
    rw [← htop]
    exact le_antisymm (sup_le (le_iSup W x) (iSup₂_le fun y _ => le_iSup W y))
      (iSup_le fun y => by
        by_cases h : y = x
        · exact h ▸ le_sup_left
        · exact le_sup_of_le_right (le_iSup₂ (f := fun y (_ : y ≠ x) => W y) y h))
  calc envelopingAlgebra.weightSpace G ℂ ρ x
      = (W x ⊔ ⨆ (y) (_ : y ≠ x), W y) ⊓ envelopingAlgebra.weightSpace G ℂ ρ x := by
        rw [hs, top_inf_eq]
    _ = W x ⊔ (⨆ (y) (_ : y ≠ x), W y) ⊓ envelopingAlgebra.weightSpace G ℂ ρ x :=
        (sup_inf_assoc_of_le _ (hW x))
    _ ≤ W x := by rw [inf_comm, hd, sup_bot_eq]

end ReductiveDatum

end QuantumGroup

end
