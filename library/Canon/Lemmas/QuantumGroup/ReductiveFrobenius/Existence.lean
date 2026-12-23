/-
Lusztig's quantum Frobenius homomorphism of a connected reductive group exists.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.KillsSmall
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.QuantumGroup.LusztigFrobenius
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.SerreFaithful
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho

/-!
# The quantum Frobenius homomorphism of a connected reductive group exists

For a root of unity of odd order `ℓ > 1` prime to the symmetrizers, the representation of
highest weight `2 ρ ℓ` kills the small quantum group and is faithful on Serre's Lie algebra, so
the prescribed values on the `E_i^(n)`, `F_i^(n)` and `K_μ` define a homomorphism of Hopf
algebras to the enveloping algebra of `G`.

* `QuantumGroup.ReductiveDatum.exists_isQuantumFrobenius`: the homomorphism exists.
* `QuantumGroup.ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder`: hence
  the chosen one has the two laws.
-/

noncomputable section

namespace QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open CartanMatrix

namespace RestrictedUq.KillsSmall

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {ζ : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  {φ : RestrictedUq R ℂ ζ →ₐ[ℂ] A} {ℓ : ℕ}

omit [DecidableEq I] in
/-- The images of `E_i^(ℓ)`, `F_i^(ℓ)` and `[K_i; 0 choose ℓ]` under a map killing the small
quantum group are a Chevalley family. -/
theorem isChevalleyFamily (hφ : KillsSmall φ ℓ) :
    Classical.IsChevalleyFamily ℂ C (fun i => φ (E R ℂ ζ i ℓ)) (fun i => φ (F R ℂ ζ i ℓ))
      (fun i => φ (kBinomial R ℂ ζ i 0 ℓ)) where
  h_mul_h i j := (hφ.commute_h i j).eq
  h_mul_e i j := by
    rw [hφ.h_mul_e, mul_add, add_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def,
      Int.cast_smul_eq_zsmul]
  h_mul_f i j := by
    rw [hφ.h_mul_f, mul_sub, sub_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def,
      Int.cast_smul_eq_zsmul]
  e_mul_f i := by rw [hφ.e_mul_f, add_sub_cancel_left]
  e_mul_f_of_ne i j hij := e_mul_f_of_ne hij
  serre_e i j hij := by rw [Classical.qSerre_one_eq_ad_pow]; exact hφ.serre_e hij
  serre_f i j hij := by rw [Classical.qSerre_one_eq_ad_pow]; exact hφ.serre_f hij

/-- A map killing the small quantum group gives an action of Serre's Lie algebra, with the
values of the map at `E_i^(ℓ)`, `F_i^(ℓ)` and `[K_i; 0 choose ℓ]` on the generators. -/
theorem exists_serreLie_hom (hφ : KillsSmall φ ℓ) :
    ∃ σ : C.SerreLie →ₗ⁅ℂ⁆ A, (∀ i, σ (serreE C.cartan i) = φ (E R ℂ ζ i ℓ)) ∧
      (∀ i, σ (serreF C.cartan i) = φ (F R ℂ ζ i ℓ)) ∧
      ∀ i, σ (serreH C.cartan i) = φ (kBinomial R ℂ ζ i 0 ℓ) := by
  obtain ⟨π, hH, hE, hF⟩ :=
    CartanDatum.Enveloping.exists_lift_of_isChevalleyFamily hφ.isChevalleyFamily
  exact ⟨(AlgHom.toLieHom π).comp (UniversalEnvelopingAlgebra.ι ℂ : C.SerreLie →ₗ⁅ℂ⁆ _),
    hE, hF, hH⟩

end RestrictedUq.KillsSmall

namespace ReductiveDatum

open RestrictedUq CartanDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The Chevalley generators of `G` are a Chevalley family in `U(𝔤)`. -/
theorem envelopingAlgebra.isChevalleyFamily [DecidableEq I] :
    Classical.IsChevalleyFamily ℂ G.cartan
      (fun i => envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i))
      (fun i => envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i))
      (fun i => envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (G.coroot i))) := by
  let j : G.lieAlgebra ℂ →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ (G.lieAlgebra ℂ) :=
    UniversalEnvelopingAlgebra.ι ℂ
  have hj : ∀ a b, j ⁅a, b⁆ = j a * j b - j b * j a := fun a b => j.map_lie a b
  constructor
  · intro i k
    change j _ * j _ = j _ * j _
    rw [← sub_eq_zero, ← hj, lieAlgebra.lie_h_h, map_zero]
  · intro i k
    change j _ * j _ - j _ * j _ = G.cartan.cartan i k • j _
    rw [← hj, lieAlgebra.lie_h_e, G.coroot_root, Int.cast_smul_eq_zsmul, map_zsmul]
  · intro i k
    change j _ * j _ - j _ * j _ = -(G.cartan.cartan i k • j _)
    rw [← hj, lieAlgebra.lie_h_f, G.coroot_root, Int.cast_smul_eq_zsmul, map_neg, map_zsmul]
  · intro i
    change j _ * j _ - j _ * j _ = j _
    rw [← hj, lieAlgebra.lie_e_f]
  · intro i k hik
    change j _ * j _ = j _ * j _
    rw [← sub_eq_zero, ← hj, lieAlgebra.lie_e_f_of_ne G ℂ hik, map_zero]
  · intro i k hik
    rw [Classical.qSerre_one_eq_ad_pow]
    have h := congrArg j (lieAlgebra.serre_e G ℂ hik)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h
    exact h
  · intro i k hik
    rw [Classical.qSerre_one_eq_ad_pow]
    have h := congrArg j (lieAlgebra.serre_f G ℂ hik)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h
    exact h

/-- The canonical homomorphism of Hopf algebras from the enveloping algebra of Serre's Lie
algebra to that of `G`, on the generators. -/
theorem exists_serreEnveloping_hom [DecidableEq I] :
    ∃ η : G.cartan.SerreEnveloping →ₐ[ℂ] G.envelopingAlgebra ℂ,
      (∀ i, η (UniversalEnvelopingAlgebra.ι ℂ (serreE G.cartan.cartan i)) =
        envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i)) ∧
      (∀ i, η (UniversalEnvelopingAlgebra.ι ℂ (serreF G.cartan.cartan i)) =
        envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i)) ∧
      (∀ u, Coalgebra.counit (R := ℂ) (η u) =
        UniversalEnvelopingAlgebra.hopfAlgebra.counit ℂ G.cartan.SerreLie u) ∧
      ∀ u, Coalgebra.comul (R := ℂ) (η u) = Algebra.TensorProduct.map η η
        (UniversalEnvelopingAlgebra.hopfAlgebra.comul ℂ G.cartan.SerreLie u) := by
  obtain ⟨η, hH, hE, hF⟩ := CartanDatum.Enveloping.exists_lift_of_isChevalleyFamily
    (envelopingAlgebra.isChevalleyFamily (G := G))
  let θ : G.cartan.SerreEnveloping →ₐ[ℂ] G.envelopingAlgebra ℂ := η
  have hgen : ∀ (x : G.cartan.SerreLie) (y : G.lieAlgebra ℂ),
      θ (UniversalEnvelopingAlgebra.ι ℂ x) = envelopingAlgebra.ι G ℂ y →
      Coalgebra.counit (R := ℂ) (θ (UniversalEnvelopingAlgebra.ι ℂ x)) =
        UniversalEnvelopingAlgebra.hopfAlgebra.counit ℂ G.cartan.SerreLie
          (UniversalEnvelopingAlgebra.ι ℂ x) ∧
      Coalgebra.comul (R := ℂ) (θ (UniversalEnvelopingAlgebra.ι ℂ x)) =
        Algebra.TensorProduct.map θ θ (UniversalEnvelopingAlgebra.hopfAlgebra.comul ℂ
          G.cartan.SerreLie (UniversalEnvelopingAlgebra.ι ℂ x)) := by
    intro x y hxy
    rw [UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι,
      UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, hxy]
    exact ⟨envelopingAlgebra.counit_ι G ℂ y, envelopingAlgebra.comul_ι G ℂ y⟩
  have hset : ∀ x ∈ Set.range (CartanDatum.Enveloping.e G.cartan) ∪
        Set.range (CartanDatum.Enveloping.f G.cartan) ∪
        Set.range (CartanDatum.Enveloping.h G.cartan),
      Coalgebra.counit (R := ℂ) (θ x) =
        UniversalEnvelopingAlgebra.hopfAlgebra.counit ℂ G.cartan.SerreLie x ∧
      Coalgebra.comul (R := ℂ) (θ x) = Algebra.TensorProduct.map θ θ
        (UniversalEnvelopingAlgebra.hopfAlgebra.comul ℂ G.cartan.SerreLie x) := by
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hgen _ _ (hE i)
    · exact hgen _ _ (hF i)
    · exact hgen _ _ (hH i)
  refine ⟨θ, hE, hF, fun u => ?_, fun u => ?_⟩
  · exact AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top
      (CartanDatum.Enveloping.adjoin_generators G.cartan)
      (φ₁ := (Bialgebra.counitAlgHom ℂ (G.envelopingAlgebra ℂ)).comp θ)
      (φ₂ := UniversalEnvelopingAlgebra.hopfAlgebra.counit ℂ G.cartan.SerreLie)
      fun x hx => (hset x hx).1) u
  · exact AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top
      (CartanDatum.Enveloping.adjoin_generators G.cartan)
      (φ₁ := (Bialgebra.comulAlgHom ℂ (G.envelopingAlgebra ℂ)).comp θ)
      (φ₂ := (Algebra.TensorProduct.map θ θ).comp
        (UniversalEnvelopingAlgebra.hopfAlgebra.comul ℂ G.cartan.SerreLie))
      fun x hx => (hset x hx).2) u

/-- A map that kills the small quantum group and is faithful and traceless on Serre's Lie
algebra. -/
theorem exists_killsSmall_leftInverse [DecidableEq I] (hq : G.IsFrobeniusOrder q) :
    ∃ (m : ℕ) (φ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ (Fin m → ℂ))
      (σ : G.cartan.SerreLie →ₗ⁅ℂ⁆ Module.End ℂ (Fin m → ℂ))
      (π : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] G.cartan.SerreLie),
        KillsSmall φ (orderOf q) ∧
        (∀ i, σ (serreE G.cartan.cartan i) = φ (E G.latticeDatum ℂ q i (orderOf q))) ∧
        (∀ i, σ (serreF G.cartan.cartan i) = φ (F G.latticeDatum ℂ q i (orderOf q))) ∧
        π 1 = 0 ∧ ∀ y, π (σ y) = y := by
  obtain ⟨m, φ, w, hφ, hw0, hw⟩ := ChainFactorization.exists_killsSmall_lattice (k := ℂ) (ζ := q)
    (R := G.latticeDatum) (x := fun _ => 2) (ℓ := orderOf q)
    (f := (orderOf q : ℤ) • AddMonoidHom.eval (∑ i, G.cartan.twoRho i • G.root i))
    G.isFiniteType hq.one_lt hq.odd hq.isPrimitiveRoot_pow_d (pow_orderOf_eq_one q)
    (fun i j hij => hq.serreExp_le hij) (fun _ => by norm_num)
    (fun i => by
      rw [AddMonoidHom.smul_apply, AddMonoidHom.eval_apply_apply, ReductiveDatum.latticeDatum_root,
        AddMonoidHom.smul_apply,
        G.coroot_sum_twoRho_smul_root i, smul_eq_mul, smul_eq_mul]
      ring)
    (fun μ => ⟨μ (∑ i, G.cartan.twoRho i • G.root i), by simp⟩)
  obtain ⟨σ, hσE, hσF, hσH⟩ := hφ.exists_serreLie_hom
  have hh : ∀ i, σ (serreH G.cartan.cartan i) ≠ 0 := fun i h0 => by
    have h := hw i
    rw [← hσH i, h0, LinearMap.zero_apply] at h
    exact hw0 ((smul_eq_zero.1 h.symm).resolve_left (by norm_num))
  obtain ⟨π, hπ1, hπ⟩ := exists_leftInverse_apply_one_eq_zero σ
    (injective_of_serreE_ne_zero G.isFiniteType σ fun i h0 => hh i (by
      have := congrArg σ (serre_lie_E_F G.cartan.cartan i i)
      rwa [if_pos rfl, LieHom.map_lie, h0, zero_lie, eq_comm] at this))
    fun h0 => hw0 (by subst h0; exact Subsingleton.elim _ _)
  exact ⟨m, φ, σ, π, hφ, hσE, hσF, hπ1, hπ⟩

/-- The quantum Frobenius homomorphism of a connected reductive group exists. -/
theorem exists_isQuantumFrobenius (hq : G.IsFrobeniusOrder q) :
    ∃ Fr : G.HopfHom q, G.IsQuantumFrobenius q Fr := by
  classical
  obtain ⟨m, φ, σ, π, hφ, hσE, hσF, hπ1, hπ⟩ := exists_killsSmall_leftInverse hq
  obtain ⟨F, hF, hε, hΔ⟩ := exists_algHom_of_mem_frobeniusPairs hφ σ hσE hσF π hπ1 hπ
    (pow_orderOf_eq_one q)
  obtain ⟨η, hηE, hηF, hηε, hηΔ⟩ := exists_serreEnveloping_hom (G := G)
  refine ⟨BialgHom.ofAlgHom (η.comp F) (AlgHom.ext fun u => (hηε (F u)).trans (hε u))
    (AlgHom.ext fun u => ?_), fun i n => ?_, fun i n => ?_⟩
  · change Algebra.TensorProduct.map (η.comp F) (η.comp F) (Coalgebra.comul (R := ℂ) u) = _
    rw [Algebra.TensorProduct.map_comp, AlgHom.comp_apply, ← hΔ u]
    exact (hηΔ (F u)).symm
  · change η (F _) = _
    rw [show F (E G.latticeDatum ℂ q i n) = _ from hF _ (frobeniusPairE_mem i n),
      CartanDatum.frobeniusPairE]
    unfold CartanDatum.frobeniusValue
    split_ifs
    · rw [map_smul, map_pow, hηE]
      rfl
    · exact map_zero η
  · change η (F _) = _
    rw [show F (RestrictedUq.F G.latticeDatum ℂ q i n) = _ from hF _ (frobeniusPairF_mem i n),
      CartanDatum.frobeniusPairF]
    unfold CartanDatum.frobeniusValue
    split_ifs
    · rw [map_smul, map_pow, hηF]
      rfl
    · exact map_zero η

/-- At a root of unity of allowed order the quantum Frobenius homomorphism of a connected
reductive group has its laws. -/
theorem isLusztigFrobenius_of_isFrobeniusOrder (hq : G.IsFrobeniusOrder q) :
    G.IsLusztigFrobenius q (G.lusztigFrobenius q) :=
  (exists_isQuantumFrobenius hq).elim fun _ h => h.isLusztigFrobenius hq.odd hq.coprime

/-- At a root of unity of allowed order the restriction of the quantum Frobenius homomorphism of a
connected reductive group to the restricted quantum group has its two laws. -/
theorem isQuantumFrobenius_restrictedFrobenius (hq : G.IsFrobeniusOrder q) :
    G.IsQuantumFrobenius q (G.restrictedFrobenius q) :=
  (isLusztigFrobenius_of_isFrobeniusOrder hq).isQuantumFrobenius

/-- `isQuantumFrobenius_restrictedFrobenius` under the other name of the restriction. -/
theorem isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder (hq : G.IsFrobeniusOrder q) :
    G.IsQuantumFrobenius q (G.quantumFrobenius q) :=
  isQuantumFrobenius_restrictedFrobenius hq

end ReductiveDatum

end QuantumGroup

end
