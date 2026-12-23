/-
The bracket of the specialised form on the negative part, by the Chevalley involution.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketPos

/-!
# The bracket on the negative part

## Main results

* `Uq.dckAd_mem_specNeg`: the derivation of an element of `U⁻` preserves the negative part.
* `Uq.dckAd_K_mem`: the derivation of `K_ν` maps the negative part into its multiples of `K_ν`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- The Chevalley involution maps `U⁻` into `U⁺`. -/
theorem chevalleyHom_mem_posPart {q : kˣ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ negPart k q (RootDatum.rootLattice C)) :
    chevalleyHom k q (RootDatum.rootLattice C) x ∈ posPart k q (RootDatum.rootLattice C) := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [chevalleyHom_F]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

/-- The Chevalley involution exchanges the two halves of `U_ζ`. -/
theorem map_specPos_chevalleySpec :
    (specPos k C ζ).map (chevalleySpec k C ζ) = specNeg k C ζ ∧
      (specNeg k C ζ).map (chevalleySpec k C ζ) = specPos k C ζ := by
  rw [specPos, specNeg, AlgHom.map_adjoin, AlgHom.map_adjoin, ← Set.range_comp, ← Set.range_comp]
  exact ⟨congrArg (fun f => Algebra.adjoin k (Set.range f)) (funext chevalleySpec_E),
    congrArg (fun f => Algebra.adjoin k (Set.range f)) (funext chevalleySpec_F)⟩

/-- The derivation of `K_ν` maps the negative part into `K_ν` times the negative part. -/
theorem dckAd_K_mem (ν : I →₀ ℤ)
    (hν : ∀ j, ζ ^ (RootDatum.rootLattice C).pairing j ν = 1)
    (hν' : dckLocalMk k C ζ (localK C ζ ν) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    {b : deConciniKacSpecialization k C ζ} (hb : b ∈ specNeg k C ζ) :
    ∃ c ∈ specNeg k C ζ, dckAd (localK C ζ ν) hν' b =
      deConciniKacSpecialization.K k C ζ ν * c := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨s, hs, -⟩ := exists_regularAt_one_sub_zpow (n := -(RootDatum.rootLattice C).pairing j ν)
      (ζ := ζ) (by rw [zpow_neg, hν j, inv_one])
    obtain ⟨t, ht, -⟩ := exists_regularAt_zpow ζ ((RootDatum.rootLattice C).pairing j ν)
    refine ⟨(-(evalAt k (ζ : k) (s * t))) • deConciniKacSpecialization.F k
      C ζ j, Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _, ?_⟩
    rw [← dckLocalMk_localF, dckAd_mk, mul_smul_comm, ← dckLocalMk_localK, ← map_mul, neg_smul,
      ← dckLocalMk_localSMul, ← map_neg]
    refine dckPoisson_eq ?_
    rw [NegMemClass.coe_neg, coe_localSMul, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_localK,
      coe_localF, smul_neg, smul_smul, ← mul_assoc, ← hs, sub_mul, one_mul, ht, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, sub_smul, one_smul, neg_sub,
      K_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul]
  | algebraMap c =>
    exact ⟨0, zero_mem _, by rw [dckAd_algebraMap, mul_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc, e⟩ := hy
    obtain ⟨c', hc', e'⟩ := hz
    exact ⟨c + c', add_mem hc hc', by rw [map_add, e, e', mul_add]⟩
  | mul y z hy' hz' hy hz =>
    obtain ⟨c, hc, e⟩ := hy
    obtain ⟨c', hc', e'⟩ := hz
    refine ⟨c * z + y * c', add_mem (mul_mem hc hz') (mul_mem hy' hc'), ?_⟩
    rw [dckAd_mul, e, e', mul_add, mul_assoc, ← mul_assoc y, ← mul_assoc _ y c', ←
      dckLocalMk_localK, Subalgebra.mem_center_iff.1 hν' y]

/-- The Chevalley involution carries the derivations to one another. -/
theorem chevalleySpec_dckAd {x : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ)) {y : dckLocalForm k C ζ}
    (hxy : (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      chevalleyHom (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x)
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (b : deConciniKacSpecialization k C ζ) :
    chevalleySpec k C ζ (dckAd x hx b) = dckAd y hy (chevalleySpec k C ζ b) := by
  obtain ⟨z, rfl⟩ := dckLocalMk_surjective b
  obtain ⟨w, hw, e⟩ := exists_dckPoisson (x := x) (y := z) (Subalgebra.mem_center_iff.1 hx _).symm
  rw [dckAd_mk, e, chevalleySpec_mk, chevalleySpec_mk, dckAd_mk]
  exact (dckPoisson_eq (by rw [hxy, ← map_mul, ← map_mul, ← map_sub, hw, map_smul])).symm

variable [Fintype I] (hζ : IsGoodValue C ζ)
include hζ

/-- **The derivation of an element of `U⁻` preserves the negative part.** -/
theorem dckAd_mem_specNeg {x : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hx' : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      negPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
    {b : deConciniKacSpecialization k C ζ} (hb : b ∈ specNeg k C ζ) :
    dckAd x hx b ∈ specNeg k C ζ := by
  have hinv := fun z => DFunLike.congr_fun (chevalleySpec_comp_self (k := k) (C := C) (ζ := ζ)) z
  have hω : dckLocalMk k C ζ ⟨_, chevalleyHom_mem_dckLocalForm x x.2⟩ ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
    rw [← chevalleySpec_mk]
    exact chevalleySpec_mem_center hx
  have hb' : chevalleySpec k C ζ b ∈ specPos k C ζ := by
    rw [← map_specPos_chevalleySpec.2]
    exact Subalgebra.mem_map.2 ⟨b, hb, rfl⟩
  have h := dckAd_mem_specPos hζ hω (chevalleyHom_mem_posPart hx') hb'
  rw [← show chevalleySpec k C ζ (chevalleySpec k C ζ (dckAd x hx b)) = dckAd x hx b from hinv _,
    ← map_specPos_chevalleySpec.1]
  refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
  have hy : ((⟨_, chevalleyHom_mem_dckLocalForm _ x.2⟩ : dckLocalForm k C ζ) :
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      chevalleyHom (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x := rfl
  exact (congrArg (· ∈ specPos k C ζ) (chevalleySpec_dckAd hx hy hω b)).mpr h

end Uq

end QuantumGroup
