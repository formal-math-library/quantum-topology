/-
The finite-dimensional small quantum group is unimodular.
-/
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.StatementNotions.SmallHopf.Basic
import Canon.Lemmas.StatementNotions.SmallHopf.Generators

/-!
# Integrals on the small quantum group

The Chevalley involution acts on the finite-dimensional small quantum group.  So its distinguished
character is invariant under the involution, hence it is the counit, and the small quantum group is
unimodular.

## Main definitions and results

* `StatementNotions.SmallHopf.chevalleyTwist`: the twist of an object by the Chevalley involution.
* `StatementNotions.SmallHopf.exists_chevalley`: the Chevalley involution.
* `StatementNotions.SmallHopf.isUnimodular`: the small quantum group is unimodular.
* `StatementNotions.SmallHopf.exists_isRightIntegralOn`: a right integral on it.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The twist of an object by the Chevalley involution. -/
def chevalleyTwist (V : FreeLusztigRep G ℂ q) : FreeLusztigRep G ℂ q where
  obj := {
    V := V.obj.V
    ρ := V.obj.ρ.comp (RestrictedUq.chevalley G.latticeDatum ℂ q)
    weight := fun x ↦ V.obj.weight (-x)
    iSupIndep_weight := V.obj.iSupIndep_weight.comp neg_injective
    iSup_weight := ((Equiv.neg Λ).iSup_comp (g := V.obj.weight)).trans V.obj.iSup_weight
    K_apply := fun μ x v hv ↦ by
      rw [AlgHom.comp_apply, RestrictedUq.chevalley_K, V.obj.K_apply _ _ v hv]
      simp
    kBinomial_apply := fun i c t x v hv ↦ by
      rw [AlgHom.comp_apply, RestrictedUq.chevalley_kBinomial, map_zsmul, LinearMap.smul_apply,
        V.obj.kBinomial_apply _ _ _ _ v hv, map_neg]
      have h := qBinomialInt_sub_one_sub (q ^ G.cartan.d i) (G.coroot i x + c) t
      rw [show -(G.coroot i x) + ((t : ℤ) - 1 - c) = t - 1 - (G.coroot i x + c) by ring, h,
        ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← mul_assoc]
      simp [← mul_pow]
    E_mem := fun i r x v hv ↦ by
      rw [AlgHom.comp_apply, RestrictedUq.chevalley_E]
      have := V.obj.F_mem i r (-x) v hv
      rwa [← neg_add'] at this
    F_mem := fun i r x v hv ↦ by
      rw [AlgHom.comp_apply, RestrictedUq.chevalley_F]
      have := V.obj.E_mem i r (-x) v hv
      rwa [neg_sub, sub_eq_neg_add]
    finite_E := fun i v ↦ by
      simpa only [AlgHom.comp_apply, RestrictedUq.chevalley_E] using V.obj.finite_F i v
    finite_F := fun i v ↦ by
      simpa only [AlgHom.comp_apply, RestrictedUq.chevalley_F] using V.obj.finite_E i v }
  property := V.property

/-- The Chevalley involution preserves the small quantum group. -/
theorem chevalley_mem {x : RestrictedUq G.latticeDatum ℂ q} (hx : x ∈ G.smallSubalgebra q) :
    RestrictedUq.chevalley G.latticeDatum ℂ q x ∈ G.smallSubalgebra q := by
  suffices h : G.smallSubalgebra q ≤
      (G.smallSubalgebra q).comap (RestrictedUq.chevalley G.latticeDatum ℂ q) from h hx
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;> rw [SetLike.mem_coe, Subalgebra.mem_comap]
  · rw [RestrictedUq.chevalley_E]
    exact RestrictedUq.F_one_mem_firstPowers G.latticeDatum ℂ q i
  · rw [RestrictedUq.chevalley_F]
    exact RestrictedUq.E_one_mem_firstPowers G.latticeDatum ℂ q i
  · rw [RestrictedUq.chevalley_K]
    exact RestrictedUq.K_mem_firstPowers G.latticeDatum ℂ q (-μ)

/-- **The Chevalley involution.** -/
theorem exists_chevalley : ∃ ω : SmallHopf G q →ₐ[ℂ] SmallHopf G q, (∀ h, ω (ω h) = h) ∧
    (∀ h, Coalgebra.counit (R := ℂ) (ω h) = Coalgebra.counit (R := ℂ) h) ∧
    ∀ μ, ω (K G q μ) = K G q (-μ) := by
  let c : G.smallSubalgebra q →ₐ[ℂ] G.smallSubalgebra q :=
    ((RestrictedUq.chevalley G.latticeDatum ℂ q).comp (G.smallSubalgebra q).val).codRestrict _
      fun x ↦ chevalley_mem x.2
  let ω : SmallHopf G q →ₐ[ℂ] SmallHopf G q := Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ ℂ (kernel G q)).comp c) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.2 fun V ↦ ha (chevalleyTwist V)
  have hE (i) : ω (E G q i) = F G q i := congrArg _ (Subtype.ext (RestrictedUq.chevalley_E ..))
  have hF (i) : ω (F G q i) = E G q i := congrArg _ (Subtype.ext (RestrictedUq.chevalley_F ..))
  have hK (μ) : ω (K G q μ) = K G q (-μ) := congrArg _ (Subtype.ext (RestrictedUq.chevalley_K ..))
  have h1 : ω.comp ω = AlgHom.id ℂ _ := algHom_ext (fun i ↦ by
    rw [AlgHom.comp_apply, hE, hF, AlgHom.id_apply]) (fun i ↦ by
    rw [AlgHom.comp_apply, hF, hE, AlgHom.id_apply]) fun μ ↦ by
    rw [AlgHom.comp_apply, hK, hK, neg_neg, AlgHom.id_apply]
  have h2 : (Bialgebra.counitAlgHom ℂ (SmallHopf G q)).comp ω = Bialgebra.counitAlgHom ℂ _ :=
    algHom_ext (fun i ↦ by
      rw [AlgHom.comp_apply, hE, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
        counit_E, counit_F]) (fun i ↦ by
      rw [AlgHom.comp_apply, hF, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
        counit_E, counit_F]) fun μ ↦ by
      rw [AlgHom.comp_apply, hK, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
        counit_K, counit_K]
  exact ⟨ω, AlgHom.congr_fun h1, AlgHom.congr_fun h2, hK⟩

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- A character of the small quantum group that the Chevalley involution fixes is the counit. -/
theorem algHom_eq_counit {ω : SmallHopf G q →ₐ[ℂ] SmallHopf G q}
    (hω : ∀ μ, ω (K G q μ) = K G q (-μ)) {α : SmallHopf G q →ₐ[ℂ] ℂ} (hα : α.comp ω = α)
    (h : SmallHopf G q) : α h = Coalgebra.counit (R := ℂ) h := by
  have hK (μ) : α (K G q μ) = 1 := by
    have h1 : α (K G q μ) ^ 2 = 1 := by
      rw [pow_two]
      nth_rw 2 [← hα]
      rw [AlgHom.comp_apply, hω, ← map_mul, K_mul_K_neg, map_one]
    have h2 : α (K G q μ) ^ orderOf q = 1 := by rw [← map_pow, K_pow_orderOf, map_one]
    have h3 := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rwa [(Nat.coprime_two_left.2 hq.1.odd).gcd_eq_one, pow_one] at h3
  have hq2 : q ^ (2 : ℤ) ≠ 1 := fun h ↦ hq.1.one_lt.ne'
    (Nat.Coprime.eq_one_of_dvd (Nat.coprime_two_right.2 hq.1.odd)
      (orderOf_dvd_of_pow_eq_one (by exact_mod_cast h)))
  have h0 {z : ℂˣ} (hz : z ≠ 1) {a : ℂ} (h : a = (z : ℂ) • a) : a = 0 := by
    by_contra ha
    exact hz (Units.ext (mul_right_cancel₀ ha (h.symm.trans (one_mul a).symm)))
  have hE (i) : α (E G q i) = 0 := by
    have h := congrArg α (K_mul_E (G.coroot i) i)
    rw [map_mul, map_smul, map_mul, hK, one_mul, mul_one, G.coroot_root, G.cartan.cartan_diag] at h
    exact h0 hq2 h
  have hF (i) : α (F G q i) = 0 := by
    have h := congrArg α (K_mul_F (G.coroot i) i)
    rw [map_mul, map_smul, map_mul, hK, one_mul, mul_one, G.coroot_root, G.cartan.cartan_diag] at h
    exact h0 (by rwa [zpow_neg, inv_ne_one]) h
  have h1 : α = Bialgebra.counitAlgHom ℂ (SmallHopf G q) :=
    algHom_ext (fun i ↦ by rw [hE, Bialgebra.counitAlgHom_apply, counit_E])
      (fun i ↦ by rw [hF, Bialgebra.counitAlgHom_apply, counit_F])
      fun μ ↦ by rw [hK, Bialgebra.counitAlgHom_apply, counit_K]
  rw [h1, Bialgebra.counitAlgHom_apply]

/-- **The small quantum group is unimodular.** -/
theorem isUnimodular : Hopf.IsUnimodular ℂ (SmallHopf G q) := by
  obtain ⟨ω, hω, hε, hK⟩ := exists_chevalley (G := G) (q := q)
  obtain ⟨L, h0, hL⟩ := Hopf.exists_isLeftIntegral_ne_zero ℂ (SmallHopf G q)
  obtain ⟨α, hα⟩ := hL.exists_algHom_mul h0
  have hωL : Hopf.IsLeftIntegral ℂ (ω L) := fun x ↦
    calc x * ω L = ω (ω x * L) := by rw [map_mul, hω]
      _ = Coalgebra.counit (R := ℂ) x • ω L := by rw [hL, map_smul, hε]
  obtain ⟨c, hc⟩ := hL.exists_eq_smul h0 hωL
  have hωL0 : ω L ≠ 0 := fun h ↦ h0 (by rw [← hω L, h, map_zero])
  refine (Hopf.isUnimodular_iff_algHom_eq_counit hL h0 hα).2 (algHom_eq_counit hK
    (AlgHom.ext fun x ↦ smul_left_injective ℂ hωL0 ?_))
  calc α (ω x) • ω L = ω L * ω x := by rw [hc, smul_mul_assoc, hα, smul_comm]
    _ = α x • ω L := by rw [← map_mul, hα, map_smul]

/-- A right integral on the small quantum group, cyclic up to the square of the antipode. -/
theorem exists_isRightIntegralOn : ∃ φ : SmallHopf G q →ₗ[ℂ] ℂ, φ ≠ 0 ∧
    Hopf.IsRightIntegralOn ℂ φ ∧
    ∀ x y, φ (x * y) = φ (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ y) * x) := by
  obtain ⟨φ, h0, hφ⟩ := Hopf.exists_isRightIntegralOn_ne_zero ℂ (SmallHopf G q)
  exact ⟨φ, h0, hφ, hφ.mul_comm isUnimodular⟩

end StatementNotions.SmallHopf

end
