import Canon.Lemmas.RingTheory.Derivation.Connection

/-!
# Sweeping modules with connections

Let all derivations of a smooth domain act on a module, of any size, by the Leibniz rule.
Its torsion part does not meet the fibres.

## Main results

* `Module.mem_smul_top_of_connections`: elements with zero divisors vanish at all points.
* `Module.exists_connection_tensorProduct`: connections on larger algebras.
* `Module.bijective_lTensor_mkQ_torsion`: the torsion part does not meet the fibres.
-/

noncomputable section

open KaehlerDifferential TensorProduct

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- Derivations lower the order of functions by one. -/
theorem Derivation.mem_pow_of_mem_pow_succ (δ : Derivation k R R) {I : Ideal R} {n : ℕ} {f : R}
    (hf : f ∈ I ^ (n + 1)) : δ f ∈ I ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem x hx g hg =>
      rw [δ.leibniz]
      refine add_mem ?_ (Ideal.mul_mem_right _ _ hg)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hx (ih hg)
    | add x _ y _ hx hy =>
      rw [map_add]
      exact add_mem hx hy

namespace Module

variable [CharZero k] {M : Type*} [AddCommGroup M] [Module R M]

/-- Elements with zero divisors vanish at all points. -/
theorem mem_smul_top_of_connections [Algebra.FormallySmooth k R] [IsNoetherianRing R] [IsDomain R]
    (h : ∀ δ : Derivation k R R, ∃ D : M →+ M, ∀ r m, D (r • m) = δ r • m + r • D m)
    (I : Ideal R) [hI : I.IsMaximal] {f : R} (hf : f ≠ 0) {m : M} (hm : f • m = 0) :
    m ∈ I • (⊤ : Submodule R M) := by
  obtain ⟨φ, hφ⟩ := I.exists_eulerField (k := k)
  have h (n : ℕ) : ∀ f ∈ I ^ n, f ∉ I ^ (n + 1) → f • m ∈ I ^ (n + 1) • (⊤ : Submodule R M) →
      m ∈ I • (⊤ : Submodule R M) := by
    induction n with
    | zero =>
      intro f _ hf hm
      rw [zero_add, pow_one] at hf hm
      obtain ⟨g, i, hi, hg⟩ := hI.exists_inv hf
      rw [← one_smul R m, ← hg, add_smul, mul_smul]
      exact add_mem (Submodule.smul_mem _ _ hm) (Submodule.smul_mem_smul hi trivial)
    | succ n ih =>
      intro f hf hf' hm
      obtain ⟨δ, hδ⟩ : ∃ δ : Derivation k R R, δ f ∉ I ^ (n + 1) := by
        by_contra! hδ
        have h := (I ^ (n + 1 + 1)).sub_mem (pow_succ I (n + 1) ▸ Ideal.map_D_mem_mul hδ φ)
          (Ideal.eulerField_sub_mem hφ (n + 1) hf)
        have hk : f = algebraMap k R ((n + 1 : ℕ) : k)⁻¹ * ((n + 1) • f) := by
          rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap k R), ← map_mul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), map_one, one_mul]
        rw [sub_sub_cancel] at h
        exact hf' (hk ▸ Ideal.mul_mem_left _ _ h)
      obtain ⟨D, hD⟩ := h δ
      have hDm {x : M} (hx : x ∈ I ^ (n + 1 + 1) • (⊤ : Submodule R M)) :
          D x ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
        induction hx using Submodule.smul_induction_on' with
        | smul r hr x _ =>
          rw [hD]
          exact add_mem (Submodule.smul_mem_smul (δ.mem_pow_of_mem_pow_succ hr) trivial)
            (Submodule.smul_mem_smul (Ideal.pow_le_pow_right (by simp) hr) trivial)
        | add x _ y _ hx hy =>
          rw [map_add]
          exact add_mem hx hy
      refine ih (δ f) (δ.mem_pow_of_mem_pow_succ hf) hδ ?_
      have h := sub_mem (hDm hm) (Submodule.smul_mem_smul hf (trivial : D m ∈ ⊤))
      rwa [hD, add_sub_cancel_right] at h
  classical
  have hn : ∃ n, f ∉ I ^ n := by
    by_contra! h
    exact hf ((Submodule.mem_bot R).1 ((Ideal.iInf_pow_eq_bot_of_isDomain I hI.ne_top).le
      ((Submodule.mem_iInf _).2 h)))
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hn) fun h0 => by
    simpa [h0] using Nat.find_spec hn
  have hn₀ := Nat.find_spec hn
  rw [hn'] at hn₀
  refine h n f ?_ hn₀ (hm ▸ zero_mem _)
  by_contra h
  exact Nat.find_min hn (hn' ▸ n.lt_succ_self) h

omit [CharZero k] in
/-- Connections on larger algebras. -/
theorem exists_connection_tensorProduct [Module.Finite R Ω[R⁄k]] [Module.Projective R Ω[R⁄k]]
    (h : ∀ δ : Derivation k R R, ∃ D : M →+ M, ∀ r m, D (r • m) = δ r • m + r • D m) {A : Type*}
    [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A] (δ : Derivation k A A) :
    ∃ D : A ⊗[R] M →+ A ⊗[R] M, ∀ a x, D (a • x) = δ a • x + a • D x := by
  choose L hL using h
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R Ω[R⁄k]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let δ' (i : Fin n) : Derivation k R R := (LinearMap.proj i ∘ₗ s).compDer (D k R)
  let l := (δ.compAlgebraMap R).liftKaehlerDifferential
  let c (i : Fin n) : A := (l ∘ₗ f) fun j => if i = j then 1 else 0
  have hδ (r : R) : δ (algebraMap R A r) = ∑ i, δ' i r • c i := by
    refine Eq.trans ?_ (LinearMap.pi_apply_eq_sum_univ (l ∘ₗ f) (s (D k R r)))
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply f s, hs, LinearMap.id_apply]
    exact ((δ.compAlgebraMap R).liftKaehlerDifferential_comp_D r).symm
  let F : A →+ M →+ A ⊗[R] M := .mk' (fun a => .mk' (fun m => δ a ⊗ₜ m +
    ∑ i, (a * c i) ⊗ₜ L (δ' i) m) fun x y => by
      simp only [map_add, tmul_add, Finset.sum_add_distrib]
      abel) fun a b => by
      ext m
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul, add_mul,
        Finset.sum_add_distrib]
      abel
  have hF (r : R) (a : A) (m : M) : F (r • a) m = F a (r • m) := by
    change δ (r • a) ⊗ₜ m + ∑ i, (r • a * c i) ⊗ₜ L (δ' i) m =
      δ a ⊗ₜ (r • m) + ∑ i, (a * c i) ⊗ₜ L (δ' i) (r • m)
    have h : δ (r • a) = r • δ a + ∑ i, δ' i r • (a * c i) := by
      rw [Algebra.smul_def, δ.leibniz, hδ, smul_eq_mul, Finset.smul_sum, ← Algebra.smul_def]
      simp only [smul_eq_mul, mul_smul_comm]
    rw [h]
    simp only [hL, add_tmul, sum_tmul, tmul_add, tmul_smul, Finset.sum_add_distrib, smul_tmul',
      smul_mul_assoc]
    abel
  refine ⟨liftAddHom F hF, fun a x => ?_⟩
  induction x with
  | zero => simp
  | tmul b m =>
    rw [smul_tmul', smul_tmul', liftAddHom_tmul, liftAddHom_tmul]
    change δ (a * b) ⊗ₜ m + ∑ i, (a * b * c i) ⊗ₜ L (δ' i) m =
      (δ a * b) ⊗ₜ m + a • (δ b ⊗ₜ m + ∑ i, (b * c i) ⊗ₜ L (δ' i) m)
    simp only [δ.leibniz, add_tmul, smul_add, Finset.smul_sum, smul_tmul', smul_eq_mul, mul_assoc]
    rw [mul_comm b]
    abel
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    abel

variable [IsDomain R] [Algebra.Smooth k R]
  (h : ∀ δ : Derivation k R R, ∃ D : M →+ M, ∀ r m, D (r • m) = δ r • m + r • D m)

include h

/-- The torsion part does not meet the fibres. -/
theorem bijective_lTensor_mkQ_torsion (K : Type*) [Field K] [Algebra R K] :
    Function.Bijective ((Submodule.torsion R M).mkQ.lTensor K) := by
  have key (m : M) (hm : m ∈ Submodule.torsion R M) : (1 : K) ⊗ₜ[R] m = 0 := by
    obtain ⟨⟨f, hf⟩, hm⟩ := (Submodule.mem_torsion_iff m).1 hm
    replace hm : f • m = 0 := hm
    let q := RingHom.ker (algebraMap R K)
    have hq : q.IsPrime := RingHom.ker_isPrime _
    let A := Localization.AtPrime q
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
    have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl A inferInstance
    have : IsDomain A := IsLocalization.isDomain_localization q.primeCompl_le_nonZeroDivisors
    have : Algebra.FormallySmooth R A := .of_isLocalization q.primeCompl
    have : Algebra.FormallySmooth k A := .comp k R A
    have hA := mem_smul_top_of_connections (k := k) (exists_connection_tensorProduct h)
      (IsLocalRing.maximalIdeal A) (f := algebraMap R A f)
      (IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors A q.primeCompl_le_nonZeroDivisors hf)
      (m := 1 ⊗ₜ m) (by rw [algebraMap_smul, ← tmul_smul, hm, tmul_zero])
    let g : A →ₐ[R] K := IsLocalization.liftAlgHom (M := q.primeCompl) (f := Algebra.ofId R K)
      fun s => isUnit_iff_ne_zero.2 s.2
    have hg : IsLocalRing.maximalIdeal A ≤ RingHom.ker g := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      exact fun r hr => (g.commutes r).trans hr
    let : Algebra A K := g.toRingHom.toAlgebra
    have : IsScalarTower R A K := .of_algebraMap_eq' g.comp_algebraMap.symm
    let ψ := AlgebraTensorModule.map (Algebra.linearMap A K) (LinearMap.id : M →ₗ[R] M)
    have h : IsLocalRing.maximalIdeal A • ⊤ ≤ ψ.ker := Submodule.smul_le.2 fun a ha x _ => by
      have ha : algebraMap A K a = 0 := hg ha
      rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul K a, ha, zero_smul]
    simpa [ψ] using h hA
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _)⟩
  obtain ⟨y, rfl⟩ := (lTensor_exact K (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _) x).1 hx
  clear hx
  induction y with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul c m =>
    rw [LinearMap.lTensor_tmul, ← mul_one c, ← smul_eq_mul, ← smul_tmul', Submodule.subtype_apply,
      key m m.2, smul_zero]

end Module
