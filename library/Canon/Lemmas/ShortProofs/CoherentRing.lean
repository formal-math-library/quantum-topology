/-
Finitely generated kernels of maps from finite free modules.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Coherent rings and modules

A module is coherent if it is finite and the kernels of maps into it from finite free modules are
finitely generated.  The second clause is local, and polynomials over a Noetherian ring satisfy it
in any number of variables.

## Main results

* `CoherentRing.ker_fg_of_isLocalizedModule`, `CoherentRing.ker_fg_of_span`: the clause passes to
  localisations, and holds if it holds after localisation at elements that span the unit ideal.
* `CoherentRing.ker_fg_mvPolynomial`: it holds for polynomial rings over a Noetherian ring.
* `CoherentRing.not_isNoetherianRing_mvPolynomial`: in infinitely many variables those rings are
  not Noetherian.
-/

noncomputable section

namespace CoherentRing

/-- The kernels of maps from finite free modules to a localised module are finitely generated if
those to the module are. -/
theorem ker_fg_of_isLocalizedModule {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Submonoid R) [IsLocalization p S] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] (g : M →ₗ[R] N) [IsLocalizedModule p g]
    (h : ∀ (n : ℕ) (φ : (Fin n → R) →ₗ[R] M), (LinearMap.ker φ).FG) (n : ℕ)
    (ψ : (Fin n → S) →ₗ[S] N) : (LinearMap.ker ψ).FG := by
  obtain ⟨s, hs⟩ := IsLocalizedModule.exist_integer_multiples_of_finite p g
    (fun i : Fin n => ψ (Pi.single i 1))
  choose m hm using hs
  let φ : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R m
  let f : (Fin n → R) →ₗ[R] (Fin n → S) :=
    LinearMap.pi fun i => (Algebra.linearMap R S).comp (LinearMap.proj i)
  have : IsLocalizedModule p f := inferInstance
  have hmap : IsLocalizedModule.map p f g φ = (s : R) • ψ.restrictScalars R := by
    refine IsLocalizedModule.ext p f (IsLocalizedModule.map_units g) ?_
    rw [IsLocalizedModule.map_comp]
    refine (Pi.basisFun R (Fin n)).ext fun i => ?_
    have hf : f (Pi.single i 1) = Pi.single i 1 := funext fun j => by
      by_cases hj : j = i
      · subst hj; simp [f]
      · simp [f, hj]
    simp [φ, hm, hf]
  have hker : LinearMap.ker ψ = (LinearMap.ker φ).localized' S p f := by
    ext x
    rw [LinearMap.localized'_ker_eq_ker_localizedMap S p f g]
    change ψ x = 0 ↔ IsLocalizedModule.map p f g φ x = 0
    rw [hmap]
    have hu := IsLocalizedModule.map_units g s
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    exact ((Module.End.isUnit_iff _).1 hu).1 (by simpa using h)
  have : Module.Finite R (LinearMap.ker φ) := Module.Finite.iff_fg.2 (h n φ)
  rw [hker]
  exact Module.Finite.iff_fg.1 (Module.Finite.of_isLocalizedModule p
    (Submodule.toLocalized' S p f (LinearMap.ker φ)))

/-- The kernel of a map from a finite free module is finitely generated if those of its
localisations at elements that span the unit ideal are. -/
theorem ker_fg_of_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (t : Finset R)
    (ht : Ideal.span (t : Set R) = ⊤) {S N : t → Type*} [∀ r, CommRing (S r)]
    [∀ r, Algebra R (S r)] [∀ r : t, IsLocalization.Away r.1 (S r)] [∀ r, AddCommGroup (N r)]
    [∀ r, Module R (N r)] [∀ r, Module (S r) (N r)] [∀ r, IsScalarTower R (S r) (N r)]
    (g : ∀ r, M →ₗ[R] N r) [∀ r : t, IsLocalizedModule.Away r.1 (g r)]
    (h : ∀ (r : t) (n : ℕ) (ψ : (Fin n → S r) →ₗ[S r] N r), (LinearMap.ker ψ).FG) (n : ℕ)
    (φ : (Fin n → R) →ₗ[R] M) : (LinearMap.ker φ).FG := by
  let f (r : t) : (Fin n → R) →ₗ[R] (Fin n → S r) :=
    LinearMap.pi fun i => (Algebra.linearMap R (S r)).comp (LinearMap.proj i)
  have (r : t) : IsLocalizedModule (Submonoid.powers r.1) (f r) := inferInstance
  refine Module.Finite.iff_fg.1 (Module.Finite.of_localizationSpan_finite' t ht
    (Rₚ := S) (fun r => Submodule.toLocalized' (S r) (Submonoid.powers r.1) (f r)
      (LinearMap.ker φ)) fun r => ?_)
  rw [LinearMap.localized'_ker_eq_ker_localizedMap (S r) (Submonoid.powers r.1) (f r) (g r)]
  exact Module.Finite.iff_fg.2 (h r n _)

/-- A map of algebras that inverts an element of the base and nothing else is a localisation. -/
theorem isLocalizedModule_of_inverts {R B C : Type*} [CommRing R] [Ring B] [Ring C] [Algebra R B]
    [Algebra R C] (g : R) (ρ : B →ₐ[R] C) (h1 : IsUnit (ρ (algebraMap R B g)))
    (h2 : ∀ y, ∃ (a : B) (n : ℕ), ρ a = ρ (algebraMap R B g ^ n) * y)
    (h3 : ∀ a, ρ a = 0 → ∃ n : ℕ, algebraMap R B g ^ n * a = 0) :
    IsLocalizedModule (Submonoid.powers g) ρ.toLinearMap := by
  have hp : ∀ (n : ℕ) (a : B), algebraMap R B g ^ n * a = g ^ n • a := fun n a => by
    rw [← map_pow, Algebra.smul_def]
  have hp' : ∀ (n : ℕ) (a : C), ρ (algebraMap R B g ^ n) * a = g ^ n • a := fun n a => by
    rw [← map_pow, AlgHom.commutes, Algebra.smul_def]
  refine ⟨?_, fun y => ?_, fun {a b} hab => ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [AlgHom.commutes] at h1
    rw [Module.End.isUnit_iff]
    have hu := h1.pow n
    rw [← map_pow] at hu
    refine ⟨fun a b hab => hu.mul_left_cancel ?_, fun y => ⟨(hu.unit⁻¹ : Cˣ) * y, ?_⟩⟩
    · change g ^ n • a = g ^ n • b at hab
      rwa [Algebra.smul_def, Algebra.smul_def] at hab
    · change g ^ n • ((hu.unit⁻¹ : Cˣ) * y) = y
      rw [Algebra.smul_def, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  · obtain ⟨a, n, ha⟩ := h2 y
    exact ⟨⟨a, ⟨g ^ n, n, rfl⟩⟩, ((hp' n y).symm.trans ha.symm : _)⟩
  · obtain ⟨n, hn⟩ := h3 (a - b) ((map_sub ρ a b).trans (sub_eq_zero.2 hab))
    rw [hp, smul_sub, sub_eq_zero] at hn
    exact ⟨⟨g ^ n, n, rfl⟩, hn⟩

/-- A ring isomorphic to `R` is the localisation of `R` at the trivial submonoid. -/
theorem isLocalization_bot_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    letI := e.toRingHom.toAlgebra
    IsLocalization (⊥ : Submonoid R) S :=
  letI := e.toRingHom.toAlgebra
  (isLocalization_iff _ _).2 ⟨fun y => by
    rw [Submonoid.mem_bot.1 y.2, map_one]
    exact isUnit_one, fun z => ⟨(e.symm z, 1), by simp [RingHom.algebraMap_toAlgebra]⟩,
    fun h => ⟨1, by rw [e.injective h]⟩⟩

/-- The clause passes along isomorphisms of rings. -/
theorem ker_fg_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : ∀ (n : ℕ) (φ : (Fin n → R) →ₗ[R] R), (LinearMap.ker φ).FG) (n : ℕ)
    (ψ : (Fin n → S) →ₗ[S] S) : (LinearMap.ker ψ).FG := by
  let := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid R) S := isLocalization_bot_of_ringEquiv e
  exact ker_fg_of_isLocalizedModule ⊥ (Algebra.linearMap R S) h n ψ

/-- A relation among elements that come from a Noetherian ring over which the given one is flat
comes from relations over that ring, so the module of relations is finitely generated. -/
theorem ker_fg_of_flat {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S] [Algebra S R]
    [Module.Flat S R] (n : ℕ) (φ : (Fin n → R) →ₗ[R] R) (q : Fin n → S)
    (hq : ∀ i, algebraMap S R (q i) = φ (Pi.single i 1)) : (LinearMap.ker φ).FG := by
  let φ₀ : (Fin n → S) →ₗ[S] S := Fintype.linearCombination S q
  let f : (Fin n → S) →ₗ[S] (Fin n → R) :=
    LinearMap.pi fun i => (Algebra.linearMap S R).comp (LinearMap.proj i)
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (LinearMap.ker φ₀)
  have hφ : ∀ x, φ x = ∑ i, q i • x i := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_eq_mul, Algebra.smul_def, hq, mul_comm]
  classical
  refine ⟨t.image f, le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩
    have h0 : φ₀ a = 0 := LinearMap.mem_ker.1 (ht ▸ Submodule.subset_span ha)
    change φ (f a) = 0
    rw [hφ, ← map_zero (algebraMap S R), ← h0]
    simp [φ₀, f, Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]
  · rw [LinearMap.mem_ker, hφ] at hx
    obtain ⟨k, a, y, hxy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx
    have hx' : x = ∑ j, y j • f (fun i => a i j) := funext fun i => by
      simp [hxy, f, Algebra.smul_def, mul_comm]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hk : (fun i => a i j) ∈ Submodule.span S (t : Set (Fin n → S)) := by
      rw [ht, LinearMap.mem_ker]
      simpa [φ₀, Fintype.linearCombination_apply, mul_comm] using ha j
    have h1 : f (fun i => a i j) ∈ Submodule.span S (f '' (t : Set (Fin n → S))) := by
      rw [← Submodule.map_span]
      exact Submodule.mem_map_of_mem hk
    rw [Finset.coe_image]
    exact Submodule.span_le_restrictScalars S R _ h1

/-- Polynomials in some of the variables make all polynomials a flat algebra. -/
theorem flat_rename {k σ : Type*} [CommRing k] (s : Set σ) :
    (MvPolynomial.rename (R := k) ((↑) : s → σ)).toRingHom.Flat := by
  classical
  let e : MvPolynomial σ k ≃ₐ[k] MvPolynomial (sᶜ : Set σ) (MvPolynomial s k) :=
    (MvPolynomial.renameEquiv k ((Equiv.Set.sumCompl s).symm.trans (Equiv.sumComm _ _))).trans
      (MvPolynomial.sumAlgEquiv k _ _)
  have hC : (MvPolynomial.C : MvPolynomial s k →+* MvPolynomial (sᶜ : Set σ) _).Flat :=
    RingHom.flat_algebraMap_iff.2 inferInstance
  have h := hC.comp (RingHom.Flat.of_bijective (f := e.symm.toRingEquiv.toRingHom) e.symm.bijective)
  convert h using 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
  · simp [e]
  · simp [e]

/-- Over a Noetherian ring, kernels of maps from finite free modules to the ring of polynomials in
any number of variables are finitely generated. -/
theorem ker_fg_mvPolynomial {k σ : Type*} [CommRing k] [IsNoetherianRing k] (n : ℕ)
    (φ : (Fin n → MvPolynomial σ k) →ₗ[MvPolynomial σ k] MvPolynomial σ k) :
    (LinearMap.ker φ).FG := by
  classical
  let s : Finset σ := Finset.univ.biUnion fun i => (φ (Pi.single i 1)).vars
  have hs : ∀ i, ∃ q : MvPolynomial s k,
      MvPolynomial.rename (Subtype.val : s → σ) q = φ (Pi.single i 1) := fun i =>
    MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective fun x hx =>
      ⟨⟨x, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩⟩, rfl⟩
  choose q hq using hs
  let := (MvPolynomial.rename (R := k) (Subtype.val : s → σ)).toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial s k) (MvPolynomial σ k) :=
    RingHom.flat_algebraMap_iff.1 (flat_rename (s : Set σ))
  exact ker_fg_of_flat n φ q hq

/-- The ring of polynomials in infinitely many variables is not Noetherian. -/
theorem not_isNoetherianRing_mvPolynomial (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsNoetherianRing (MvPolynomial ℕ k) := by
  intro h
  let ψ (n : ℕ) : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k :=
    MvPolynomial.aeval fun i => if i < n then 0 else MvPolynomial.X i
  let I : ℕ →o Submodule (MvPolynomial ℕ k) (MvPolynomial ℕ k) :=
    ⟨fun n => RingHom.ker (ψ n), fun m n hmn p hp => by
      have hc : (ψ n).comp (ψ m) = ψ n := MvPolynomial.algHom_ext fun i => by
        by_cases hi : i < m
        · simp [ψ, hi, hi.trans_le hmn]
        · simp [ψ, hi]
      have h0 : ψ m p = 0 := hp
      have h1 := congrArg (fun g => g p) hc
      rw [AlgHom.comp_apply, h0, map_zero] at h1
      exact h1.symm⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 h I
  have h1 : MvPolynomial.X n ∈ I (n + 1) := by
    change ψ (n + 1) (MvPolynomial.X n) = 0
    simp [ψ]
  rw [← hn (n + 1) n.le_succ] at h1
  have h2 : ψ n (MvPolynomial.X n) = 0 := h1
  simp [ψ] at h2

end CoherentRing

end
