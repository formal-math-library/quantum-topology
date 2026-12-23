import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.AdicPairings
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral

/-!
# Eigenvalues on the duals of nearly adic systems

Let `A` be a nearly adic system of modules with an invertible endomorphism. Let the elements of the
members of a system `B` be families of maps from the members of `A` to the quotients of the ring,
and let the endomorphisms multiply the values by a unit `u`. Then the eigenvalues on `B` are the
quotients of `u` by eigenvalues on `A`. The members of `B` need not be finite.

## Main results

* `WebsterWilliamson.isKilledBy_of_pairings`
-/

open CategoryTheory Limits Opposite Polynomial TensorProduct StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

/-- A polynomial over the ring whose roots are eigenvalues kills an endomorphism of a finite module,
up to a factor. -/
theorem exists_smul_aeval_eq_zero {O K L : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [Field K] [Algebra O K] [FaithfulSMul O K] [AddCommGroup L] [Module O L] [Module.Finite O L]
    (f : Module.End O L) :
    ∃ (p : O[X]) (c : O), p ≠ 0 ∧ c ≠ 0 ∧ c • aeval f p = 0 ∧
      ∀ α : K, aeval α p = 0 → Module.End.HasEigenvalue (f.baseChange K) α := by
  let Q := FractionRing O
  let := FractionRing.liftAlgebra O K
  have := FractionRing.isScalarTower_liftAlgebra O K
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O)
    (f.baseChange Q).charpoly
  set p := IsLocalization.integerNormalization (nonZeroDivisors O) (f.baseChange Q).charpoly
  replace hb : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [← algebraMap_smul Q] at h
  have hT : Module.IsTorsion O (LinearMap.range (aeval f p)) := by
    rintro ⟨_, x, rfl⟩
    have := (isLocalizedModule_iff_isBaseChange (nonZeroDivisors O) Q (TensorProduct.mk O Q L 1)).2
      (TensorProduct.isBaseChange _ _ _)
    refine ((IsLocalizedModule.eq_zero_iff (nonZeroDivisors O) (TensorProduct.mk O Q L 1)).1
      ?_).imp fun c hc ↦ Subtype.ext hc
    have h₁ : aeval (f.baseChange Q) p = 0 := by
      rw [← aeval_map_algebraMap Q, h, map_smul, LinearMap.aeval_self_charpoly, smul_zero]
    have h₂ := aeval_algHom_apply (Module.End.baseChangeHom O Q L) f p
    exact congr($(h₂.symm.trans h₁) (1 ⊗ₜ x))
  obtain ⟨c, hc, hc'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hT
  refine ⟨p, c, fun h₀ ↦ ?_, nonZeroDivisors.ne_zero hc', LinearMap.ext fun x ↦ ?_, fun α hα ↦ ?_⟩
  · rw [h₀, Polynomial.map_zero] at h
    exact (smul_eq_zero.1 h.symm).elim (by simpa using hb) (LinearMap.charpoly_monic _).ne_zero
  · exact congrArg Subtype.val (Submodule.mem_annihilator.1 hc ⟨_, x, rfl⟩ Submodule.mem_top)
  · have h₁ : (AlgebraTensorModule.cancelBaseChange O Q K K L).conj
        ((f.baseChange Q).baseChange K) = f.baseChange K := by
      refine TensorProduct.AlgebraTensorModule.curry_injective
        (LinearMap.ext_ring (LinearMap.ext fun x ↦ ?_))
      simp [LinearEquiv.conj_apply]
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← h₁, LinearEquiv.charpoly_conj,
      LinearMap.charpoly_baseChange, IsRoot.def, eval_map_algebraMap]
    rw [← aeval_map_algebraMap Q, h, map_smul] at hα
    exact (smul_eq_zero.1 hα).resolve_left (by simpa using hb)

section

variable {O : Type*} [CommRing O] (u : O) (p : O[X])

/-- The polynomial with the roots `u / β`, for the roots `β` of a polynomial. -/
noncomputable def quotientRoots : O[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i * u ^ i) • X ^ (p.natDegree - i)

variable {u p}

/-- The value of the polynomial on an element of an algebra. -/
theorem aeval_quotientRoots {R : Type*} [Semiring R] [Algebra O R] (a : R) :
    aeval a (quotientRoots u p) =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i * u ^ i) • a ^ (p.natDegree - i) := by
  simp [quotientRoots]

/-- The roots are the quotients of `u` by the roots of the first polynomial. -/
theorem aeval_quotientRoots_of_ne_zero {K : Type*} [Field K] [Algebra O K] {α : K} (hα : α ≠ 0) :
    aeval α (quotientRoots u p) = α ^ p.natDegree * aeval (algebraMap O K u / α) p := by
  rw [aeval_quotientRoots, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, div_pow,
    pow_sub₀ α hα (Finset.mem_range_succ_iff.1 hi)]
  field_simp

/-- The value at zero. -/
theorem aeval_zero_quotientRoots {K : Type*} [Field K] [Algebra O K] :
    aeval (0 : K) (quotientRoots u p) = algebraMap O K (p.leadingCoeff * u ^ p.natDegree) := by
  rw [aeval_quotientRoots, Finset.sum_eq_single p.natDegree]
  · simp [Algebra.smul_def]
  · intro i hi hi'
    rw [zero_pow (by have := Finset.mem_range_succ_iff.1 hi; omega), smul_zero]
  · simp

/-- Operators that are adjoint up to a factor. -/
theorem pairing_aeval_quotientRoots {M N T : Type*} [AddCommGroup M] [Module O M] [AddCommGroup N]
    [Module O N] [AddCommGroup T] [Module O T] {b : N →ₗ[O] M →ₗ[O] T} {F : Module.End O M}
    {G : Module.End O N} (h : ∀ y x, b (G y) (F x) = u • b y x) (y : N) (x : M) :
    b (aeval G (quotientRoots u p) y) ((F ^ p.natDegree) x) =
      u ^ p.natDegree • b y (aeval F p x) := by
  have hpow (j : ℕ) (y : N) (x : M) : b ((G ^ j) y) ((F ^ j) x) = u ^ j • b y x := by
    induction j generalizing y x with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih,
        smul_smul, pow_succ']
  rw [aeval_quotientRoots, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range_succ_iff.1 hi
  have h₁ : (F ^ p.natDegree) x = (F ^ (p.natDegree - i)) ((F ^ i) x) := by
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hi']
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h₁, hpow, LinearMap.smul_apply,
    map_smul, smul_smul, smul_smul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi', mul_comm]

/-- A map that carries one operator to another carries the polynomials in them to each other. -/
theorem map_aeval_apply {M N : Type*} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
    {f : Module.End O M} {g : Module.End O N} {h : M →ₗ[O] N} (hfg : h ∘ₗ f = g ∘ₗ h) (p : O[X])
    (x : M) : h (aeval f p x) = aeval g p (h x) := by
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _
    congr($(Module.End.commute_pow_left_of_commute hfg.symm i) x).symm

end

variable {O : Type} [CommRing O] {ℓ : ℕ} {K : Type} [Field K] [Algebra O K] [Module.Flat O K]
  {A B : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))}

variable (A) in
/-- The endomorphism of a member of a system. -/
abbrev memberEnd (n : ℕᵒᵖ) : Module.End O (A.a.obj n) := (A.str.app n).hom

/-- Polynomials in the endomorphism of the product of the members. -/
theorem aeval_productEnd_apply (p : O[X]) (x : ∀ m : ULift.{1} ℕ, A.a.obj (op m.down))
    (m : ULift.{1} ℕ) : aeval (productEnd A) p x m = aeval (memberEnd A (op m.down)) p (x m) :=
  map_aeval_apply (f := productEnd A) (g := memberEnd A (op m.down))
    (h := LinearMap.proj (φ := fun m : ULift.{1} ℕ ↦ A.a.obj (op m.down)) m)
    (LinearMap.ext fun _ ↦ rfl) p x

/-- A bound for the eigenvalues on the product of the members is one for those on the limit. -/
theorem HasEigenvaluesIn.mem_of_hasEigenvalue_limitEnd {S : Set K}
    (hS : HasEigenvaluesIn S ((productRep O ⋙ extendRep O K _).obj A)) {β : K}
    (hβ : Module.End.HasEigenvalue ((limitEnd A).baseChange K) β) : β ∈ S := by
  obtain ⟨v, hv, hv₀⟩ := hβ.exists_hasEigenvector
  refine hS β (limitElement K A v) (fun h ↦ hv₀ ?_) (extendRep_limitElement v) ?_
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ injective_limitProduct
      (h.trans (map_zero (limitElement K A)).symm)
  · refine (congrArg (fun f ↦ LinearMap.baseChange K f (limitElement K A v)) productRep_ρ.1).trans
      ((congr($(LinearMap.baseChange_comp (A := K) (f := limitProduct A) (g := productEnd A))
        v)).symm.trans ?_)
    rw [← limitProduct_comp, LinearMap.baseChange_comp]
    exact (congrArg (limitElement K A) (Module.End.mem_eigenspace_iff.1 hv)).trans (map_smul _ _ _)

/-- Let the elements of the `n`-th member of `B` be families of maps from the first members of a
nearly adic system `A` to the quotients of the ring, and let the operators multiply the values by
the unit `u`. Then the eigenvalues on `B` are the quotients of `u` by eigenvalues on `A`. -/
theorem isKilledBy_of_pairings [IsDomain O] [IsNoetherianRing O] [FaithfulSMul O K]
    (hℓ : (ℓ : O) ≠ 0) (hA : IsNearlyAdic (ℓ : O) A.a) [IsIso A.str]
    (b : ∀ i : ℕᵒᵖ, B.a.obj i →ₗ[O] A.a.obj i →ₗ[O] (adicQuotients ℓ O).obj i) {u : Oˣ}
    (hb : ∀ (n : ℕᵒᵖ) (y : B.a.obj n) (x : A.a.obj n),
      b n (B.str.app n y) (A.str.app n x) = u • b n y x)
    (h₀ : ∀ (n : ℕ) (y : B.a.obj (op n)), (∀ (i : ℕ) (h : i ≤ n) (x : A.a.obj (op i)),
      b (op i) (B.a.map (homOfLE h).op y) x = 0) → y = 0)
    {S : Set K} (hS : HasEigenvaluesIn S ((productRep O ⋙ extendRep O K _).obj A)) :
    IsKilledBy {α | ∃ β ∈ S, β * α = algebraMap O K u}
      ((productRep O ⋙ extendRep O K _).obj B) := by
  have := hA.finite_limit
  obtain ⟨k, hk⟩ := hA.exists_isAdicUpTo
  obtain ⟨p, c, hp, hc, hpc, hp'⟩ := exists_smul_aeval_eq_zero (K := K) (limitEnd A)
  -- the polynomial kills the members of `A` up to one factor
  have hA' (n : ℕ) (x : A.a.obj (op n)) :
      (c * (ℓ : O) ^ k) • aeval (memberEnd A (op n)) p x = 0 := by
    obtain ⟨z, hz⟩ := ((hk n).1 x).2
    have h₁ := map_aeval_apply (f := limitEnd A) (g := memberEnd A (op n))
      (h := (limit.π A.a (op n)).hom) (LinearMap.ext fun y ↦ congr($(limMap_π A.str (op n)) y)) p z
    rw [mul_smul, ← map_smul, ← hz]
    refine (congrArg (c • ·) h₁).symm.trans ((map_smul _ c _).symm.trans ?_)
    exact (congrArg _ congr($hpc z)).trans (map_zero _)
  -- so the polynomial with the other roots kills those of `B`
  set q := quotientRoots (u : O) p
  have hB (n : ℕ) (y : B.a.obj (op n)) :
      (c * (ℓ : O) ^ k) • aeval (memberEnd B (op n)) q y = 0 := by
    refine h₀ n _ fun i h x ↦ ?_
    have hF : Function.Surjective (memberEnd A (op i) ^ p.natDegree) := by
      rw [Module.End.coe_pow]
      exact (ConcreteCategory.bijective_of_isIso (A.str.app (op i))).surjective.iterate _
    obtain ⟨x, rfl⟩ := hF x
    have h₁ := map_aeval_apply (f := memberEnd B (op n)) (g := memberEnd B (op i))
      (h := (B.a.map (homOfLE h).op).hom)
      (LinearMap.ext fun y ↦ congr($(B.str.naturality (homOfLE h).op) y).symm) q y
    have h₂ := pairing_aeval_quotientRoots (p := p) (b := b (op i)) (hb (op i))
      (B.a.map (homOfLE h).op y) x
    refine (congrArg (fun y ↦ b (op i) y _) ((map_smul (B.a.map (homOfLE h).op).hom _ _).trans
      (congrArg _ h₁))).trans ((LinearMap.map_smul₂ _ _ _ _).trans ?_)
    rw [h₂, smul_comm, ← map_smul, hA', map_zero, smul_zero]
  have hc' : algebraMap O K (c * (ℓ : O) ^ k) ≠ 0 := (map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective O K)).2 (mul_ne_zero hc (pow_ne_zero _ hℓ))
  have hq (α : K) (hα : aeval α q = 0) : ∃ β ∈ S, β * α = algebraMap O K u := by
    rcases eq_or_ne α 0 with rfl | h
    · rw [aeval_zero_quotientRoots] at hα
      simp [hp] at hα
    · rw [aeval_quotientRoots_of_ne_zero h] at hα
      exact ⟨_, hS.mem_of_hasEigenvalue_limitEnd (hp' _ ((mul_eq_zero.1 hα).resolve_left
        (pow_ne_zero _ h))), div_mul_cancel₀ _ h⟩
  refine ⟨q.map (algebraMap O K), fun h ↦ ?_, fun α hα ↦ hq α ?_, ?_⟩
  · have h₁ : aeval (0 : K) q = 0 := by rw [← aeval_map_algebraMap K, h, map_zero]
    rw [aeval_zero_quotientRoots] at h₁
    simp [hp] at h₁
  · rwa [IsRoot.def, eval_map_algebraMap] at hα
  · have h₁ : (c * (ℓ : O) ^ k) • aeval (productEnd B) q = 0 := LinearMap.ext fun y ↦
      funext fun m ↦ (congrArg ((c * (ℓ : O) ^ k) • ·) (aeval_productEnd_apply q y m)).trans
        (hB m.down (y m))
    refine (congrArg (fun F : Module.End O _ ↦ aeval (F.baseChange K) (q.map (algebraMap O K)))
      productRep_ρ.1).trans ?_
    rw [aeval_map_algebraMap]
    refine (aeval_algHom_apply (Module.End.baseChangeHom O K _) (productEnd B) q).trans ?_
    have h₂ := congrArg (Module.End.baseChangeHom O K _) h₁
    rw [map_smul, map_zero, ← algebraMap_smul K] at h₂
    exact (smul_eq_zero.1 h₂).resolve_left hc'

end WebsterWilliamson
