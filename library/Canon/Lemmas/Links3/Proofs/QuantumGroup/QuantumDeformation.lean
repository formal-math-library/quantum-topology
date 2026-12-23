/-
Quantum deformations of modules, in the proofs and officially.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Lemmas.Tame.Laurent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.DeformationCriterion
import Canon.Published3.QuantumGroup.QuantumDeformation

/-!
# Quantum deformations of modules

In the proofs a quantum deformation of a module of a semisimple Lie algebra may come from a family
over any domain, the official one comes from a family over the Laurent polynomials.  At a complex
parameter that is not a root of unity the two notions agree.

## Main results

* `Published3.Links.QuantumDeformation.isQuantumDeformation_iff`
-/

noncomputable section

open LaurentPolynomial TensorProduct
open Published3.QuantumGroup Canon.WeightRepresentation

universe u

namespace Published3.Links.QuantumDeformation

/-- The elements of `I • P` are those with coordinates in `I`. -/
theorem mem_smul_top_iff {A P J : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    (b : Module.Basis J A P) {I : Ideal A} {v : P} :
    v ∈ I • (⊤ : Submodule A P) ↔ ∀ j, b.repr v j ∈ I := by
  constructor
  · intro hv j
    induction hv using Submodule.smul_induction_on' with
    | smul a ha w _ =>
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact I.mul_mem_right _ ha
    | add w _ w' _ h h' =>
      rw [map_add, Finsupp.add_apply]
      exact add_mem h h'
  · intro h
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun j _ =>
      Submodule.smul_mem_smul (h j) Submodule.mem_top

/-- A surjective semilinear map with the smallest possible kernel sends a basis to a basis. -/
theorem exists_basis {A k P M J : Type*} [CommRing A] [CommRing k] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module k M] {φ : A →+* k} [RingHomSurjective φ] (b : Module.Basis J A P)
    {π : P →ₛₗ[φ] M} (hπ : Function.Surjective π)
    (hk : ∀ v, π v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule A P)) :
    ∃ b' : Module.Basis J k M, ∀ j, b' j = π (b j) := by
  have key : ∀ a : J →₀ A, Finsupp.linearCombination k (π ∘ b) (a.mapRange φ (map_zero φ)) =
      π (Finsupp.linearCombination A b a) := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [Finsupp.mapRange_add (map_add φ), map_add, hf, hg, map_add, map_add]
    | single j c => simp
  have hb : Function.Bijective (Finsupp.linearCombination k (π ∘ b)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun m => ?_⟩
    · obtain ⟨a, rfl⟩ := Finsupp.mapRange_surjective φ (map_zero φ)
        (RingHomSurjective.is_surjective (σ := φ)) c
      rw [key, hk, mem_smul_top_iff b, b.repr_linearCombination] at hc
      exact Finsupp.ext hc
    · obtain ⟨v, rfl⟩ := hπ m
      exact ⟨_, (key (b.repr v)).trans (congrArg π (b.linearCombination_repr v))⟩
  exact ⟨.ofRepr (LinearEquiv.ofBijective _ hb).symm, fun j => by simp⟩

variable {I : Type} {D : Canon.CartanDatum I}

/-- A representation over a principal ideal domain specialises to the representations with the same
weight multiplicities, if these are isomorphic. -/
theorem isSpecialization_of_finrank {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    {p : Aˣ} (F : Canon.WeightRepresentation D.weightLattice p) (ε : A →+* ℂ) [RingHomSurjective ε]
    {r : ℂˣ} (hr : Units.map (ε : A →* ℂ) p = r) (W : Canon.WeightRepresentation D.weightLattice r)
    (hF : ∀ μ, Module.finrank A (F.weightSpace μ) = Module.finrank ℂ (W.weightSpace μ))
    (hW : ∀ U : Canon.WeightRepresentation D.weightLattice r,
      (∀ μ, Module.finrank ℂ (U.weightSpace μ) = Module.finrank ℂ (W.weightSpace μ)) →
        Nonempty (U ≅ W)) :
    (WeightRep.ofCanon F).IsSpecialization ε (WeightRep.ofCanon W) := by
  subst hr
  let := ε.toAlgebra
  obtain ⟨f⟩ := hW (F.baseChange ℂ) fun μ => (F.finrank_baseChangeWeightSpace ℂ μ).trans (hF μ)
  obtain ⟨φ, hE, hF', hw⟩ := exists_linearEquiv_of_iso f
  let b := Module.Free.chooseBasis A F.space
  let e := φ.symm.trans (Algebra.TensorProduct.basis ℂ b).repr
  let π : F.space →ₛₗ[ε] W.space :=
    { toFun := fun v => φ ((1 : ℂ) ⊗ₜ[A] v)
      map_add' := fun v w => by rw [tmul_add, map_add]
      map_smul' := fun a v => by
        rw [tmul_smul, ← algebraMap_smul ℂ a, map_smul]
        rfl }
  have he : ∀ v, e (π v) = (b.repr v).mapRange ε (map_zero ε) := fun v => by
    change (Algebra.TensorProduct.basis ℂ b).repr (φ.symm (φ ((1 : ℂ) ⊗ₜ[A] v))) = _
    rw [φ.symm_apply_apply, Algebra.TensorProduct.basis_repr_tmul, one_smul]
    rfl
  have hs : Function.Surjective π := fun m => by
    obtain ⟨a, ha⟩ := Finsupp.mapRange_surjective ε (map_zero ε)
      (RingHomSurjective.is_surjective (σ := ε)) (e m)
    exact ⟨b.repr.symm a, e.injective (by rw [he, LinearEquiv.apply_symm_apply, ha])⟩
  have hk : ∀ v, π v = 0 ↔ v ∈ RingHom.ker ε • (⊤ : Submodule A F.space) := fun v => by
    rw [← e.map_eq_zero_iff, he, mem_smul_top_iff b]
    exact DFunLike.ext_iff
  exact ⟨rfl, π, hs, hk, fun i v => hE i ((1 : ℂ) ⊗ₜ[A] v), fun i v => hF' i ((1 : ℂ) ⊗ₜ[A] v),
    fun x v hv => hw x _ (F.tmul_mem_baseChangeWeightSpace ℂ 1 hv)⟩

variable [DecidableEq I] {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]

/-- **Quantum deformations** of a module `V` of finite dimension at a complex parameter that is not
a root of unity. -/
theorem isQuantumDeformation_iff (hD : D.IsFiniteType) {q : ℂˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (W : Canon.WeightRepresentation D.weightLattice q) :
    Canon.WeightRepresentation.IsQuantumDeformation V W ↔
      Published3.QuantumGroup.IsQuantumDeformation (WeightRep.ofCanon W)
        (WeightRep.ofCanon (ofLieModule V hD)) := by
  have hq' : ∀ n : ℕ, 0 < n → q ^ n ≠ 1 := fun n hn => hq n hn.ne'
  constructor
  · intro h
    have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
    have hε : ∀ r : ℂˣ, Units.map (eval₂ (RingHom.id ℂ) r : ℂ[T;T⁻¹] →* ℂ) (isUnit_T 1).unit = r :=
      fun r => Units.ext (by simp)
    have hT : ∀ n : ℕ, 0 < n → (isUnit_T 1 : IsUnit (T 1 : ℂ[T;T⁻¹])).unit ^ n ≠ 1 :=
      fun n hn h => hq' n hn (by rw [← hε q, ← map_pow, h, map_one])
    obtain ⟨F, hF⟩ := exists_finrank_weightSpace_eq V hD hT (eval₂ (RingHom.id ℂ) 1)
      (congrArg Units.val (hε 1))
    have hgen : ∀ U : Canon.WeightRepresentation D.weightLattice (1 : ℂˣ),
        IsSingularlyGenerated U := fun U =>
      U.isSingularlyGenerated_of_retraction hD fun U' => U'.exists_retraction_one hD rfl
    have : Module.IsTorsionFree ℂ[T;T⁻¹] F.space := inferInstance
    have hfree : ∀ x, Module.Free ℂ[T;T⁻¹] (F.weightSpace x) := fun x => inferInstance
    refine ⟨WeightRep.ofCanon F, hfree,
      isSpecialization_of_finrank F _ (hε q) W
        (fun μ => (hF μ).trans (h.finrank_weightSpace μ).symm)
        fun U hU => nonempty_iso_of_finrank_eq hD hq' U W hU,
      isSpecialization_of_finrank F _ (hε 1) (ofLieModule V hD) hF fun U hU =>
        (hgen U).nonempty_iso hD (hgen _) hU⟩
  · rintro ⟨L, hL, ⟨-, π, h1, h2, -, -, h3⟩, ⟨-, π', h1', h2', -, -, h3'⟩⟩
    classical
    let b := L.isInternal.collectedBasis fun x => Module.Free.chooseBasis _ (L.weight x)
    obtain ⟨b₁, hb₁⟩ := exists_basis b h1 h2
    obtain ⟨b₂, hb₂⟩ := exists_basis b h1' h2'
    have : Module.Finite ℂ (WeightRep.ofCanon W).V := W.finite
    have := Module.Finite.finite_basis b₁
    have := Fintype.ofFinite (Σ x, Module.Free.ChooseBasisIndex ℂ[T;T⁻¹] (L.weight x))
    have hb := L.isInternal.collectedBasis_mem fun x => Module.Free.chooseBasis _ (L.weight x)
    refine isQuantumDeformation_of_finrank hD hq' fun μ => ?_
    have h4 := (finrank_eq_card_of_weightBasis W.weightSpace_indep b₁ Sigma.fst
      (fun j => hb₁ j ▸ h3 _ _ (hb j)) μ).2
    have h5 := (finrank_eq_card_of_weightBasis (ofLieModule V hD).weightSpace_indep b₂ Sigma.fst
      (fun j => hb₂ j ▸ h3' _ _ (hb j)) μ).2
    exact h4.trans h5.symm

end Published3.Links.QuantumDeformation
