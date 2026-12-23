/-
The intersection of the framed Lagrangians as orbits of a small group.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CountChain
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.TupleArray

/-!
# The intersection of the framed Lagrangians as orbits

The fundamental group of a space with a marked Heegaard splitting is a quotient of a free group of
finite rank, so the regularity hypotheses on it, which may live in any universe, move to a
countable group in `Type`.  The intersection of the two framed Lagrangians is then a disjoint
union of open and closed copies of conjugacy orbits of that group, as many as the characters.

## Main results

* `FarTopology.SkeinFloer.exists_intersection_orbits`
-/

open Set Topology Manifold3 CharacterVariety AlgebraicTopology Matrix TrivSqZeroExt
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

/-- The rank of the commutator map is unchanged by conjugation and by reading the representation
through a surjective homomorphism. -/
theorem finrank_range_commutatorMap_comp {G H : Type*} [Group G] [Group H] (f : H →* G)
    (hf : Function.Surjective f) (P : SL(2, ℂ)) (ρ : G →* SL(2, ℂ)) :
    Module.finrank ℂ (LinearMap.range (commutatorMap ((conjRep P ρ).comp f))) =
      Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q = (P⁻¹ : SL(2, ℂ)).1 := ⟨_, rfl⟩
  have hQP : Q * P.1 = 1 := hQ ▸ congrArg Subtype.val (inv_mul_cancel P)
  have hPQ : P.1 * Q = 1 := hQ ▸ congrArg Subtype.val (mul_inv_cancel P)
  let c : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearEquiv.ofLinearMap (LinearMap.mulLeft ℂ P.1 ∘ₗ LinearMap.mulRight ℂ Q)
      (LinearMap.mulLeft ℂ Q ∘ₗ LinearMap.mulRight ℂ P.1)
      (LinearMap.ext fun A => show P.1 * (Q * (A * P.1) * Q) = A by
        rw [Matrix.mul_assoc Q, Matrix.mul_assoc A, hPQ, Matrix.mul_one, ← Matrix.mul_assoc, hPQ,
          Matrix.one_mul])
      (LinearMap.ext fun A => show Q * (P.1 * (A * Q) * P.1) = A by
        rw [Matrix.mul_assoc P.1, Matrix.mul_assoc A, hQP, Matrix.mul_one, ← Matrix.mul_assoc, hQP,
          Matrix.one_mul])
  have hker : LinearMap.ker (commutatorMap ((conjRep P ρ).comp f)) =
      (LinearMap.ker (commutatorMap ρ)).map (c : _ →ₗ[ℂ] _) := by
    ext A
    rw [Submodule.mem_map_equiv, mem_ker_commutatorMap, mem_ker_commutatorMap,
      hf.forall (p := fun g => c.symm A * (ρ g).1 = (ρ g).1 * c.symm A)]
    refine forall_congr' fun b => ?_
    have hv : ((conjRep P ρ).comp f b).1 = P.1 * (ρ (f b)).1 * Q := hQ ▸ rfl
    rw [hv, show c.symm A = Q * (A * P.1) from rfl]
    constructor <;> intro h
    · have h' := congrArg (fun B => Q * (B * P.1)) h
      simp only [Matrix.mul_assoc, hQP, Matrix.mul_one] at h' ⊢
      rw [h', ← Matrix.mul_assoc Q P.1, hQP, Matrix.one_mul]
    · have h' := congrArg (fun B => P.1 * (B * Q)) h
      simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one] at h' ⊢
      rw [← Matrix.mul_assoc P.1 Q, hPQ, Matrix.one_mul] at h'
      exact h'
  have h₁ := LinearMap.finrank_range_add_finrank_ker (commutatorMap ρ)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (commutatorMap ((conjRep P ρ).comp f))
  rw [hker, c.finrank_map_eq] at h₂
  omega

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}

/-- **The orbits in the intersection.** A countable group `Γ` in `Type` with diagonalisable
reducible representations, and as many clopen pieces of the intersection as there are characters,
each homeomorphic to an orbit of `Γ` with the same dimension of coboundaries. -/
theorem exists_intersection_orbits (h : IsHeegaardSplitting g U₀ U₁)
    (μ : SplittingMarking g U₀ U₁)
    (hd : ∀ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0)
    (hrig : ∀ (ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y μ.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A)
    [Finite (CharRing ℂ (FundamentalGroup Y μ.base.1) →ₐ[ℂ] ℂ)] :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : Type) (_ : Finite ι)
      (ρ : ι → Γ →* SL(2, ℂ)) (Z : ι → Set μ.framedPair.intersection),
      (∀ τ : Γ →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
        ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0) ∧
      Nat.card ι = (characterSet (FundamentalGroup Y μ.base.1)).ncard ∧
      (∀ i, IsClopen (Z i)) ∧ (Pairwise fun i j => Disjoint (Z i) (Z j)) ∧
      (∀ x, ∃ i, x ∈ Z i) ∧
      (∀ i, ∀ x ∈ Z i, ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
        (∀ s, matrixAt x.1 s = (η (Splitting.surfaceToSpace U₀ U₁ μ.base
          (μ.surfaceGroup (PresentedGroup.of s)))).1) →
          Module.finrank ℂ (LinearMap.range (commutatorMap η)) =
            Module.finrank ℂ (LinearMap.range (commutatorMap (ρ i)))) ∧
      ∀ i, Nonempty (@Homeomorph (Z i) (conjOrbit (ρ i)) inferInstance
        (TopologicalSpace.induced Subtype.val (repTopology Γ))) := by
  let f : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup Y μ.base.1 := FreeGroup.lift fun s =>
    Splitting.surfaceToSpace U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s))
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure,
      Splitting.closure_range_surfaceToSpace h μ.closure_range_generators]
  let Γ := FreeGroup (Fin g ⊕ Fin g) ⧸ f.ker
  let e : Γ ≃* FundamentalGroup Y μ.base.1 := QuotientGroup.quotientKerEquivOfSurjective f hf
  let _ := repTopology Γ
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  let φ : (FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) ≃ₜ (Γ →* SL(2, ℂ)) :=
    { toFun := fun ρ => ρ.comp e.toMonoidHom
      invFun := fun σ => σ.comp e.symm.toMonoidHom
      left_inv := fun ρ => MonoidHom.ext fun γ => by simp
      right_inv := fun σ => MonoidHom.ext fun a => by simp
      continuous_toFun :=
        continuous_induced_rng.2 (continuous_pi fun a => continuous_apply_repTopology (e a))
      continuous_invFun :=
        continuous_induced_rng.2 (continuous_pi fun γ => continuous_apply_repTopology (e.symm γ)) }
  have hinj : Function.Injective
      fun (χ : FundamentalGroup Y μ.base.1 → ℂ) => χ ∘ e :=
    e.surjective.injective_comp_right
  have hset : characterSet Γ = (fun χ => χ ∘ e) '' characterSet (FundamentalGroup Y μ.base.1) := by
    refine Subset.antisymm ?_ (image_subset_iff.2 ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨φ.symm σ, rfl⟩, funext fun a => by simp [φ, character]⟩
    · rintro _ ⟨σ, rfl⟩
      exact ⟨φ σ, rfl⟩
  have hfin₀ : (characterSet (FundamentalGroup Y μ.base.1)).Finite :=
    Set.finite_coe_iff.1 (characterPointsEquiv.finite_iff.1 inferInstance)
  have hfin : Finite (CharRing ℂ Γ →ₐ[ℂ] ℂ) :=
    characterPointsEquiv.finite_iff.2 (hset ▸ (hfin₀.image _).to_subtype)
  have hdΓ : ∀ τ : Γ →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0 := by
    rintro τ ⟨v, hv, hev⟩
    obtain ⟨P, hP⟩ := hd (φ.symm τ) ⟨v, hv, fun γ => hev (e.symm γ)⟩
    exact ⟨P, fun a => by simpa [φ] using hP (e a)⟩
  have hrigΓ : ∀ (ρ : Γ →* SL(2, ℂ)) (σ : Γ →* SL(2, DualNumber ℂ)),
      (∀ a, (σ a).1.map fst = (ρ a).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ a, (σ a).1.map snd = A * (ρ a).1 - (ρ a).1 * A := by
    intro ρ σ hσ
    obtain ⟨A, hA, hA'⟩ := hrig (φ.symm ρ) (σ.comp e.symm.toMonoidHom) fun γ => hσ (e.symm γ)
    exact ⟨A, hA, fun a => by simpa [φ] using hA' (e a)⟩
  obtain ⟨ι, _, ρ, hcard, hemb, hdis, hcov, -⟩ :=
    exists_orbit_decomposition hdΓ hrigΓ ℂ (isUnit_iff_ne_zero.2 two_ne_zero)
  obtain ⟨-, E, hE⟩ := exists_homeomorph_intersection μ h
  let ψ : (Γ →* SL(2, ℂ)) ≃ₜ μ.framedPair.intersection := φ.symm.trans E
  have hcl : ∀ i, IsClopen (conjOrbit (ρ i)) := fun i =>
    isClopen_conjOrbit_of_diagonalisable hdΓ _
  refine ⟨Γ, inferInstance, Quotient.countable, ι, inferInstance, ρ,
    fun i => ψ '' conjOrbit (ρ i), hdΓ,
    by rw [hcard, hset, ncard_image_of_injective _ hinj],
    fun i => ⟨ψ.isClosed_image.2 (hcl i).1, ψ.isOpen_image.2 (hcl i).2⟩,
    fun i j hij => (disjoint_image_iff ψ.injective).2 (hdis hij),
    fun x => (hcov (ψ.symm x)).imp fun i hi => ⟨_, hi, ψ.apply_symm_apply x⟩, ?_,
    fun i => ⟨(ψ.image _).symm⟩⟩
  rintro i _ ⟨η, ⟨A, rfl⟩, rfl⟩ τ hτ
  have hτE : E τ = E (φ.symm (conjRep A (ρ i))) := Subtype.ext (funext fun s => by
    have h1 := hE τ s
    rw [← hτ s] at h1
    exact h1)
  rw [E.injective hτE,
    ← finrank_range_commutatorMap_comp e.symm.toMonoidHom e.symm.surjective A (ρ i)]
  rfl

end FarTopology.SkeinFloer

end
