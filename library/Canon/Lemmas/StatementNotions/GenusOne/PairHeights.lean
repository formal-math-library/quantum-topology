/-
The heights of the fixed points of the twist by a commuting pair, over the base ring.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseMap
import Canon.Lemmas.StatementNotions.GenusOne.GenericPairs
import Canon.Lemmas.StatementNotions.GenusOne.GroupDimension
import Canon.Lemmas.StatementNotions.GenusOne.TwistHeight

/-!
# The heights of the fixed points over the base ring

The base ring `R` of a covering group maps to the functions `S` near a commuting pair. The twist of
`S` is trivial where it is trivial on `R`, and those points have at least the codimension
`2 ℓ(w₀) + rank M - rank Λᵛ`, where `v` is the element of the Weyl group; the zeros of a generic
function on them have one more.

## Main results

* `StatementNotions.GenusOne.map_mem_classFunctions`: class functions on a covering group.
* `StatementNotions.GenusOne.exists_forall_le_height`: **the heights.**
-/

open AddMonoidAlgebra AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open IsLocalRing Module QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum SatakeCategory
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

/-- The pullback of a class function along a homomorphism of groups is a class function. -/
theorem map_mem_classFunctions {k H H' : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] (φ : H →ₐc[k] H') {a : H} (ha : a ∈ classFunctions k H) :
    φ a ∈ classFunctions k H' :=
  mem_classFunctions.2 fun g => (apply_pointConjugation φ g a).symm.trans
    (congrArg φ (mem_classFunctions.1 ha _))

variable {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M}

/-- **The heights of the fixed points of the twist** by a commuting pair, over the base ring. -/
theorem exists_forall_le_height
    -- the covering group
    (hC : G'.cartan = G.cartan) {f : Λ →+ M} (hroot : ∀ i, f (G.root i) = G'.root i)
    (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    (hG' : ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i) {N : ℕ} (hN : 0 < N)
    (hM : ∀ y, N • y ∈ f.range)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {φ' : ClassicalFunctions G' →ₐc[ℂ] AddMonoidAlgebra ℂ M} (hφ' : IsWeightTorus G' φ')
    {ι : ClassicalFunctions G →ₐc[ℂ] ClassicalFunctions G'}
    (hφι : ∀ a, φ' (ι a) = mapDomain f (φ₀ a)) {Δ : ClassicalFunctions G}
    (hΔ : IsDiscriminant φ₀ Δ) {w : List I} (hw : G'.cartan.IsLongestWord w)
    {W : Subgroup (M ≃ₗ[ℤ] M)} (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection))
    -- the element of the Weyl group
    {s : Multiplicative M →* ℂˣ} {v : Λ ≃ₗ[ℤ] Λ}
    (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v) {v' : M ≃ₗ[ℤ] M}
    (hv' : ∀ x, v' (f x) = f (v x))
    -- the functions near the pair, and their twist
    {S : Type} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra ℂ S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S]
    {x y u : Points ℂ (ClassicalFunctions G) S}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hu : IsLowerFactor (maximalIdeal S) (x * y * x⁻¹ * y⁻¹) u) {ψ : S ≃ₐ[ℂ] S}
    (hψ : x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹)
    (hJ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun a => ψ (x.hom a) - x.hom a))
    (hrel : (relationIdeal (ClassicalFunctions G) 1).map (algebraMap _ S) ≤
      Ideal.span (Set.range fun a => ψ (x.hom a) - x.hom a))
    -- the base ring
    {R : Type} [CommRing R] [Algebra (ClassicalFunctions G') R] [Algebra (stableGerms W s) R]
    [Algebra R S] {m : ℕ}
    (hcl : ∀ b : torusInvariants ℂ W, ∀ a ∈ classFunctions ℂ (ClassicalFunctions G'), φ' a = b →
      algebraMap (stableGerms W s) R (expandInvariants W s m b) =
        algebraMap (ClassicalFunctions G') R a)
    (hxS : ∀ a, algebraMap R S (algebraMap _ R (ι a)) = x.hom a)
    (hψv : ∀ b b' : stableGerms W s, (b' : torusGerm ℂ M) = v' • (b : torusGerm ℂ M) →
      ψ (algebraMap R S (algebraMap _ R b)) = algebraMap R S (algebraMap _ R b'))
    -- the function
    {g : FramedRing (ClassicalFunctions G) 1} (hg : IsGeneric Δ g) :
    (∀ s, ψ s - s ∈
      Ideal.span (Set.range fun r => ψ (algebraMap R S r) - algebraMap R S r)) ∧
    ∃ n, 2 * w.length + finrank ℤ M ≤
        n + finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ∧
      ∀ Q : Ideal S, Q.IsPrime → (∀ r, ψ (algebraMap R S r) - algebraMap R S r ∈ Q) →
        n ≤ Q.height ∧ (algebraMap _ S g ∈ Q → (n + 1 : ℕ) ≤ Q.height) := by
  have hlM : finrank ℤ M ≤ finrank ℤ Λ := by
    have h1 : Function.Injective (LinearMap.lsmul ℤ M N) := fun a b hab =>
      (smul_right_injective M (Nat.cast_ne_zero.2 hN.ne' : (N : ℤ) ≠ 0)) hab
    let h : M →ₗ[ℤ] LinearMap.range f.toIntLinearMap :=
      (LinearMap.lsmul ℤ M N).codRestrict _ fun y => by
        obtain ⟨x, hx⟩ := hM y
        exact ⟨x, hx.trans (natCast_zsmul y N).symm⟩
    have h2 : Function.Injective h := fun a b hab => h1 (congrArg Subtype.val hab)
    exact (LinearMap.finrank_le_finrank_of_injective h2).trans (LinearMap.finrank_range_le _)
  have hker : finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ≤ finrank ℤ Λ :=
    Submodule.finrank_le _
  have hdim := finrank_lieAlgebra_classicalFunctions G (hC ▸ hw)
  have hxy : (commutatorProduct (universalPoint (ClassicalFunctions G) 1)).map
      (IsScalarTower.toAlgHom ℂ _ S) = x * y * x⁻¹ * y⁻¹ := by
    simp [commutatorProduct, commutatorElement_def, hx, hy]
  refine ⟨fun a => Ideal.span_mono ?_ (hJ a),
    2 * w.length + finrank ℤ Λ - finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)), by omega,
    fun Q _ hQ => ?_⟩
  · exact Set.range_subset_iff.2 fun a => ⟨algebraMap _ R (ι a), by simp only [hxS]⟩
  · refine le_height_of_forall_twist_sub_mem hC hroot hcoroot hG' hφ₀.surjective hΔ.mem
      (fun τ hτ => ?_) hv hv' hW hx hy (hxy ▸ hu) hψ hJ hrel
      (h := (algebraMap R S).comp (algebraMap (stableGerms W s) R)) (m := m) (fun c hc => ?_) hψv
      (by omega) hg fun a => ?_
    · by_contra h
      push Not at h
      exact (hΔ.apply_ne_zero_iff τ).2 h hτ
    · have h1 := map_mem_classFunctions ι hc
      refine ⟨⟨φ' (ι c), (hφ'.map_classFunctions hW).le ⟨_, h1, rfl⟩⟩, hφι c, ?_⟩
      exact (congrArg (algebraMap R S) (hcl _ _ h1 rfl)).trans (hxS c)
    · have h1 := hQ (algebraMap _ R (ι a))
      rwa [hxS] at h1

end StatementNotions.GenusOne
