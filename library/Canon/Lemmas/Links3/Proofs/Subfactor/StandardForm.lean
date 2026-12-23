import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Subfactor.Factor

/-!
# Subfactors without a Hilbert space in standard form

Some proofs about subfactors use II₁ factors `M` that carry a trace but no Hilbert space. This file
puts each subfactor `P ⊆ M` of this kind on the Hilbert space `L²(M)`: the left multiplications by
the elements of `P` and of `M` are two von Neumann algebras of type II₁. So statements about
inclusions of von Neumann algebras apply to all subfactors of this kind.

## Main results

* `Published3.Links.exists_vonNeumannAlgebra_leftMul`: the left multiplications by a subfactor.
* `Published3.Links.exists_standardForm`: the inclusion, with its trace.
-/

open scoped ComplexOrder InnerProductSpace

namespace Published3.Links

open Canon.FiniteVonNeumannAlgebra

universe u

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]

/-- The left multiplications by the elements of a subfactor form a von Neumann algebra. -/
theorem exists_vonNeumannAlgebra_leftMul (P : Canon.Subfactor M) :
    ∃ N : VonNeumannAlgebra (L2 M), ∀ T, T ∈ N ↔ ∃ x ∈ P, leftMul x = T := by
  let S : StarSubalgebra ℂ (L2 M →L[ℂ] L2 M) := P.toStarSubalgebra.map leftMul
  have hS : ∀ T, T ∈ S ↔ ∃ x ∈ P, leftMul x = T := fun T => StarSubalgebra.mem_map
  refine ⟨⟨S, Set.Subset.antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer⟩, hS⟩
  have hcomm : ∀ R : L2 M →L[ℂ] L2 M, (∀ x ∈ P, leftMul x * R = R * leftMul x) → R * T = T * R :=
    fun R hR => hT R fun _ h => by
      obtain ⟨x, hx, rfl⟩ := (hS _).1 h
      exact hR x hx
  obtain ⟨m, rfl⟩ := exists_leftMul_eq fun a =>
    (hcomm (rightMul a) fun x _ => leftMul_comp_rightMul x a).symm
  refine (hS _).2 ⟨m, ?_, rfl⟩
  have h := congrArg (fun R : L2 M →L[ℂ] L2 M => R (toL2 1))
    (hcomm P.jonesProjection fun x hx => (P.jonesProjection_mul_leftMul ⟨x, hx⟩).symm)
  have h1 : P.jonesProjection (toL2 m) = toL2 m := by
    simpa [P.jonesProjection_toL2_one] using h
  exact toL2_injective ((P.jonesProjection_toL2 m).symm.trans h1) ▸ (P.condExp m).2

/-- **Standard form.** Each subfactor `P ⊆ M` is a copy of an inclusion of factors of type II₁ on
the Hilbert space `L²(M)`, traces included. -/
theorem exists_standardForm (P : Canon.Subfactor M) :
    ∃ (N₀ M₀ : VonNeumannAlgebra (L2 M)) (τ : (L2 M →L[ℂ] L2 M) → ℂ)
      (θ : M ≃⋆ₐ[ℂ] M₀.toStarSubalgebra), N₀.IsIIOneFactor ∧ M₀.IsIIOneFactor ∧ N₀ ≤ M₀ ∧
        M₀.IsTrace τ ∧ (∀ x, tr x = τ (θ x)) ∧ ∀ x, (θ x : L2 M →L[ℂ] L2 M) ∈ N₀ ↔ x ∈ P := by
  let τ : (L2 M →L[ℂ] L2 M) → ℂ := fun T => ⟪toL2 1, T (toL2 1)⟫_ℂ
  have hτ : ∀ x : M, τ (leftMul x) = tr x := fun x => by simp [τ, inner_toL2]
  have key : ∀ Q : Canon.Subfactor M, ∃ N : VonNeumannAlgebra (L2 M),
      (∀ T, T ∈ N ↔ ∃ x ∈ Q, leftMul x = T) ∧ N.IsIIOneFactor ∧ N.IsTrace τ := by
    intro Q
    obtain ⟨N, hN⟩ := exists_vonNeumannAlgebra_leftMul Q
    have htr : N.IsTrace τ := by
      refine ⟨⟨Pi.single 0 (toL2 1), ?_, fun T _ => ?_⟩, ?_, fun S hS T hT => ?_, fun T hT h => ?_⟩
      · refine summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset fun n hn => ?_)
        by_contra h0
        exact hn (by simp [Pi.single_eq_of_ne (show n ≠ 0 from h0)])
      · rw [tsum_eq_single 0 fun n hn => by rw [Pi.single_eq_of_ne hn, inner_zero_left],
          Pi.single_eq_same]
      · rw [← map_one leftMul, hτ, tr_one]
      · obtain ⟨x, -, rfl⟩ := (hN S).1 hS
        obtain ⟨y, -, rfl⟩ := (hN T).1 hT
        rw [← map_mul, ← map_mul, hτ, hτ, tr_mul_comm]
      · obtain ⟨x, -, rfl⟩ := (hN T).1 hT
        rw [← map_star, ← map_mul, hτ] at h
        by_contra h0
        exact (tr_star_mul_self_pos x fun hx => h0 (by rw [hx, map_zero])).ne' h
    refine ⟨N, hN, ⟨fun z hz hz' => ?_, fun h => ?_, τ, htr⟩, htr⟩
    · obtain ⟨x, hx, rfl⟩ := (hN z).1 hz
      have hc : (⟨x, hx⟩ : Q) ∈ Set.center Q := Semigroup.mem_center_iff.2 fun y =>
        Subtype.ext (leftMul_injective (by
          simpa using VonNeumannAlgebra.mem_commutant_iff.1 hz' _ ((hN _).2 ⟨y, y.2, rfl⟩)))
      rw [Canon.IIOneFactor.center_eq] at hc
      obtain ⟨c, hc⟩ := hc
      obtain rfl : c • (1 : M) = x := by
        simpa [Algebra.algebraMap_eq_smul_one] using congrArg Subtype.val hc
      exact ⟨c, by rw [map_smul, map_one]⟩
    · refine Canon.IIOneFactor.not_finiteDimensional (M := Q) ?_
      let f : Q →ₗ[ℂ] N.toStarSubalgebra :=
        { toFun := fun x => ⟨leftMul (x : M), (hN _).2 ⟨x, x.2, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add leftMul (x : M) y)
          map_smul' := fun c x => Subtype.ext (map_smul leftMul c (x : M)) }
      exact Module.Finite.of_injective f fun x y hxy =>
        Subtype.ext (leftMul_injective (congrArg Subtype.val hxy))
  obtain ⟨N₀, hN, hN₀, -⟩ := key P
  obtain ⟨M₀, hM, hM₀, htr⟩ := key (.self M)
  let θ : M ≃⋆ₐ[ℂ] M₀.toStarSubalgebra := StarAlgEquiv.ofBijective
    (leftMul.codRestrict M₀.toStarSubalgebra fun x => (hM _).2 ⟨x, trivial, rfl⟩)
    ⟨fun x y hxy => leftMul_injective (congrArg Subtype.val hxy), fun y => by
      obtain ⟨x, -, hx⟩ := (hM _).1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨N₀, M₀, τ, θ, hN₀, hM₀, fun T hT => ?_, htr, fun x => (hτ x).symm, fun x => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (hN T).1 hT
    exact (hM _).2 ⟨x, trivial, rfl⟩
  · refine (hN _).trans ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
    exact leftMul_injective hyx ▸ hy

end Published3.Links
