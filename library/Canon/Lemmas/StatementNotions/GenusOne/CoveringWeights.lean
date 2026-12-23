/-
Irreducible representations of a reductive group as representations of a covering group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalCell
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeyl
import Canon.Lemmas.StatementNotions.GenusOne.EtaleCovering
import Canon.Lemmas.StatementNotions.GenusOne.HighestWeightMatrix

/-!
# Dominant weights of a group, for a covering group

Lemmas only.  The irreducible representation of a dominant weight of a reductive group is also a
representation of a covering group.

## Main results

* `FDComod.IsComatrix.map_bialgHom`: images of matrices of comodules.
* `StatementNotions.GenusOne.IsWeightTorus.nonempty_rootDecomposition`: the root decomposition of a
  classical group for a given torus of the weights.
* `StatementNotions.GenusOne.forall_coroot'_of_covering`: general fixed weights.
* `StatementNotions.GenusOne.exists_covering_comatrix`: the matrix of a dominant weight.
-/

noncomputable section

open ChainFactorization HopfAlgebra QuantumGroup ShortProofs.GoodLocus
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)
open scoped TensorProduct

/-- A homomorphism of bialgebras maps the matrix of a comodule to such a matrix. -/
theorem FDComod.IsComatrix.map_bialgHom {k A B : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] {d : ℕ} {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c)
    (f : A →ₐc[k] B) : IsComatrix (k := k) fun i j => f (c i j) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [← CoalgHomClass.map_comp_comul_apply, hc.1, map_sum]
    rfl
  · rw [CoalgHomClass.counit_comp_apply, hc.2]

/-- An injective homomorphism keeps families independent. -/
private theorem LinearIndependent.comp_bialgHom {k A B ι : Type*} [Field k] [CommRing A]
    [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {v : ι → A} (hv : LinearIndependent k v)
    {f : A →ₐc[k] B} (hf : Function.Injective f) : LinearIndependent k fun i => f (v i) :=
  hv.map' (f : A →ₐ[k] B).toLinearMap (LinearMap.ker_eq_bot.2 hf)

namespace StatementNotions.GenusOne

/-- A classical group has a root decomposition for the torus of the weights. -/
theorem IsWeightTorus.nonempty_rootDecomposition {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ) :
    Nonempty (RootDecomposition φ (rootDatum G)) := by
  obtain ⟨φ', hφ', F⟩ := exists_classicalRootDecomposition G
  have h : φ = φ' := DFunLike.ext _ _ fun a => LinearMap.mem_eqLocus.1 (mem_of_weightBasis
    (LinearMap.eqLocus (φ : _ →ₗ[ℂ] AddMonoidAlgebra ℂ Λ) (φ' : _ →ₗ[ℂ] AddMonoidAlgebra ℂ Λ))
      (fun V hV n e w he i j => LinearMap.mem_eqLocus.2
        ((hφ V hV _ _ _ (he j)).trans (hφ' V hV _ _ _ (he j)).symm)) a)
  exact h ▸ F

/-- **Fixed weights of a covering group**: if a weight of a group is orthogonal to no root with the
value `1` at a point, and only to those roots to which all weights that `v` fixes are orthogonal,
then this is so for the covering group, too. -/
theorem forall_coroot'_of_covering {I : Type*} [Fintype I] [DecidableEq I] {Λ M : Type*}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M}
    (hC : G'.cartan = G.cartan) {f : Λ →+ M} (hf : Function.Injective f)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    {N : ℕ} (hN : 0 < N) (hM : ∀ y, N • y ∈ f.range) {v : Λ ≃ₗ[ℤ] Λ} {v' : M ≃ₗ[ℤ] M}
    (hv : ∀ x, v' (f x) = f (v x)) {s : Multiplicative M →* ℂˣ} {μ : Λ}
    (h : ∀ β, s (ofAdd (f ((rootDatum G).root β))) = 1 → (rootDatum G).coroot' β μ ≠ 0)
    (h' : ∀ β, (rootDatum G).coroot' β μ = 0 → ∀ m, v m = m → (rootDatum G).coroot' β m = 0) :
    (∀ β, s (ofAdd ((rootDatum G').root β)) = 1 → (rootDatum G').coroot' β (f μ) ≠ 0) ∧
      ∀ β, (rootDatum G').coroot' β (f μ) = 0 → ∀ m, v' m = m → (rootDatum G').coroot' β m = 0 := by
  obtain ⟨e, he⟩ := exists_equiv_forall_root_eq hC hroot hcoroot
  refine ⟨fun β hβ => ?_, fun β hβ m hm => ?_⟩ <;> obtain ⟨β, rfl⟩ := e.surjective β
  · rw [(he β).2]
    exact h β ((he β).1 ▸ hβ)
  · obtain ⟨x, hx⟩ := hM m
    rw [(he β).2] at hβ
    have h1 : v x = x := hf (by rw [← hv, hx, map_nsmul, hm])
    have h2 := h' β hβ x h1
    rw [← (he β).2, hx, map_nsmul, nsmul_eq_mul, mul_eq_zero] at h2
    exact h2.resolve_left (Nat.cast_ne_zero.2 hN.ne')

/-- **Dominant weights of a group and of a covering group**: the matrix of an irreducible
representation of a group, and its image for the covering group. -/
theorem exists_covering_comatrix {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {f : Λ →+ M}
    (hroot : ∀ i, f (G.root i) = G'.root i)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (F : RootDecomposition φ (rootDatum G))
    {φ' : ClassicalFunctions G' →ₐc[ℂ] AddMonoidAlgebra ℂ M}
    {ι : ClassicalFunctions G →ₐc[ℂ] ClassicalFunctions G'} (hι : Function.Injective ι)
    (hφ : ∀ a, φ' (ι a) = AddMonoidAlgebra.mapDomain f (φ a)) {r : Module.Dual ℤ M}
    (hr : ∀ i, (base G').IsPos i → 0 < (rootDatum G').root' i r) {μ : Λ}
    (hμ : ∀ i, 0 ≤ G.coroot i μ) :
    ∃ (N : ℕ) (c : Fin N → Fin N → ClassicalFunctions G) (χ : Fin N → Λ) (i₀ : Fin N),
      FDComod.IsComatrix (k := ℂ) c ∧ χ i₀ = μ ∧
      FDComod.IsComatrix (k := ℂ) (fun i j => ι (c i j)) ∧
      (∀ i j, φ' (ι (c i j)) = if i = j then AddMonoidAlgebra.single (f (χ i)) 1 else 0) ∧
      (∀ i ≠ i₀, (rootDatum G').toLinearMap (f (χ i)) r <
        (rootDatum G').toLinearMap (f (χ i₀)) r) ∧
      ∀ i, LinearIndependent ℂ fun j => ι (c i j) := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  let r' : Module.Dual ℤ Λ := r ∘ₗ f.toIntLinearMap
  have h0 (i) (hi : i ∈ (base G).support) : 0 < (rootDatum G).root' i r' := by
    obtain ⟨j, hj⟩ := (CommutingPairs.simpleEquiv G).surjective ⟨i, hi⟩
    have h := hr _ (RootPairing.Base.isPos_of_mem_support (CommutingPairs.simpleEquiv G' j).2)
    have h1 : (rootDatum G).root i = G.root j := by rw [← CommutingPairs.root_simpleEquiv, hj]
    refine h.trans_eq ?_
    change r ((rootDatum G').root _) = r (f ((rootDatum G).root i))
    rw [CommutingPairs.root_simpleEquiv, h1, hroot]
  have hr' (i) (hi : (base G).IsPos i) : 0 < (rootDatum G).root' i r' := by
    refine hi.induction_on_add (p := fun i => 0 < (rootDatum G).root' i r') h0
      fun i j l h hi hj => ?_
    change 0 < r' ((rootDatum G).root l)
    rw [h, map_add]
    exact add_pos hi (h0 j hj)
  have hμ' (i) (hi : i ∈ (base G).support) : 0 ≤ (rootDatum G).coroot' i μ := by
    obtain ⟨j, hj⟩ := (CommutingPairs.simpleEquiv G).surjective ⟨i, hi⟩
    have h : (rootDatum G).coroot i = (G.coroot j).toIntLinearMap := by
      rw [← CommutingPairs.coroot_simpleEquiv, hj]
    exact (hμ j).trans_eq (LinearMap.congr_fun h μ).symm
  obtain ⟨N, c, χ, i₀, h1, h2, h3, h4, h5⟩ := exists_comatrix_of_dominant F hr' hμ'
  refine ⟨N, c, χ, i₀, h1, h3, h1.map_bialgHom ι, fun i j => ?_, fun i hi => ?_, fun i => ?_⟩
  · rw [hφ, h2]
    split_ifs
    · rw [AddMonoidAlgebra.mapDomain_single]
    · rw [AddMonoidAlgebra.mapDomain_zero]
  · rw [h3]
    exact h4 i hi
  · exact (h5 i).comp_bialgHom hι

end StatementNotions.GenusOne
