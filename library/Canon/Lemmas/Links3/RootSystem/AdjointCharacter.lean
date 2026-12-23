/-
The formal character of the adjoint module of a semisimple Lie algebra.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Canon.Lemmas.FurtherNotions.FusionRing.Data
import Canon.Lemmas.RootSystem.MarkTwoThree
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis

/-!
# The adjoint module and the roots of a Cartan datum

Let `L` be a semisimple Lie algebra with a Cartan subalgebra `H` and a base `b` of its roots, and
let `C` be a Cartan datum with the same Cartan matrix.  The weights of `C`, given by their
coordinates in the fundamental weights, are linear forms on `H`; let `ω` be this map.

## Main results

* `formalCharacter_adjoint`: the formal character of the adjoint module of `L` is the image under
  `ω` of the rank times `e^0` plus the sum of the `e^β` over the roots `β` of `C`.
* `weylCharacter_toWeight_highestRoot`: for an indecomposable datum of finite type this sum is the
  Weyl character of the highest root.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.IsKilling LieModule Module UniversalEnvelopingAlgebra QuantumGroup

namespace Published3.Links.AdjointCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A linear form with a non-zero root space is zero or a root. -/
theorem eq_zero_or_exists_root_eq {ν : Dual K H} (hν : rootSpace H (ν : H → K) ≠ ⊥) :
    ν = 0 ∨ ∃ α : H.root, (rootSystem H).root α = ν := by
  refine or_iff_not_imp_left.2 fun h => ⟨⟨⟨ν, hν⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩,
    rfl⟩
  exact fun h0 => h (LinearMap.ext (congrFun h0))

section Adjoint

variable [Module (UniversalEnvelopingAlgebra K L) L]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) L]
  (hL : ∀ x v : L, ι K x • v = ⁅x, v⁆)
include hL

/-- The weight spaces of the adjoint module are the root spaces. -/
theorem weightSpace_eq_rootSpace (ν : Dual K H) :
    formalCharacter.weightSpace H L ν = (rootSpace H (ν : H → K)).toSubmodule := by
  ext v
  rw [formalCharacter.mem_weightSpace_iff, LieSubmodule.mem_toSubmodule]
  refine ⟨fun h => weightSpace_le_genWeightSpace L _ ((mem_weightSpace _ _).2 fun x => ?_),
    fun h x => ?_⟩
  · exact (hL x v).symm.trans (h x)
  · exact (hL x v).trans (lie_eq_smul_of_mem_rootSpace h x)

/-- The coefficients of the formal character of the adjoint module are the dimensions of the root
spaces. -/
theorem coeff_formalCharacter_adjoint (ν : Dual K H) :
    (formalCharacter H L).coeff ν = finrank K (rootSpace H (ν : H → K)) := by
  rw [coeff_formalCharacter, weightSpace_eq_rootSpace hL]
  rfl

variable {b : (rootSystem H).Base} {I : Type*} [Fintype I] {e : I ≃ ↥b.support}
  {C : CartanDatum I} {ω : (I → ℤ) →+ Dual K H}
  (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
  (hC : ∀ i i', (rootSystem H).pairing (e i' : H.root) (e i : H.root) = (C.cartan i i' : K))
include hω hC

/-- The formal character of the adjoint module is the rank times `e^0` plus the sum of the `e^β`
over the roots `β`. -/
theorem formalCharacter_adjoint :
    formalCharacter H L = AddMonoidAlgebra.mapDomain ω
      (AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) +
        ∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)) := by
  classical
  have hinj := weightHom_toWeight_injective hω hC
  have hfin : C.roots.Finite := by
    refine Set.Finite.of_finite_image (f := fun β => ω (C.toWeight β))
      ((Set.finite_range fun α : H.root => (rootSystem H).root α).subset ?_) hinj.injOn
    rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨α, hα⟩ := exists_root_eq_weightHom hω hC hβ
    exact ⟨α, hα.symm⟩
  have hmap : ∀ F : AddMonoidAlgebra ℤ (I → ℤ), AddMonoidAlgebra.mapDomain ω F =
      AddMonoidAlgebra.mapDomainRingHom ℤ ω F := fun _ => rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hmap, map_add, map_sum]
  simp only [← hmap, AddMonoidAlgebra.mapDomain_single, map_zero]
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  rw [coeff_formalCharacter_adjoint hL, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.add_apply, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : ∀ β ∈ hfin.toFinset, ω (C.toWeight β) ≠ 0 := fun β hβ h0 => by
    obtain ⟨α, hα⟩ := exists_root_eq_weightHom hω hC (hfin.mem_toFinset.1 hβ)
    exact (rootSystem H).ne_zero α (hα.symm.trans h0)
  rcases eq_or_ne 0 ν with rfl | hν
  · have hcard : finrank K (rootSpace H ((0 : Dual K H) : H → K)) = Fintype.card I := by
      have h1 : (rootSpace H ((0 : Dual K H) : H → K)).toSubmodule = H.toSubmodule := by
        rw [show ((0 : Dual K H) : H → K) = 0 from rfl, rootSpace_zero_eq,
          LieSubalgebra.coe_toLieSubmodule]
      have h2 : finrank K H = Fintype.card I := by
        rw [finrank_eq_card_basis b.toCoweightBasis, Fintype.card_congr e]
      exact (congrArg (fun S : Submodule K L => finrank K S) h1).trans h2
    rw [if_pos rfl, hcard, Finset.sum_eq_zero fun β hβ => if_neg (hne β hβ), add_zero]
  rw [if_neg hν, zero_add]
  by_cases hα : ∃ α : H.root, (rootSystem H).root α = ν
  · obtain ⟨α, rfl⟩ := hα
    obtain ⟨β, hβ, -⟩ := exists_toWeight_eq_root hω hC α
    have hmem : β ∈ hfin.toFinset := hfin.mem_toFinset.2 (mem_roots_of_weightHom_eq hω hC hβ)
    rw [Finset.sum_eq_single β (fun γ _ hγ => if_neg fun h => hγ (hinj (h.trans hβ.symm)))
      fun h => absurd hmem h, if_pos hβ]
    exact_mod_cast finrank_rootSpace_eq_one α.1 (Finset.mem_filter.1 α.2).2
  · rw [Finset.sum_eq_zero fun β hβ => if_neg fun h => ?_]
    · have h1 : rootSpace H (ν : H → K) = ⊥ := by
        by_contra hbot
        exact (eq_zero_or_exists_root_eq hbot).elim hν.symm hα
      rw [h1]
      exact_mod_cast finrank_bot K L
    · obtain ⟨α, h1⟩ := exists_root_eq_weightHom hω hC (hfin.mem_toFinset.1 hβ)
      exact hα ⟨α, h1.symm.trans h⟩

/-- The adjoint module of a simple Lie algebra is the irreducible module whose highest weight is the
highest root. -/
theorem formalCharacter_adjoint_eq_highestWeightCharacter [DecidableEq I] [LieAlgebra.IsSimple K L]
    (hfin : C.IsFiniteType) (hI : C.IsIndecomposable) :
    formalCharacter H L = highestWeightCharacter H b (ω (C.toWeight C.highestRoot)) := by
  have hinj := weightHom_toWeight_injective hω hC
  have hθ := hfin.isGreatest_highestRoot hI
  obtain ⟨α, hα⟩ := exists_root_eq_weightHom hω hC hθ.1
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ rootSpace H (α.1 : H → K), v ≠ 0 := by
    by_contra! h
    exact α.1.2 ((LieSubmodule.eq_bot_iff _).2 h)
  have : Nontrivial L := ⟨⟨v, 0, hv0⟩⟩
  have : IsSimpleModule (UniversalEnvelopingAlgebra K L) L := by
    refine isSimpleModule_iff _ _ |>.2 ⟨fun S => ?_⟩
    let J : LieIdeal K L := { S.restrictScalars K with
      lie_mem := fun {x m} hm => by
        rw [← hL]
        exact S.smul_mem _ hm }
    have hJ (w : L) : w ∈ J ↔ w ∈ S := Iff.rfl
    refine (LieAlgebra.IsSimple.eq_bot_or_eq_top J).imp (fun hS => ?_) fun hS => ?_ <;>
      exact Submodule.ext fun w => by rw [← hJ, hS]; simp
  have hh : ∀ h : H, ι K (h : L) • v = ω (C.toWeight C.highestRoot) h • v := fun h => by
    rw [hL, hα]
    exact lie_eq_smul_of_mem_rootSpace hv h
  have hn : ∀ γ : H.root, b.IsPos γ → ∀ x ∈ rootSpace H (γ.1 : H → K), ι K x • v = 0 := by
    intro γ hγ x hx
    by_contra hne
    obtain ⟨g, hg, hpos⟩ := exists_toWeight_eq_root hω hC γ
    have hg0 : 0 ≤ g := hpos.1 hγ
    have h1 := formalCharacter.ι_smul_mem_weightSpace hx (formalCharacter.mem_weightSpace_iff.2 hh)
    rw [weightSpace_eq_rootSpace hL, ← hg, ← map_add, ← C.toWeight_add] at h1
    have h2 : g ≤ 0 := by
      rcases eq_zero_or_exists_root_eq fun hbot => hne (by rwa [hbot] at h1) with h | ⟨δ, hδ⟩
      · have h3 : C.highestRoot + g = 0 := hinj (by simpa [CartanDatum.toWeight_zero] using h)
        have h4 := C.highestRoot_nonneg
        rw [← h3]
        exact le_add_of_nonneg_left h4
      · exact (add_le_iff_nonpos_right _).1 (hθ.2 (mem_roots_of_weightHom_eq hω hC hδ.symm))
    rw [le_antisymm h2 hg0, CartanDatum.toWeight_zero, map_zero] at hg
    exact (rootSystem H).ne_zero γ hg.symm
  obtain ⟨f⟩ := nonempty_linearEquiv_of_highest H b hv0 hn hh
  exact (formalCharacter_eq_of_linearEquiv f).symm

end Adjoint

/-- The Weyl character of the highest root, for a datum with the Cartan matrix of Chevalley
generators of a simple Lie algebra. -/
private theorem weylCharacter_of_basis {g J I : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] [Fintype J] {H : LieSubalgebra ℂ g}
    (B : LieAlgebra.Basis J H) [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (e : I ≃ J)
    (h : ∀ i j, B.A (e i) (e j) = C.cartan j i) :
    C.weylCharacter (C.toWeight C.highestRoot) =
      AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) +
        ∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ) := by
  have := B.isCartanSubalgebra
  have hp (i i' : I) : (rootSystem H).pairing (B.baseSupportEquiv (e i') : H.root)
      (B.baseSupportEquiv (e i) : H.root) = (C.cartan i i' : ℂ) := by
    have h1 := congrFun (congrFun B.cartanMatrix_base_eq (B.baseSupportEquiv (e i')))
      (B.baseSupportEquiv (e i))
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, h] at h1
    rw [← h1]
    exact (B.base.algebraMap_cartanMatrixIn_apply ℤ _ _).symm
  obtain ⟨ω, hω⟩ := exists_weightHom H (e.trans B.baseSupportEquiv)
  let _ : Module (UniversalEnvelopingAlgebra ℂ g) g :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ (LieAlgebra.ad ℂ g)).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) g :=
    ⟨fun c u w => LinearMap.congr_fun
      (map_smul (UniversalEnvelopingAlgebra.lift ℂ (LieAlgebra.ad ℂ g)) c u) w⟩
  have hg (x v : g) : ι ℂ x • v = ⁅x, v⁆ :=
    LinearMap.congr_fun (lift_ι_apply ℂ (LieAlgebra.ad ℂ g) x) v
  have h1 := formalCharacter_adjoint hg hω hp
  rw [formalCharacter_adjoint_eq_highestWeightCharacter hg hω hp hC hI,
    highestWeightCharacter_eq_mapDomain_weylCharacter B.base hω hp] at h1
  · exact AddMonoidAlgebra.mapDomain_injective (weightHom_injective hω) h1
  · refine isDominantWeight_of_forall_mem_support _ fun α hα => ?_
    obtain ⟨i, hi⟩ := (e.trans B.baseSupportEquiv).surjective ⟨α, hα⟩
    refine ⟨(C.toWeight C.highestRoot i).toNat, ?_⟩
    have h2 := hω (C.toWeight C.highestRoot) i
    rw [hi] at h2
    have h3 := Int.toNat_of_nonneg (hC.toWeight_highestRoot_nonneg C hI i)
    exact h2.trans (by exact_mod_cast h3.symm)

open FurtherNotions FurtherNotions.QuantumGroup.CartanDatum in
/-- The Weyl character of the highest root of an indecomposable Cartan datum of finite type is the
rank times `e^0` plus the sum of the `e^β` over the roots `β`. -/
theorem weylCharacter_toWeight_highestRoot {I : Type*} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    C.weylCharacter (C.toWeight C.highestRoot) =
      AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) +
        ∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ) := by
  classical
  have : Fintype C.roots := hC.finite_roots.fintype
  have : (hC.rootPairing ℂ).IsIrreducible := hC.isIrreducible_rootPairing_iff.2 hI
  let b := hC.baseOf _ (dotProductEquiv_simpleRoot_single ℂ)
  have : (IsKilling.rootSystem (RootPairing.GeckConstruction.cartanSubalgebra' b)).IsIrreducible :=
    FurtherNotions.FusionRing.isIrreducible_of_equiv (RootPairing.GeckConstruction.equivRootSystem b)
  have : LieAlgebra.IsSimple ℂ (RootPairing.GeckConstruction.lieAlgebra b) :=
    IsKilling.isSimple_iff_isIrreducible.1 this
  exact weylCharacter_of_basis (RootPairing.GeckConstruction.basis b) hC hI
    (hC.supportEquiv _ (dotProductEquiv_simpleRoot_single ℂ))
    (hC.cartanMatrix_baseOf _ (dotProductEquiv_simpleRoot_single ℂ))

end Published3.Links.AdjointCharacter

end
