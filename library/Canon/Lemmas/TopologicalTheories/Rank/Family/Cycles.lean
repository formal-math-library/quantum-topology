/-
Cycles that detect the cohomology, and cocycles with given values on cycles.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.TopManifold.RhoInvariant
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Cycles that detect the cohomology

When the second homology of a space has rank at most `D`, at most `D` cycles detect the cocycles
with values in a field of characteristic zero up to coboundaries, and every homomorphism of the
homology to `ℤ` is the value of a rational cocycle.

## Main results

* `FarTopology.Rank.exists_classMap`: the class of a cycle as a homomorphism.
* `FarTopology.Rank.exists_detecting_cycles`.
* `FarTopology.Rank.exists_cocycle_of_homologyHom`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X]

/-- The class of a cycle, as a homomorphism onto homology with the boundaries as kernel. -/
theorem exists_classMap (d : ℕ) :
    ∃ L : LinearMap.ker (singularChainBoundary X d) →+
        (singularChainComplexB ℤ X).homology d,
      Function.Surjective L ∧
      (∀ x, L x = cycleClass ℤ (singularChainComplexB ℤ X) d
        ((singularChainLinearEquivFinsupp ℤ X d).symm x.1)) ∧
      ∀ x, L x = 0 ↔ ∃ w, singularChainBoundary X (d + 1) w = x.1 := by
  let K := singularChainComplexB ℤ X
  let e := singularChainLinearEquivFinsupp ℤ X d
  let ι : LinearMap.ker (singularChainBoundary X d) →+ LinearMap.ker (K.sc d).g.hom :=
    AddMonoidHom.mk' (fun x =>
        ⟨e.symm x.1, isCycle_singularChainLinearEquivFinsupp_symm x.1 x.2⟩)
      fun x y => Subtype.ext (map_add e.symm x.1 y.1)
  let L := (K.homologyπ d).hom.toAddMonoidHom.comp
    (((K.sc d).moduleCatCyclesIso.inv.hom).toAddMonoidHom.comp ι)
  have hL : ∀ x, L x = cycleClass ℤ K d (e.symm x.1) := fun x =>
    (cycleClass_of_isCycle ℤ d _ (isCycle_singularChainLinearEquivFinsupp_symm x.1 x.2)).symm
  have hker : ∀ x, L x = 0 ↔ ∃ w, singularChainBoundary X (d + 1) w = x.1 := fun x => by
    have h0 : singularChainBoundary X d 0 = 0 := map_zero _
    rw [hL, ← map_zero L, ← sub_zero x.1]
    refine Iff.trans ?_ (cycleClass_symm_eq_iff x.1 0 x.2 h0)
    rw [sub_zero, show L 0 = cycleClass ℤ K d (e.symm (0 : singularChain X d)) from hL 0]
  refine ⟨L, fun h => ?_, hL, hker⟩
  obtain ⟨y, hy, rfl⟩ := exists_cycleClass ℤ d h
  have hy' : singularChainBoundary X d (e y) = 0 := by
    cases d with
    | zero => rfl
    | succ n =>
      have h1 := LinearMap.congr_fun
        (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      rw [show e y = singularChainLinearEquivFinsupp ℤ X (n + 1) y from rfl, h1,
        (isCycle_succ_iff ℤ n y).1 hy, map_zero]
  exact ⟨⟨e y, hy'⟩, (hL _).trans (congrArg (cycleClass ℤ K d) (e.symm_apply_apply y))⟩

/-- **Detecting cycles.**  If the second homology has rank at most `D`, at most `D` cycles detect
the cochains with values in a field of characteristic zero up to coboundaries. -/
theorem exists_detecting_cycles {D : ℕ}
    (hD : Module.rank ℤ ((singularChainComplexB ℤ X).homology 2) ≤ D) :
    ∃ (r : ℕ) (c : Fin r → singularChain X 2), r ≤ D ∧
      (∀ j, singularChainBoundary X 2 (c j) = 0) ∧
      ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (φ : singularCochain X 𝕜 2),
        singularCoboundary 𝕜 X 𝕜 2 φ = 0 →
          (∀ j, Finsupp.linearCombination ℤ φ (c j) = 0) →
            φ ∈ singularCoboundariesB 𝕜 X 𝕜 2 := by
  classical
  obtain ⟨L, hLs, -, hker⟩ := exists_classMap (X := X) 2
  let P : ℕ → Prop := fun r =>
    ∃ v : Fin r → (singularChainComplexB ℤ X).homology 2, LinearIndependent ℤ v
  have hP : ∀ r, P r → r ≤ D := fun r ⟨v, hv⟩ => by
    have h := hv.cardinal_le_rank.trans hD
    rw [Cardinal.mk_fin, Nat.cast_le] at h
    exact h
  obtain ⟨r, ⟨v, hv⟩, hrD, hmax⟩ : ∃ r, P r ∧ r ≤ D ∧ ¬P (r + 1) := by
    refine ⟨Nat.findGreatest P D,
      Nat.findGreatest_spec (Nat.zero_le D) ⟨Fin.elim0, linearIndependent_empty_type⟩,
      Nat.findGreatest_le D, fun h => ?_⟩
    have := Nat.le_findGreatest (hP _ h) h
    omega
  choose c hc using fun j => hLs (v j)
  refine ⟨r, fun j => (c j).1, hrD, fun j => (c j).2, fun 𝕜 _ _ φ hφ hv0 => ?_⟩
  -- the values on all cycles vanish
  suffices hall : ∀ x : LinearMap.ker (singularChainBoundary X 2),
      Finsupp.linearCombination ℤ φ x.1 = 0 by
    obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := 𝕜) (Module.Baer.of_divisible 𝕜)
      (S := ∅) (m := 1) (φ := φ) fun z hz => hall ⟨z, LinearMap.mem_ker.2
        (eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left (mem_relativeCycles.1 hz)
          (mem_relativeCycles.1 hz))⟩
    exact ⟨χ, hχ⟩
  intro x
  have hdep : ¬LinearIndependent ℤ (Fin.snoc v (L x) : Fin (r + 1) →
      (singularChainComplexB ℤ X).homology 2) := fun h => hmax ⟨_, h⟩
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  rw [Fin.sum_univ_castSucc] at hg
  -- the scalars of the module are the multiples of its group
  let M := (singularChainComplexB ℤ X).homology 2
  have hsm : ∀ (n : ℤ) (a : M), @HSMul.hSMul ℤ M M (@instHSMul ℤ M M.isModule.toSMul) n a = n • a :=
    fun n a => int_smul_eq_zsmul M.isModule n a
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hc, hsm, ← map_zsmul, ← map_sum,
    ← map_add] at hg
  have hlast : g (Fin.last r) ≠ 0 := fun h0 => by
    rw [h0, zero_smul, add_zero, map_sum] at hg
    simp only [map_zsmul, ← hsm, hc] at hg
    have := Fintype.linearIndependent_iff.1 hv _ hg
    exact hi (Fin.lastCases h0 this i)
  obtain ⟨w, hw⟩ := (hker _).1 hg
  have h := congrArg (Finsupp.linearCombination ℤ φ) hw
  rw [← linearCombination_singularCoboundary_eq (R := 𝕜), hφ, linearCombination_zero_cochain,
    Submodule.coe_add, Submodule.coe_sum, map_add, map_sum] at h
  simp only [Submodule.coe_smul, map_zsmul, hv0, smul_zero, Finset.sum_const_zero, zero_add] at h
  rw [zsmul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (Int.cast_ne_zero.2 hlast)

/-- **Cocycles with given values.**  A homomorphism of the homology to `ℤ` is the value of a
rational cocycle on the cycles. -/
theorem exists_cocycle_of_homologyHom (f : (singularChainComplexB ℤ X).homology 2 →ₗ[ℤ] ℤ) :
    ∃ φ ∈ singularCocyclesB ℚ X ℚ 2, ∀ x : singularChain X 2, singularChainBoundary X 2 x = 0 →
      Finsupp.linearCombination ℤ φ x =
        (f (cycleClass ℤ (singularChainComplexB ℤ X) 2
          ((singularChainLinearEquivFinsupp ℤ X 2).symm x)) : ℚ) := by
  obtain ⟨L, -, hL, hker⟩ := exists_classMap (X := X) 2
  have hcyc : ∀ z ∈ relativeCycles X (∅ : Set X) 2, singularChainBoundary X 2 z = 0 := fun z hz =>
    eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left (mem_relativeCycles.1 hz)
      (mem_relativeCycles.1 hz)
  let ι : relativeCycles X (∅ : Set X) 2 →+ LinearMap.ker (singularChainBoundary X 2) :=
    (Submodule.inclusion fun z hz => hcyc z hz).toAddMonoidHom
  obtain ⟨φ, -, hφ, hval⟩ := exists_isVanishingOn_cocycle_eq (R := ℚ)
    (Module.Baer.of_divisible ℚ)
    ((Int.castAddHom ℚ).comp (f.toAddMonoidHom.comp (L.comp ι))).toIntLinearMap
    (fun z hz => by
      have h0 : z = 0 := Subtype.ext
        (eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left hz hz)
      rw [h0, map_zero])
    (fun w z hw => by
      show (Int.castAddHom ℚ) (f (L (ι z))) = 0
      rw [(hker (ι z)).2 ⟨w, hw.symm⟩, map_zero, map_zero])
  refine ⟨φ, LinearMap.mem_ker.2 hφ, fun x hx => ?_⟩
  refine (hval ⟨x, by rw [mem_relativeCycles, hx]; exact Submodule.zero_mem _⟩).trans ?_
  show (Int.castAddHom ℚ) (f (L _)) = _
  rw [hL]
  rfl

end FarTopology.Rank

end
