/-
Dual Weyl modules of the restricted quantum group in rank one.
-/
import Canon.Lemmas.QuantumGroup.RestrictedDualWeylCostandard
import Canon.Lemmas.Tilting.RankOneGenerators
import Canon.Lemmas.Tilting.RankOneMonoidal

/-!
# Dual Weyl modules of quantum `sl₂`

For quantum `sl₂` at a unit `ζ` of a field of characteristic zero, a root of unity or not, the
dual Weyl module `∇(n)` of a weight `n ≥ 0` is isomorphic to the dual of the Weyl module `Δ(n)`
(`nonempty_linearEquiv_dualWeylModule_of_unique`) and has dimension `n + 1`
(`finrank_dualWeylModule_of_unique`).
-/

namespace QuantumGroup

namespace RestrictedUq

open DualWeylModule

open Tilting

variable {I : Type*} [Unique I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {x : I → ℤ}

/-- In rank one over a field of characteristic zero, the dual Weyl module of a dominant weight
`x` is isomorphic to the dual of the Weyl module of highest weight `x`, on which the restricted
quantum group acts through the antipode. -/
theorem nonempty_linearEquiv_dualWeylModule_of_unique (hx : C.IsDominant x) :
    Nonempty (Tilting.DualWeylModule C k ζ x ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      DualWeylModule C k ζ x) := by
  obtain ⟨y, hy, ⟨e, -⟩, hg⟩ :=
    exists_linearEquiv_dualWeylModule (k := k) (ζ := ζ) (isFiniteType_of_unique C) hx
  have h1 := finrank_weylModule_of_unique C ζ y (y default).toNat
    (Int.toNat_of_nonneg (hy default)).symm
  have h2 := finrank_weylModule_of_unique C ζ x (x default).toNat
    (Int.toNat_of_nonneg (hx default)).symm
  have h3 := LinearEquiv.finrank_eq e
  have hyx : y = x := by
    funext i
    rw [Unique.eq_default i]
    have hy0 := hy default
    have hx0 := hx default
    omega
  rw [hyx] at hg
  exact hg

/-- In rank one over a field of characteristic zero, the dual Weyl module of highest weight
`n ≥ 0` has dimension `n + 1`. -/
theorem finrank_dualWeylModule_of_unique (n : ℕ) (hx : x default = n) :
    Module.finrank k (DualWeylModule C k ζ x) = n + 1 := by
  rw [finrank_dualWeylModule (isFiniteType_of_unique C) (fun i => by
    rw [Unique.eq_default i, hx]
    exact Int.natCast_nonneg n), finrank_weylModule_of_unique C ζ x n hx]

/-- In rank one over a field of characteristic zero, for `n ≥ 1` a map of the dual Weyl module
of highest weight `n` does not vanish at `E`: in the Weyl module `Δ(y)` whose dual is `∇(n)`,
the vector that generates it and that `F` kills is not killed by `E`. -/
theorem exists_mem_dualWeylModule_apply_E_ne_zero (n : ℕ) (hn : n ≠ 0) (hx : x default = n) :
    ∃ f ∈ DualWeylModule C k ζ x,
      f.1 (E (RootDatum.rootLattice C) k ζ default 1) ≠ 0 := by
  have hC := isFiniteType_of_unique C
  have hdom : C.IsDominant x := fun i => by
    rw [Unique.eq_default i, hx]
    exact Int.natCast_nonneg n
  obtain ⟨y, e, u, hy, he, heu, -, hu, hF, -⟩ :=
    exists_lowestWeightVector_weylModule_comp_chevalley (k := k) (ζ := ζ) hC hdom
  have hfin := finite_weylModule C hC ζ hy
  have hEu : WeylModule.action C k ζ y (E (RootDatum.rootLattice C) k ζ default 1) u ≠ 0 := by
    intro h0
    have h1 := he.apply (E (RootDatum.rootLattice C) k ζ default 1) u
    rw [h0, LinearEquiv.coe_coe, map_zero, heu, AlgHom.comp_apply, chevalley_E] at h1
    have h2 := congrArg (WeylModule.rankOneCoord C k ζ x n hx) h1
    rw [map_zero, ← WeylModule.smul_eq_action, WeylModule.rankOneCoord_F_smul,
      WeylModule.rankOneCoord_highestWeightVector,
      Sl2Weyl.FDiv_mulVec_single_zero (v := ζ ^ C.d default) (n := n) 1 (by omega)] at h2
    have h3 := congrFun h2 ⟨1, by omega⟩
    rw [Pi.zero_apply, Pi.single_eq_same] at h3
    exact zero_ne_one h3
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hEu
  refine ⟨CoinducedModule.ofDualWeylModule hu hF φ,
    CoinducedModule.range_ofDualWeylModule_le hu hF ⟨_, rfl⟩, ?_⟩
  rw [CoinducedModule.ofDualWeylModule_apply_apply, antipode_E_one, map_neg, map_mul,
    LinearMap.neg_apply, Module.End.mul_apply, K_apply_of_mem_weightSpace hu, map_smul, map_neg,
    map_smul]
  exact neg_ne_zero.2 (smul_ne_zero (Units.ne_zero _) hφ)

end RestrictedUq

end QuantumGroup
