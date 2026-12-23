/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationHomology
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfold

/-!
# The support of the homology of an unfolded braid

A function with a homotopy acts by zero on the homology of the differential without generators.
So for an unfolded braid the entries of the gaps between the moved matrices of the slots and `Y`
kill that homology.

## Main definitions

* `OblomkovRozansky.slotGap`: an entry of the difference of the moved matrix of a slot and `Y`.

## Main results

* `MatrixFactorization.EquivariantFactorization.smul_homologyModule_eq_zero`: functions with a
  homotopy kill the homology without generators.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace MatrixFactorization.EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (P : MixedFactorization S F)

-- nested instance problems for quotients of submodules of the regular maps
set_option maxSynthPendingDepth 3

/-- A function with a homotopy kills the homology of the differential without generators. -/
theorem smul_homologyModule_eq_zero (hF : F = 0) [IsNoetherianRing S.ring]
    [FiniteDimensional ℂ P.carrier] {g : S.ring} (hg : P.IsNullScalar (g : S.Point → ℂ))
    (y : (P.homologyModule hF).carrier) : g • y = 0 := by
  obtain ⟨L, hreg, -, hsum⟩ := hg
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (Submodule.Quotient.mk_eq_zero _).2
    ⟨⟨fun z => L z (f.1.1 z), apply_mem_regularMaps hreg f.1.2⟩,
      Subtype.ext (funext fun z => ?_)⟩
  have hf : P.diff ∅ z (f.1.1 z) = 0 := congrFun (congrArg Subtype.val f.2) z
  have h := hsum z (f.1.1 z)
  rw [hf, map_zero, add_zero] at h
  exact h

end MatrixFactorization.EquivariantFactorization

namespace OblomkovRozansky

variable {n : ℕ}

theorem slotMatrix_mem_chainRing {l : ℕ} (k : Fin (l + 2)) (i j : Fin n) :
    (fun z : ChainPoint n l => slotMatrix k z i j) ∈ chainRing n l := by
  refine (chainFrame n l).regular
    (fun x : ConfigPoint n (l + 2) => ((x.g k).val * x.Y k * ((x.g k)⁻¹).val) i j) ?_
  exact matrixMul_mem (matrixMul_mem (g_mem_configRing k) (Y_mem_configRing k))
    (fun p q => by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) p q) i j

/-- An entry of the difference of the moved matrix of a slot and the last matrix `Y`. -/
def slotGap {l : ℕ} (s : Fin (l + 1)) (i j : Fin n) : (chainSpace n l).ring :=
  ⟨fun z : ChainPoint n l => (slotMatrix s.castSucc z - z.base.triple.Y) i j, by
    refine sub_mem (slotMatrix_mem_chainRing s.castSucc i j) ?_
    simpa [slotMatrix_last] using slotMatrix_mem_chainRing (n := n) (Fin.last (l + 1)) i j⟩

end OblomkovRozansky
