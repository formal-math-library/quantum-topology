/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.TowerBottom.PieceDifferential
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite

/-!
# Finiteness at the bottom of the towers of frames

Over the triples, with the charts of the free Hilbert scheme and no frame of a further copy, the
forms with values in a line on which the roots of all copies act by zero have finite-dimensional
Čech homology in each weight.  In a degree in the roots of the further copies the homology is that
of the functions of the triples, beside each monomial in those roots.

## Main results

* `OblomkovRozansky.finiteDimensional_homology_bottom`: the finiteness.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech MvPolynomial

namespace OblomkovRozansky

open FreeTriple

set_option synthInstance.maxHeartbeats 200000

variable {n l : ℕ}

theorem functionsComplex_bijective_smul_one :
    Function.Bijective fun f : functions n => (f • (1 : functions n) : functions n) :=
  ⟨fun f g h => (mul_one f).symm.trans (h.trans (mul_one g)), fun f => ⟨f, mul_one f⟩⟩

theorem functionsComplex_rep_one (h : EquivGroup Unit n 1) :
    (functionsComplex n).rep h (1 : functions n) = (1 : ℂ) • (1 : functions n) :=
  Subtype.ext (funext fun _ => (one_smul ℂ (1 : ℂ)).symm)

set_option maxHeartbeats 400000 in
/-- The cycles of a degree in the further roots are, modulo boundaries of the part of the
differential that keeps it, in a finitely generated space. -/
theorem exists_fg_kept_cycles {C : RootCoefficients n (l + 1)} (ι : C.carrier ≃ₗ[ℂ] ℂ)
    (h0 : ∀ a, C.operator a = 0) (c : FormsTorus n (l + 1) →* ℂˣ) (p : ℕ) :
    ∃ S : Submodule ℂ (bottomModule C).Cochain, S.FG ∧
      ∀ x ∈ ((bottomModule C).withDifferential (keptDifferential C)
          keptDifferential_action).cycles Finset.univ c,
        WeightedModule.cochainMap (M := bottomModule C) (outerDegree C p) x = x →
        ∃ y : (bottomModule C).Cochain, (∀ J ∉ cover Finset.univ, y J = 0) ∧
          x - ((bottomModule C).withDifferential (keptDifferential C)
            keptDifferential_action).coverDifferential Finset.univ y ∈ S := by
  classical
  choose V hV hVz using fun z : Finset (Root n l) =>
    PeriodicComplex.exists_fg_weight_cycles (P := functionsComplex n) (e := (1 : functions n))
      functionsComplex_bijective_smul_one (FractionRing (functions n)) (χ := fun _ => 1)
      functionsComplex_rep_one rfl (pieceCharacter ι z c)
  let Θ : (bottomModule C).Cochain →ₗ[ℂ] Finset (Root n l) → (functionsComplex n).Cochain :=
    LinearMap.pi fun z => pieceMap ι z
  have hΘ : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun x hx =>
    funext fun J => pieceLocal_injective ι fun z => congrFun (congrFun hx z) J
  refine ⟨(⨆ z, (V z).map (LinearMap.single ℂ _ z)).comap Θ, ?_, fun x hx hxp => ?_⟩
  · refine Submodule.fg_of_fg_map_injective Θ hΘ ?_
    exact Submodule.FG.of_le (Submodule.fg_iSup _ fun z => (hV z).map _)
      (Submodule.map_comap_le _ _)
  obtain ⟨hxg, hxd⟩ := hx
  have hx₀ : x ∅ = 0 := hxg.1 ∅ fun h => Finset.not_nonempty_empty h.1
  have hx' : ∀ z, ∀ T, pieceMap ι z x ∅ T = 0 := fun z T => by
    rw [pieceMap_apply, hx₀, map_zero, Pi.zero_apply]
  choose Y hY₀ _ hYV using fun z => hVz z (pieceMap ι z x) (hx' z)
    (pieceMap_mem_weightVectors ι hxg z) (by
      rw [← pieceMap_coverDifferential ι h0 z hx₀, LinearMap.mem_ker.1 hxd, map_zero])
  let Y' : Finset (Root n l) → (functionsComplex n).Cochain := fun z =>
    if z.card = p then Y z else 0
  choose u hu using fun J : Finset (ChartIndex n) =>
    exists_pieceLocal_eq (C := C) ι (J := J) fun z => Y' z J
  let y : (bottomModule C).Cochain := fun J =>
    if J ∈ cover (Finset.univ : Finset (ChartIndex n)) then u J else 0
  have hyY : ∀ z, pieceMap ι z y = Y' z := fun z => funext fun J => by
    by_cases hJ : J ∈ cover (Finset.univ : Finset (ChartIndex n))
    · rw [pieceMap_apply, show y J = u J from if_pos hJ, hu]
    · rw [pieceMap_apply, show y J = 0 from if_neg hJ, map_zero,
        Finset.not_nonempty_iff_eq_empty.1 fun h => hJ ⟨h, Finset.subset_univ J⟩]
      refine funext fun T => ?_
      simp only [Y']
      split_ifs
      · exact (hY₀ z T).symm
      · rfl
  refine ⟨y, fun J hJ => if_neg hJ, ?_⟩
  rw [Submodule.mem_comap, ← Finset.univ_sum_single (Θ _)]
  refine sum_mem fun z _ => Submodule.mem_iSup_of_mem z ⟨_, ?_, rfl⟩
  show pieceMap ι z (x - _) ∈ V z
  rw [map_sub, pieceMap_coverDifferential ι h0 z (x := y)
    (if_neg fun h => Finset.not_nonempty_empty h.1), hyY]
  by_cases hz : z.card = p
  · rw [show Y' z = Y z from if_pos hz]
    exact hYV z
  · rw [show Y' z = 0 from if_neg hz, map_zero, sub_zero]
    suffices h : pieceMap ι z x = 0 by rw [h]; exact zero_mem _
    refine funext fun J => ?_
    rw [pieceMap_apply, ← congrFun hxp J, WeightedModule.cochainMap_apply]
    exact pieceLocal_localEnd ι (outerDegree C p) 0
      (fun m => by rw [pieceForm_outerDegree, if_neg hz, LinearMap.zero_apply])
      (fun k v => by simp) (x J)

/-- **Finiteness at the bottom.** -/
theorem finiteDimensional_homology_bottom (C : RootCoefficients n (l + 1))
    (h1 : Module.finrank ℂ C.carrier = 1) (h0 : ∀ a, C.operator a = 0)
    (c : FormsTorus n (l + 1) →* ℂˣ) :
    FiniteDimensional ℂ (((C.baseChange (frameTower n l [])).formsModule
      (CoverFamily.pull (towerTriple []) (tripleCover n))).Homology Finset.univ c) := by
  have : FiniteDimensional ℂ C.carrier := Module.finite_of_finrank_eq_succ h1
  let ι : C.carrier ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofFinrankEq C.carrier ℂ (h1.trans (Module.finrank_self ℂ).symm)
  exact (bottomModule C).finiteDimensional_homology_of_diag (outerDegree C) (keptDifferential C)
    keptDifferential_action sum_outerDegree outerDegree_mul
    (fun p s m => outerDegree_action p s m) (outerDegree_differential_lower ι h0)
    outerDegree_differential_diag outerDegree_keptDifferential_comm
    ((C.baseChange (frameTower n l [])).formsModule_differential_mul_self _)
    (exists_fg_kept_cycles ι h0 c)

end OblomkovRozansky
