import Canon.Lemmas.StableMappingClass.GroupCompletion.Cohomology
import Canon.Lemmas.StableMappingClass.RationalLoop.Spheres
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.ChainClass

/-!
# Rational cohomology is bounded by rational homology

In positive degrees a rational cocycle gives a functional on homology that vanishes only for
coboundaries, and in degree zero a cocycle is constant on a space whose vertices are joined to one
of them.  So a bound on the rank of rational homology is one on that of rational cohomology.

## Main results

* `StableMappingClass.RationalLoop.rank_cohomology_le`: the bound.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace StableMappingClass.RationalLoop

open Classifying (cohomology coboundaries cocycles mem_cocycles)

variable {C : SSet.{0}} {m n : ℕ}

/-- The boundary of the free simplicial vector space is the boundary of chains. -/
theorem boundaryMap_eq_chainBoundary (z : Chains ℚ C (m + 1)) :
    boundaryMap (freeS.obj C) m z = chainBoundary m z := by
  refine (boundaryMap_apply (M := freeS.obj C) (n := m) z).trans ?_
  simp only [chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

variable (C m) in
/-- The functional of a cochain on the cycles. -/
def cyclePairing : (C _⦋m + 1⦌ → ℚ) →ₗ[ℚ] Module.Dual ℚ (RationalLoop.cycles (freeS.obj C) m) :=
  (LinearMap.lcomp ℚ ℚ (RationalLoop.cycles (freeS.obj C) m).subtype).comp
    (Finsupp.bilinearCombination ℚ ℚ)

/-- A cocycle kills the cycles of class zero. -/
theorem cyclePairing_mem_dualAnnihilator {a : C _⦋m + 1⦌ → ℚ} (ha : a ∈ cocycles ℚ C (m + 1)) :
    cyclePairing C m a ∈ (classOf (freeS.obj C) m).ker.dualAnnihilator := by
  refine (Submodule.mem_dualAnnihilator _).2 fun z hz => ?_
  obtain ⟨w, hw⟩ := (classOf_eq_zero_iff z).1 hz
  show Finsupp.linearCombination ℚ a z.1 = 0
  rw [← hw]
  exact (congrArg (Finsupp.linearCombination ℚ a) (boundaryMap_eq_chainBoundary _)).trans
    (linearCombination_chainBoundary_eq_zero ha _)

/-- Cohomology of positive degree maps injectively to the dual of homology. -/
theorem exists_injective_dual (C : SSet.{0}) (m : ℕ) :
    ∃ Φ : cohomology ℚ C (m + 1) →ₗ[ℚ] Module.Dual ℚ (homol (freeS.obj C) (m + 1)),
      Function.Injective Φ := by
  let κ := classOf (freeS.obj C) m
  let e₁ : (RationalLoop.cycles (freeS.obj C) m ⧸ κ.ker) ≃ₗ[ℚ] homol (freeS.obj C) (m + 1) :=
    κ.quotKerEquivOfSurjective classOf_surjective
  let ψ : cocycles ℚ C (m + 1) →ₗ[ℚ] κ.ker.dualAnnihilator :=
    ((cyclePairing C m).comp (cocycles ℚ C (m + 1)).subtype).codRestrict _ fun a =>
      cyclePairing_mem_dualAnnihilator a.2
  let Φ₀ := e₁.symm.dualMap.toLinearMap.comp
    ((Submodule.dualQuotEquivDualAnnihilator κ.ker).symm.toLinearMap.comp ψ)
  have hker : LinearMap.ker Φ₀ =
      (coboundaries ℚ C (m + 1)).submoduleOf (cocycles ℚ C (m + 1)) := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
    show ψ a = 0 ↔ a.1 ∈ coboundaries ℚ C (m + 1)
    rw [mem_coboundaries_iff]
    refine ⟨fun h => isCoboundary_of_cycles fun z hz => ?_, fun h => ?_⟩
    · exact LinearMap.congr_fun (congrArg Subtype.val h)
        ⟨z, (boundaryMap_eq_chainBoundary z).trans (isCycle_succ_iff.1 hz)⟩
    · refine Subtype.ext (LinearMap.ext fun z => ?_)
      exact h.linearCombination_eq_zero
        (isCycle_succ_iff.2 ((boundaryMap_eq_chainBoundary _).symm.trans z.2))
  exact ⟨Submodule.liftQ _ Φ₀ hker.ge, LinearMap.ker_eq_bot.1
    (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)⟩

/-- In degree zero the cohomology of a space whose vertices are joined to one of them is at most
a line. -/
theorem rank_cohomology_zero_le {v : C _⦋0⦌} (h : ∀ w, Nonempty (SSet.Edge v w)) :
    Module.rank ℚ (cohomology ℚ C 0) ≤ 1 := by
  let ev : cocycles ℚ C 0 →ₗ[ℚ] ℚ := (LinearMap.proj v).comp (cocycles ℚ C 0).subtype
  have hev : Function.Injective ev := (injective_iff_map_eq_zero _).2 fun a ha => by
    refine Subtype.ext (funext fun w => ?_)
    obtain ⟨e⟩ := h w
    have hd := congrFun (mem_cocycles.1 a.2) e.edge
    rw [Classifying.dCochain_apply, Fin.sum_univ_two] at hd
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, e.src_eq, e.tgt_eq, one_smul,
      neg_smul, Pi.zero_apply] at hd
    exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact hd)).trans ha
  calc Module.rank ℚ (cohomology ℚ C 0) ≤ Module.rank ℚ (cocycles ℚ C 0) :=
        rank_quotient_le _
    _ ≤ Module.rank ℚ ℚ := LinearMap.rank_le_of_injective ev hev
    _ = 1 := Module.rank_self ℚ

/-- There is one monomial of weight zero. -/
theorem monomialCount_zero : monomialCount 0 = 1 := by
  rw [monomialCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun s t => Subtype.ext (Finsupp.ext fun j => ?_)⟩, ⟨⟨0, map_zero _⟩⟩⟩
  have hw : 2 * (j + 1) ≠ 0 := by omega
  have hs := (Finsupp.le_weight (fun j : ℕ => 2 * (j + 1)) hw s.1).trans_eq s.2
  have ht := (Finsupp.le_weight (fun j : ℕ => 2 * (j + 1)) hw t.1).trans_eq t.2
  omega

/-- **A bound on rational homology bounds rational cohomology.** -/
theorem rank_cohomology_le {v : C _⦋0⦌} (h : ∀ w, Nonempty (SSet.Edge v w)) (d : ℕ)
    (hd : Module.rank ℚ (homol (freeS.obj C) d) ≤ (monomialCount d : Cardinal)) :
    Module.rank ℚ (cohomology ℚ C d) ≤ (monomialCount d : Cardinal) := by
  cases d with
  | zero => simpa [monomialCount_zero] using rank_cohomology_zero_le h
  | succ m =>
    obtain ⟨Φ, hΦ⟩ := exists_injective_dual C m
    have : Module.Finite ℚ (homol (freeS.obj C) (m + 1)) :=
      Module.rank_lt_aleph0_iff.1 (hd.trans_lt Cardinal.natCast_lt_aleph0)
    refine (LinearMap.rank_le_of_injective Φ hΦ).trans ?_
    rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, Module.finrank_eq_rank]
    exact hd

end StableMappingClass.RationalLoop
