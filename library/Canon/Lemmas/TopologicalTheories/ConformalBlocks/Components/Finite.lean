/-
Coinvariants on compact Riemann surfaces that need not be connected are finite-dimensional.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties

/-!
# Finite-dimensional coinvariants

The Laurent tails of functions have finite codimension on every compact Riemann surface, connected
or not, with any number of marked points.  So the coinvariants of integrable modules are
finite-dimensional.

## Main results

* `FarTopology.ConformalBlocks.finite_quotient_conformalRelations_sl`: finite coinvariants.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent QuantumGroup

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- **Coinvariants are finite-dimensional** on every compact Riemann surface, connected or not,
for integrable modules at any finite set of points. -/
theorem finite_quotient_conformalRelations_sl {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : InsertionData X ι) (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) :
    Module.Finite ℂ
      ((⨂[ℂ] i, slModule hN (lab i)) ⧸ conformalRelations P fun i => slRep hN (lab i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hV : ∀ i, ∃ V : Submodule ℂ (slModule hN (lab i)), V.FG ∧ slHighestVector hN (lab i) ∈ V ∧
      ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x, ∀ u ∈ V,
        (slRep hN (lab i)).toLieHom (loop (slTraceForm_lieInvariant _) (slTraceForm_isSymm _)
          (c ⊗ₜ x)) u ∈ V := fun i => by
    obtain ⟨-, -, hpos, hup, hH, -⟩ := isIntegrableHighestWeight_slRep hN (lab i)
    exact exists_fg_stable_sl _ (fun f x hf => hpos f hf x) (fun a b _ h => hup a b h)
      (fun a => ⟨_, hH a⟩) (slRep_rootLoop_pow_apply_eq_zero hN _)
  choose V hfg hvV hstab using hV
  have := P.finite_quotient_expansions_sup_powerTuples
  obtain ⟨U, hU, hUtop⟩ := exists_fg_sup_tupleRelations_eq_top (fun i => slRep hN (lab i))
    (E := P.expansions) hfg hstab
    (fun i S hVS hS => eq_top_of_op_mem _ (slRep_eq_top_of_mem hN _) S (hVS (hvV i)) hS)
    span_single_union_mixedMatrix_eq_top fun i x hx k u => by
      rcases hx with ⟨a, c, h, rfl⟩ | ⟨a, c, h, rfl⟩
      · exact slRep_rootLoop_pow_apply_eq_zero hN _ a c h _ u
      · exact exists_pow_mixedMatrix_apply_eq_zero (slRep hN (lab i)) (fun A B => rfl)
          (slRep_rootLoop_pow_apply_eq_zero hN _) a c h _ u
  have htop : conformalRelations P (fun i => slRep hN (lab i)) ⊔ U = ⊤ := by
    refine top_unique (hUtop.ge.trans (sup_le_sup_right (Submodule.span_le.2 ?_) _))
    rintro _ ⟨c, ⟨f, hf, hc⟩, x, u, rfl⟩
    rw [SetLike.mem_coe, tupleAction_apply, LinearMap.sum_apply]
    exact Submodule.subset_span ⟨x, f, c, u, hf, hc, rfl⟩
  have : Module.Finite ℂ U := Module.Finite.iff_fg.2 hU
  refine Module.Finite.of_surjective ((conformalRelations P _).mkQ.comp U.subtype) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
  have h := congrArg (Submodule.map (conformalRelations P fun i => slRep hN (lab i)).mkQ) htop
  rwa [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_top,
    Submodule.range_mkQ] at h

end FarTopology.ConformalBlocks

end
