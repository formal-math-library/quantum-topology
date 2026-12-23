/-
Spanning of the coinvariants of the smoothed curves for sl(N), and the bound on their dimension.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Finite
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.FamilyFunctions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.NodalBound

/-!
# Coinvariants of smoothed curves for `sl(N)`

For the integrable modules of level `K` finitely many tensors span modulo any family which reaches
the monomials up to poles of bounded order, with coefficients in its functions of the parameter.
For the families of a nodal curve tensors spanning its coinvariants still span at nearby values, so
there the coinvariants are at most those of the normalisation summed over the labels at the node.

## Main results

* `FarTopology.ConformalBlocks.exists_span_slModule`.
* `FarTopology.ConformalBlocks.eventually_finrank_familyRelations_le`.
-/

noncomputable section

open scoped TensorProduct Topology
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent QuantumGroup
  Filter Module

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

attribute [local instance] parameterCommRing

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finitely many tensors span** modulo a family which reaches the monomials up to poles of
bounded order, with coefficients in its functions of the parameter. -/
theorem exists_span_slModule {Par : Type*} {R : Subalgebra ℂ (Par → ℂ)}
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    {E : Set (seriesFamilies R ι)} {n₀ : ℤ}
    (hE : ∀ i, ∀ k < 0, ∃ c ∈ E, ∀ t j, ∀ n < n₀, (monomialAt i k j - c.1 t j).coeff n = 0) :
    ∃ u : Finset (⨂[ℂ] i, slModule hN (lab i)),
      relationCurves E (ρ := fun i => slRep hN (lab i))
          (fun i => isSmoothModule_slRep hN (lab i)) ⊔
        Submodule.span R (constCurve R '' (u : Set (⨂[ℂ] i, slModule hN (lab i)))) = ⊤ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hV : ∀ i, ∃ V : Submodule ℂ (slModule hN (lab i)), V.FG ∧ slHighestVector hN (lab i) ∈ V ∧
      ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x, ∀ u ∈ V,
        (slRep hN (lab i)).toLieHom (loop (slTraceForm_lieInvariant _) (slTraceForm_isSymm _)
          (c ⊗ₜ x)) u ∈ V := fun i => by
    obtain ⟨-, -, hpos, hup, hH, -⟩ := isIntegrableHighestWeight_slRep hN (lab i)
    exact exists_fg_stable_sl _ (fun f x hf => hpos f hf x) (fun a b _ h => hup a b h)
      (fun a => ⟨_, hH a⟩) (slRep_rootLoop_pow_apply_eq_zero hN _)
  choose V hfg hvV hstab using hV
  exact exists_span_modulo_relationCurves (fun i => isSmoothModule_slRep hN (lab i)) hfg hstab
    (fun i S hVS hS => eq_top_of_op_mem _ (slRep_eq_top_of_mem hN _) S (hVS (hvV i)) hS)
    span_single_union_mixedMatrix_eq_top (fun i x hx k u => by
      rcases hx with ⟨a, c, h, rfl⟩ | ⟨a, c, h, rfl⟩
      · exact slRep_rootLoop_pow_apply_eq_zero hN _ a c h _ u
      · exact exists_pow_mixedMatrix_apply_eq_zero (slRep hN (lab i)) (fun A B => rfl)
          (slRep_rootLoop_pow_apply_eq_zero hN _) a c h _ u) hE

/-- A spanning family bounds the dimension of a quotient. -/
theorem finite_and_finrank_quotient_le_of_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : Submodule ℂ V} {d : ℕ} {u : Fin d → V}
    (h : W ⊔ Submodule.span ℂ (Set.range u) = ⊤) :
    Module.Finite ℂ (V ⧸ W) ∧ finrank ℂ (V ⧸ W) ≤ d := by
  have h' := congrArg (Submodule.map W.mkQ) h
  rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_top,
    Submodule.range_mkQ, Submodule.map_span, ← Set.range_comp] at h'
  have : Module.Finite ℂ (V ⧸ W) :=
    Module.Finite.of_fg_top (h' ▸ Submodule.fg_span (Set.finite_range _))
  refine ⟨this, ?_⟩
  have := finrank_range_le_card (R := ℂ) (W.mkQ ∘ u)
  rwa [Set.finrank, h', finrank_top, Fintype.card_fin] at this

/-- **The coinvariants of nearby smoothed curves are bounded** by those of the normalisation,
summed over the labels at the node. -/
theorem eventually_finrank_familyRelations_le {n : ℕ} (hN : 2 ≤ n + 2) {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
    (Q : InsertionData X (Option (Option ι)))
    (hx : ∀ y : X, ∃ i, Q.point (some (some i)) ∈ connectedComponent y) {r S r₀ : ℝ}
    (hr₀ : 0 < r₀) {n₀ : ℤ}
    (hE : ∀ i, ∀ k < 0, ∃ c ∈ nodalFamilies Q r S r₀,
      ∀ z j, ∀ m < n₀, (monomialAt i k j - c.1 z j).coeff m = 0)
    (hext : ∀ f ∈ nodalFunctions Q (some none) none,
      ∃ c ∈ nodalFamilies Q r S r₀, c.1 0 = otherExpansions Q f)
    [Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}]
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      Module.Finite ℂ ((⨂[ℂ] i, slModule hN (lab i)) ⧸
        familyRelations (fun i => slRep hN (lab i)) (nodalFamilies Q r S r₀) z) ∧
      finrank ℂ ((⨂[ℂ] i, slModule hN (lab i)) ⧸
          familyRelations (fun i => slRep hN (lab i)) (nodalFamilies Q r S r₀) z) ≤
        ∑ μ, finrank ℂ (slCoinvariants hN Q (branchLabels lab μ)) := by
  obtain ⟨hfin, hle⟩ := finrank_nodal_eq hN Q hx lab
  obtain ⟨w, hw⟩ := exists_span_slModule hN lab hE
  set W := tupleRelations (fun i => slRep hN (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)
  set b := Module.finBasis ℂ (nodalCoinvariants hN Q lab)
  choose u hu using fun i => W.mkQ_surjective (b i)
  have htop : familyRelations (fun i => slRep hN (lab i)) (nodalFamilies Q r S r₀) 0 ⊔
      Submodule.span ℂ (Set.range u) = ⊤ := by
    rw [familyRelations_nodalFamilies_zero _ hext, ← Submodule.comap_map_mkQ, Submodule.map_span,
      ← Set.range_comp, show W.mkQ ∘ u = b from funext hu, b.span_eq, Submodule.comap_top]
  obtain ⟨δ, hδ0, hδ⟩ := exists_smul_mem_of_span_at
    (fun i => isSmoothModule_slRep hN (lab i)) hw htop
  have hcont := (analyticAt_zero hr₀ δ).continuousAt.eventually_ne
    (show δ.1 0 ≠ 0 by rw [hδ0]; exact one_ne_zero)
  filter_upwards [hcont] with z hz
  obtain ⟨hf, hd⟩ := finite_and_finrank_quotient_le_of_span
    (familyRelations_sup_span_eq_top (fun i => isSmoothModule_slRep hN (lab i)) hδ hz)
  exact ⟨hf, hd.trans_eq hle⟩

end FarTopology.ConformalBlocks

end
