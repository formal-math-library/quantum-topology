/-
The coinvariants of a nodal curve which need not be connected.
-/
import Canon.TopologicalTheories.ConformalBlocks.Labels
import Canon.Lemmas.ConformalBlock.Factorisation.SeparatingDecomposition
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Finite
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Restrict
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Nodal

/-!
# Coinvariants at a node of any compact surface

Two points of a compact Riemann surface are glued and each component has a further point.  The
part away from the components of the two branches splits off as a factor, and what is left is
either a connected surface or two connected ones, where the factorisation holds.  So the
coinvariants of the nodal curve are counted by those of the normalisation with a label and its
dual at the branches.

## Main definitions

* `FarTopology.ConformalBlocks.slCoinvariants`, `FarTopology.ConformalBlocks.nodalCoinvariants`.
* `FarTopology.ConformalBlocks.branchSumEquiv`: labels of the two branches beside those of a
  split surface.

## Main results

* `FarTopology.ConformalBlocks.finrank_nodal_eq`: the count.
-/

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear QuantumGroup Module

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- A space whose forms killing a subspace are a finite product of finite spaces. -/
theorem finite_and_finrank_quotient_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) {α : Type*} [Fintype α] {D : α → Type*} [∀ a, AddCommGroup (D a)]
    [∀ a, Module ℂ (D a)] [∀ a, Module.Finite ℂ (D a)]
    (e : W.dualAnnihilator ≃ₗ[ℂ] ∀ a, D a) :
    Module.Finite ℂ (V ⧸ W) ∧ finrank ℂ (V ⧸ W) = ∑ a, finrank ℂ (D a) := by
  let f := W.dualQuotEquivDualAnnihilator.trans e
  have : Module.Finite ℂ (Dual ℂ (V ⧸ W)) := Module.Finite.equiv f.symm
  have : Module.Finite ℂ (V ⧸ W) :=
    Module.Finite.of_injective (Dual.eval ℂ _) (eval_apply_injective ℂ)
  exact ⟨this, by rw [← Subspace.dual_finrank_eq, f.finrank_eq, finrank_pi_fintype]⟩

/-- The forms killing a subspace of finite codimension have that dimension. -/
theorem finrank_dualAnnihilator_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V)
    [Module.Finite ℂ (V ⧸ W)] : finrank ℂ W.dualAnnihilator = finrank ℂ (V ⧸ W) := by
  rw [← W.dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq]

/-- Adjoining the constants to tuples on two parts, the second containing them. -/
theorem mem_sup_span_one_iff {ι κ₁ κ₂ : Type*} (e : κ₁ ⊕ κ₂ ≃ ι)
    {E : Submodule ℂ (ι → LaurentSeries ℂ)} {E₁ : Submodule ℂ (κ₁ → LaurentSeries ℂ)}
    {E₂ : Submodule ℂ (κ₂ → LaurentSeries ℂ)}
    (h : ∀ c, c ∈ E ↔ (fun k => c (e (.inl k))) ∈ E₁ ∧ (fun k => c (e (.inr k))) ∈ E₂)
    (h₂ : (1 : κ₂ → LaurentSeries ℂ) ∈ E₂) (c : κ₁ ⊕ κ₂ → LaurentSeries ℂ) :
    c ∈ sumTuples (E₁ ⊔ ℂ ∙ 1) E₂ ↔ (fun i => c (e.symm i)) ∈ E ⊔ ℂ ∙ 1 := by
  rw [mem_sumTuples]
  simp only [Submodule.mem_sup, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨m, hm, _, ⟨r, rfl⟩, hc⟩, hc₂⟩
    refine ⟨fun i => c (e.symm i) - r • 1, (h _).2 ⟨?_, ?_⟩, _, ⟨r, rfl⟩,
      funext fun i => sub_add_cancel _ _⟩
    · convert hm using 1
      funext k
      have := congrFun hc k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, Function.comp_apply] at this
      simp [← this]
    · convert sub_mem hc₂ (E₂.smul_mem r h₂) using 1
      funext k
      simp
  · rintro ⟨m, hm, _, ⟨r, rfl⟩, hc⟩
    obtain ⟨hm₁, hm₂⟩ := (h m).1 hm
    have hc' : ∀ k, c k = m (e k) + r • 1 := fun k => by
      simpa using (congrFun hc (e k)).symm
    refine ⟨⟨_, hm₁, _, ⟨r, rfl⟩, funext fun k => by simp [hc']⟩, ?_⟩
    convert add_mem hm₂ (E₂.smul_mem r h₂) using 1
    funext k
    simp [hc']

/-- The labels of two branches beside those of a split surface. -/
def branchSumEquiv {ι κ₁ κ₂ : Type*} (e : κ₁ ⊕ κ₂ ≃ ι) :
    Option (Option κ₁) ⊕ κ₂ ≃ Option (Option ι) where
  toFun := Sum.elim (Option.map (Option.map fun k => e (.inl k))) fun k => some (some (e (.inr k)))
  invFun j := j.elim (.inl none) fun j => j.elim (.inl (some none))
    fun i => (e.symm i).map (fun k => some (some k)) id
  left_inv j := by rcases j with (_ | _ | k) | k <;> simp
  right_inv j := by
    rcases j with _ | _ | i
    · simp
    · simp
    · obtain ⟨k | k, rfl⟩ := e.surjective i <;> simp

/-- The labels of two surfaces with one branch each. -/
def branchPairEquiv {ι κ₁ κ₂ : Type*} (e : κ₁ ⊕ κ₂ ≃ ι) :
    Option κ₁ ⊕ Option κ₂ ≃ Option (Option ι) where
  toFun := Sum.elim (fun j => j.elim (some none) fun k => some (some (e (.inl k))))
    fun j => j.elim none fun k => some (some (e (.inr k)))
  invFun j := j.elim (.inr none) fun j => j.elim (.inl none) fun i => (e.symm i).map some some
  left_inv j := by rcases j with (_ | k) | (_ | k) <;> simp
  right_inv j := by
    rcases j with _ | _ | i
    · simp
    · simp
    · obtain ⟨k | k, rfl⟩ := e.surjective i <;> simp

variable {n K : ℕ} (hN : 2 ≤ n + 2) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coinvariants of the modules of labels at points of a surface. -/
abbrev slCoinvariants (P : InsertionData X ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :=
  (⨂[ℂ] i, slModule hN (lab i)) ⧸ conformalRelations P fun i => slRep hN (lab i)

/-- The coinvariants of the modules of labels on the surface with the two branches glued. -/
abbrev nodalCoinvariants (Q : InsertionData X (Option (Option ι)))
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :=
  (⨂[ℂ] i, slModule hN (lab i)) ⧸
    tupleRelations (fun i => slRep hN (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)

/-- The dimension of coinvariants depends on the labels alone. -/
theorem finrank_slCoinvariants_congr (P : InsertionData X ι)
    {lab lab' : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}}
    (h : ∀ i, lab i = lab' i) :
    finrank ℂ (slCoinvariants hN P lab) = finrank ℂ (slCoinvariants hN P lab') := by
  rw [funext h]

/-- The coinvariants, by the tuples of expansions. -/
theorem finrank_slCoinvariants_eq (P : InsertionData X ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    finrank ℂ (slCoinvariants hN P lab) = finrank ℂ ((⨂[ℂ] i, slModule hN (lab i)) ⧸
      tupleRelations (fun i => slRep hN (lab i)) P.expansions) :=
  (Submodule.quotEquivOfEq _ _ (conformalRelations_eq_tupleRelations P _)).finrank_eq

/-- Coinvariants of tuples which split along a partition of the labels. -/
theorem finrank_quotient_sumTuples {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] (e : κ₁ ⊕ κ₂ ≃ ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    {E : Submodule ℂ (ι → LaurentSeries ℂ)} {E₁ : Submodule ℂ (κ₁ → LaurentSeries ℂ)}
    {E₂ : Submodule ℂ (κ₂ → LaurentSeries ℂ)}
    (hE : ∀ c, c ∈ sumTuples E₁ E₂ ↔ (fun i => c (e.symm i)) ∈ E)
    [Module.Finite ℂ ((⨂[ℂ] k, slModule hN (lab (e (.inl k)))) ⧸
      tupleRelations (fun k => slRep hN (lab (e (.inl k)))) E₁)]
    [Module.Finite ℂ ((⨂[ℂ] k, slModule hN (lab (e (.inr k)))) ⧸
      tupleRelations (fun k => slRep hN (lab (e (.inr k)))) E₂)] :
    Module.Finite ℂ ((⨂[ℂ] i, slModule hN (lab i)) ⧸
        tupleRelations (fun i => slRep hN (lab i)) E) ∧
      finrank ℂ ((⨂[ℂ] i, slModule hN (lab i)) ⧸
          tupleRelations (fun i => slRep hN (lab i)) E) =
        finrank ℂ ((⨂[ℂ] k, slModule hN (lab (e (.inl k)))) ⧸
            tupleRelations (fun k => slRep hN (lab (e (.inl k)))) E₁) *
          finrank ℂ ((⨂[ℂ] k, slModule hN (lab (e (.inr k)))) ⧸
            tupleRelations (fun k => slRep hN (lab (e (.inr k)))) E₂) := by
  let Θ := (Submodule.Quotient.equiv _ _
    (PiTensorProduct.reindex ℂ (fun i => slModule hN (lab i)) e.symm)
    (map_reindex_tupleRelations (fun i => slRep hN (lab i)) e hE)).trans
    (sumQuotientEquiv E₁ E₂ fun k => slRep hN (lab (e k)))
  exact ⟨Module.Finite.equiv Θ.symm, Θ.finrank_eq.trans finrank_tensorProduct⟩

section Split

variable [CompactSpace X] (U V : TopologicalSpace.Opens X) [CompactSpace U] [CompactSpace V]
  (hUV : IsCompl (U : Set X) V) {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
  [DecidableEq κ₂]

omit [CompactSpace X] [CompactSpace U] [CompactSpace V] in
include hUV in
/-- The coinvariants of a disjoint union are counted by the product. -/
theorem finrank_slCoinvariants_split (P : InsertionData X ι) (e : κ₁ ⊕ κ₂ ≃ ι)
    (hU : ∀ k, P.point (e (.inl k)) ∈ U) (hV : ∀ k, P.point (e (.inr k)) ∈ V)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    finrank ℂ (slCoinvariants hN P lab) =
      finrank ℂ (slCoinvariants hN (leftPart U P e hU) fun k => lab (e (.inl k))) *
        finrank ℂ (slCoinvariants hN (rightPart P V e hV) fun k => lab (e (.inr k))) := by
  rw [(coinvariantsSplitEquiv U P V hUV e hU hV fun i => slRep hN (lab i)).finrank_eq,
    finrank_tensorProduct, finrank_slCoinvariants_eq, finrank_slCoinvariants_eq]

omit [Fintype ι] [DecidableEq ι] [CompactSpace X] [CompactSpace U] [CompactSpace V] [Fintype κ₁]
  [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] in
include hUV in
/-- The functions vanishing at two branches in one part split. -/
theorem mem_nodeTuples_split_iff (Q : InsertionData X (Option (Option ι))) (e₀ : κ₁ ⊕ κ₂ ≃ ι)
    (hU : ∀ k, Q.point (branchSumEquiv e₀ (.inl k)) ∈ U)
    (hV : ∀ k, Q.point (branchSumEquiv e₀ (.inr k)) ∈ V) (c : ι → LaurentSeries ℂ) :
    c ∈ nodeTuples Q ↔
      (fun k => c (e₀ (.inl k))) ∈ nodeTuples (leftPart U Q (branchSumEquiv e₀) hU) ∧
        (fun k => c (e₀ (.inr k))) ∈ (rightPart Q V (branchSumEquiv e₀) hV).expansions := by
  have hsplit := fun {d} => mem_expansions_split_iff U Q V hUV (branchSumEquiv e₀) hU hV (c := d)
  constructor
  · rintro ⟨d', ⟨d, hd, hdb, hdd⟩, hda, hdc⟩
    obtain ⟨h₁, h₂⟩ := hsplit.1 hd
    refine ⟨⟨fun j => d' (j.map fun k => e₀ (.inl k)), ⟨_, h₁, hdb, fun j => hdd _⟩, hda,
      fun k => hdc _⟩, ?_⟩
    convert h₂ using 1
    exact funext fun k => ((hdd _).trans (hdc _)).symm
  · rintro ⟨⟨d', ⟨d₁, hd₁, hdb, hdd⟩, hda, hdc⟩, h₂⟩
    let d : Option (Option ι) → LaurentSeries ℂ := fun j =>
      Sum.elim d₁ (fun k => c (e₀ (.inr k))) ((branchSumEquiv e₀).symm j)
    have hd : d ∈ Q.expansions := hsplit.2 ⟨by simpa [d] using hd₁, by simpa [d] using h₂⟩
    refine ⟨fun j => d (some j), ⟨d, hd, hdb, fun _ => rfl⟩, ?_, fun i => ?_⟩
    · rw [← hdd] at hda
      exact hda
    · obtain ⟨k | k, rfl⟩ := e₀.surjective i
      · simp [d, branchSumEquiv, hdd, hdc]
      · simp [d, branchSumEquiv]

omit [CompactSpace X] [CompactSpace U] in
include hUV in
/-- **The part away from the branches splits off.** -/
theorem finrank_nodal_split (Q : InsertionData X (Option (Option ι))) (e₀ : κ₁ ⊕ κ₂ ≃ ι)
    (hU : ∀ k, Q.point (branchSumEquiv e₀ (.inl k)) ∈ U)
    (hV : ∀ k, Q.point (branchSumEquiv e₀ (.inr k)) ∈ V)
    [Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}]
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (hfin : Module.Finite ℂ (nodalCoinvariants hN (leftPart U Q (branchSumEquiv e₀) hU)
      fun k => lab (e₀ (.inl k))))
    (heq : finrank ℂ (nodalCoinvariants hN (leftPart U Q (branchSumEquiv e₀) hU)
        fun k => lab (e₀ (.inl k))) =
      ∑ μ, finrank ℂ (slCoinvariants hN (leftPart U Q (branchSumEquiv e₀) hU)
        (branchLabels (fun k => lab (e₀ (.inl k))) μ))) :
    Module.Finite ℂ (nodalCoinvariants hN Q lab) ∧
      finrank ℂ (nodalCoinvariants hN Q lab) =
        ∑ μ, finrank ℂ (slCoinvariants hN Q (branchLabels lab μ)) := by
  have := hfin
  have : Module.Finite ℂ ((⨂[ℂ] k, slModule hN (lab (e₀ (.inr k)))) ⧸
      tupleRelations (fun k => slRep hN (lab (e₀ (.inr k))))
        (rightPart Q V (branchSumEquiv e₀) hV).expansions) := by
    rw [← conformalRelations_eq_tupleRelations]
    exact finite_quotient_conformalRelations_sl hN _ _
  obtain ⟨hf, he⟩ := finrank_quotient_sumTuples hN e₀ lab
    (E := nodeTuples Q ⊔ ℂ ∙ 1)
    (E₁ := nodeTuples (leftPart U Q (branchSumEquiv e₀) hU) ⊔ ℂ ∙ 1)
    (mem_sup_span_one_iff e₀ (mem_nodeTuples_split_iff U V hUV Q e₀ hU hV)
      (rightPart Q V (branchSumEquiv e₀) hV).one_mem_expansions)
  refine ⟨hf, ?_⟩
  rw [he, heq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [finrank_slCoinvariants_split hN U V hUV Q (branchSumEquiv e₀) hU hV]
  exact congrArg₂ (· * ·) (finrank_slCoinvariants_congr hN _ (by rintro (_ | _ | k) <;> rfl))
    (finrank_slCoinvariants_eq hN _ _).symm

end Split

/-- The case of a connected surface. -/
theorem finrank_nodal_of_connected [CompactSpace X] [ConnectedSpace X] [Nonempty ι]
    [hL : Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}]
    (Q : InsertionData X (Option (Option ι)))
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    Module.Finite ℂ (nodalCoinvariants hN Q lab) ∧
      finrank ℂ (nodalCoinvariants hN Q lab) =
        ∑ μ, finrank ℂ (slCoinvariants hN Q (branchLabels lab μ)) := by
  have := fun μ => finite_quotient_conformalRelations_sl hN Q (branchLabels lab μ)
  choose z hz0 hz _ using exists_invariant_slRep (K := K) hN
  obtain ⟨hL', E, -⟩ := exists_nodalVacua_equiv_pi hN Q lab z hz hz0
  obtain rfl := Subsingleton.elim hL' hL
  have : ∀ μ, Module.Finite ℂ (slVacua hN Q (branchLabels lab μ)) := fun μ =>
    Module.Finite.equiv (conformalRelations Q _).dualQuotEquivDualAnnihilator
  obtain ⟨hf, he⟩ := finite_and_finrank_quotient_eq _ E.symm
  exact ⟨hf, he.trans (Finset.sum_congr rfl fun μ _ => finrank_dualAnnihilator_eq _)⟩

/-- The case of two connected surfaces with one branch each. -/
theorem finrank_nodal_of_separating [CompactSpace X]
    [hL : Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}]
    (U V : TopologicalSpace.Opens X) (hUV : IsCompl (U : Set X) V) [CompactSpace U]
    [ConnectedSpace U] [CompactSpace V] [ConnectedSpace V] {κ₁ κ₂ : Type*} [Fintype κ₁]
    [DecidableEq κ₁] [Nonempty κ₁] [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂]
    (Q : InsertionData X (Option (Option ι))) (e₀ : κ₁ ⊕ κ₂ ≃ ι)
    (hU : ∀ k, Q.point (branchPairEquiv e₀ (.inl k)) ∈ U)
    (hV : ∀ k, Q.point (branchPairEquiv e₀ (.inr k)) ∈ V)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    Module.Finite ℂ (nodalCoinvariants hN Q lab) ∧
      finrank ℂ (nodalCoinvariants hN Q lab) =
        ∑ μ, finrank ℂ (slCoinvariants hN Q (branchLabels lab μ)) := by
  set e := branchPairEquiv e₀ with he
  set P₁ := leftPart U Q e hU
  set P₂ := rightPart Q V e hV
  have hsplit := fun {d} => mem_expansions_split_iff U Q V hUV e hU hV (c := d)
  have hnode : ∀ c, c ∈ nodeTuples Q ↔ (fun k => c (e₀ (.inl k))) ∈ pointTuples P₁ ∧
      (fun k => c (e₀ (.inr k))) ∈ pointTuples P₂ := fun c => by
    rw [pointTuples, pointTuples, P₁.mem_pointExpansions_iff, P₂.mem_pointExpansions_iff]
    constructor
    · rintro ⟨d', ⟨d, hd, hdb, hdd⟩, hda, hdc⟩
      obtain ⟨h₁, h₂⟩ := hsplit.1 hd
      rw [← hdd] at hda
      exact ⟨⟨_, h₁, hda, fun k => (hdd _).trans (hdc _)⟩,
        ⟨_, h₂, hdb, fun k => (hdd _).trans (hdc _)⟩⟩
    · rintro ⟨⟨d₁, hd₁, hda, hdc₁⟩, ⟨d₂, hd₂, hdb, hdc₂⟩⟩
      let d : Option (Option ι) → LaurentSeries ℂ := fun j => Sum.elim d₁ d₂ (e.symm j)
      refine ⟨fun j => d (some j),
        ⟨d, hsplit.2 ⟨by simpa [d] using hd₁, by simpa [d] using hd₂⟩, hdb, fun _ => rfl⟩, hda,
        fun i => ?_⟩
      obtain ⟨k | k, rfl⟩ := e₀.surjective i
      · simp [d, he, branchPairEquiv, hdc₁]
      · simp [d, he, branchPairEquiv, hdc₂]
  obtain ⟨lab', rfl⟩ : ∃ lab' : ι → CFT.Propagation.LevelLabel n K,
      (fun i => labelEquiv n K (lab' i)) = lab :=
    ⟨fun i => (labelEquiv n K).symm (lab i),
      funext fun i => (labelEquiv n K).apply_symm_apply (lab i)⟩
  let _ : Fintype (CFT.Propagation.LevelLabel n K) := Fintype.ofEquiv _ (labelEquiv n K).symm
  let π := fun a : CFT.Propagation.LevelLabel n K => slRep hN (labelEquiv n K a)
  obtain ⟨E⟩ := exists_separatingBlocks_equiv_pi P₁ P₂ π (fun _ _ => rfl)
    (isIntegrableModule_slRep hN) fun k => lab' (e₀ k)
  let B₁ := fun a => conformalRelations P₁ fun j => π (Option.elim j a fun k => lab' (e₀ (.inl k)))
  let B₂ := fun a : CFT.Propagation.LevelLabel n K =>
    conformalRelations P₂ fun j => π (Option.elim j a.rev fun k => lab' (e₀ (.inr k)))
  have hB₁ : ∀ a, Module.Finite ℂ _ := fun a => finite_quotient_conformalRelations_sl hN P₁
    fun j => labelEquiv n K (Option.elim j a fun k => lab' (e₀ (.inl k)))
  have hB₂ : ∀ a : CFT.Propagation.LevelLabel n K, Module.Finite ℂ _ := fun a =>
    finite_quotient_conformalRelations_sl hN P₂
      fun j => labelEquiv n K (Option.elim j a.rev fun k => lab' (e₀ (.inr k)))
  have : ∀ a, Module.Finite ℂ (B₁ a).dualAnnihilator := fun a =>
    have := hB₁ a
    Module.Finite.equiv (B₁ a).dualQuotEquivDualAnnihilator
  have : ∀ a, Module.Finite ℂ (B₂ a).dualAnnihilator := fun a =>
    have := hB₂ a
    Module.Finite.equiv (B₂ a).dualQuotEquivDualAnnihilator
  obtain ⟨hf, hrank⟩ := finite_and_finrank_quotient_eq
    (D := fun a => (B₁ a).dualAnnihilator ⊗[ℂ] (B₂ a).dualAnnihilator) _ E
  have hnode' : ∀ c, c ∈ sumTuples (pointTuples P₁) (pointTuples P₂) ⊔ ℂ ∙ 1 ↔
      (fun i => c (e₀.symm i)) ∈ nodeTuples Q ⊔ ℂ ∙ 1 := fun c => by
    simp only [Submodule.mem_sup, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨m, hm, _, ⟨r, rfl⟩, rfl⟩
      exact ⟨fun i => m (e₀.symm i), (hnode _).2 (by simpa [mem_sumTuples, Function.comp_def] using hm), _,
        ⟨r, rfl⟩, funext fun i => by simp⟩
    · rintro ⟨m, hm, _, ⟨r, rfl⟩, hc⟩
      refine ⟨fun k => m (e₀ k), mem_sumTuples.2 ((hnode m).1 hm), _, ⟨r, rfl⟩, funext fun k => ?_⟩
      simpa using congrFun hc (e₀ k)
  let Θ := Submodule.Quotient.equiv _ _
    (PiTensorProduct.reindex ℂ (fun i => slModule hN (labelEquiv n K (lab' i))) e₀.symm)
    (map_reindex_tupleRelations (fun i => slRep hN (labelEquiv n K (lab' i))) e₀ hnode')
  have := hf
  refine ⟨Module.Finite.equiv Θ.symm, ?_⟩
  rw [Θ.finrank_eq]
  refine hrank.trans (Fintype.sum_equiv (labelEquiv n K) _ _ fun a => ?_)
  have := hB₁ a
  have := hB₂ a
  rw [finrank_tensorProduct, finrank_dualAnnihilator_eq, finrank_dualAnnihilator_eq,
    finrank_slCoinvariants_split hN U V hUV Q e hU hV]
  refine congrArg₂ (· * ·) (finrank_slCoinvariants_congr hN P₁
    (lab := fun j => labelEquiv n K (Option.elim j a fun k => lab' (e₀ (.inl k)))) ?_)
    (finrank_slCoinvariants_congr hN P₂
      (lab := fun j => labelEquiv n K (Option.elim j a.rev fun k => lab' (e₀ (.inr k)))) ?_)
  · rintro (_ | k) <;> rfl
  · rintro (_ | k)
    exacts [labelEquiv_rev a, rfl]

/-- **The coinvariants of a nodal curve are counted by those of its normalisation.** -/
theorem finrank_nodal_eq [CompactSpace X] (Q : InsertionData X (Option (Option ι)))
    (hp : ∀ y : X, ∃ i, Q.point (some (some i)) ∈ connectedComponent y)
    [Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}]
    (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}) :
    Module.Finite ℂ (nodalCoinvariants hN Q lab) ∧
      finrank ℂ (nodalCoinvariants hN Q lab) =
        ∑ μ, finrank ℂ (slCoinvariants hN Q (branchLabels lab μ)) := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  set b := Q.point none
  set a := Q.point (some none)
  have hclopen : ∀ x : X, IsClopen (connectedComponent x) := fun x => isClopen_connectedComponent
  let W : TopologicalSpace.Opens X :=
    ⟨connectedComponent a ∪ connectedComponent b, (hclopen a).isOpen.union (hclopen b).isOpen⟩
  let R : TopologicalSpace.Opens X :=
    ⟨(W : Set X)ᶜ, ((hclopen a).union (hclopen b)).isClosed.isOpen_compl⟩
  have : CompactSpace W :=
    isCompact_iff_compactSpace.1 ((hclopen a).union (hclopen b)).isClosed.isCompact
  have : CompactSpace R :=
    isCompact_iff_compactSpace.1 ((hclopen a).union (hclopen b)).compl.isClosed.isCompact
  let e₀ : {i // Q.point (some (some i)) ∈ W} ⊕ {i // ¬Q.point (some (some i)) ∈ W} ≃ ι :=
    Equiv.sumCompl _
  have hU : ∀ k, Q.point (branchSumEquiv e₀ (.inl k)) ∈ W := by
    rintro (_ | _ | ⟨i, hi⟩)
    exacts [Or.inr mem_connectedComponent, Or.inl mem_connectedComponent, hi]
  have hV : ∀ k, Q.point (branchSumEquiv e₀ (.inr k)) ∈ R := fun ⟨i, hi⟩ => hi
  set Q' := leftPart W Q (branchSumEquiv e₀) hU
  suffices h : Module.Finite ℂ (nodalCoinvariants hN Q' fun k => lab (e₀ (.inl k))) ∧
      finrank ℂ (nodalCoinvariants hN Q' fun k => lab (e₀ (.inl k))) =
        ∑ μ, finrank ℂ (slCoinvariants hN Q' (branchLabels (fun k => lab (e₀ (.inl k))) μ)) from
    finrank_nodal_split hN W R isCompl_compl Q e₀ hU hV lab h.1 h.2
  obtain ⟨ia, hia⟩ := hp a
  obtain ⟨ib, hib⟩ := hp b
  have : Nonempty {i // Q.point (some (some i)) ∈ W} := ⟨⟨ia, Or.inl hia⟩⟩
  by_cases hab : connectedComponent a = connectedComponent b
  · have : ConnectedSpace W := isConnected_iff_connectedSpace.1 <| by
      show IsConnected (connectedComponent a ∪ connectedComponent b)
      rw [hab, Set.union_self]
      exact isConnected_connectedComponent
    exact finrank_nodal_of_connected hN Q' _
  · have hdisj : Disjoint (connectedComponent a) (connectedComponent b) :=
      connectedComponent_disjoint hab
    let A : TopologicalSpace.Opens W :=
      ⟨Subtype.val ⁻¹' connectedComponent a, (hclopen a).isOpen.preimage continuous_subtype_val⟩
    let B : TopologicalSpace.Opens W :=
      ⟨Subtype.val ⁻¹' connectedComponent b, (hclopen b).isOpen.preimage continuous_subtype_val⟩
    have hAB : IsCompl (A : Set W) B :=
      ⟨hdisj.preimage _, codisjoint_iff_le_sup.2 fun y _ => y.2⟩
    have hcon : ∀ x, connectedComponent x ⊆ (W : Set X) →
        IsConnected (Subtype.val ⁻¹' connectedComponent x : Set W) := fun x hx => by
      refine ⟨⟨⟨x, hx mem_connectedComponent⟩, mem_connectedComponent⟩,
        Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      convert isPreconnected_connectedComponent (x := x) using 1
      exact Set.image_preimage_eq_of_subset fun y hy => ⟨⟨y, hx hy⟩, rfl⟩
    have : ConnectedSpace A :=
      isConnected_iff_connectedSpace.1 (hcon a Set.subset_union_left)
    have : ConnectedSpace B :=
      isConnected_iff_connectedSpace.1 (hcon b Set.subset_union_right)
    have : CompactSpace A := isCompact_iff_compactSpace.1
      ((hclopen a).isClosed.preimage continuous_subtype_val).isCompact
    have : CompactSpace B := isCompact_iff_compactSpace.1
      ((hclopen b).isClosed.preimage continuous_subtype_val).isCompact
    let p := fun k : {i // Q.point (some (some i)) ∈ W} =>
      Q.point (some (some k.1)) ∈ connectedComponent a
    have : Nonempty {k // p k} := ⟨⟨⟨ia, Or.inl hia⟩, hia⟩⟩
    have : Nonempty {k // ¬p k} :=
      ⟨⟨⟨ib, Or.inr hib⟩, fun h => Set.disjoint_left.1 hdisj h hib⟩⟩
    refine finrank_nodal_of_separating hN A B hAB Q' (Equiv.sumCompl p) ?_ ?_ _
    · rintro (_ | ⟨k, hk⟩)
      exacts [mem_connectedComponent (x := a), hk]
    · rintro (_ | ⟨⟨i, hi⟩, hk⟩)
      exacts [mem_connectedComponent (x := b), hi.resolve_left hk]

end FarTopology.ConformalBlocks
