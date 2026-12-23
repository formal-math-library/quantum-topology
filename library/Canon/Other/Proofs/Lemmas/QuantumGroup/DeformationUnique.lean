import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.SingularGeneration
import Canon.Other.Proofs.QuantumGroup.FormalParameter
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Deformation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Uniqueness of quantum deformations

In finite type, weight representations with weight spaces of the same ranks are isomorphic over a
field at a parameter that is no root of unity, and over formal power series in characteristic zero
at a parameter that is no root of unity and has constant term one. A quantum deformation has the
weight multiplicities of its module, as both have bases of weight vectors with the weights of one
family. So two quantum deformations of a module at `q = exp (c ℏ)` are isomorphic.

## Main results

* `Canon.WeightRepresentation.nonempty_iso_of_finrank_eq`
* `Canon.WeightRepresentation.nonempty_iso_of_finrank_eq_series`
* `Canon.WeightRepresentation.IsQuantumDeformation.finrank_weightSpace`
* `Canon.WeightRepresentation.IsQuantumDeformation.nonempty_iso`
-/

noncomputable section

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

/-- Over a field, in finite type and off roots of unity, the weight space dimensions determine a
weight representation. -/
theorem nonempty_iso_of_finrank_eq {K : Type u} [Field K] {q : Kˣ} (hD : D.IsFiniteType)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (V W : WeightRepresentation R q)
    (h : ∀ μ, Module.finrank K (V.weightSpace μ) = Module.finrank K (W.weightSpace μ)) :
    Nonempty (V ≅ W) :=
  (V.isSingularlyGenerated_of_generic hD hq).nonempty_iso hD
    (W.isSingularlyGenerated_of_generic hD hq) h

open IsLocalRing in
/-- Over formal power series, at a parameter off roots of unity with constant term one, the
weight space ranks determine a weight representation. -/
theorem nonempty_iso_of_finrank_eq_series {k : Type u} [Field k] [CharZero k]
    {q : (PowerSeries k)ˣ} (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hq1 : PowerSeries.constantCoeff (q : PowerSeries k) = 1) (V W : WeightRepresentation R q)
    (h : ∀ μ, Module.finrank (PowerSeries k) (V.weightSpace μ) =
      Module.finrank (PowerSeries k) (W.weightSpace μ)) :
    Nonempty (V ≅ W) := by
  have : CharZero (ResidueField (PowerSeries k)) :=
    charZero_of_injective_ringHom ((residue (PowerSeries k)).comp PowerSeries.C).injective
  have hres : residue (PowerSeries k) (q : PowerSeries k) = 1 := by
    rw [← map_one (residue (PowerSeries k)), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, map_sub, hq1,
      map_one, sub_self, isUnit_zero_iff]
    exact zero_ne_one
  exact (V.isSingularlyGenerated_of_residue hD hq hres).nonempty_iso hD
    (W.isSingularlyGenerated_of_residue hD hq hres) h

/-- Where a basis consists of vectors in independent submodules, each of these is free on the
members of the basis in it. -/
theorem finrank_eq_card_of_weightBasis {S M X : Type*} [CommRing S] [Nontrivial S] [AddCommGroup M]
    [Module S M] [DecidableEq X] {N : X → Submodule S M} (hN : iSupIndep N) {n : Type*}
    [Fintype n] (b : Module.Basis n S M) (wt : n → X) (hb : ∀ k, b k ∈ N (wt k)) (μ : X) :
    Module.Free S (N μ) ∧ Module.finrank S (N μ) = Fintype.card {k // wt k = μ} := by
  let v : {k // wt k = μ} → M := fun k => b k.1
  have hli : LinearIndependent S v := b.linearIndependent.comp _ Subtype.val_injective
  have hspan : N μ = Submodule.span S (Set.range v) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · have h := b.sum_repr x
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => wt k = μ)] at h
      have h₁ : ∑ k with wt k = μ, b.repr x k • b k ∈ Submodule.span S (Set.range v) :=
        Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, rfl⟩)
      have h₂ : ∑ k with ¬wt k = μ, b.repr x k • b k = 0 := by
        refine Submodule.disjoint_def.1 (hN μ) _ ?_ (Submodule.sum_mem _ fun k hk =>
          Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (wt k)
            (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hk).2 (hb k))))
        rw [eq_sub_of_add_eq' h]
        refine sub_mem hx (Submodule.sum_mem _ fun k hk => ?_)
        exact (Finset.mem_filter.1 hk).2 ▸ Submodule.smul_mem _ _ (hb k)
      rw [h₂, add_zero] at h
      exact h ▸ h₁
    · rintro _ ⟨k, rfl⟩
      exact k.2 ▸ hb k.1
  rw [hspan]
  exact ⟨Module.Free.of_basis (Module.Basis.span hli), finrank_span_eq_card hli⟩

section Classical

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]

/-- A quantum deformation has the weight multiplicities of its module. -/
theorem IsQuantumDeformation.finrank_weightSpace {S : Type*} [CommRing S] [IsDomain S] {q : Sˣ}
    {W : WeightRepresentation D.weightLattice q} (h : IsQuantumDeformation V W) (μ : I → ℤ) :
    Module.finrank S (W.weightSpace μ) = Module.finrank ℂ (lieWeightSpace (D := D) V μ) := by
  classical
  obtain ⟨-, -, A, _, _, p, F, n, b, wt, -, ⟨ε₁, -, b₁, h₁⟩, ε, -, b₂, h₂⟩ := h
  rw [(finrank_eq_card_of_weightBasis W.weightSpace_indep b₂ wt (fun j => (h₂ j).1) μ).2,
    (finrank_eq_card_of_weightBasis (iSupIndep_lieWeightSpace (D := D) (V := V)) b₁ wt
      (fun j => (h₁ j).1) μ).2]

/-- Two quantum deformations of a module at `q = exp (c ℏ)` are isomorphic. -/
theorem IsQuantumDeformation.nonempty_iso {c : ℂ}
    {W W' : WeightRepresentation D.weightLattice (QuantumGroup.formalExp c)}
    (hW : IsQuantumDeformation V W) (hW' : IsQuantumDeformation V W') : Nonempty (W ≅ W') := by
  refine nonempty_iso_of_finrank_eq_series hW.1 (fun n hn => hW.2.1 n hn.ne') ?_ W W'
    fun μ => (hW.finrank_weightSpace μ).trans (hW'.finrank_weightSpace μ).symm
  simp [QuantumGroup.formalExp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale]

end Classical

end Canon.WeightRepresentation
