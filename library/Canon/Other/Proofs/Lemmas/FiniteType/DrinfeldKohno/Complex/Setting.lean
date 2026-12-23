import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.DeformationUnique
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SumOfSimples
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.HighestFamily

/-!
# A module and its deformation as sums of the same simples

A finite-dimensional module of Serre's Lie algebra and a deformation at a parameter that is no
root of unity are sums of simples with the same highest weights, and simples of one highest
weight at the parameter and at one have the same weight multiplicities.

## Main results

* `Canon.WeightRepresentation.finrank_weightSpace_eq_one`
* `Canon.WeightRepresentation.exists_summands_pair`
-/

noncomputable section

open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open QuantumGroup SerreAlgebra

variable {I : Type} {D : CartanDatum I} {q : ℂˣ}

/-- Simples of one highest weight at a parameter that is no root of unity and at one have the same
weight multiplicities. -/
theorem finrank_weightSpace_eq_one (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    {l : I → ℤ} (hl : D.weightLattice.IsDominant l)
    {L : WeightRepresentation D.weightLattice q} {v : L.space} {φ : L.space →ₗ[ℂ] ℂ}
    (h : IsHighest L l v φ) {L₁ : WeightRepresentation D.weightLattice (1 : ℂˣ)} {v₁ : L₁.space}
    {φ₁ : L₁.space →ₗ[ℂ] ℂ} (h₁ : IsHighest L₁ l v₁ φ₁) (μ : I → ℤ) :
    Module.finrank ℂ (L.weightSpace μ) = Module.finrank ℂ (L₁.weightSpace μ) := by
  obtain ⟨P, hP⟩ := exists_isHighest_family hD hl one_pos
  have key : ∀ (p : ℂˣ) (hp : p = 1 ∨ ∀ n : ℕ, 0 < n → p ^ n ≠ 1)
      {M : WeightRepresentation D.weightLattice p} {w : M.space} {ξ : M.space →ₗ[ℂ] ℂ},
      IsHighest M l w ξ →
        Module.finrank ℂ (M.weightSpace μ) = Module.finrank RegularRing (P.weightSpace μ) := by
    intro p hp M w ξ hM
    let := (regularHom p fun n => isUnit_geom_of_pow_ne_one hp n).toAlgebra
    have e : baseParameter ℂ (regularVar ^ 1) = p := by
      rw [pow_one]
      exact map_regularVar p _
    exact hM.finrank_weightSpace_eq e (hP ℂ (by rw [e]; exact hp)) μ
  rw [key q (Or.inr hq) h, key 1 (Or.inl rfl) h₁]

variable [DecidableEq I] {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]
  {W : WeightRepresentation D.weightLattice q}

/-- A module and a deformation are sums of simples with the same highest weights and the same
weight multiplicities. -/
theorem exists_summands_pair (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hW : IsQuantumDeformation V W) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (wt : ι → I → ℤ)
      (S₁ : Summands (ofLieModule V hD) ι) (S₂ : Summands W ι),
      (∀ j, D.weightLattice.IsDominant (wt j)) ∧ S₁.wt = wt ∧ S₂.wt = wt ∧
      ((∀ r s, r ≠ s → ∀ x, (S₁.proj r).toLinearMap ((S₁.incl s).toLinearMap x) = 0) ∧
        ∀ z, ∑ r, (S₁.incl r).toLinearMap ((S₁.proj r).toLinearMap z) = z) ∧
      ((∀ r s, r ≠ s → ∀ x, (S₂.proj r).toLinearMap ((S₂.incl s).toLinearMap x) = 0) ∧
        ∀ z, ∑ r, (S₂.incl r).toLinearMap ((S₂.proj r).toLinearMap z) = z) ∧
      ∀ j μ, Module.finrank ℂ ((S₁.rep j).weightSpace μ) =
        Module.finrank ℂ ((S₂.rep j).weightSpace μ) := by
  classical
  have := hD.1
  obtain ⟨ι, _, l, hl, hsum⟩ := exists_finrank_eq_sum hD (ofLieModule V hD)
  choose L₁ v₁ φ₁ h₁ using fun j => exists_isHighest_one (k := ℂ) hD (hl j)
  choose L₂ v₂ φ₂ h₂ using fun j => exists_isHighest (q := q) hD hq (hl j)
  have hrank : ∀ j μ, Module.finrank ℂ ((L₁ j).weightSpace μ) =
      Module.finrank ℂ ((L₂ j).weightSpace μ) := fun j μ =>
    (finrank_weightSpace_eq_one hD hq (hl j) (h₂ j) (h₁ j) μ).symm
  have hV : ∀ μ, Module.finrank ℂ ((piRep L₁).weightSpace μ) =
      Module.finrank ℂ ((ofLieModule V hD).weightSpace μ) := fun μ => by
    rw [finrank_piRep_weightSpace, hsum L₁ v₁
      (fun j => mem_singular.2 ⟨(h₁ j).mem, (h₁ j).E_eq_zero⟩)
      (fun j e => zero_ne_one (α := ℂ) (by rw [← (h₁ j).apply_self, e, map_zero]))
      (fun j => eq_top_iff.2 fun z _ => by
        obtain ⟨y, rfl⟩ := (h₁ j).generated z
        exact (L₁ j).lower_mem_span (v₁ j) y) μ]
  have hgen : ∀ U : WeightRepresentation D.weightLattice (1 : ℂˣ), IsSingularlyGenerated U :=
    fun U => U.isSingularlyGenerated_of_retraction hD fun U' => U'.exists_retraction_one hD rfl
  obtain ⟨e₁⟩ := (hgen (piRep L₁)).nonempty_iso hD (hgen _) hV
  obtain ⟨e₂⟩ := nonempty_iso_of_finrank_eq hD hq (piRep L₂) W fun μ => by
    rw [hW.finrank_weightSpace μ, finrank_piRep_weightSpace, ← Finset.sum_congr rfl fun j _ => hrank j μ,
      ← finrank_piRep_weightSpace L₁ μ, hV μ]
    rfl
  refine ⟨ι, inferInstance, inferInstance, l,
    (piSummands L₁ l fun j => ⟨v₁ j, φ₁ j, h₁ j⟩).ofIso e₁,
    (piSummands L₂ l fun j => ⟨v₂ j, φ₂ j, h₂ j⟩).ofIso e₂, hl, rfl, rfl,
    Summands.ofIso_split _ e₁ (fun r s h x => piSummands_proj_incl_of_ne L₁ l _ h x)
      (fun z => piSummands_sum L₁ l _ z),
    Summands.ofIso_split _ e₂ (fun r s h x => piSummands_proj_incl_of_ne L₂ l _ h x)
      (fun z => piSummands_sum L₂ l _ z), hrank⟩

end Canon.WeightRepresentation

end
