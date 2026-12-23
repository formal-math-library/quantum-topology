import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Setting
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Spectrum
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.StandardTensor
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexConjugation
import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.Fibres
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Sector
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SummandBasis

/-!
# From the sectors to the tensor powers

A sum of simples is cut by the colours of the factors, up to order, and the total weight into
sectors of its tensor power. When on every sector the braiding of a deformation and the braid
operators of the associator are isomorphic, for all generators at once, the monodromy is
isomorphic to the representation by the braiding.

## Main definitions

* `Canon.WeightRepresentation.Summands.colourSector`: the sector in the tensor power of modules.

## Main results

* `Canon.WeightRepresentation.Summands.exists_root_list`
* `Canon.FiniteType.KZ.exists_intertwiner_of_sectors`
-/

noncomputable section

open Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon

universe u

namespace WeightRepresentation.Summands

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  {Z : WeightRepresentation D.weightLattice q} {R : Type} (S : Summands Z R)

/-- The span of the pure tensors of weight vectors of summands with colours `col` up to order and
weights of sum `μ`. -/
def colourSector {n : ℕ} (col : Fin n → I → ℤ) (μ : I → ℤ) :
    Submodule k (⨂[k] _ : Fin n, Z.space) :=
  labelledSpan (fun a : R × (I → ℤ) => ((S.rep a.1).weightSpace a.2).map (S.incl a.1).toLinearMap)
    fun a : Fin n → R × (I → ℤ) =>
      ((List.ofFn fun j => (a j).1).map S.wt).Perm (List.ofFn col) ∧ ∑ j, (a j).2 = μ

/-- The weights of a summand lie below its highest weight by roots. -/
theorem exists_root_list {r : R} {ν : I → ℤ} (h : (S.rep r).weightSpace ν ≠ ⊥) :
    ∃ t : List I, ν + (t.map D.weightLattice.root).sum = S.wt r := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
  by_contra hne
  refine hx0 ((Submodule.mem_bot k).1 ((Submodule.span_le.2 ?_ :
    Submodule.span k {z | ∃ t : List I, ν + (t.map D.weightLattice.root).sum = S.wt r ∧
      z = (S.rep r).monomialF t (S.top r)} ≤ ⊥) ((S.isHighest r).mem_span_monomialF hx)))
  rintro z ⟨t, ht, -⟩
  exact absurd ⟨t, ht⟩ hne

/-- Weights of several summands lie below the sum of the highest weights by roots. -/
theorem exists_root_list_sum : ∀ {n : ℕ} (a : Fin n → R × (I → ℤ)),
    (∀ j, (S.rep (a j).1).weightSpace (a j).2 ≠ ⊥) →
      ∃ η : List I, ∑ j, (a j).2 + (η.map D.weightLattice.root).sum = ∑ j, S.wt (a j).1
  | 0, _, _ => ⟨[], by simp⟩
  | n + 1, a, ha => by
    obtain ⟨t, ht⟩ := S.exists_root_list (ha 0)
    obtain ⟨η, hη⟩ := exists_root_list_sum (fun j => a j.succ) fun j => ha _
    refine ⟨t ++ η, ?_⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, List.map_append, List.sum_append, ← hη, ← ht]
    abel

end WeightRepresentation.Summands

namespace FiniteType.KZ

open WeightRepresentation SerreAlgebra

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {q : ℂˣ}
  {W : WeightRepresentation D.weightLattice q} {R : Type} [Fintype R]

/-- Isomorphisms of all sectors, carrying the braiding at neighbouring factors to the braid
operators, give an isomorphism of the monodromy with the representation by the braiding. -/
theorem exists_intertwiner_of_sectors (hD : D.IsFiniteType) (ht : IsStandardCasimir D t) {ℏ : ℂ}
    (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) (S₁ : Summands (ofLieModule V hD) R)
    (S₂ : Summands W R) (hwt : S₁.wt = S₂.wt)
    (h₁ : (∀ r s, r ≠ s → ∀ x, (S₁.proj r).toLinearMap ((S₁.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S₁.incl r).toLinearMap ((S₁.proj r).toLinearMap z) = z)
    (h₂ : (∀ r s, r ≠ s → ∀ x, (S₂.proj r).toLinearMap ((S₂.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S₂.incl r).toLinearMap ((S₂.proj r).toLinearMap z) = z)
    (hrank : ∀ r μ, finrank ℂ ((S₁.rep r).weightSpace μ) = finrank ℂ ((S₂.rep r).weightSpace μ))
    (c : W.tensor W ⟶ W.tensor W) {m : ℕ}
    (hsector : ∀ (col : Fin (m + 1) → I → ℤ) (μ : I → ℤ) (η : List I),
      μ + (η.map D.weightLattice.root).sum = ∑ j, col j →
      ∃ Θ : S₂.colourSector col μ ≃ₗ[ℂ] S₁.colourSector col μ,
        ∀ (i : Fin m) x, ∃ hx :
          pairMap c.toLinearMap (Fin.castSucc_lt_succ (i := i)).ne x.1 ∈ S₂.colourSector col μ,
          (Θ ⟨_, hx⟩).1 =
            assocBraid V (n := m + 1) t i ℏ (Θ x).1)
    {ρ : BraidGroup (m + 1) →* (Module.End ℂ (⨂[ℂ] _ : Fin (m + 1), V))ˣ}
    (hρ : IsMonodromy t ℏ ρ) :
    ∃ e : (⨂[ℂ] _ : Fin (m + 1), V) ≃ₗ[ℂ] ⨂[ℂ] _ : Fin (m + 1), W.space,
      ∀ (i : Fin m) (p p' : Fin (m + 1)) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
        e.toLinearMap ∘ₗ (ρ (BraidGroup.σ i) : Module.End ℂ (⨂[ℂ] _ : Fin (m + 1), V)) =
          pairMap c.toLinearMap h ∘ₗ e.toLinearMap := by
  classical
  have hd : ℏ ∈ braidDomain V (m + 1) t := mem_braidDomain_standardCasimir hD ht hℏ
  choose s hs using fun r => (S₁.rep r).exists_weights
  have hs' : ∀ r, ∀ μ ∉ s r, finrank ℂ ((S₁.rep r).weightSpace μ) = 0 := fun r μ hμ => by
    rw [hs r μ hμ, finrank_bot]
  obtain ⟨b₁, hb₁⟩ := S₁.exists_adapted_basis h₁.1 h₁.2 (fun _ _ => rfl) hs'
  obtain ⟨b₂, hb₂⟩ := S₂.exists_adapted_basis h₂.1 h₂.2 (fun r μ => (hrank r μ).symm) hs'
  let key : (Fin (m + 1) → R × (I → ℤ)) → Multiset (I → ℤ) × (I → ℤ) := fun a =>
    ((List.ofFn fun j => S₁.wt (a j).1 : List (I → ℤ)), ∑ j, (a j).2)
  let lab : (Σ r, Σ μ : s r, Fin (finrank ℂ ((S₁.rep r).weightSpace μ))) → R × (I → ℤ) :=
    fun x => (x.1, x.2.1.1)
  obtain ⟨G, hG⟩ := exists_linearEquiv_of_labelled (J := Fin m) b₁ b₂ lab hb₁ hb₂ key
    (p₁ := fun i => assocBraid V (n := m + 1) t i ℏ)
    (p₂ := fun i => pairMap c.toLinearMap (Fin.castSucc_lt_succ (i := i)).ne) fun f => by
      obtain ⟨η, hη⟩ := S₁.exists_root_list_sum (fun j => lab (f j)) fun j h => by
        have hj := (f j).2.2.pos
        have h0 : finrank ℂ ((S₁.rep (f j).1).weightSpace (f j).2.1.1) = 0 := by
          rw [show (S₁.rep (f j).1).weightSpace (f j).2.1.1 = ⊥ from h, finrank_bot]
        omega
      obtain ⟨Θ, hΘ⟩ := hsector (fun j => S₁.wt (lab (f j)).1) (∑ j, (lab (f j)).2) η hη
      have hP : ∀ {W' : Type} [AddCommGroup W'] [Module ℂ W'] (Q : R × (I → ℤ) → Submodule ℂ W')
          (wt : R → I → ℤ), wt = S₁.wt →
          labelledSpan Q (fun a : Fin (m + 1) → R × (I → ℤ) =>
            ((List.ofFn fun j => (a j).1).map wt).Perm (List.ofFn fun j => S₁.wt (lab (f j)).1) ∧
              ∑ j, (a j).2 = ∑ j, (lab (f j)).2) =
          labelledSpan Q fun a => key a = key (lab ∘ f) := by
        rintro W' _ _ Q wt rfl
        congr 1
        exact funext fun a => propext (by
          simp only [key, Prod.mk.injEq, Multiset.coe_eq_coe, List.map_ofFn, Function.comp_def])
      let e₁ := LinearEquiv.ofEq _ _ (hP (fun a => ((S₁.rep a.1).weightSpace a.2).map
        (S₁.incl a.1).toLinearMap) S₁.wt rfl)
      let e₂ := LinearEquiv.ofEq _ _ (hP (fun a => ((S₂.rep a.1).weightSpace a.2).map
        (S₂.incl a.1).toLinearMap) S₂.wt hwt.symm)
      refine ⟨e₂.symm.trans (Θ.trans e₁), fun i x => ?_⟩
      obtain ⟨hx, e⟩ := hΘ i (e₂.symm x)
      exact ⟨(e₂ ⟨_, hx⟩).2, e⟩
  obtain ⟨C, hC⟩ := isUnit_braidConjugator hd
  let E : (⨂[ℂ] _ : Fin (m + 1), V) ≃ₗ[ℂ] ⨂[ℂ] _ : Fin (m + 1), V :=
    LinearMap.GeneralLinearGroup.toLinearEquiv C⁻¹
  refine ⟨E.trans G, fun i p p' h hp hp' => ?_⟩
  obtain rfl : p = i.castSucc := Fin.ext hp
  obtain rfl : p' = i.succ := Fin.ext hp'
  have hconj := hρ.mul_braidConjugator (ht.isQuasitriangularTensor hD) hd i
  rw [← hC] at hconj
  have hAC : (↑C⁻¹ : Module.End ℂ (⨂[ℂ] _ : Fin (m + 1), V)) * (ρ (BraidGroup.σ i)).val =
      assocBraid V (n := m + 1) t i ℏ * ↑C⁻¹ := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hconj, mul_assoc, C.mul_inv, mul_one]
  refine LinearMap.ext fun x => ?_
  have hE : ∀ y, E y = (↑C⁻¹ : Module.End ℂ (⨂[ℂ] _ : Fin (m + 1), V)) y := fun _ => rfl
  change G (E ((ρ (BraidGroup.σ i)).val x)) = pairMap c.toLinearMap h (G (E x))
  rw [hE, hE]
  rw [← Module.End.mul_apply, hAC, Module.End.mul_apply]
  exact hG i _

end FiniteType.KZ

end Canon

end
