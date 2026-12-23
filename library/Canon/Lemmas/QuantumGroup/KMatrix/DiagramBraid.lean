/-
Diagram automorphisms and the braid automorphisms of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.BraidWord
import Canon.QuantumGroup.DiagramTwist

/-!
# Diagram automorphisms commute with the braid automorphisms

For an automorphism `σ` of the Dynkin diagram `φ T_i = T_(σ i) φ`, so the root vector
`T_w (E_j)` goes to `T_(σ w) (E_(σ j))`.

## Main results

* `Uq.diagramHom_braid`, `Uq.diagramHom_braidWord`, `Uq.diagramHom_braidImageE`.
-/

namespace QuantumGroup.Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {σ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ)

variable (k q) in
/-- The automorphism of the bialgebra given by a diagram automorphism that preserves the
symmetrizers. -/
noncomputable abbrev _root_.QuantumGroup.CartanDatum.IsFormAutomorphism.equiv :
    Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C) :=
  diagramEquiv k q σ hσ.toIsDiagramAutomorphism hσ.d_apply

variable (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- `φ T_i = T_(σ i) φ`. -/
theorem diagramHom_braid (i : I) (x : Uq k q (RootDatum.rootLattice C)) :
    diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply (braid k q hC hq i x) =
        braid k q hC hq (σ i) (diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply x) := by
  induction x using induction_on with
  | algebraMap c => simp only [AlgEquiv.commutes, AlgHom.commutes]
  | E j =>
    rw [braid_E, diagramHom_E, braid_E]
    by_cases hj : j = i
    · subst hj
      rw [braidE, if_pos rfl, braidE, if_pos rfl, map_neg, map_mul, diagramHom_F, diagramHom_K,
        Finsupp.mapDomain_single]
    · rw [braidE_eq_sum hq hj, braidE_eq_sum hq (σ.injective.ne hj), map_sum,
        hσ.cartan_apply, hσ.d_apply]
      exact Finset.sum_congr rfl fun s _ => by
        rw [map_smul, map_mul, map_mul, map_dividedPower, map_dividedPower, diagramHom_E,
          diagramHom_E]
  | F j =>
    rw [braid_F, diagramHom_F, braid_F]
    by_cases hj : j = i
    · subst hj
      rw [braidF, if_pos rfl, braidF, if_pos rfl, map_neg, map_mul, diagramHom_E, diagramHom_K,
        Finsupp.mapDomain_single]
    · rw [braidF_eq_sum hq hj, braidF_eq_sum hq (σ.injective.ne hj), map_sum,
        hσ.cartan_apply, hσ.d_apply]
      exact Finset.sum_congr rfl fun s _ => by
        rw [map_smul, map_mul, map_mul, map_dividedPower, map_dividedPower, diagramHom_F,
          diagramHom_F]
  | K μ =>
    rw [braid_K, diagramHom_K, diagramHom_K, braid_K, hσ.rootLatticeReflection_mapDomain]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]

/-- `φ T_w = T_(σ w) φ`. -/
theorem diagramHom_braidWord (w : List I) (x : Uq k q (RootDatum.rootLattice C)) :
    diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply (braidWord k q hC hq w x) =
      braidWord k q hC hq (w.map σ) (diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [braidWord_cons, List.map_cons, braidWord_cons, diagramHom_braid hσ hC hq, ih]

include hC hq in
/-- `φ (T_w E_j) = T_(σ w) (E_(σ j))`. -/
theorem diagramHom_braidImageE (w : List I) (j : I) :
    diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply (braidImageE k q C w j) =
        braidImageE k q C (w.map σ) (σ j) := by
  rw [braidImageE_eq_braidWord hC hq, braidImageE_eq_braidWord hC hq,
    diagramHom_braidWord hσ hC hq, diagramHom_E]

end QuantumGroup.Uq
