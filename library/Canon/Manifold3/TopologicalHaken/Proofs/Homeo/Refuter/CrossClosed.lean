/-
A closed special code is no code of a standard graph.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Certificate
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ClosedKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.ModelLatticeRigid

/-!
# Closed special codes against standard graphs

The group of a closed special code has a normal commutative subgroup, the fibre or the lattice.
It leaves a standard graph without odd elements no dart, and at the one vertex there is none,
as the vertex is then a lattice.

## Main results

* `LowDimensionalTopology.Refuter.exists_normal_commutative_of_isClosedCode`.
* `LowDimensionalTopology.Refuter.IsStandardGraph.false_of_closedCode`.
-/

open Hyperbolic LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- **The group of a closed special code has a normal commutative subgroup.** -/
theorem exists_normal_commutative_of_isClosedCode {d : ClosedCode} (hd : isClosedCode d = true) :
    ∃ A : Subgroup (listedGroup (closedPresentation d)),
      (∀ a ∈ A, ∀ g, g * a * g⁻¹ ∈ A) ∧ (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧ A ≠ ⊥ := by
  rcases d with c | c
  · change ∃ A : Subgroup (listedGroup (ClosedFibred.presentation c)),
      (∀ a ∈ A, ∀ g, g * a * g⁻¹ ∈ A) ∧ (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧ A ≠ ⊥
    obtain ⟨t, ht, hn⟩ := exists_normalized_of_isNormalCode (c := c) hd
    refine ⟨Subgroup.zpowers t, ?_, ?_, fun h => ht ?_⟩
    · rintro _ ⟨k, rfl⟩ g
      show g * t ^ k * g⁻¹ ∈ Subgroup.zpowers t
      rw [← conj_zpow]
      rcases hn g with h | h <;> rw [h]
      · exact ⟨k, rfl⟩
      · exact ⟨-k, by simp⟩
    · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
      exact (Commute.refl t).zpow_zpow k l
    · rw [Subgroup.zpowers_eq_bot.1 h]
      exact IsOfFinOrder.one
  · change ∃ A : Subgroup (listedGroup (Sol.solPresentation c)),
      (∀ a ∈ A, ∀ g, g * a * g⁻¹ ∈ A) ∧ (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧ A ≠ ⊥
    obtain ⟨Q, _, ι, π, act, he, -⟩ := Sol.exists_solData (c := c) hd
    refine ⟨ι.range, ?_, ?_, fun h => ?_⟩
    · rintro _ ⟨v, rfl⟩ g
      exact ⟨_, (he.conj g v.toAdd).symm⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
      exact (Commute.all v w).map ι
    · have h1 : Multiplicative.ofAdd (Pi.single 0 1 : Sol.Vec) = 1 := he.injective (by
        rw [map_one]
        exact (Subgroup.eq_bot_iff_forall _).1 h _ ⟨_, rfl⟩)
      have := congrFun (congrArg Multiplicative.toAdd h1) 0
      simp at this

variable {K V D : Type} [Group K] {Γ : GraphGroup K V D}
  {χ : Γ.Group →* Multiplicative (ZMod 2)} {X : ∀ v, MarkedVertex ↥(Γ.grp v)}
  {small : Set V} {endOf : D → ℕ}

/-- **A standard graph without odd elements has no closed special code**, when its vertices, alone
and without odd elements, have no normal commutative subgroup. -/
theorem IsStandardGraph.false_of_closedCode (h : IsStandardGraph Γ χ X small endOf) (hχ : χ = 1)
    {d : ClosedCode} (hd : isClosedCode d = true)
    (e : listedGroup (closedPresentation d) ≃* Γ.Group)
    (hvertex : IsEmpty D → ∀ v, v ∉ small → (X v).parity = 1 → ∀ A : Subgroup ↥(Γ.grp v),
      (∀ a ∈ A, ∀ g, g * a * g⁻¹ ∈ A) → (∀ a ∈ A, ∀ b ∈ A, Commute a b) → A = ⊥) : False := by
  have hD : IsEmpty D := by
    rcases d with c | c
    · obtain ⟨t, ht, hn⟩ := exists_normalized_of_isNormalCode (c := c) hd
      let e' : listedGroup (ClosedFibred.presentation c) ≃* Γ.Group := e
      refine h.isEmpty_darts_of_normalized (t := e' t) (by rw [hχ]; rfl) (fun e1 => ht ?_)
        fun g _ => ?_
      · rw [(map_eq_one_iff e' e'.injective).1 e1]
        exact IsOfFinOrder.one
      · obtain ⟨g, rfl⟩ := e'.surjective g
        simp only [← map_inv, ← map_mul, e'.injective.eq_iff]
        exact hn g
    · exact h.isEmpty_darts_of_sol e (c := c) hd (MulEquiv.refl _)
  obtain ⟨v, hv, -⟩ := exists_vert_bijective (Γ := Γ)
  have hns : v ∉ small := fun hs => by
    obtain ⟨dd, -⟩ := h.small_dart v hs
    exact hD.elim dd
  obtain ⟨A, hn, hc, hA⟩ := exists_normal_commutative_of_isClosedCode hd
  let f : ↥(Γ.grp v) →* listedGroup (closedPresentation d) := e.symm.toMonoidHom.comp (Γ.vert v)
  have hf : Function.Bijective f := e.symm.bijective.comp hv
  refine hA ((Subgroup.eq_bot_iff_forall A).2 fun a ha => ?_)
  obtain ⟨a, rfl⟩ := hf.2 a
  have hb := hvertex hD v hns (by ext a; rw [← h.parity_eq, hχ]; rfl) (A.comap f)
    (fun b hb g => by simpa using hn _ hb (f g))
    (fun b hb b' hb' => hf.1 (by simpa using (hc _ hb _ hb').eq))
  rw [(Subgroup.eq_bot_iff_forall _).1 hb a ha, map_one]

end LowDimensionalTopology.Refuter
