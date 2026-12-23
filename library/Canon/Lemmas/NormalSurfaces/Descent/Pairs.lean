/-
The pairs that an octagon step leaves.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Basic

/-!
# Pairs of tetrahedra

Crushing after an octagon step leaves two tetrahedra `n a b c` and `n a b d` that share the face
`n a b`, each with its faces at `n c` and at `n d` respectively folded onto one another.  The
vertex `n` lies in these two alone and all its edges to `a` and `b` form one class.  The edges
`n a` of all such pairs form a forest, so a closing can start with them, and the tetrahedra
outside pairs measure what is left to crush.

## Main definitions and results

* `NormalSurfaces.IsPairFrame`: the corners `n`, `a`, `b`, `c` of a tetrahedron of a pair.
* `NormalSurfaces.IsPairTetrahedron`, `NormalSurfaces.pairMeasure`.
* `NormalSurfaces.exists_grownEdges_pairs`: the forest of the edges `n a`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

variable (g) in
/-- The corners `π 0`, `π 1`, `π 2`, `π 3` of `t` are `n`, `a`, `b`, `c`: the faces at `n c` are
folded onto one another, and the face opposite `c` leads to another such tetrahedron. -/
def IsPairFrame (t : Fin n) (π : Perm (Fin 4)) : Prop :=
  g.partner (t, π 1) = (t, π 2) ∧ g.vertexMap (t, π 1) = swap (π 1) (π 2) ∧
    ∃ s σ, s ≠ t ∧ g.partner (s, σ 1) = (s, σ 2) ∧ g.vertexMap (s, σ 1) = swap (σ 1) (σ 2) ∧
      g.partner (t, π 3) = (s, σ 3) ∧ g.vertexMap (t, π 3) = σ * π⁻¹

variable (g) in
/-- The tetrahedron belongs to a pair. -/
def IsPairTetrahedron (t : Fin n) : Prop :=
  ∃ π, IsPairFrame g t π

variable (g) in
open scoped Classical in
/-- The number of tetrahedra outside pairs. -/
noncomputable def pairMeasure : ℕ :=
  (Finset.univ.filter fun t => ¬IsPairTetrahedron g t).card

variable {t : Fin n} {π : Perm (Fin 4)}

/-- The tetrahedron across the middle face has a frame too. -/
theorem IsPairFrame.exists_across (h : IsPairFrame g t π) :
    ∃ s σ, s ≠ t ∧ IsPairFrame g s σ ∧ g.partner (t, π 3) = (s, σ 3) ∧
      g.vertexMap (t, π 3) = σ * π⁻¹ := by
  obtain ⟨h1, h2, s, σ, hs, h3, h4, h5, h6⟩ := h
  refine ⟨s, σ, hs, ⟨h3, h4, t, π, hs.symm, h1, h2, ?_, ?_⟩, h5, h6⟩
  · rw [← h5, g.partner_partner]
  · rw [← h5, g.vertexMap_partner, h6]
    group

/-- The class of the edge `n a` is also that of `n b`. -/
theorem IsPairFrame.endPair_two (h : IsPairFrame g t π) :
    g.endPair (t, π 0, π 2) = g.endPair (t, π 0, π 1) := by
  obtain ⟨h1, h2, -⟩ := h
  have e := g.endPair_map (t := t) (a := π 2) (i := π 0) (j := π 1)
    (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hp : g.partner (t, π 2) = (t, π 1) := by rw [← h1, g.partner_partner]
  have hm : g.vertexMap (t, π 2) = swap (π 1) (π 2) := by
    rw [← h1, g.vertexMap_partner, h2, swap_inv]
  rwa [hp, hm, swap_apply_of_ne_of_ne (π.injective.ne (by decide)) (π.injective.ne (by decide)),
    swap_apply_left] at e

/-- Two frames of one tetrahedron fold the same two faces. -/
theorem IsPairFrame.fold_subset (h : IsPairFrame g t π) {ρ : Perm (Fin 4)}
    (h' : IsPairFrame g t ρ) : ρ 1 = π 1 ∨ ρ 1 = π 2 := by
  obtain ⟨h1, -, s, σ, hs, -, -, h5, -⟩ := h
  obtain ⟨j, hj⟩ := π.surjective (ρ 1)
  obtain ⟨k, hk⟩ := π.surjective (ρ 2)
  have e := h'.1
  rw [← hj, ← hk] at e
  have hne : ∀ l : Fin 4, l = 1 ∨ l = 2 → j = l → ρ 1 = π 1 ∨ ρ 1 = π 2 := by
    rintro l (rfl | rfl) rfl
    exacts [Or.inl hj.symm, Or.inr hj.symm]
  have h2 : g.partner (t, π 2) = (t, π 1) := by rw [← h1, g.partner_partner]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · have hk' : g.partner (t, π k) = (t, π 0) := by rw [← e, g.partner_partner]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact absurd e (g.partner_ne _)
    · exact absurd (π.injective (Prod.ext_iff.1 (h1.symm.trans hk')).2) (by decide)
    · exact absurd (π.injective (Prod.ext_iff.1 (h2.symm.trans hk')).2) (by decide)
    · exact absurd (Prod.ext_iff.1 (h5.symm.trans hk')).1 hs
  · exact hne 1 (Or.inl rfl) rfl
  · exact hne 2 (Or.inr rfl) rfl
  · exact absurd (Prod.ext_iff.1 (h5.symm.trans e)).1 hs

/-- The corners at the vertex `n` of a pair are the two corners called so. -/
theorem IsPairFrame.corner_cases (h : IsPairFrame g t π) :
    ∃ s σ, s ≠ t ∧ IsPairFrame g s σ ∧ g.endPair (s, σ 0, σ 1) = g.endPair (t, π 0, π 1) ∧
      ∀ c : Fin n × Fin 4, g.endPair (c.1, c.2, c.2) = g.endPair (t, π 0, π 0) →
        c = (t, π 0) ∨ c = (s, σ 0) := by
  obtain ⟨s, σ, hs, hσ, h5, h6⟩ := h.exists_across
  refine ⟨s, σ, hs, hσ, ?_, fun c hc => ?_⟩
  · have e := g.endPair_map (t := t) (a := π 3) (i := π 0) (j := π 1)
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    simpa [h5, h6] using e
  let S : Fin n × Fin 4 → Prop := fun c => c = (t, π 0) ∨ c = (s, σ 0)
  have hstep : ∀ (c : Fin n × Fin 4) a, a ≠ c.2 → S c →
      S ((g.partner (c.1, a)).1, g.vertexMap (c.1, a) c.2) := by
    have key : ∀ {t : Fin n} {π : Perm (Fin 4)} {s : Fin n} {σ : Perm (Fin 4)},
        IsPairFrame g t π → g.partner (t, π 3) = (s, σ 3) →
          g.vertexMap (t, π 3) = σ * π⁻¹ → ∀ a, a ≠ π 0 →
            ((g.partner (t, a)).1, g.vertexMap (t, a) (π 0)) = (t, π 0) ∨
              ((g.partner (t, a)).1, g.vertexMap (t, a) (π 0)) = (s, σ 0) := by
      intro t π s σ h h5 h6 a ha
      obtain ⟨h1, h2, -⟩ := h
      obtain ⟨j, rfl⟩ := π.surjective a
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · exact absurd rfl ha
      · refine Or.inl ?_
        rw [h1, h2, swap_apply_of_ne_of_ne (π.injective.ne (by decide))
          (π.injective.ne (by decide))]
      · refine Or.inl ?_
        rw [← h1, g.partner_partner, g.vertexMap_partner, h2, swap_inv,
          swap_apply_of_ne_of_ne (π.injective.ne (by decide)) (π.injective.ne (by decide))]
      · exact Or.inr (by simp [h5, h6])
    rintro c a ha (rfl | rfl)
    · exact key h h5 h6 a ha
    · refine (key hσ ?_ ?_ a ha).symm
      · rw [← h5, g.partner_partner]
      · rw [← h5, g.vertexMap_partner, h6]
        group
  let F : g.EndPair → Prop := Quot.lift (fun p => S (p.1, p.2.1)) fun p _ ⟨a, hi, _, e⟩ =>
    propext (by
      subst e
      refine ⟨hstep (p.1, p.2.1) a hi, fun hS => ?_⟩
      have := hstep _ (g.partner (p.1, a)).2 (by
        rw [← g.vertexMap_self (p.1, a)]
        exact (g.vertexMap (p.1, a)).injective.ne hi) hS
      simpa [g.partner_partner, g.vertexMap_partner] using this)
  have hF : F (g.endPair (t, π 0, π 0)) := Or.inl rfl
  rw [← hc] at hF
  exact hF

/-- The other ends of the edges `n a` are no vertices `n` of pairs. -/
theorem IsPairFrame.endPair_one_ne (h : IsPairFrame g t π) {u : Fin n} {ρ : Perm (Fin 4)}
    (h' : IsPairFrame g u ρ) : g.endPair (t, π 1, π 1) ≠ g.endPair (u, ρ 0, ρ 0) := fun e => by
  obtain ⟨s, σ, -, hσ, -, hc⟩ := h'.corner_cases
  have key : ∀ {τ : Perm (Fin 4)}, IsPairFrame g t τ → π 1 ≠ τ 0 := fun {τ} hτ e => by
    rcases hτ.fold_subset h with e' | e' <;>
      exact absurd (τ.injective (e.symm.trans e')) (by decide)
  rcases hc (t, π 1) e with e₁ | e₁ <;> obtain ⟨rfl, e₂⟩ := Prod.mk.inj e₁
  exacts [key h' e₂, key hσ e₂]

/-- Frames at one vertex `n` have one edge `n a`. -/
theorem IsPairFrame.endPair_eq (h : IsPairFrame g t π) {u : Fin n} {ρ : Perm (Fin 4)}
    (h' : IsPairFrame g u ρ) (e : g.endPair (u, ρ 0, ρ 0) = g.endPair (t, π 0, π 0)) :
    g.endPair (u, ρ 0, ρ 1) = g.endPair (t, π 0, π 1) := by
  obtain ⟨s, σ, -, hσ, hedge, hc⟩ := h.corner_cases
  have key : ∀ {v : Fin n} {τ τ' : Perm (Fin 4)}, IsPairFrame g v τ → IsPairFrame g v τ' →
      τ' 0 = τ 0 → g.endPair (v, τ' 0, τ' 1) = g.endPair (v, τ 0, τ 1) := by
    intro v τ τ' hτ hτ' e0
    rw [e0]
    rcases hτ.fold_subset hτ' with e' | e' <;> rw [e']
    exact hτ.endPair_two
  rcases hc (u, ρ 0) e with e₁ | e₁ <;> obtain ⟨rfl, e₂⟩ := Prod.mk.inj e₁
  · exact key h h' e₂
  · exact (key hσ h' e₂).trans hedge

/-- **The edges `n a` of the pairs form a forest.** -/
theorem exists_grownEdges_pairs (g : TetrahedralGluing (Fin n)) :
    ∃ P, GrownEdges g P ∧
      ∀ t π, IsPairFrame g t π → g.endPair (t, π 0, π 1) ∈ P ∧ g.endPair (t, π 0, π 2) ∈ P := by
  classical
  have key : ∀ S : Finset (Fin n × Perm (Fin 4)), (∀ p ∈ S, IsPairFrame g p.1 p.2) →
      ∃ P, GrownEdges g P ∧ (∀ p ∈ S, g.endPair (p.1, p.2 0, p.2 1) ∈ P) ∧
        ∀ C ∈ P, ∃ p ∈ S, C = g.endPair (p.1, p.2 0, p.2 1) ∨
          C = g.endPair (p.1, p.2 1, p.2 0) := by
    intro S
    induction S using Finset.induction with
    | empty => exact fun _ => ⟨∅, .empty, by simp, by simp⟩
    | @insert p S _ ih =>
      intro hS
      obtain ⟨P, hP, hmem, hsub⟩ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hp := hS p (Finset.mem_insert_self p S)
      by_cases hpP : g.endPair (p.1, p.2 0, p.2 1) ∈ P
      · refine ⟨P, hP, fun q hq => ?_, fun C hC => ?_⟩
        · rcases Finset.mem_insert.1 hq with rfl | hq
          exacts [hpP, hmem q hq]
        · obtain ⟨q, hq, h⟩ := hsub C hC
          exact ⟨q, Finset.mem_insert_of_mem hq, h⟩
      have hiso : ∀ C ∈ P, g.tail C ≠ g.endPair (p.1, p.2 0, p.2 0) := fun C hC e => by
        obtain ⟨q, hq, rfl | rfl⟩ := hsub C hC
        · exact hpP (hp.endPair_eq (hS q (Finset.mem_insert_of_mem hq)) e ▸ hC)
        · exact (hS q (Finset.mem_insert_of_mem hq)).endPair_one_ne hp e
      have hne := hp.endPair_one_ne hp
      have hcon : ∀ {u v : g.EndPair}, EdgesConnect g P u v →
          (u = g.endPair (p.1, p.2 0, p.2 0) ↔ v = g.endPair (p.1, p.2 0, p.2 0)) := by
        intro u v h
        induction h with
        | rel u v h =>
          obtain ⟨C, hC, rfl, rfl⟩ := h
          exact iff_of_false (hiso C hC) (hiso _ (hP.reverse_mem hC))
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      refine ⟨_, hP.tree p.1 (p.2 0) (p.2 1) (p.2.injective.ne (by decide))
        fun h => hne ((hcon h).1 rfl), fun q hq => ?_, fun C hC => ?_⟩
      · rcases Finset.mem_insert.1 hq with rfl | hq
        exacts [mem_addEdge.2 (Or.inl rfl), mem_addEdge.2 (Or.inr (Or.inr (hmem q hq)))]
      · rcases mem_addEdge.1 hC with rfl | rfl | hC
        · exact ⟨p, Finset.mem_insert_self p S, Or.inl rfl⟩
        · exact ⟨p, Finset.mem_insert_self p S, Or.inr rfl⟩
        · obtain ⟨q, hq, h⟩ := hsub C hC
          exact ⟨q, Finset.mem_insert_of_mem hq, h⟩
  obtain ⟨P, hP, hmem, -⟩ :=
    key (Finset.univ.filter fun p => IsPairFrame g p.1 p.2) fun p hp => (Finset.mem_filter.1 hp).2
  refine ⟨P, hP, fun t π h => ?_⟩
  have h' := hmem (t, π) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  exact ⟨h', h.endPair_two ▸ h'⟩

end NormalSurfaces
