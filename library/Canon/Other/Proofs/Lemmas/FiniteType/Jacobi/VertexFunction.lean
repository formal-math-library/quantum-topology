import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Connected
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Graph

/-!
# Functions of a diagram and one of its vertices

A function of legged graphs with a chosen vertex that commutes with rotations, changes by the sign
under permutations at the vertex, agrees at the two ends of an edge and satisfies IHX there gives a
function of connected diagrams that respects the relations, whatever vertices are chosen.
-/

namespace Canon.FiniteType

open JacobiDiagram LeggedGraph

variable {R : Type} [CommRing R] {L : Type} {M : Type*} [AddCommGroup M] [Module R M]

/-- The four laws asked of a function of a legged graph and a vertex of it. -/
structure IsVertexFunction (R : Type) [CommRing R] [Module R M]
    (F : ∀ n, LeggedGraph (Fin n) L → Fin n → M) : Prop where
  rotate : ∀ {n m} (σ : Fin n ≃ Fin m) (r : Fin n → Fin 3) (G : LeggedGraph (Fin n) L) (v : Fin n),
    F m (G.rewire (rotateVertices σ r)) (σ v) = F n G v
  atVertex : ∀ {n} (G : LeggedGraph (Fin n) L) (v : Fin n) (π : Equiv.Perm (Fin 3)),
    F n (G.rewire (LeggedGraph.atVertex v π)) v = ((Equiv.Perm.sign π : ℤ) : R) • F n G v
  adjacent : ∀ {n} (G : LeggedGraph (Fin n) L) (v w : Fin n), v ≠ w →
    G.mate (.inl (v, 2)) = .inl (w, 0) → F n G v = F n G w
  ihx : ∀ {n} (G : LeggedGraph (Fin n) L) (v w : Fin n), v ≠ w →
    G.mate (.inl (v, 2)) = .inl (w, 0) →
      F n G v + F n (G.rewire (ihxPerm v w)) v +
        F n ((G.rewire (ihxPerm v w)).rewire (ihxPerm v w)) v = 0

namespace IsVertexFunction

variable {F : ∀ n, LeggedGraph (Fin n) L → Fin n → M} (hF : IsVertexFunction R F)

include hF

theorem adjacent_ends {n : ℕ} (G : LeggedGraph (Fin n) L) {v w : Fin n} {i j : Fin 3}
    (he : G.mate (.inl (v, i)) = .inl (w, j)) : F n G v = F n G w := by
  by_cases hne : v = w
  · rw [hne]
  set r : Fin n → Fin 3 := fun x ↦ if x = v then 2 - i else if x = w then -j else 0
  set ρ := rotateVertices (Equiv.refl (Fin n)) r
  have hv : ρ (v, i) = (v, 2) := by simp [ρ, r]
  have hw : ρ (w, j) = (w, 0) := by simp [ρ, r, Ne.symm hne]
  have he' : (G.rewire ρ).mate (.inl (v, 2)) = .inl (w, 0) := by
    have := map_mate (ρ.sumCongr (Equiv.refl L)) G (.inl (v, i))
    rw [he] at this
    simpa [LeggedGraph.rewire, hv, hw] using this
  exact (hF.rotate (Equiv.refl _) r G v).symm.trans
    ((hF.adjacent _ v w hne he').trans (hF.rotate (Equiv.refl _) r G w))

theorem eq_of_connected (D : JacobiDiagram (Skeleton.circles 0) L) (hD : D.IsConnected)
    (hc : Function.Bijective D.colour) (v w : Fin D.numVertices) :
    F _ (ofDiagram D hc) v = F _ (ofDiagram D hc) w := by
  let S : Fin D.numVertices → Prop := fun x ↦
    F _ (ofDiagram D hc) v = F _ (ofDiagram D hc) x
  let Φ : D.Ends → Prop := fun b ↦
    Sum.elim (fun q ↦ S q.1) (fun _ ↦ Sum.elim (fun q ↦ S q.1) (fun _ ↦ True) (D.mate b)) b
  have hstep : ∀ b, Φ b → Φ (D.mate b) := by
    intro b hb
    rcases b with q | x <;> rcases hm : D.mate _ with q' | x'
    · have he : (ofDiagram D hc).mate (.inl q) = .inl q' := by
        rw [← portEquiv_vertexEnd D hc, ofDiagram_mate, hm, portEquiv_vertexEnd]
      exact Eq.trans hb (hF.adjacent_ends _ he)
    · have : D.mate (.inr x') = .inl q := by rw [← hm, D.mate_mate]
      simp only [Φ, Sum.elim_inr, this, Sum.elim_inl]
      exact hb
    · simp only [Φ, Sum.elim_inr, hm, Sum.elim_inl] at hb
      exact hb
    · have : D.mate (.inr x') = .inr x := by rw [← hm, D.mate_mate]
      simp [Φ, this]
  have : ∀ a b, D.Reach a b → Φ a → Φ b := by
    intro a b h
    induction h with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hab
      rcases hbc with rfl | ⟨x, k, l, rfl, rfl⟩
      · exact hstep _ (ih hab)
      · exact ih hab
  exact this (vertexEnd v 0) (vertexEnd w 0) (hD.2 _ _) rfl

/-- The values at any chosen vertices of connected diagrams respect the relations. -/
theorem linearCombination_eq_zero
    (v : ∀ D : {D : JacobiDiagram (Skeleton.circles 0) L //
      D.IsConnected ∧ Function.Bijective D.colour}, Fin D.1.numVertices)
    (r : {D : JacobiDiagram (Skeleton.circles 0) L //
      D.IsConnected ∧ Function.Bijective D.colour} →₀ R)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations R) :
    Finsupp.linearCombination R (fun D ↦ F _ (ofDiagram D.1 D.2.2) (v D)) r = 0 := by
  refine linearCombination_relation_eq_zero isStablePredicate_connected_bijective _ ?_ ?_ ?_ r hr
  · intro D D' e
    rw [hF.eq_of_connected D'.1 D'.2.1 D'.2.2 (v D') (e.vertexEquiv (v D)),
      ← ofDiagram_eq_of_iso D.2.2 D'.2.2 e]
    exact (hF.rotate _ _ _ _).symm
  · rintro ⟨D, hD⟩ ⟨_, hD'⟩ w rfl
    refine (congrArg₂ (· + ·) (hF.eq_of_connected D hD.1 hD.2 _ w)
      (hF.eq_of_connected (D.flipVertex w) hD'.1 hD'.2 _ w)).trans ?_
    refine (congrArg (fun G ↦ F _ (ofDiagram D hD.2) w + F _ G w)
      (flipVertex_eq D hD.2 w)).trans ?_
    rw [hF.atVertex, show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 by decide]
    simp
  · rintro ⟨D, hD⟩ ⟨_, hD₁⟩ ⟨_, hD₂⟩ x i y j hne he rfl rfl
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hF.eq_of_connected D hD.1 hD.2 _ x)
      (hF.eq_of_connected _ hD₁.1 hD₁.2 _ x)) (hF.eq_of_connected _ hD₂.1 hD₂.2 _ x)).trans ?_
    let c : Equiv.Perm (Fin D.numVertices × Fin 3) :=
      Equiv.swap (x, i + 1) (x, i + 2) * Equiv.swap (x, i + 2) (y, j + 1)
    have hc : ∀ q, D.ihxCycle x i y j (.inl q) = .inl (c q) := fun q ↦ by
      simp only [ihxCycle, c, Equiv.Perm.mul_apply]
      rw [← Sum.inl_injective.swap_apply, ← Sum.inl_injective.swap_apply]
    have hc' : ∀ z, D.ihxCycle x i y j (.inr z) = .inr z := fun z ↦ by
      simp [ihxCycle, Equiv.swap_apply_of_ne_of_ne]
    have e₁ := ofDiagram_rewire D hD.2 _ c hc hc'
    have e₂ : ofDiagram (D.rewire (D.ihxCycle x i y j * D.ihxCycle x i y j)) hD₂.2 =
        ((ofDiagram D hD.2).rewire c).rewire c := by
      rw [← e₁]
      exact ofDiagram_rewire (D.rewire (D.ihxCycle x i y j)) hD.2 _ c hc hc'
    refine (congrArg₂ (fun G H ↦ F _ (ofDiagram D hD.2) x + F _ G x + F _ H x) e₁ e₂).trans ?_
    set G := ofDiagram D hD.2
    set r : Fin D.numVertices → Fin 3 := fun z ↦ if z = x then 2 - i else if z = y then -j else 0
    set ρ := rotateVertices (Equiv.refl (Fin D.numVertices)) r
    have hx : ∀ k, ρ (x, k) = (x, k + (2 - i)) := fun k ↦ by simp [ρ, r]
    have hy : ∀ k, ρ (y, k) = (y, k + -j) := fun k ↦ by simp [ρ, r, hne.symm]
    have hρc : c.trans ρ = ρ.trans (ihxPerm x y) := by
      refine Equiv.ext fun p ↦ ?_
      simp only [Equiv.trans_apply, c, ihxPerm, Equiv.Perm.mul_apply]
      rw [← Function.Injective.swap_apply ρ.injective, ← Function.Injective.swap_apply ρ.injective,
        hx, hx, hy]
      have h : ∀ i j : Fin 3, i + 1 + (2 - i) = 0 ∧ i + 2 + (2 - i) = 1 ∧ j + 1 + -j = 1 := by
        decide
      rw [(h i j).1, (h i j).2.1, (h i j).2.2]
    have hpush : ∀ H : LeggedGraph (Fin D.numVertices) L,
        (H.rewire c).rewire ρ = (H.rewire ρ).rewire (ihxPerm x y) := fun H ↦ by
      rw [LeggedGraph.rewire_rewire, LeggedGraph.rewire_rewire, hρc]
    have hins : ∀ H : LeggedGraph (Fin D.numVertices) L,
        F _ (H.rewire ρ) x = F _ H x := fun H ↦ hF.rotate (Equiv.refl _) r H x
    rw [← hins G, ← hins (G.rewire c), ← hins ((G.rewire c).rewire c), hpush, hpush, hpush]
    refine hF.ihx _ x y hne ?_
    have h := map_mate (ρ.sumCongr (Equiv.refl L)) G (.inl (x, i))
    have hG : G.mate (.inl (x, i)) = .inl (y, j) := by
      rw [← portEquiv_vertexEnd D hD.2, ofDiagram_mate, he, portEquiv_vertexEnd]
    rw [hG] at h
    simpa [LeggedGraph.rewire, hx, hy] using h

end IsVertexFunction

end Canon.FiniteType
