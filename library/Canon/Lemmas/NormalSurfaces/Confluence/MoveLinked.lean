/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.SphereBand
import Canon.Lemmas.NormalSurfaces.Pattern.BandExists
import Canon.Lemmas.NormalSurfaces.Pattern.EndRuns
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical

/-!
# States linked by moves

Spherical states are linked when steps and passing to similar states lead from one to the other.
An invariant of steps and of similar spherical states is equal on linked states.

* `NormalSurfaces.State.IsMoveLinked`: linked states.
* `NormalSurfaces.State.IsGap.isMoveLinked_fillGap`: filling a gap that is short or leads between
  two components.
* `NormalSurfaces.State.isMoveLinked_of_endMoves`: moving ends.

This file contains lemmas and auxiliary definitions only.
-/

open Relation StateCircles

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- Steps and similarities between spherical states lead from one state to the other. -/
def IsMoveLinked (Q R : State g N) : Prop :=
  EqvGen (fun x y => x.IsSpherical ∧ y.IsSpherical ∧ (x.Step y ∨ x.Similar y)) Q R

/-- An invariant of the moves is equal on linked states. -/
theorem IsMoveLinked.apply_eq {C : Type*} {ν : State g N → C}
    (hν : ∀ x y : State g N, x.IsSpherical → y.IsSpherical → x.Step y ∨ x.Similar y → ν x = ν y)
    (h : IsMoveLinked Q R) : ν Q = ν R := by
  induction h with
  | rel x y h => exact hν x y h.1 h.2.1 h.2.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Linked states are linked transitively. -/
theorem IsMoveLinked.trans {S : State g N} (h : IsMoveLinked Q R) (h' : IsMoveLinked R S) :
    IsMoveLinked Q S :=
  EqvGen.trans _ _ _ h h'

/-- A similar state is linked. -/
theorem Similar.isMoveLinked [Finite τ] (h : Q.Similar R) (hQ : Q.IsSpherical) :
    R.IsSpherical ∧ IsMoveLinked Q R :=
  ⟨h.isSpherical hQ, EqvGen.rel _ _ ⟨hQ, h.isSpherical hQ, .inr h⟩⟩

/-- A step leads to a linked state. -/
theorem isMoveLinked_of_step [Finite τ] (hrev : g.HasNoReversedEdge) (h : Q.Step R)
    (hQ : Q.IsSpherical) : R.IsSpherical ∧ IsMoveLinked Q R :=
  ⟨isSpherical_of_step hrev hQ h, EqvGen.rel _ _ ⟨hQ, isSpherical_of_step hrev hQ h, .inl h⟩⟩

/-- Moving ends leads to a linked state. -/
theorem isMoveLinked_of_endMoves [Finite τ]
    (h : ReflTransGen (fun R R' : State g N => ∃ (P : τ → Set (Point N)) (hP : R.IsEndMove P),
      R' = R.fill P hP.1) Q R) (hQ : Q.IsSpherical) :
    R.IsSpherical ∧ IsMoveLinked Q R := by
  induction h with
  | refl => exact ⟨hQ, EqvGen.refl _⟩
  | tail _ h ih =>
    have := Similar.isMoveLinked (.inr (.inr h)) ih.1
    exact ⟨this.1, ih.2.trans this.2⟩

/-- **Filling a gap** that is short or leads between two components gives a linked state: between
two components a good band makes it a bigon first. -/
theorem IsGap.isMoveLinked_fillGap [Finite τ] (hrev : g.HasNoReversedEdge) {t : τ} {p r : Point N}
    (h : Q.IsGap t p r) (hQ : Q.IsSpherical)
    (hgood : Q.Conn t p r ∨ ∀ φ ψ : Q.Crossing, φ.tetrahedron = t → φ.near = p →
      ψ.tetrahedron = t → ψ.near = r → ¬Q.componentSetoid φ ψ) :
    (Q.fillGap t p r).IsSpherical ∧ IsMoveLinked Q (Q.fillGap t p r) := by
  by_cases hc : Q.Conn t p r
  · exact isMoveLinked_of_step hrev (.inl ⟨t, p, r, ⟨h, hc⟩, rfl⟩) hQ
  have hsep := hgood.resolve_left hc
  obtain ⟨q, hq⟩ := h.exists_between
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hq
  have key : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨s, hsa, hsb⟩ := key a b
  obtain ⟨φ, hφt, hφs, hφn, hφf, hψt, hψn, -, -⟩ :=
    h.exists_ends s (h0 s hsa hsb).1 (h0 s hsa hsb).2.2
  have hrun := h.isRunFamily
  have hφP : φ.far ∈ gapPoints g t p r φ.tetrahedron := hφt ▸ IsGap.mem_gapPoints hφf
  obtain ⟨-, -, hψs, he⟩ := hrun.sew_spec hφP
  -- the gap is one region of the other side
  have facing : ∀ {u v}, EqvGen (AdjWithin (gapPoints g t p r φ.tetrahedron)) u v →
      u.OnFace φ.face → u ∈ gapPoints g t p r φ.tetrahedron →
        Q.dualRel (φ.tetrahedron, φ.face) u v := by
    intro u v huv
    induction huv with
    | rel u v e =>
      exact fun hu _ => Q.dual.rel_adj (φ.tetrahedron, φ.face) u v hu
        (hu.of_adj e.2.2 (hrun.inner _ _ e.1)) e.2.2 (hrun.notMem _ _ e.1) (hrun.notMem _ _ e.2.1)
    | refl u => exact fun hu hmem => Q.dual.rel_refl _ u hu (hrun.notMem _ _ hmem)
    | symm u v e ih =>
      exact fun hv hmem => Q.dual.rel_symm _ _ _ (ih ((hrun.onFace_of_eqvGen e).2 hv)
        ((mem_iff_of_eqvGen_adjWithin e).2 hmem))
    | trans u v w e _ ih ih' =>
      exact fun hu hmem => Q.dual.rel_trans _ _ _ _ (ih hu hmem)
        (ih' ((hrun.onFace_of_eqvGen e).1 hu) ((mem_iff_of_eqvGen_adjWithin e).1 hmem))
  have hne : ¬Q.rel (φ.tetrahedron, φ.face) φ.near (hrun.sew φ).near := fun e => hc (by
    have := Q.conn_of_rel e
    rwa [hφt, hφn, hψn] at this)
  obtain ⟨B, hB⟩ := exists_isBandBy φ (hrun.sew φ) (hψt.trans hφt.symm) hψs
    (facing he φ.onFace_far hφP) hne
  obtain ⟨hBs, hlink⟩ := Similar.isMoveLinked
    (.inl ⟨φ, hrun.sew φ, hB, .inr (hsep φ _ hφt hφn hψt hψn)⟩) hQ
  have hband : IsBandAt Q B (t, φ.face) p r := by
    have := hB.band
    rwa [hφt, hφn, hψn] at this
  have hshort : B.IsShort t p r :=
    ⟨h.congr hband.pts_eq, B.conn_of_rel ((hband.rel_iff p r).2
      (.inr (.inl ⟨hband.rel_left, hband.rel_right⟩)))⟩
  have := isMoveLinked_of_step hrev (.inl ⟨t, p, r, hshort, rfl⟩) hBs
  rw [hband.fillGap_eq (f := (t, φ.face)) h] at this
  exact ⟨this.1, hlink.trans this.2⟩

end NormalSurfaces.State
