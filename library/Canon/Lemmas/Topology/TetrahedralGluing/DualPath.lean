/-
Paths of glued tetrahedra and 2–3 moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Joined
import Canon.Lemmas.Topology.TetrahedralGluing.MaterialVertex

/-!
# Dual paths

A dual path steps from a tetrahedron to one glued to it.  A 2–3 move at the first step of a path
gives a path that is one step shorter, from a new tetrahedron to the same corners.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- A path of the given number of steps between glued tetrahedra. -/
def DualPath (K : TetrahedralGluing σ) : ℕ → σ → σ → Prop
  | 0, s, t => s = t
  | n + 1, s, t => ∃ a, K.DualPath n (K.partner (s, a)).1 t

/-- In a gluing in one piece a path leads from any tetrahedron to any other. -/
theorem IsJoined.exists_dualPath {K : TetrahedralGluing σ} (h : K.IsJoined) (s t : σ) :
    ∃ n, K.DualPath n s t := by
  suffices key : ∀ {s t}, Relation.EqvGen K.Adjacent s t → ∀ u,
      ((∃ n, K.DualPath n t u) → ∃ n, K.DualPath n s u) ∧
        ((∃ n, K.DualPath n s u) → ∃ n, K.DualPath n t u) from
    (key (h s t) t).1 ⟨0, rfl⟩
  intro s t hst
  induction hst with
  | rel s t h =>
    obtain ⟨a, rfl⟩ := h
    refine fun u => ⟨fun ⟨n, hn⟩ => ⟨n + 1, a, hn⟩, fun ⟨n, hn⟩ => ⟨n + 1, (K.partner (s, a)).2,
      ?_⟩⟩
    rwa [Prod.mk.eta, K.partner_partner]
  | refl => exact fun u => ⟨id, id⟩
  | symm s t _ ih => exact fun u => ⟨(ih u).2, (ih u).1⟩
  | trans s t v _ _ ih ih' =>
    exact fun u => ⟨fun h => (ih u).1 ((ih' u).1 h), fun h => (ih' u).2 ((ih u).2 h)⟩

/-- Relabelling keeps paths. -/
theorem DualPath.relabel {K : TetrahedralGluing σ} (e : σ ≃ σ') (π : σ → Perm (Fin 4)) :
    ∀ {n : ℕ} {s t : σ}, K.DualPath n s t → (K.relabel e π).DualPath n (e s) (e t)
  | 0, _, _, h => congrArg e h
  | n + 1, s, t, ⟨a, h⟩ => ⟨π s a, by
      simpa [TetrahedralGluing.relabel] using DualPath.relabel e π h⟩

section Move

open Patch

variable (C : Context τ (Fin 2 × Fin 3))

/-- A face glued to an old tetrahedron stays so in a 2–3 move, and one glued to the two
tetrahedra becomes glued to one of the three. -/
theorem bipyramid_partner_inl (s : τ) (b : Fin 4) :
    (∀ t, ((twoBipyramid.assemble C).partner (.inl s, b)).1 = .inl t →
      ((threeBipyramid.assemble C).partner (.inl s, b)).1 = .inl t) ∧
    (∀ i, ((twoBipyramid.assemble C).partner (.inl s, b)).1 = .inr i →
      ∃ k, ((threeBipyramid.assemble C).partner (.inl s, b)).1 = .inr k) := by
  have e2 : twoBipyramid.embed (.inl (s, b) : τ × Fin 4 ⊕ Fin 2 × Fin 3) = ((.inl s, b), 1) := rfl
  have e3 : threeBipyramid.embed (.inl (s, b) : τ × Fin 4 ⊕ Fin 2 × Fin 3) = ((.inl s, b), 1) :=
    rfl
  have h2 := (twoBipyramid.assemble_embed C (.inl (s, b))).1
  have h3 := (threeBipyramid.assemble_embed C (.inl (s, b))).1
  rw [e2] at h2
  rw [e3] at h3
  rw [h2, h3]
  cases C.partner (.inl (s, b)) with
  | inl f => simp [embed]
  | inr p => simp [embed]

/-- A path of the two tetrahedra gives one of the three that is no longer, starting at a new
tetrahedron if the path meets the old two, and ending at the same vertices. -/
theorem exists_dualPath_move {w : (twoBipyramid.assemble C).EndPair} :
    ∀ {n : ℕ} {u v : τ ⊕ Fin 2}, (twoBipyramid.assemble C).DualPath n u v →
      (∃ i, (twoBipyramid.assemble C).cornerClass (v, i) = w) →
      ∃ m v', m ≤ n ∧ (∃ i, (threeBipyramid.assemble C).cornerClass (v', i) =
          bipyramidReplacement.oldClass C w) ∧
        ((∃ k, (threeBipyramid.assemble C).DualPath m (.inr k) v') ∨
          ∃ s, u = .inl s ∧ (threeBipyramid.assemble C).DualPath m (.inl s) v')
  | 0, u, v, huv, ⟨i, hi⟩ => by
    obtain rfl : u = v := huv
    have hc := (cornerClass_carry (Rep := bipyramidReplacement) C (u, i, i)).1
    rw [hi] at hc
    refine ⟨0, _, le_rfl, ⟨_, hc⟩, ?_⟩
    rcases u with s | k
    exacts [.inr ⟨s, rfl, rfl⟩, .inl ⟨_, rfl⟩]
  | n + 1, u, v, ⟨a, h⟩, hv => by
    obtain ⟨m, v', hm, hv', h'⟩ := exists_dualPath_move h hv
    rcases h' with h' | ⟨s, hs, h'⟩
    · exact ⟨m, v', hm.trans n.le_succ, hv', .inl h'⟩
    obtain ⟨b, hb⟩ : ∃ b, (twoBipyramid.assemble C).partner (u, a) = (.inl s, b) :=
      ⟨_, Prod.ext hs rfl⟩
    have hback : ((twoBipyramid.assemble C).partner (.inl s, b)).1 = u := by
      rw [← hb, (twoBipyramid.assemble C).partner_partner]
    have step : ∀ w', ((threeBipyramid.assemble C).partner (.inl s, b)).1 = w' →
        (threeBipyramid.assemble C).DualPath (m + 1) w' v' := by
      rintro _ rfl
      refine ⟨((threeBipyramid.assemble C).partner (.inl s, b)).2, ?_⟩
      rwa [Prod.mk.eta, (threeBipyramid.assemble C).partner_partner]
    rcases u with t | i
    · exact ⟨m + 1, v', Nat.succ_le_succ hm, hv', .inr ⟨t, rfl,
        step _ ((bipyramid_partner_inl C s b).1 t hback)⟩⟩
    · obtain ⟨k, hk⟩ := (bipyramid_partner_inl C s b).2 i hback
      exact ⟨m + 1, v', Nat.succ_le_succ hm, hv', .inl ⟨k, step _ hk⟩⟩

/-- After a 2–3 move each of the three tetrahedra has a corner at each of the two ends of the
axis. -/
theorem exists_corner_move (i : Fin 2) (k : Fin 3) :
    ∃ c, (threeBipyramid.assemble C).cornerClass (.inr k, c) =
      bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).cornerClass (.inr i, 3)) := by
  have key : ∀ (i : Fin 2) (k : Fin 3), ∃ c : Fin 4,
      threeBipyramid.InnerNear 3 (bipyramidReplacement.fwd (i, 3, 3)) (k, c, c) := by
    decide +kernel
  obtain ⟨c, hc⟩ := key i k
  exact ⟨c, (hc.innerPair_eq C).symm.trans
    (bipyramidReplacement.oldClass_endPair C (.inr i, 3, 3)).symm⟩

end Move

end TetrahedralGluing
