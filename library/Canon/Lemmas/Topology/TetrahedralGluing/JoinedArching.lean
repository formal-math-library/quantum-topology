/-
Gluings in one piece under arching and 1–4 moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.FourMoves
import Canon.Lemmas.Topology.TetrahedralGluing.Joined
import Canon.Lemmas.Topology.TetrahedralGluing.Substitution

/-!
# Arching keeps gluings in one piece

Relabelling, arching, 2–3 moves and 1–4 moves neither join nor separate a gluing.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}

/-- A relabelled gluing is in one piece exactly when the gluing is. -/
theorem isJoined_relabel_iff (e : σ ≃ σ') (π : σ → Perm (Fin 4)) :
    (K.relabel e π).IsJoined ↔ K.IsJoined := by
  refine ⟨fun h => ?_, fun h => h.relabel e π⟩
  have hK : (K.relabel e π).relabel e.symm (fun s => (π (e.symm s))⁻¹) = K := by
    rw [relabel_relabel]
    exact Patch.gluing_ext (fun f => by simp [TetrahedralGluing.relabel])
      fun f => by simp [TetrahedralGluing.relabel]
  simpa [hK] using h.relabel e.symm fun s => (π (e.symm s))⁻¹

/-- An isomorphic gluing is in one piece with the gluing. -/
theorem IsIso.isJoined (h : K.IsIso L) (hK : K.IsJoined) : L.IsJoined := by
  obtain ⟨e, π, hπ⟩ := h
  intro u v
  obtain ⟨s, rfl⟩ := e.surjective u
  obtain ⟨t, rfl⟩ := e.surjective v
  induction hK s t with
  | rel s t h =>
    obtain ⟨a, rfl⟩ := h
    exact .rel _ _ ⟨π s a, by rw [(hπ (s, a)).1]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

namespace Patch

/-- The arched tetrahedron is in one piece. -/
theorem isJoined_archedTetrahedron : archedTetrahedron.IsJoined := by
  have h : ∀ a a' : Fin 3,
      a ≠ a' → ∃ c d, archedTetrahedron.partner (.inl (a, c)) = .inl (a', d) := by
    decide +kernel
  intro a a'
  rcases eq_or_ne a a' with rfl | hne
  exacts [.refl _, .rel _ _ (h a a' hne)]

/-- The cones over the faces of a tetrahedron are in one piece. -/
theorem isJoined_coneTetrahedra : coneTetrahedra.IsJoined := by
  have h : ∀ a a' : Fin 4,
      a ≠ a' → ∃ c d, coneTetrahedra.partner (.inl (a, c)) = .inl (a', d) := by
    decide +kernel
  intro a a'
  rcases eq_or_ne a a' with rfl | hne
  exacts [.refl _, .rel _ _ (h a a' hne)]

/-- A 1–4 move neither joins nor separates. -/
theorem isJoined_assemble_cone_iff (C : Context τ (Fin 4)) :
    (coneTetrahedra.assemble C).IsJoined ↔ (tetrahedron.assemble C).IsJoined :=
  ⟨fun h => isJoined_tetrahedron.assemble h, fun h => isJoined_coneTetrahedra.assemble h⟩

/-- A 2–3 move neither joins nor separates. -/
theorem isJoined_assemble_bipyramid_iff (C : Context τ (Fin 2 × Fin 3)) :
    (threeBipyramid.assemble C).IsJoined ↔ (twoBipyramid.assemble C).IsJoined :=
  ⟨fun h => isJoined_bipyramid.1.assemble h, fun h => isJoined_bipyramid.2.assemble h⟩

end Patch

/-- An arched gluing is in one piece exactly when the gluing is. -/
theorem IsArching.isJoined_iff {x : σ × Fin 4 × Fin 4} (h : K.IsArching x L) :
    L.IsJoined ↔ K.IsJoined := by
  obtain ⟨τ, e, π, C, hC, -, hL⟩ := h
  rw [← isJoined_relabel_iff (K := K) e π, hC]
  exact ⟨fun hj => Patch.isJoined_tetrahedron.assemble (hL.isJoined hj),
    fun hj => hL.symm.isJoined (Patch.isJoined_archedTetrahedron.assemble hj)⟩

end TetrahedralGluing
