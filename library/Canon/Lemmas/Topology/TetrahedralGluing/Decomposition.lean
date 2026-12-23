/-
Gluings as patches without surroundings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedMoves

/-!
# Gluings decomposed into patches

A gluing whose pairing inside given groups of tetrahedra is that of a patch is the patch with
surroundings that have no tetrahedra and only join ports.  A gluing that joins the corresponding
faces of a second patch in the same way is the second patch in these surroundings.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {α ρ B : Type}

/-- The marks outside a patch whose surroundings have no tetrahedra. -/
def noMarks (c : Empty × Fin 4) : Prop :=
  c.1.elim

/-- The face of a gluing at a port of a patch placed in it, with the frame of the port. -/
def portSite (P : Patch α B) (e : α ≃ ρ) (π : α → Perm (Fin 4)) (b : B) :
    (ρ × Fin 4) × Perm (Fin 4) :=
  ((e (P.portFace b).1, π (P.portFace b).1 (P.portFace b).2),
    π (P.portFace b).1 * P.map (.inr b))

/-- The gluing has the inner pairings of the patch placed in it. -/
def HasInner (P : Patch α B) (L : TetrahedralGluing ρ) (e : α ≃ ρ) (π : α → Perm (Fin 4)) :
    Prop :=
  ∀ i g, P.partner (.inl i) = .inl g →
    L.partner (e i.1, π i.1 i.2) = (e g.1, π g.1 g.2) ∧
      L.vertexMap (e i.1, π i.1 i.2) = π g.1 * P.map (.inl i) * (π i.1)⁻¹

/-- A gluing with the inner pairings of a patch that joins the port sites as the surroundings
join the ports is the assembled gluing, with its marks. -/
theorem markedEquivalent_of_context (P : Patch α B) (L : TetrahedralGluing ρ)
    (m : ρ × Fin 4 → Prop) (e : α ≃ ρ) (π : α → Perm (Fin 4)) (hin : P.HasInner L e π)
    (C : Context Empty B)
    (hport : ∀ b b', C.partner (.inr b) = .inr b' →
      L.partner (P.portSite e π b).1 = (P.portSite e π b').1 ∧
        L.vertexMap (P.portSite e π b).1 =
          (P.portSite e π b').2 * C.map (.inr b) * (P.portSite e π b).2⁻¹) :
    TetrahedralGluing.MarkedEquivalent (P.withMarks C noMarks fun c => m (e c.1, π c.1 c.2))
      ⟨L, m⟩ := by
  refine TetrahedralGluing.MarkedEquivalent.of_iso ((Equiv.emptySum Empty α).trans e)
    (Sum.elim (fun t => t.elim) π) ?_ (by rintro ⟨t | i, a⟩ <;> [exact t.elim; exact Iff.rfl])
  rintro ⟨t | i, a⟩
  · exact t.elim
  cases hp : P.partner (.inl (i, a)) with
  | inl g =>
    obtain ⟨h1, h2⟩ := P.assemble_inner C hp
    simp only at h1 h2
    rw [h1, h2]
    obtain ⟨k1, k2⟩ := hin (i, a) g hp
    exact ⟨by simpa using k1, by simpa using k2⟩
  | inr b =>
    have hb : P.partner (.inr b) = .inl (i, a) := by rw [← hp, P.partner_partner]
    have hf : P.portFace b = (i, a) := Sum.inl_injective ((P.inl_portFace b).trans hb)
    obtain ⟨h1, h2⟩ := P.assemble_embed C (.inr b)
    rcases hC : C.partner (.inr b) with f | b'
    · exact f.1.elim
    obtain ⟨k1, k2⟩ := hport b b' hC
    simp only [embed, hf, hC] at h1 h2
    rw [h1, h2]
    simp only [portSite, hf] at k1 k2
    exact ⟨by simpa using k1, by simpa [mul_assoc] using k2⟩

/-- A gluing with the inner pairings of a patch is the patch in surroundings that join ports as
the gluing joins the port sites. -/
theorem exists_context (P : Patch α B) (L : TetrahedralGluing ρ) (e : α ≃ ρ)
    (π : α → Perm (Fin 4)) (hin : P.HasInner L e π) :
    ∃ C : Context Empty B, ∀ b b', C.partner (.inr b) = .inr b' →
      L.partner (P.portSite e π b).1 = (P.portSite e π b').1 ∧
        L.vertexMap (P.portSite e π b).1 =
          (P.portSite e π b').2 * C.map (.inr b) * (P.portSite e π b).2⁻¹ := by
  let f : ρ ≃ Empty ⊕ α := e.symm.trans (Equiv.emptySum Empty α).symm
  let r : ρ → Perm (Fin 4) := fun s => (π (e.symm s))⁻¹
  obtain ⟨C, hC⟩ := P.exists_eq_assemble (L.relabel f r) fun i g h => by
    obtain ⟨k1, k2⟩ := hin i g h
    simp [TetrahedralGluing.relabel, f, r, k1, k2, mul_assoc]
  refine ⟨C, fun b b' hb => ?_⟩
  obtain ⟨h1, h2⟩ := P.assemble_embed C (.inr b)
  rw [← hC, hb] at h1 h2
  simp only [embed, TetrahedralGluing.relabel, f, r] at h1 h2
  simp [Prod.ext_iff] at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  have key : (L.partner (P.portSite e π b).1).1 = e (P.portFace b').1 := by
    rw [← h1]
    simp [portSite]
  refine ⟨Prod.ext key ?_, ?_⟩
  · simp only [portSite] at key ⊢
    rw [← h1', key]
    simp
  · simp only [portSite] at key ⊢
    simp only [key] at h2
    simp at h2
    rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul] at h2
    rw [h2]
    simp [mul_assoc]

end Patch

end TetrahedralGluing
