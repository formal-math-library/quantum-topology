/-
A gluing as a patch without ports.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Decomposition

/-!
# Gluings as patches without ports

A gluing is a patch without ports, and assembling it with empty surroundings gives it back.
-/

open Equiv

namespace TetrahedralGluing

variable {α : Type}

/-- A gluing as a patch without ports. -/
def closedPatch (H : TetrahedralGluing α) : Patch α Empty where
  partner := Sum.elim (fun f => .inl (H.partner f)) fun b => b.elim
  map := Sum.elim H.vertexMap fun b => b.elim
  partner_partner := by rintro (f | b) <;> [simp [H.partner_partner]; exact b.elim]
  partner_ne := by rintro (f | b) <;> [simp [H.partner_ne]; exact b.elim]
  map_self := by rintro (f | b) <;> [exact H.vertexMap_self f; exact b.elim]
  map_partner := by rintro (f | b) <;> [exact H.vertexMap_partner f; exact b.elim]
  isLeft_port b := b.elim

/-- Empty surroundings. -/
def emptyContext : Context Empty Empty where
  partner x := x
  map _ := 1
  partner_partner _ := rfl
  partner_ne := by rintro (f | b) <;> [exact f.1.elim; exact b.elim]
  map_self _ := rfl
  map_partner _ := by simp

/-- A gluing with marks is its patch in empty surroundings. -/
theorem markedEquivalent_closedPatch (H : TetrahedralGluing α) (m : α × Fin 4 → Prop) :
    MarkedEquivalent ((closedPatch H).withMarks emptyContext Patch.noMarks m) ⟨H, m⟩ := by
  refine (closedPatch H).markedEquivalent_of_context H m (Equiv.refl α) (fun _ => 1) ?_ _
    fun b => b.elim
  intro i g h
  simp only [closedPatch, Sum.elim_inl, Sum.inl.injEq] at h
  subst h
  simp [closedPatch]

/-- Exchangeable patches without ports are equivalent gluings with marks. -/
theorem Patch.MarkedEquivalent.of_closedPatch {β : Type} {H : TetrahedralGluing α}
    {H' : TetrahedralGluing β} {μ : α × Fin 4 → Prop} {ν : β × Fin 4 → Prop}
    (h : (closedPatch H).MarkedEquivalent μ (closedPatch H') ν) :
    TetrahedralGluing.MarkedEquivalent ⟨H, μ⟩ ⟨H', ν⟩ :=
  ((markedEquivalent_closedPatch H μ).symm.trans (h _ emptyContext Patch.noMarks)).trans
    (markedEquivalent_closedPatch H' ν)

end TetrahedralGluing
