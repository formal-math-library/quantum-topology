/-
Exchanges of marked patches inside larger ones.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Exchange
import Canon.Lemmas.Topology.TetrahedralGluing.PatchFamily
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedMoves
import Canon.Lemmas.Topology.TetrahedralGluing.Transport

/-!
# Exchanges inside marked patches

A patch with its tetrahedra renamed and relabelled is exchangeable with it, and so are two
patches that contain in one surrounding patches exchangeable there.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {α α' B B' : Type}

/-- The patch with renamed and relabelled tetrahedra, the ports kept. -/
def relabelled (P : Patch α B) (e : α ≃ α') (π : α → Perm (Fin 4)) : Patch α' B where
  toPairing := P.toPairing.transport (faceEquiv e π (Equiv.refl B)) (faceFrame π fun _ => 1)
    (faceFrame_label e π (Equiv.refl B) fun _ => rfl)
  isLeft_port b := by
    have h : (faceEquiv e π (Equiv.refl B)).symm (.inr b) = .inr b := rfl
    simp only [Pairing.transport, h, ← P.inl_portFace]
    rfl

/-- Exchangeable patches stay exchangeable when their ports are renamed. -/
theorem MarkedEquivalent.mapPorts {β : Type} {P : Patch α B} {Q : Patch β B}
    {μ : α × Fin 4 → Prop} {ν : β × Fin 4 → Prop} (h : P.MarkedEquivalent μ Q ν) (p : B ≃ B') :
    (P.mapPorts p).MarkedEquivalent μ (Q.mapPorts p) ν := by
  intro τ C m
  have hC : (C.mapPorts p.symm).mapPorts p = C := by
    obtain ⟨q, r, _, _, _, _⟩ := C
    simp only [Pairing.mapPorts, Sum.map_map, Equiv.self_comp_symm,
      Function.comp_id, Equiv.symm_symm, Sum.map_id_id, id]
  have := h τ (C.mapPorts p.symm) m
  simp only [withMarks, ← assemble_mapPorts _ p (C.mapPorts p.symm), hC] at this ⊢
  exact this

/-- A patch with renamed and relabelled tetrahedra is exchangeable with it. -/
theorem markedEquivalent_relabelled (P : Patch α B) (e : α ≃ α') (π : α → Perm (Fin 4))
    (μ : α × Fin 4 → Prop) :
    P.MarkedEquivalent μ (P.relabelled e π)
      fun c => μ (e.symm c.1, (π (e.symm c.1))⁻¹ c.2) := by
  refine .of_iso e π (fun f => ?_) fun c => by simp
  have h : (faceEquiv e π (Equiv.refl B)).symm (.inl (e f.1, π f.1 f.2)) = .inl f := by
    simp [faceEquiv]
  simp only [Sum.elim_inl, relabelled, Pairing.transport, h]
  rcases P.partner (.inl f) with g | b <;> simp [faceEquiv, faceFrame]

variable {γ αX αY BX : Type} {P₀ : Patch (γ ⊕ αX) B} {Q₀ : Patch (γ ⊕ αY) B}
  {X : Patch αX BX} {Y : Patch αY BX} {μX : αX × Fin 4 → Prop} {μY : αY × Fin 4 → Prop}

/-- Patches that are, in every surrounding, two patches in one surrounding are exchangeable if
these two are, wherever some tetrahedron is outside when one is inside. -/
theorem MarkedEquivalent.inside
    (h : ∀ (τ : Type) (C : Context τ B), ∃ C' : Context (τ ⊕ γ) BX,
      (P₀.assemble C).reindex (sumAssoc τ γ αX).symm = X.assemble C' ∧
        (Q₀.assemble C).reindex (sumAssoc τ γ αY).symm = Y.assemble C')
    (hXY : ∀ (τ : Type) (C : Context τ BX) (m : τ × Fin 4 → Prop), (Nonempty γ → Nonempty τ) →
      TetrahedralGluing.MarkedEquivalent (X.withMarks C m μX) (Y.withMarks C m μY))
    (κ : γ × Fin 4 → Prop) :
    P₀.MarkedEquivalent (fun c => Sum.elim (fun g => κ (g, c.2)) (fun i => μX (i, c.2)) c.1)
      Q₀ fun c => Sum.elim (fun g => κ (g, c.2)) (fun i => μY (i, c.2)) c.1 := by
  intro τ C m
  obtain ⟨C', e1, e2⟩ := h τ C
  let m' : (τ ⊕ γ) × Fin 4 → Prop := fun c =>
    Sum.elim (fun t => m (t, c.2)) (fun g => κ (g, c.2)) c.1
  have main : ∀ {αZ : Type} (Z : Patch αZ BX) (ν : αZ × Fin 4 → Prop)
      (R : Patch (γ ⊕ αZ) B), (R.assemble C).reindex (sumAssoc τ γ αZ).symm = Z.assemble C' →
      TetrahedralGluing.MarkedEquivalent
        (R.withMarks C m fun c => Sum.elim (fun g => κ (g, c.2)) (fun i => ν (i, c.2)) c.1)
        (Z.withMarks C' m' ν) := by
    intro αZ Z ν R hR
    have := TetrahedralGluing.MarkedEquivalent.reindex (R.assemble C)
      (fun c => Sum.elim (fun t => m (t, c.2))
        (Sum.elim (fun g => κ (g, c.2)) (fun i => ν (i, c.2))) c.1)
      (sumAssoc τ γ αZ).symm
    rw [hR] at this
    refine this.trans (TetrahedralGluing.MarkedEquivalent.of_iso (Equiv.refl _) (fun _ => 1)
      (fun f => by simp) ?_)
    rintro ⟨(t | s) | i, a⟩ <;> simp [m']
  exact ((main X μX P₀ e1).trans (hXY _ C' m' fun ⟨g⟩ => ⟨.inr g⟩)).trans (main Y μY Q₀ e2).symm

end Patch

end TetrahedralGluing
