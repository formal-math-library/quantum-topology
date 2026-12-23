/-
Vertical arcs inside a face of a glued space of ideal triangles that is glued to itself.
-/
import Canon.Lemmas.QuantumTrace.SquareArc

/-!
# Vertical arcs inside a face of a surface glued to itself

When a glued space of ideal triangles is obtained from another one by gluing two of its boundary
components, the stated tangles of the cut space that glue to the vertical arc over a face arc
are that arc in its own face, with the same states, and nothing else:
`Skein.isSelfGluing_faceArc_iff`.  This is the counterpart of `Skein.isGluing_faceArc_iff` for
`Skein.StatedTangle.IsSelfGluing`; it serves the tests of the quantum trace on a surface that is
not connected.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section SelfFaceArc

open Surface Surface.IdealRealization

universe v

variable {F₁ F : Type v} {E₁ E : Type*} {side₁ : F₁ → Fin 3 → E₁} {side : F → Fin 3 → E}
  [Fact (SideLeTwo side₁)] [Fact (SideLeTwo side)] {L : Type*} [Finite L] {φ₁ : F₁ → F}
  {ψ₁ : E₁ → E} {f₁ : F₁} {x : ℝ → Fin 3 → ℝ} {η : ℝ → ℝ} {r : ℝ}

/-- **The piece of an arc inside a face, for a glued space glued to itself.**  Let a glued space
of triangles be glued to itself along two boundary components by the map induced by a map of
faces `φ₁`, and let `K` be the vertical arc over a regular arc of the face `φ₁ f₁` of the glued
space.  Then a stated tangle of the cut space glues to `K` exactly when it is the same vertical
arc of the face `f₁`, with the same states. -/
theorem isSelfGluing_faceArc_iff (hφ₁ : Function.Injective φ₁)
    (hc₁ : ∀ f k, side (φ₁ f) k = ψ₁ (side₁ f k))
    (hglue : IsBoundarySelfGluing (𝓡∂ 2) (map φ₁ hφ₁ ψ₁ hc₁))
    (hx : IsFaceArc side (φ₁ f₁) x) (hr : 0 < r)
    (hK : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (faceCurve side (φ₁ f₁) x) η r))
    (hK₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₁))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (faceCurve side₁ f₁ x) η r))
    (ε₁ ε₂ : L) (L₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₁)) L) :
    StatedTangle.IsSelfGluing (map φ₁ hφ₁ ψ₁ hc₁) (arcTangle hK ε₁ ε₂) L₁ ↔
      L₁ = arcTangle hK₁ ε₁ ε₂ := by
  have hs₁ : SideLeTwo side₁ := Fact.out
  have hs : SideLeTwo side := Fact.out
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hj₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, map φ₁ hφ₁ ψ₁ hc₁ z = faceCurve side (φ₁ f₁) x t ↔
      z = faceCurve side₁ f₁ x t := fun t ht z => hx.map_eq_faceCurve_iff hs₁ hs hφ₁ hc₁ ht z
  have hB₁ : ∀ δ₁ δ₂ : L, (arcTangle hK₁ δ₁ δ₂).1.1 =
      Prod.map (map φ₁ hφ₁ ψ₁ hc₁) id ⁻¹' (arcTangle hK ε₁ ε₂).1.1 := by
    intro δ₁ δ₂
    rw [arcTangle_verticalBand_bands hr, arcTangle_verticalBand_bands hr]
    exact verticalBand_preimage (α := id) (fun τ hτ => hτ) (fun τ hτ => (hj₁ τ hτ _).2 rfl)
      (fun _ _ => rfl) (fun t ht z e => ⟨t, ht, rfl, ((hj₁ t ht z).1 e).symm⟩)
  have hinj := hx.injOn_faceCurve hs
  have hne : faceCurve side (φ₁ f₁) x 0 ≠ faceCurve side (φ₁ f₁) x 1 := fun e =>
    zero_ne_one (hinj h0mem h1mem e)
  constructor
  · intro hG
    obtain ⟨δ₁, δ₂, rfl⟩ := exists_eq_arcTangle_of_bands_eq hK₁ (ε₁ := ε₁) (ε₂ := ε₂)
      (hG.2.1.trans (hB₁ ε₁ ε₂).symm)
    have e₀ : ε₁ = δ₁ := by
      have hp : ((faceCurve side₁ f₁ x 0, η 0) : IdealRealization side₁ × ℝ) ∈
          (arcTangle hK₁ δ₁ δ₂).1.2 δ₁ :=
        (mem_arcTangle_verticalBand_ends hr hK₁ δ₁ δ₂ δ₁ _).2
          (Or.inl ⟨rfl, rfl, by simp [hr.le]⟩)
      have hb : map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ x 0) ∈
          (𝓡∂ 2).boundary (IdealRealization side) := by
        rw [(hj₁ 0 h0mem _).2 rfl]
        exact (hx.faceCurve_mem_boundary_iff h0mem).2 (Or.inl rfl)
      have h := (hG.2.2.1 δ₁ (faceCurve side₁ f₁ x 0, η 0) hb).1 hp
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e
      · exact absurd (((hj₁ 0 h0mem _).2 rfl).symm.trans e) hne
    have e₁ : ε₂ = δ₂ := by
      have hp : ((faceCurve side₁ f₁ x 1, η 1) : IdealRealization side₁ × ℝ) ∈
          (arcTangle hK₁ δ₁ δ₂).1.2 δ₂ :=
        (mem_arcTangle_verticalBand_ends hr hK₁ δ₁ δ₂ δ₂ _).2
          (Or.inr ⟨rfl, rfl, by simp [hr.le]⟩)
      have hb : map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ x 1) ∈
          (𝓡∂ 2).boundary (IdealRealization side) := by
        rw [(hj₁ 1 h1mem _).2 rfl]
        exact (hx.faceCurve_mem_boundary_iff h1mem).2 (Or.inr rfl)
      have h := (hG.2.2.1 δ₂ (faceCurve side₁ f₁ x 1, η 1) hb).1 hp
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨-, e, -⟩ | ⟨e, -⟩
      · exact absurd (e.symm.trans ((hj₁ 1 h1mem _).2 rfl)) hne
      · exact e
    subst e₀ e₁
    rfl
  · rintro rfl
    refine ⟨hglue, hB₁ ε₁ ε₂, fun l p _ => ?_, fun l p p' e eh => ?_⟩
    · rw [mem_arcTangle_verticalBand_ends hr, mem_arcTangle_verticalBand_ends hr]
      simp only [hj₁ 0 h0mem, hj₁ 1 h1mem]
    · rw [mem_arcTangle_verticalBand_ends hr, mem_arcTangle_verticalBand_ends hr,
        ← hj₁ 0 h0mem, ← hj₁ 1 h1mem, ← hj₁ 0 h0mem, ← hj₁ 1 h1mem, e, eh]

end SelfFaceArc

end Skein
