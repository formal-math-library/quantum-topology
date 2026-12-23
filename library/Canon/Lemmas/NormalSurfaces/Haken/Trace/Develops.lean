/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Transition

/-!
# The state of an injective zero set develops

A cocycle on the lifted crossings gives transitions between the lifts of the zeros.  When the
loops of the zero set that are null in the space are null in it, these have a section, which
turns the cocycle into a potential: the state develops.

* `NormalSurfaces.Haken.develops_traceState`: the statement.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {N : ℕ} {f : g.space → ℝ}
  (hf : IsInGeneralPosition g f) (hN : IsFine g f N) [PathConnectedSpace g.space]
  (x₀ : g.space) [LocallyPathConnectedSpace {x : g.space | f x = 0}]

/-- **The state of an injective zero set develops** for the translations of the faces. -/
theorem develops_traceState (hs : SemilocallySimplyConnected g.space)
    (hinj : ∀ (x : {x : g.space | f x = 0}) (γ : Path x x),
      (γ.map continuous_subtype_val).Homotopic (Path.refl x.1) → γ.Homotopic (Path.refl x)) :
    (traceState hf hN).Develops (faceTranslation x₀) := by
  intro H _ F hF₁ hF₂
  have hU : ∀ a b : OverPoint g {x | f x = 0}, a.image = b.image → a ≠ b → ¬ IsOnEdge a.1 →
      ∀ h : FundamentalGroup g.space x₀, (1 : H) * 1 = 1 := fun _ _ _ _ _ _ => one_mul _
  obtain ⟨A, hA, hAev⟩ := exists_section x₀ hs hinj
    (transition hf hN x₀ F fun _ _ _ => (1 : H))
    (transition_mul hf hN x₀ F _ hF₁ hF₂ hU)
    (eventually_transition_eq hf hN x₀ F _ hF₁ hF₂
      (fun _ _ _ _ _ => Eventually.of_forall fun _ _ => rfl) hs)
    (isClosed_eq hf.continuous continuous_const)
  refine ⟨fun φ h => A (overCrossing hf hN φ) h * F φ h, fun φ h => ?_, fun φ h => ?_,
    fun φ h => ?_⟩
  · show A (overCrossing hf hN φ.sideFlip) h * F φ.sideFlip h = _
    rw [overCrossing_sideFlip, show F φ.sideFlip h = F φ h from hF₁ φ h]
  · have hshift : shift x₀ (overCrossing hf hN φ).1 (overCrossing hf hN φ.sheetFlip).1 =
        faceTranslation x₀ (φ.tetrahedron, φ.face) := by
      rw [overCrossing_sheetFlip]
      exact shift_gluedPoint x₀ (f := (φ.tetrahedron, φ.face)) (crossingPlace_face hf hN φ)
    have e := hA _ _ (image_overCrossing_sheetFlip hf hN φ) h
    rw [hshift, transition_of_sees hf hN x₀ F _ hF₁ hF₂ (sees_crossingPlace hf hN φ)
      (overCrossing_sheetFlip hf hN φ)] at e
    show A (overCrossing hf hN φ.sheetFlip) (h * faceTranslation x₀ (φ.tetrahedron, φ.face)) *
      F φ.sheetFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)) = _
    rw [e]
    group
  · show (A (overCrossing hf hN φ) h * F φ h)⁻¹ *
      (A (overCrossing hf hN φ.endFlip) h * F φ.endFlip h) = (F φ h)⁻¹ * F φ.endFlip h
    have hend : Sees hf hN φ (overCrossing hf hN φ.endFlip).1 :=
      (sees_endFlip_iff hf hN φ _).1 (sees_crossingPlace hf hN φ.endFlip)
    classical
    -- the section, read on the zeros of the face
    let A' : stdSimplex ℝ (Fin 4) → H := fun z =>
      if hz : readTetrahedron f φ.tetrahedron z = 0 then A ⟨⟨φ.tetrahedron, z⟩, hz⟩ h else 1
    have hval : ∀ b : OverPoint g {x | f x = 0}, b.1.1 = φ.tetrahedron →
        A' b.1.2 = A b h := by
      rintro ⟨⟨t, z⟩, hz⟩ (rfl : t = φ.tetrahedron)
      exact dif_pos hz
    have key : A' (crossingPlace hf hN φ) = A' (overCrossing hf hN φ.endFlip).1.2 := by
      refine apply_eq_of_sees (fun z hz => ?_) (sees_crossingPlace hf hN φ) ?_
      · have hev := hAev ⟨⟨φ.tetrahedron, z⟩, hz.2⟩
        obtain ⟨u, hu, hsub⟩ :=
          (mem_nhds_subtype {a | Quot.mk g.Glued a ∈ {x | f x = 0}} _ _).1 hev
        filter_upwards [(continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))
          (i := φ.tetrahedron)).continuousAt.preimage_mem_nhds hu] with w hw hw0
        simp only [A', dif_pos (show readTetrahedron f φ.tetrahedron z = 0 from hz.2),
          dif_pos (show readTetrahedron f φ.tetrahedron w = 0 from hw0.2)]
        exact congrFun (@hsub ⟨⟨φ.tetrahedron, w⟩, hw0.2⟩ hw) h
      · rwa [show (overCrossing hf hN φ.endFlip).1 =
          ⟨φ.tetrahedron, (overCrossing hf hN φ.endFlip).1.2⟩ from
            Sigma.ext hend.1 HEq.rfl] at hend
    rw [← hval (overCrossing hf hN φ.endFlip) hend.1, ← hval (overCrossing hf hN φ) rfl,
      show A' (overCrossing hf hN φ).1.2 = _ from key]
    group

end NormalSurfaces.Haken
