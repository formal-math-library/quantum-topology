/-
Compact connected surfaces with boundary as discs with bands.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.Surface.BorderedClassification

/-!
# Surfaces with boundary are discs with bands

A diffeomorphism carries the bands of a disc with bands to bands. With the classification of compact
surfaces, every compact connected oriented surface with boundary is a disc with bands.

## Main results

* `FarFloer.Contact.BandedDisc.exists_isBandedModel`: the surface as a disc with bands.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Contact.BandedDisc

variable {X P : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {d : ℕ}
  {e : Fin d × Bool → Fin (2 * d)} {Q : ℂ → X} {S : Fin d → ℝ × ℝ → X} {G : Fin d → X → ℝ × ℝ}

/-- A diffeomorphism carries a cut and strips to a cut and strips. -/
theorem IsBandedModel.diffeomorph (h : IsBandedModel e Q S G) (Φ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ P) :
    IsBandedModel e (Φ ∘ Q) (fun i => Φ ∘ S i) fun i => G i ∘ Φ.symm := by
  have hb : ∀ x, Φ x ∈ (𝓡∂ 2).boundary P ↔ x ∈ (𝓡∂ 2).boundary X := fun x => by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary (by simp) Φ.isLocalDiffeomorph]
  have hS : ∀ i, (Φ ∘ S i) '' stripBox = Φ '' (S i '' stripBox) := fun i => image_comp _ _ _
  exact
    { continuousOn := Φ.continuous.comp_continuousOn h.continuousOn
      image_eq := by rw [image_comp, h.image_eq]; exact image_univ_of_surjective Φ.surjective
      apply_side := fun i b s hs => congrArg Φ (h.apply_side i b s hs)
      eq_or_of_apply_eq := fun hx hy hxy => h.eq_or_of_apply_eq hx hy (Φ.injective hxy)
      mem_boundary_iff := fun hx => (hb _).trans (h.mem_boundary_iff hx)
      contMDiffOn_strip := fun i => Φ.contMDiff.comp_contMDiffOn (h.contMDiffOn_strip i)
      isOpen_image := fun i => by
        rw [hS]
        exact Φ.toHomeomorph.isOpenMap _ (h.isOpen_image i)
      contMDiffOn_inv := fun i => (h.contMDiffOn_inv i).comp Φ.symm.contMDiff.contMDiffOn (by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨p, hp, (Φ.symm_apply_apply _).symm⟩)
      inv_apply := fun i p hp => (congrArg (G i) (Φ.symm_apply_apply _)).trans (h.inv_apply i p hp)
      disjoint_image := fun i j hij => by
        show Disjoint ((Φ ∘ S i) '' stripBox) ((Φ ∘ S j) '' stripBox)
        rw [hS, hS]
        exact (disjoint_image_iff Φ.injective).2 (h.disjoint_image hij)
      strip_mem_boundary_iff := fun i p hp => (hb _).trans (h.strip_mem_boundary_iff i p hp) }

/-- **Every compact connected oriented surface with boundary is a disc with bands.** -/
theorem exists_isBandedModel [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P] [T2Space P] [ConnectedSpace P]
    (o : Manifold.Orientation (𝓡∂ 2) P) (hP : ((𝓡∂ 2).boundary P).Nonempty) :
    ∃ (d : ℕ) (e : Fin d × Bool → Fin (2 * d)) (Q : ℂ → P) (S : Fin d → ℝ × ℝ → P)
      (G : Fin d → P → ℝ × ℝ), IsBandedModel e Q S G := by
  obtain ⟨g, hg⟩ := exists_isOfType_of_orientation o
  have := StatementNotions.OpenModuli.finite_connectedComponents_boundary (S := P)
  have : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary P)) := hP.to_subtype.map (↑)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.card_pos (α := ConnectedComponents ((𝓡∂ 2).boundary P))).ne'
  rw [hm] at hg
  obtain ⟨X, _, _, _, _, _, _, oX, Q, S, G, h⟩ :=
    exists_bandedDisc (stdPairing g m) (injective_stdPairing g m)
  obtain ⟨Φ, -⟩ :=
    Surface.exists_diffeomorph_of_isOfType_bordered oX o (isOfType_stdPairing oX h) hg
  exact ⟨_, _, _, _, _, h.diffeomorph Φ⟩

end FarFloer.Contact.BandedDisc
