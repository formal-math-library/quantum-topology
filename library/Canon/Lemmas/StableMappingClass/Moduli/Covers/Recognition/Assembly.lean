/-
A surface covered by a map of the core and maps of the models is the model surface.
-/
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Glue
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Recognising the model surface

A surface covered by an injective holomorphic image of the core and an injective holomorphic
image of the models, which meet exactly as core and models are glued, is biholomorphic to the
glued surface.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.exists_biholomorph_carrier`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A map whose composite with a local diffeomorphism is holomorphic is holomorphic there. -/
theorem mdifferentiableAt_of_comp_isLocalDiffeomorph {M N Y : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [TopologicalSpace N] [ChartedSpace ℂ N] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {j : M → N} (hj : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω j) {E : N → Y} {x : M}
    (hE : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E ∘ j) x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E (j x) := by
  have hx := hj x
  have hinv : hx.localInverse (j x) = x := hx.localInverse_left_inv hx.localInverse_mem_target
  refine ((hE.comp_of_eq (j x) (hx.localInverse_mdifferentiableAt (by simp)) hinv)
    ).congr_of_eventuallyEq ?_
  filter_upwards [hx.localInverse_eventuallyEq_right] with y hy
  exact congrArg E hy.symm

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {w : Param F.crit C.nodes n}

/-- **A surface covered like the model surface is the model surface.**  Let `Φ` on the core and
`Ψ` on the models be injective and holomorphic, agree along the gluing, meet nowhere else and
cover `Y`.  Then they come from a biholomorphism of the glued surface with `Y`. -/
theorem exists_biholomorph_carrier (hw : ‖w‖ < 1 / 8) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [RiemannSurface Y] {Φ : C.carrier → Y} {Ψ : ℂ → Y}
    (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ F.core) (hΦinj : InjOn Φ F.core)
    (hΨ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ (F.pieces w)) (hΨinj : InjOn Ψ (F.pieces w))
    (hglue : ∀ x s, x ∈ F.collar s →
      Ψ (F.shift (pieceSource w s) + toPiece w s (F.coord (.inl s) x)) = Φ x)
    (hmeet : ∀ x ∈ F.core, ∀ y ∈ F.pieces w, Φ x = Ψ y → ∃ s, x ∈ F.collar s)
    (hcover : ∀ y : Y, y ∈ Φ '' F.core ∪ Ψ '' F.pieces w) :
    haveI := F.riemannSurface_carrier w hw
    ∃ e : RiemannSurface.Biholomorph (F.Carrier w hw) Y,
      (∀ x : F.core, e.toEquiv (F.ofCore w hw x) = Φ x) ∧
        ∀ y : F.pieces w, e.toEquiv (F.ofPiece w hw y) = Ψ y := by
  have := F.riemannSurface_carrier w hw
  obtain ⟨hlc, hlp⟩ := F.isLocalDiffeomorph_ofCore_ofPiece w hw
  set D := F.model w hw
  set E : F.Carrier w hw → Y := fun p =>
    Sum.elim (fun x : F.core => Φ x) (fun y : F.pieces w => Ψ y) (surjInv D.surjective_proj p)
  have hagree : ∀ (x : F.core) (y : F.pieces w), F.ofCore w hw x = F.ofPiece w hw y →
      Φ x = Ψ y := fun x y he => by
    obtain ⟨⟨s, hs⟩, he'⟩ := (F.ofCore_eq_ofPiece w hw).1 he
    rw [← hglue x s hs, ← F.gluingMap_eq w hw hs, he']
  have hcore : ∀ x : F.core, E (F.ofCore w hw x) = Φ x := fun x => by
    have h := surjInv_eq D.surjective_proj (F.ofCore w hw x)
    simp only [E]
    rcases hs : surjInv D.surjective_proj (F.ofCore w hw x) with x' | y' <;> rw [hs] at h
    · rw [Sum.elim_inl, D.inl_injective h]
    · exact (hagree x y' h.symm).symm
  have hpiece : ∀ y : F.pieces w, E (F.ofPiece w hw y) = Ψ y := fun y => by
    have h := surjInv_eq D.surjective_proj (F.ofPiece w hw y)
    simp only [E]
    rcases hs : surjInv D.surjective_proj (F.ofPiece w hw y) with x' | y' <;> rw [hs] at h
    · exact hagree x' y h
    · rw [Sum.elim_inr, D.inr_injective h]
  have hproj : ∀ p : F.Carrier w hw, (∃ x, F.ofCore w hw x = p) ∨ ∃ y, F.ofPiece w hw y = p := by
    intro p
    obtain ⟨x | y, rfl⟩ := D.surjective_proj p
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
  have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E := fun p => by
    rcases hproj p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact mdifferentiableAt_of_comp_isLocalDiffeomorph hlc (((hΦ.mdifferentiableAt
        (F.core.isOpen.mem_nhds x.2)).comp x
          (contMDiff_subtype_val.mdifferentiableAt (n := ω) (by simp))).congr_of_eventuallyEq
            (Eventually.of_forall hcore))
    · exact mdifferentiableAt_of_comp_isLocalDiffeomorph hlp (((hΨ.mdifferentiableAt
        ((F.pieces w).isOpen.mem_nhds y.2)).comp y
          (contMDiff_subtype_val.mdifferentiableAt (n := ω) (by simp))).congr_of_eventuallyEq
            (Eventually.of_forall hpiece))
  have hmixed : ∀ (x : F.core) (y : F.pieces w), Φ x = Ψ y →
      F.ofCore w hw x = F.ofPiece w hw y := fun x y he => by
    obtain ⟨s, hs⟩ := hmeet x x.2 y y.2 he
    refine (F.ofCore_eq_ofPiece w hw).2 ⟨⟨s, hs⟩, Subtype.ext (hΨinj (F.gluingMap w hw x).2 y.2 ?_)⟩
    rw [F.gluingMap_eq w hw hs, hglue x s hs, he]
  have hinj : Injective E := fun p q he => by
    rcases hproj p with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases hproj q with ⟨x', rfl⟩ | ⟨y', rfl⟩ <;>
      simp only [hcore, hpiece] at he
    · rw [Subtype.ext (hΦinj x.2 x'.2 he)]
    · exact hmixed x y' he
    · exact (hmixed x' y he.symm).symm
    · rw [Subtype.ext (hΨinj y.2 y'.2 he)]
  have hsurj : Surjective E := fun y => by
    rcases hcover y with ⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩
    exacts [⟨_, hcore ⟨x, hx⟩⟩, ⟨_, hpiece ⟨u, hu⟩⟩]
  have hopen : IsOpenMap E := fun s hs =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hs
      (hdiff.mdifferentiableOn) hinj.injOn
  obtain ⟨e, he⟩ := exists_biholomorph_of_bijective hdiff
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hdiff.continuous hinj hopen) ⟨hinj, hsurj⟩
  exact ⟨e, fun x => by rw [he, hcore], fun y => by rw [he, hpiece]⟩

end CoverDiscs

end StableMappingClass.Moduli
