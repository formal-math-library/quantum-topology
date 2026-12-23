import Canon.Lemmas.StableMappingClass.Holed.Filling

/-!
# Conjugation by a diffeomorphism onto a surface without boundary

Diffeomorphisms that fix a point, and isotopies through them, are carried to such of the image.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} {A B : Type*} [TopologicalSpace A] [ChartedSpace H A]
  [IsManifold I ∞ A] [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation J B}

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem preserves_symm (Ψ : A ≃ₘ^∞⟮I, J⟯ B) (hΨ : oA.Preserves oB Ψ) :
    oB.Preserves oA Ψ.symm := fun y => by
  have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := Ψ.symm) (hΨ (Ψ.symm y))
    ((oA.preservesAt_id (Ψ.symm y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (Ψ.symm_apply_apply z).symm))
    (Ψ.symm.contMDiff.mdifferentiableAt (by simp)) (Ψ.contMDiff.mdifferentiableAt (by simp))
  rwa [Ψ.apply_symm_apply] at h

/-- Conjugation by a diffeomorphism onto a surface without boundary carries the diffeomorphisms
fixing a point to those fixing its image. -/
theorem conj_mem_diffeoGroup_singleton (Ψ : A ≃ₘ^∞⟮I, J⟯ B) (hB : J.boundary B = ∅)
    (hΨ : oA.Preserves oB Ψ) {c : A} {f : A ≃ₜ A}
    (hf : f ∈ Surface.diffeoGroup oA ({c} : Set A)) :
    (Ψ.toHomeomorph.symm.trans f).trans Ψ.toHomeomorph ∈
      Surface.diffeoGroup oB ({Ψ c} : Set B) := by
  obtain ⟨⟨⟨h1, h2, h3⟩, -⟩, h5⟩ := hf
  have hd : MDifferentiable I J Ψ := Ψ.contMDiff.mdifferentiable (by simp)
  have hd' : MDifferentiable J I Ψ.symm := Ψ.symm.contMDiff.mdifferentiable (by simp)
  have ho' := preserves_symm Ψ hΨ
  refine ⟨⟨⟨Ψ.contMDiff.comp (h1.comp Ψ.symm.contMDiff),
    Ψ.contMDiff.comp (h2.comp Ψ.symm.contMDiff), ?_⟩, fun y hy => ?_⟩, ?_⟩
  · exact fun y => Manifold.Orientation.PreservesAt.comp (f := f ∘ Ψ.symm) (g := Ψ) (hΨ _)
      (Manifold.Orientation.PreservesAt.comp (h3 _) (ho' y)
        (h1.mdifferentiable (by simp) _) (hd' y))
      (hd _) ((h1.mdifferentiable (by simp)).comp hd' y)
  · rw [hB] at hy
    exact hy.elim
  · change (fun y => Ψ (f (Ψ.symm y))) '' {Ψ c} = {Ψ c}
    change f '' {c} = {c} at h5
    rw [image_singleton, Ψ.symm_apply_apply]
    rw [image_singleton, singleton_eq_singleton_iff] at h5
    rw [h5]

/-- Isotopies fixing a point are carried to isotopies fixing its image. -/
theorem smoothIsotopicThrough_conj (Ψ : A ≃ₘ^∞⟮I, J⟯ B) (hB : J.boundary B = ∅)
    (hΨ : oA.Preserves oB Ψ) {c : A} {f f' : A ≃ₜ A}
    (h : Surface.SmoothIsotopicThrough I (Surface.diffeoGroup oA ({c} : Set A)) f f') :
    Surface.SmoothIsotopicThrough J (Surface.diffeoGroup oB ({Ψ c} : Set B))
      ((Ψ.toHomeomorph.symm.trans f).trans Ψ.toHomeomorph)
      ((Ψ.toHomeomorph.symm.trans f').trans Ψ.toHomeomorph) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := h
  exact ⟨fun t => (Ψ.toHomeomorph.symm.trans (F t)).trans Ψ.toHomeomorph,
    fun t => conj_mem_diffeoGroup_singleton Ψ hB hΨ (hF t),
    Ψ.contMDiff.comp (hs.comp (contMDiff_fst.prodMk (Ψ.symm.contMDiff.comp contMDiff_snd))),
    by simp only [h0], by simp only [h1]⟩

end StableMappingClass
