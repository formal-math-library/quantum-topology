/-
A pair of pants times a circle with three solid tori attached.
-/
import Canon.Manifold3.SeifertManifold
import Mathlib.Topology.Instances.Shrink

/-!
# Three fillings of the pants times a circle

Gluing maps of three solid tori on `holedAnnulus 1 × S¹`, in a space of any universe that is
small, exhibit it as a Seifert manifold over the sphere with three slopes.

## Main result

* `Manifold3.isSeifertManifold_three_of_gluing`.
-/

open Set Metric Topology

namespace Manifold3

/-- Gluing maps of three solid tori on the pants times the circle give a Seifert manifold over
the sphere. -/
theorem isSeifertManifold_three_of_gluing {M : Type*} [TopologicalSpace M] [Small.{0} M]
    {j : holedAnnulus 1 × Circle → M} {G : Fin 3 → closedBall (0 : ℂ) 1 × Circle → M}
    {r : Fin 3 → ℚ}
    (h : IsDehnFillingGluing j G (fun i => boundaryTorus 1 i)
      fun i => slopeCurve (boundaryCircle 1 i) (r i)) :
    IsSeifertManifold 0 0 [r 0, r 1, r 2] M := by
  obtain ⟨hj, hG, hdisj, hcover, hint, hbd, hmer⟩ := h
  let sh : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  have hfill : IsDehnFillingGluing (sh ∘ j) (fun i => sh ∘ G i) (fun i => boundaryTorus 1 i)
      (fun i => slopeCurve (boundaryCircle 1 i) ([r 0, r 1, r 2].getD i 0)) := by
    refine ⟨sh.isClosedEmbedding.comp hj, fun i => sh.isClosedEmbedding.comp (hG i),
      fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_, fun i u => ?_⟩
    · rw [range_comp, range_comp]
      exact (disjoint_image_iff sh.injective).2 (hdisj i k hik)
    · simp only [range_comp, ← image_iUnion, ← image_union, hcover, image_univ,
        sh.surjective.range_eq]
    · simp only [range_comp, ← image_inter sh.injective, image_comp]
      exact congrArg _ (hint i)
    · simp only [image_comp]
      exact congrArg _ (hbd i)
    · refine congrArg sh ((hmer i u).trans ?_)
      have hr : [r 0, r 1, r 2].getD i 0 = r i := by fin_cases i <;> rfl
      exact congrArg (fun x => j (slopeCurve (boundaryCircle 1 i) x u)) hr.symm
  refine ⟨Shrink.{0} M, inferInstance, sh ∘ j, sh.symm, ⟨_, hfill⟩, sh.symm.isQuotientMap,
    fun y y' => ⟨fun he => Or.inl (sh.symm.injective he), ?_⟩⟩
  rintro (rfl | ⟨x₁, x₂, ⟨i, i', u, t, -, hglue⟩, -⟩)
  · rfl
  · rw [if_pos le_rfl] at hglue
    obtain ⟨⟨k, hk⟩, -⟩ := hglue
    have hi := i.isLt
    have hi' := i'.isLt
    simp only [List.length_cons, List.length_nil, genusHoles] at hk hi hi'
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at hi hi' <;> omega

end Manifold3
