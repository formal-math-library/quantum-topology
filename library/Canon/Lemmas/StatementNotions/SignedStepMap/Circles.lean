/-
The circles of a diagram under diffeomorphisms and changes of the analytic choices.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.StatementNotions.SignedPerturbation.SmallDeformation

/-!
# The circles of a diagram under moves

A diffeomorphism carries the circles of a diagram to those of its image, also on the surfaces.  A
change of the complex structure and the path keeps the circles in the manifold.

## Main definitions and results

* `StatementNotions.SameCircles γ δ`: the circles of two diagrams are the same, in the manifold or up
  to a biholomorphic map.
* `StatementNotions.sameCircles_of_isTransport`, `StatementNotions.sameCircles_of_isSignedPerturbation`:
  they are the same after diffeomorphisms and changes of the analytic choices.
-/

open FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

namespace StatementNotions

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}

/-- The circles `γ` of one diagram and `δ` of another one are *the same*: they are so as circles in
the manifold, or a biholomorphic map of the surfaces carries the ones to the others. -/
def SameCircles {p q : ℕ} (γ : Fin p → Circle → D.Surface) (δ : Fin q → Circle → D'.Surface) :
    Prop :=
  (range fun i => range (D.inclusion ∘ γ i)) = (range fun i => range (D'.inclusion ∘ δ i)) ∨
    ∃ f : D.Surface ≃ₜ D'.Surface, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.symm ∧
      (range fun i => range (f ∘ γ i)) = range fun i => range (δ i)

/-- The relation is symmetric. -/
theorem SameCircles.symm {p q : ℕ} {γ : Fin p → Circle → D.Surface}
    {δ : Fin q → Circle → D'.Surface} (h : SameCircles γ δ) : SameCircles δ γ := by
  refine h.imp Eq.symm fun ⟨f, hf, hf', h⟩ => ⟨f.symm, hf', hf, ?_⟩
  refine image_injective.2 (image_injective.2 f.injective) ?_
  rw [← range_comp, ← range_comp]
  convert h.symm using 3 with i i
  · exact (range_comp _ _).symm.trans (congrArg range (funext fun u => f.apply_symm_apply _))
  · exact (range_comp _ _).symm

/-- A diffeomorphism carries the circles of a diagram to those of its image. -/
theorem sameCircles_of_isTransport {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} {J : D.StructurePath}
    {J' : D'.StructurePath} {h : D.Surface ≃ₜ D'.Surface} (hh : IsTransport d D J D' J' h) :
    SameCircles D.lower D'.lower ∧ SameCircles D.upper D'.upper := by
  obtain ⟨⟨-, -, -, hι, hl, hu, -⟩, hf, hf', -⟩ := hh
  have key : ∀ {p q : ℕ} {γ : Fin p → Circle → D.Surface} {δ : Fin q → Circle → D'.Surface},
      (range fun i => d '' range (D.inclusion ∘ γ i)) =
        (range fun i => range (D'.inclusion ∘ δ i)) → SameCircles γ δ := by
    refine fun {p q γ δ} hγ => .inr ⟨h, hf, hf', ?_⟩
    refine image_injective.2 (image_injective.2
      D'.isDiagram.complexStructure.isEmbedding.injective) ?_
    rw [← range_comp, ← range_comp]
    convert hγ using 3 with i i
    · rw [Function.comp_apply, ← range_comp, ← range_comp, ← Function.comp_assoc, hι]
      rfl
    · exact (range_comp _ _).symm
  exact ⟨key hl, key hu⟩

variable {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}

/-- A change of the analytic choices keeps the circles in the manifold. -/
theorem sameCircles_of_isSignedPerturbation (h : IsSignedPerturbation o o' e) :
    SameCircles n.diagram.lower n'.diagram.lower ∧
      SameCircles n.diagram.upper n'.diagram.upper := by
  suffices h : ((range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i)) ∧
      (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
        range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i) from ⟨.inl h.1, .inl h.2⟩
  induction h with
  | count => exact ⟨rfl, rfl⟩
  | unchanged small =>
    obtain ⟨-, -, -, -, hl, hu, -⟩ := small.isImageDiagram (right_mem_Icc.2 zero_le_one)
    simp only [Diffeomorph.coe_refl, image_id] at hl hu
    exact ⟨hl, hu⟩
  | trans _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

end StatementNotions
