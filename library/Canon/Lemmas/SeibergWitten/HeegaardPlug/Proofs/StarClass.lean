/-
The spin-c structure of the fields that lead the lines of the generators to the handles.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass

/-!
# The vector field of a star

The spinors of a datum belong to a vector field. The generators of the spin-c structure of the datum
have the class of this field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStar.exists_vectorField`
-/

open HeegaardFloer Manifold FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : Set (E.Surface × ℝ)} {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L}
  {A : Set Y} {w d : ℝ} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ μ B η : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {J : Type*}
  {x' : J → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} {G : J → ExactField (-o)}
  {G₀ : ExactField (-o)} {Q : DataPath Y}

/-- **The vector field of a star** has the direction of the spinors, and the generators of the
spin-c structure have its class. -/
theorem AlignedField.IsStar.exists_vectorField (h : N.IsStar η x' G G₀ Q)
    (hs : (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞)) (hz : c.symm 0 = E.basepoint) :
    ∃ (u : (y : Y) → TangentSpace (𝓡 3) y)
      (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
      (hu0 : ∀ y, u y ≠ 0), direction N.isFrame u = Q.direction ∧
        ∀ (x : E.spinGenerators s) t, SymmetricProductSpace.mk t = x.1.1 →
          IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
            (fun i => E.inclusion ∘ E.lower i) (E.inclusion (c.symm 0)) (E.inclusion ∘ t)
              (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0)) := by
  have hQ1 (y : Y) : Q.direction y ⬝ᵥ Q.direction y = 1 := h.isFitting.dotProduct_self y
  refine ⟨fun y => G₀.vector (Q.direction y) y, G₀.contMDiff_vector_comp Q.contMDiff_direction,
    G₀.vector_ne_zero hQ1, ExactField.direction_eq_of_frame_eq _ h.frame_eq hQ1, fun x t ht => ?_⟩
  obtain ⟨t₀, hu, h1, h2⟩ := h.isFieldPath.exists_isGeneratorSpinClass hs x.2
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff t₀ t).1 (h1.trans ht.symm)
  rw [hz]
  exact FloerAnalysis.SpinClass.isGeneratorSpinClass_comp_perm τ h2

end SeibergWitten.HeegaardPlug
