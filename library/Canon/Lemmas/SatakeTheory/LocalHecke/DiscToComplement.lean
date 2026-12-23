import Canon.LanglandsStatement.DiscToCurve
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs

/-!
# Punctured discs map to the complement of the graphs

For a smooth projective curve a punctured disc over a map of algebras maps to the complement of the
graphs of a tuple whose points go to punctured ones, by the inclusion of the disc.

## Main results

* `LanglandsStatement.exists_discToComplement`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A punctured disc maps to the complement of the graphs of a tuple by the inclusion of the disc,
when the points of the tuple go to punctured points of the disc. -/
theorem exists_discToComplement {κ : Type*} [Fintype κ] {R : CommAlgCat.{u} k}
    (y : κ → (testScheme R ⟶ X)) (D : PuncturedDiscData X) (φ : R ⟶ D.algebra)
    (h : ∀ j, testHom φ ≫ y j ∈ D.punctured) :
    ∃ g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ graphsComplement y,
      IsDiscToCurve D φ (g ≫ graphsComplementι y) := by
  classical
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve D.tuple
  let g₀ := (PuncturedDiscData.toDisc hi ≫ discTupleOverι i) ≫ X ◁ testHom φ
  have hr : Set.range g₀.left ⊆ Set.range (graphsComplementι y).left := by
    rintro _ ⟨p, rfl⟩
    refine (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2 ?_
    let z := (PuncturedDiscData.toDisc hi).left p
    change i z ∈ (X ◁ testHom φ).left ⁻¹ᵁ graphsComplementOpens y
    rw [preimage_graphsComplementOpens, mem_graphsComplementOpens]
    intro j
    have hz : z ∈ (PuncturedDiscData.toDisc hi).left.opensRange := ⟨p, rfl⟩
    rw [PuncturedDiscData.opensRange_toDisc, ← hi.preimage_graphsComplementOpens] at hz
    change i z ∈ graphsComplementOpens _ at hz
    rw [mem_graphsComplementOpens] at hz
    exact hz ⟨⟨testHom φ ≫ y j, D.punctured_subset (h j)⟩, h j⟩
  let g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ graphsComplement y :=
    Over.homMk (IsOpenImmersion.lift (graphsComplementι y).left g₀.left hr)
      ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w g₀))
  have hg : g ≫ graphsComplementι y = g₀ :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨g, i, hi, ?_⟩
  rw [hg, Over.comp_left, Over.comp_left, show (discTupleOverι i).left = i from rfl,
    show testMap (X := X) (testHom φ) = (X ◁ testHom φ).left from rfl]
  have hto : (puncturedAt D.tuple D.puncturedLabels).toSpecΓ ≫
      (PuncturedDiscData.toDisc hi).left = (puncturedAt D.tuple D.puncturedLabels).ι :=
    (hi.isAffineOpen_puncturedAt (I := {p // p ∈ D.points}) D.puncturedLabels).toSpecΓ_fromSpec
  simp only [← Category.assoc]
  exact congrArg (fun a => (a ≫ i) ≫ (X ◁ testHom φ).left) hto

end LanglandsStatement

end
