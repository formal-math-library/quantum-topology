import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModificationClass
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceTypes

/-!
# Modifications are determined by their lattices

A bundle with a frame on the disc at a point has modifications there.  Their parameters and their
lattices determine them up to a unique isomorphism.  So all other images of a modification, as the
bundle before it, are determined by these.

## Main results

* `SatakeTheory.HeckeSlices.existsUnique_hom_of_typedForget`: morphisms of modifications are those of
  their parameters and lattices.
* `SatakeTheory.HeckeSlices.isDetermined_typedSlice`: the bundle before a modification.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open ClassicalLanglands LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k) [IsClosedImmersion i.left]
  (U : Γ.left.Opens) {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor)

/-- A map of the parameters and the lattices of two modifications comes from exactly one morphism of
the modifications. -/
theorem existsUnique_hom_of_typedForget {w₁ w₂ : (typedSlice σ i U).obj}
    (j : (typedForget σ i U).obj w₁ ⟶ (typedForget σ i U).obj w₂) :
    ∃! φ : w₁ ⟶ w₂, (typedForget σ i U).map φ = j := by
  let g : (Hecke.heckePt w₁.obj).algebra ⟶ (Hecke.heckePt w₂.obj).algebra := j.1
  have h : testHom g ≫ prod.lift (testHom (Hecke.paramHom w₁.obj)) (latticePoint σ i U w₁) =
      prod.lift (testHom (Hecke.paramHom w₂.obj)) (latticePoint σ i U w₂) := j.2
  have h1 : testHom g ≫ testHom (Hecke.paramHom w₁.obj) = testHom (Hecke.paramHom w₂.obj) := by
    simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) h
  have h2 : testHom g ≫ latticePoint σ i U w₁ = latticePoint σ i U w₂ := by
    simpa only [Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) h
  have h3 : (torsorGrassmannian (hopfGroup k H)).map g ((sliceClass σ).cls w₁.obj) =
      (sliceClass σ).cls w₂.obj :=
    (classWindow_eq_iff (w₁.property.choose.map g) w₂.property.choose).1
      ((map_classWindow w₁.property.choose g).symm.trans
        ((congrArg (testHom g ≫ ·) (latticePoint_comp σ i U w₁).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ openPartι U ≫ i) h2).trans
            (latticePoint_comp σ i U w₂)))))
  have h4 : Hecke.paramHom w₁.obj ≫ g = Hecke.paramHom w₂.obj :=
    CommAlgCat.hom_ext (algHomEquivSpec.injective ((PuncturedDiscData.testHom_comp _ _).trans h1))
  obtain ⟨φ, hφ, hu⟩ := Hecke.existsUnique_hom_of_isPush g (isPush_of_map_modificationClass σ g
    (M := Hecke.modification w₁.obj) (M' := Hecke.modification w₂.obj)
    (congrArg CommAlgCat.Hom.hom h4) h3)
  exact ⟨⟨φ⟩, CategoryOfElements.ext _ _ _ hφ, fun ψ hψ =>
    InducedCategory.hom_ext (hu ψ.hom (congrArg (·.1) hψ))⟩

/-- **Modifications are determined by their lattices.** -/
theorem isDetermined_typedSlice : IsDetermined (typedSource σ i U) (typedForget σ i U) := by
  intro w₀ w₁ w₂ f₁ f₂ j hj _
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_of_typedForget i U σ j.hom
  obtain ⟨ψ, hψ, -⟩ := existsUnique_hom_of_typedForget i U σ j.inv
  have h {w w' : (typedSlice σ i U).obj} {f g : w ⟶ w'}
      (h : (typedForget σ i U).map f = (typedForget σ i U).map g) : f = g :=
    (existsUnique_hom_of_typedForget i U σ _).unique h rfl
  let e : w₁ ≅ w₂ := ⟨φ, ψ, h (by simp [hφ, hψ]), h (by simp [hφ, hψ])⟩
  exact ⟨(prodLift (typedSource σ i U) (typedForget σ i U)).mapIso e, hφ,
    ((prodLift (typedSource σ i U) (typedForget σ i U)).map_comp φ f₂).symm.trans
      (congrArg _ (h (by rw [Functor.map_comp, hφ, hj])))⟩

end SatakeTheory.HeckeSlices

end
