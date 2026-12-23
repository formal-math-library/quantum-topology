import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.InfinityCat.HomotopyFromInitial
import Canon.Lemmas.MainEquivalence.DirectImage.VerticalPaths

/-!
# Homotopic maps of prestacks

Two maps from a contractible prestack over a prestack `V` with values joined by an edge over an
identity are the two ends of one family of paths over `V`.

## Main results

* `SatakeTheory.MainEquivalence.verticalPaths.exists_map`
* `SatakeTheory.MainEquivalence.verticalPaths.isEquivalence_refl`: constant paths are an equivalence.
* `SatakeTheory.MainEquivalence.isEquivalence_prodMap`: products of equivalences with a prestack.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- The product of an equivalence with a prestack. -/
theorem isEquivalence_prodMap {Y Z : Prestack k} {c : Y ⟶ Z}
    (hc : InfinityCat.IsEquivalence (Hom.points c)) (A : Prestack k) :
    InfinityCat.IsEquivalence (Hom.points (prod.map c (𝟙 A))) :=
  isEquivalence_pullback_map_fst A.property (Hom.points_proj c) hc

variable {V P P' : Prestack k} (π : P ⟶ V) (hπ : leftFibrations (Hom.points π))

/-- The constant paths are an equivalence. -/
theorem verticalPaths.isEquivalence_refl : InfinityCat.IsEquivalence (Hom.points (refl π hπ)) := by
  have := pointSlice.quasicategory_base P
  exact (isEquivalence_start π hπ).of_comp_right
    ((congrArg (fun i => InfinityCat.IsEquivalence (Hom.points i)) (refl_start π hπ)).mpr
      (isEquivalence_of_trivialFibration (𝟙 P.points) fun _ => inferInstance))

/-- **Maps over `V` with joined values** at an initial point are the ends of a family of paths. -/
theorem verticalPaths.exists_map {h h' : P' ⟶ P} (w : h ≫ π = h' ≫ π) {x : P'.points _⦋0⦌}
    (hx : IsStronglyInitial x) (e : Edge ((Hom.points h).app _ x) ((Hom.points h').app _ x))
    {r : V.points _⦋0⦌} (he : (Hom.points π).app _ e.edge = V.points.σ 0 r) :
    ∃ H : P' ⟶ verticalPaths π hπ, H ≫ start π hπ = h ∧ H ≫ finish π hπ = h' := by
  obtain ⟨H, h₀, h₁, hH, -⟩ := exists_homotopy_extending hπ hx (congrArg Hom.points w) e he
  let c := VerticalPath.curry (Hom.points π) H hH
  have hc₀ : c ≫ VerticalPath.source (Hom.points π) = Hom.points h := by
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, h₀]
  have hc₁ : c ≫ VerticalPath.target (Hom.points π) = Hom.points h' := by
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, h₁]
  refine ⟨ObjectProperty.homMk (Over.homMk c ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hc₀), ObjectProperty.hom_ext _ (Over.OverMorphism.ext hc₁)⟩
  change c ≫ VerticalPath.source (Hom.points π) ≫ P.proj = P'.proj
  rw [← Category.assoc, hc₀, Hom.points_proj]

end SatakeTheory.MainEquivalence
