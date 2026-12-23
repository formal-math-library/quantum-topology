import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalCovers
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SmoothFrames
import Canon.Lemmas.SatakeTheory.PointWindow.LoopCover

/-!
# Modifications by loops

A bundle on a family of curves may have a frame on the disc at a moving point.  The class of a
modification there is smooth locally that of a loop.  So the modifications by loops cover all
modifications.

## Main definitions

* `SatakeTheory.HeckeSlices.loopSlice`: the modifications by loops.

## Main results

* `SatakeTheory.HeckeSlices.exists_smooth_modificationClass`: the loop of a modification.
* `SatakeTheory.HeckeSlices.isLocusCover_loopSlice`: the cover.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)
open LanglandsTheory.Kashiwara (avoiding cutOut_avoiding)
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s}

/-- **Classes of modifications are classes of loops smooth locally.** -/
theorem exists_smooth_modificationClass [CharZero k] {R : CommAlgCat.{u} k} {x : specOver R ⟶ X}
    {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
    (σ : DiscFrame hV hs hx P) {A : CommAlgCat.{u} k} (M : Modification A (oneTuple x) P) :
    ∃ (B : CommAlgCat.{u} k) (g : A ⟶ B) (l : LoopGroup k H B), g.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap g.hom.toRingHom) ∧
        (torsorGrassmannian (hopfGroup k H)).map g (modificationClass σ M) =
          loopTorsorClass k H B l := by
  obtain ⟨B, g, h, h', q, hq⟩ :=
    exists_smooth_discFrame hV hs (le_preimage_paramTuple hx M.map) M.source
  let a := onDisc M.source (seriesDisc hV hs (le_preimage_paramTuple hx M.map)) (sourceFrame σ M)
    (sourceFrame_proj σ M)
  obtain ⟨l, hl⟩ := OneLabel.exists_loopTorsorClass_of_section
    (a.pullback (discOverMap g) (puncturedDiscOverMap g) (puncturedDiscOverMap_comp g))
    ((a.torsor.isPullback_pullbackFst (discOverMap g)).lift
      ((M.source.isPullback_pullbackFst _).lift q (discOverMap g) hq) (𝟙 _)
        ((IsPullback.lift_snd _ _ _ _).trans (Category.id_comp _).symm))
    (IsPullback.lift_snd _ _ _ _)
  exact ⟨B, g, l, h, h', hl.symm⟩

variable {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx b.torsor)

/-- The class of the modification of a point is that of a loop. -/
def IsLoopModification (z : (Hecke.targetSlice b (oneTuple x)).obj) : Prop :=
  ∃ g, loopTorsorClass k H _ g = (sliceClass σ).cls z

variable {σ} in
theorem IsLoopModification.map {z z' : (Hecke.targetSlice b (oneTuple x)).obj} (φ : z ⟶ z')
    (h : IsLoopModification σ z) : IsLoopModification σ z' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, (map_loopTorsorClass k H _ g).symm.trans
    ((congrArg _ hg).trans ((sliceClass σ).map_cls φ))⟩

/-- The modifications of a bundle by loops. -/
abbrev loopSlice : ClassicalPrestack k :=
  restrictPoints (Hecke.targetSlice b (oneTuple x)) (IsLoopModification σ) IsLoopModification.map

/-- **All modifications come from those by loops.** -/
theorem isLocusCover_loopSlice [CharZero k] :
    IsLocusCover (restrictPointsι (Hecke.targetSlice b (oneTuple x)) (IsLoopModification σ)
      IsLoopModification.map) (avoiding _ Set.univ) where
  exists_coversLocus := by
    refine ⟨Set.univ, cutOut_avoiding fun a => ⟨∅, fun _ _ => by simp⟩,
      fun _ _ => trivial, fun a _ _ p => ?_⟩
    obtain ⟨B, g, l, hg, hg', hl⟩ := exists_smooth_modificationClass
      (A := (Hecke.targetSlice b (oneTuple x)).p.obj a) σ (Hecke.modification a)
    obtain ⟨z, φ, hφ⟩ := (Hecke.targetSlice b (oneTuple x)).exists_lift a g
    obtain rfl := IsHomLift.codomain_eq (Hecke.targetSlice b (oneTuple x)).p g φ
    obtain rfl := IsHomLift.eq_of_isHomLift (Hecke.targetSlice b (oneTuple x)).p g φ
    exact ⟨⟨z, l, hl.symm.trans ((sliceClass σ).map_cls φ)⟩, φ, hg, hg' p⟩
  bijective_map _ _ := ⟨fun _ _ h => ObjectProperty.hom_ext _ h,
    fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

end SatakeTheory.HeckeSlices
