import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model

/-!
# Stacks of pairs and of paths, and the diagonal

The pairs of points of a derived stack over one algebra form a derived stack, and so do its
paths.  A stack whose paths are affine over their ends has affine diagonal, the constant paths
being a section.

## Main results

* `DerivedGeometry.isDerivedStack_pairs`, `DerivedGeometry.isDerivedStack_paths`: the stacks.
* `DerivedGeometry.hasAffineDiagonal_of_isAffineMorphism_ends`: the diagonal.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {Z : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The pairs of points of a derived stack over one algebra form a derived stack. -/
theorem isDerivedStack_pairs (hZ : IsDerivedStack Z) :
    IsDerivedStack (Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom)) := by
  have hpt : IsDerivedStack (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) := by
    have h : ∀ {T T' : Over (animatedAlgebras k)} (g : T ⟶ T'),
        SSet.IsLocalAlong g (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) := fun {T T'} g => by
      have : Mono (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
        inferInstanceAs (Mono (𝟙 (animatedAlgebras k : SSet.{u + 1})))
      exact SSet.isLocalAlong_of_mono g (MorphismProperty.rlp_of_isIso _ (𝟙 _))
        fun _ => ⟨Over.homMk T'.hom⟩
    exact ⟨MorphismProperty.rlp_of_isIso _ (𝟙 _), fun _ _ _ => h _, fun _ _ _ _ _ _ _ => h _⟩
  exact isDerivedStack_pullback (W := Z) (S := Over.mk (𝟙 _))
    (Over.homMk Z.hom (Category.comp_id _)) hZ.1 hZ hpt Z.hom hZ.1 (by
      change IsDerivedStack (Over.mk (Z.hom ≫ 𝟙 _))
      rwa [Category.comp_id])

/-- The paths of a derived stack form a derived stack. -/
theorem isDerivedStack_paths (hZ : IsDerivedStack Z) :
    IsDerivedStack (Over.mk (VerticalPath.ends Z.hom ≫ pullback.snd Z.hom Z.hom ≫ Z.hom)) :=
  isDerivedStack_of_rlp (Over.homMk (VerticalPath.target Z.hom) (by
    change VerticalPath.target Z.hom ≫ Z.hom =
      VerticalPath.ends Z.hom ≫ pullback.snd Z.hom Z.hom ≫ Z.hom
    rw [VerticalPath.ends_snd_assoc])) hZ.1.rlp_monomorphisms_target hZ

/-- **The diagonal is affine when paths are affine over their ends.** -/
theorem hasAffineDiagonal_of_isAffineMorphism_ends {B Y : SSet.{u}} [Quasicategory B] {p : Y ⟶ B}
    (hp : leftFibrations p) (h : IsAffineMorphism (VerticalPath.ends p)) : HasAffineDiagonal p := by
  refine (hasAffineDiagonal_iff hp).2 ?_
  rw [show pullback.diagonal p = VerticalPath.refl p ≫ VerticalPath.ends p from
    (pullback.hom_ext (by simp) (by simp)).symm]
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hp)
  have : Quasicategory (VerticalPath p) :=
    quasicategory_of_leftFibrations hp.leftFibrations_ends
  exact (isAffineMorphism_of_section hp.rlp_monomorphisms_source
    (VerticalPath.refl_source p)).comp h

end SatakeTheory.RankOne.DerivedGeometry

end
