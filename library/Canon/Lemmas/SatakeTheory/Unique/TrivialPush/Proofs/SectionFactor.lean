import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ZeroLocusPerfect
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedPush

/-!
# Sections of maps with affine diagonal

A section of a map of prestacks with affine diagonal is affine: up to a pointwise equivalence it is
an affine left fibration, the paths out of the section.  So the unit sheaf on it is compact.

## Main results

* `SatakeTheory.hasCompactUnits_of_isAffineMorphism`: affine left fibrations have compact units.
* `SatakeTheory.exists_affine_factor`: the factorisation of a section.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.FamilySheaves Limits DerivedGeometry
open DerivedGeometry.Prestack (Hom.points IsPointwiseEquivalence)

noncomputable section

namespace SatakeTheory

/-- **Affine left fibrations have compact units.** -/
theorem hasCompactUnits_of_isAffineMorphism {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}}
    [Quasicategory S] {hp : IsModuleFamily p} (hgen : UnitGenerates hp) [Quasicategory K]
    (v : K ⟶ S) {z : L ⟶ K} (hz : leftFibrations z) (h : IsAffineMorphism z) :
    HasCompactUnits hp v z := by
  intro U W g a f hsq hg c hc
  have := DerivedGeometry.quasicategory_of_leftFibrations hg
  have hf : leftFibrations f := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hsq hz
  have := DerivedGeometry.quasicategory_of_leftFibrations hf
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_iff_of_iso hsq.flip.isoPullback).2
    (h.exists_isStronglyInitial_pullback hg hc)
  exact hasCompactUnit_of_isStronglyInitial hgen _ hw

/-- **A section of a map with affine diagonal is affine**: it is a pointwise equivalence followed by
an affine left fibration. -/
theorem exists_affine_factor {k : Type u} [CommRing k] {T R : Prestack k} {q : R ⟶ T}
    (hq : leftFibrations (Hom.points q)) (hd : HasAffineDiagonal (Hom.points q)) {s : T ⟶ R}
    (hs : s ≫ q = 𝟙 T) :
    ∃ (Q : Prestack k) (l : T ⟶ Q) (g : Q ⟶ R), IsPointwiseEquivalence l ∧
      leftFibrations (Hom.points g) ∧ IsAffineMorphism (Hom.points g) ∧ l ≫ g = s := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory T.points := DerivedGeometry.quasicategory_of_leftFibrations T.property
  let q' := Hom.points q
  let s' := Hom.points s
  have hs' : s' ≫ q' = 𝟙 _ := congrArg Hom.points hs
  let G : R.points ⟶ pullback q' q' := pullback.lift (q' ≫ s') (𝟙 _) (by
    rw [Category.assoc, hs', Category.comp_id, Category.id_comp])
  let g' : pullback (VerticalPath.ends q') G ⟶ R.points := pullback.snd _ _
  have hg' : leftFibrations g' :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq.leftFibrations_ends
  let l' : T.points ⟶ pullback (VerticalPath.ends q') G :=
    pullback.lift (s' ≫ VerticalPath.refl q') s' (by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source, G,
          pullback.lift_fst, reassoc_of% hs', Category.comp_id]
      · simp only [Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target, G,
          pullback.lift_snd])
  have hG : G ≫ pullback.fst q' q' ≫ q' = q' := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hs', Category.comp_id]
  have sq : IsPullback G q' (pullback.fst q' q') s' :=
    .of_right (h₁₂ := pullback.snd q' q') (h₂₂ := q') (v₁₃ := q')
      (by
        rw [pullback.lift_snd, hs']
        exact .of_horiz_isIso ⟨by simp⟩)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q' q').flip
  let Q : Prestack k := ⟨Over.mk (g' ≫ R.proj),
    leftHornInclusions.rlp.comp_mem _ _ hg' R.property⟩
  let g : Q ⟶ R := ObjectProperty.homMk (Over.homMk g' rfl)
  let l : T ⟶ Q := ObjectProperty.homMk (Over.homMk l' (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.proj)
      (pullback.lift_snd _ _ _)).trans (Prestack.Hom.points_proj s))))
  have hl : l ≫ g = s :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
  refine ⟨Q, l, g, Prestack.isPointwiseEquivalence_of_section (p := g ≫ q) ?_ ?_, hg', ?_, hl⟩
  · rw [← Category.assoc, hl, hs]
  · have h := (IsPullback.of_hasPullback (VerticalPath.ends q') G).flip.paste_horiz sq.flip
    rw [VerticalPath.ends_fst] at h
    exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      h.flip hq.rlp_monomorphisms_source
  · exact (hd.isAffineMorphism_ends hq).of_isPullback_over hq.leftFibrations_ends
      (leftFibrations_diagonalObj hq) (hG.symm ▸ hq) (IsPullback.of_hasPullback _ G)

end SatakeTheory

end
