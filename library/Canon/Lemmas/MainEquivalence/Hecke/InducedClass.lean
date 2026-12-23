import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Hecke.LoopSections
import Canon.MainEquivalence.PushOff

/-!
# Classes of induced modifications

The class of a modification of a bundle at a framed point is natural in the group: if it is that of
a loop, then the class of the modification of the induced bundle is that of the image of the loop.

## Main results

* `AlgebraicGeometry.TrivialisedTorsor.toClass_induced`: induced torsors with a trivialisation.
* `SatakeTheory.MainEquivalence.FramedPoint.HasClass.induced`: classes of modifications.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsTheory.BunPicard LanglandsStatement SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace AlgebraicGeometry.TrivialisedTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (r : G ⟶ G') [IsMonHom r]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] {U Y : Over B} {j : U ⟶ Y}

/-- The torsor induced along a homomorphism, with the trivialisation. -/
def induced (a : TrivialisedTorsor G j) : TrivialisedTorsor G' j where
  torsor := inducedAlong r a.torsor
  triv := a.triv ≫ toInducedAlong r a.torsor
  triv_proj := by rw [Category.assoc, toInducedAlong_proj, a.triv_proj]

/-- **Classes of points of the group** go to those of their images. -/
theorem toClass_induced [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {a : TrivialisedTorsor G j} {c : U ⟶ G} (h : a.toClass = (ofSection j c).toClass) :
    (a.induced r).toClass = (ofSection j (c ≫ r)).toClass := by
  obtain ⟨s, hs, hc⟩ := exists_section_of_toClass_eq h
  have hs' : (s ≫ toInducedAlong r a.torsor) ≫ (inducedAlong r a.torsor).proj = 𝟙 Y := by
    rw [Category.assoc, toInducedAlong_proj, hs]
  refine (toClass_eq_iff.2 ⟨((inducedAlong r a.torsor).ofPoint _ hs').toIso rfl, ?_⟩).symm
  have h₁ : lift j (c ≫ r) ≫ lift (fst Y G' ≫ s ≫ toInducedAlong r a.torsor) (snd Y G') ≫
      (inducedAlong r a.torsor).act = a.triv ≫ toInducedAlong r a.torsor := by
    rw [← hc, Category.assoc, act_toInducedAlong, comp_lift_assoc, comp_lift_assoc]
    simp only [lift_fst_assoc, lift_snd, lift_snd_assoc, Category.assoc]
  exact h₁

end AlgebraicGeometry.TrivialisedTorsor

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I] {A : CommAlgCat.{u} k}

/-- **Classes of loops are natural in the group.** -/
theorem FramedPoint.HasClass.induced [Algebra.FinitePresentation k H] {H' : Type u}
    [CommRing H'] [HopfAlgebra k H'] [Algebra.FinitePresentation k H'] {r : H' →ₐc[k] H}
    {F : FramedPoint P} {y : I → (testScheme P.algebra ⟶ X)} {M : Modification A y P.torsor}
    {g : LoopGroup k H A} (hM : F.HasClass M (loopTorsorClass k H A g)) :
    (F.induced (groupMap r)).HasClass (M.induced (groupMap r))
      (loopTorsorClass k H' A (Points.comap r g)) := by
  obtain ⟨t, a, m, ht, hm, hc⟩ := hM
  let ρ := groupMap r
  let o := offToBase y M.map
  have hP := P.torsor.isPullback_pullbackFst o
  have hP' := (inducedAlong ρ P.torsor).isPullback_pullbackFst o
  have h₁ : (F.band M.map ≫ toInducedAlong ρ P.torsor) ≫ (inducedAlong ρ P.torsor).proj =
      (t ≫ (P.torsor.pullback o).proj) ≫ o := by
    rw [Category.assoc, toInducedAlong_proj, ← ht, Category.assoc, hP.w, Category.assoc]
  let t' := hP'.lift _ _ h₁
  refine ⟨t', a.induced ρ, inducedMapOver ρ m, (hP'.lift_fst _ _ h₁).trans ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  · let n := inducedMapOver ρ (.ofPullback P.torsor o)
    let α := n.lift (.ofPullback (inducedAlong ρ P.torsor) o) (𝟙 _) (Category.id_comp _)
    have hα : t' ≫ α.hom = t ≫ toInducedAlong ρ _ := by
      refine n.isPullback.hom_ext ?_ ?_
      · rw [Category.assoc, MapOver.lift_hom_fst, Category.assoc, toInducedAlong_inducedMapOver]
        exact (hP'.lift_fst _ _ h₁).trans ((congrArg (· ≫ _) ht.symm).trans (Category.assoc _ _ _))
      · rw [Category.assoc, α.isPullback.w, Category.comp_id, Category.assoc, toInducedAlong_proj]
        exact hP'.lift_snd _ _ h₁
    have h₂ : (a.triv ≫ toInducedAlong ρ a.torsor) ≫ (inducedMapOver ρ m).hom =
        (t' ≫ α.hom) ≫ (inducedMapOver ρ M.off).hom := by
      rw [hα, Category.assoc, Category.assoc, toInducedAlong_inducedMapOver,
        toInducedAlong_inducedMapOver, reassoc_of% hm]
    exact h₂.trans (Category.assoc _ _ _)
  · have hD := F.isDiscIn M.map
    have h₂ := TrivialisedTorsor.toClass_induced ρ ((bijective_seriesClass F.isAffineOpen
      F.isCoordinate hD).1 (hc.trans (seriesClass_discLoop _ _ hD g).symm))
    have h₃ : discLoop F.isAffineOpen F.isCoordinate hD g⁻¹ ≫ ρ =
        discLoop F.isAffineOpen F.isCoordinate hD (Points.comap r g)⁻¹ := by
      rw [← map_inv]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (algHomEquivSpec_comp _ _).symm)
    exact (congrArg (seriesClass F.isAffineOpen F.isCoordinate hD) (h₂.trans (congrArg (fun c =>
      (TrivialisedTorsor.ofSection _ c).toClass) h₃))).trans (seriesClass_discLoop ..)

end SatakeTheory.MainEquivalence

end
