import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints

/-!
# Square roots over bundles with a section on the disc

A section of a bundle over the disc at a point is a frame on the disc of power series, and each root
over a bundle with a frame is a root over the bundle that the trivial loop makes of its restriction.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.DiscSection.discFrame`: the frame of a section.
* `SatakeTheory.MainEquivalence.RegluedRoot.ofFrame`: roots over bundles with a frame.
* `SatakeTheory.MainEquivalence.RegluedRoot.discSection_ofFrame`: their sections.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.PointFibre
open Opposite (op)
open scoped MonObj

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}

namespace SatakeTheory.CoarseFunctor.DiscSection

variable (ht : IsUniformizerAt (ratPoint x) t) {P : BunPoint X (hopfGroup k H)}
  (σ : DiscSection x P)

/-- A section over the disc at a point is a frame on the disc of power series. -/
def discFrame : DiscFrame ht P where
  hom := seriesDisc ht P.algebra ≫ σ.hom
  hom_proj := (Category.assoc _ _ _).trans (seriesDisc_comp ht σ.isDiscToCurve)

theorem discSection_discFrame : (σ.discFrame ht).discSection = σ := by
  have h : inv (seriesDisc ht P.algebra) ≫ seriesDisc ht P.algebra ≫ σ.hom = σ.hom :=
    IsIso.inv_hom_id_assoc _ _
  obtain ⟨s, hs⟩ := σ
  exact (DiscSection.mk.injEq ..).mpr h

end SatakeTheory.CoarseFunctor.DiscSection

namespace SatakeTheory.MainEquivalence.RegluedRoot

variable {ht : IsUniformizerAt (ratPoint x) t}
  {L : StackLine (bunStack X (hopfGroup k H))} (b : (squareRootGerbe L).obj)
  (r : DiscFrame ht ((squareRootGerbeProj L).obj b))

/-- A root over a bundle with a frame, over what the trivial loop makes of its restriction. -/
def ofFrame : RegluedRoot L r.offPoint (𝟙 r.offPoint.algebra)
    (loopSection k H r.offPoint.algebra 1) where
  point := b
  glueing := .ofHom (𝟙 r.offPoint) ((Glueing.ofFrame (C := pointCover ht)
    ((squareRootGerbeProj L).obj b) r.hom r.hom_proj).reframe 1
      (by rw [MonObj.comp_one, loopSection_one]; rfl))
  hom := 𝟙 ((squareRootGerbeProj L).obj b)
  isIso := IsIso.id ((squareRootGerbeProj L).obj b).algebra

theorem discSection_ofFrame : (ofFrame b r).discSection = r.discSection := by
  have h : (frameUnder (ofFrame b r).glueing (ofFrame b r).hom).hom = r.hom := by
    let m := (ofFrame b r).hom.torsor
    have hm : m.hom = 𝟙 _ := rfl
    refine m.isPullback.hom_ext ((m.isPullback.lift_fst _ _ _).trans ?_)
      ((m.isPullback.lift_snd _ _ _).trans r.hom_proj.symm)
    have h₁ : (ofFrame b r).glueing.frame = r.hom :=
      ((squareRootGerbeProj L).obj b).torsor.action.act_one_point r.hom
    have h₂ : (pointCover ht).disc.map (ofFrame b r).hom.map.op = 𝟙 _ :=
      (pointCover ht).disc.map_id _
    rw [hm, h₁, h₂]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact (DiscSection.mk.injEq ..).mpr (congrArg (CategoryTheory.inv (seriesDisc ht _) ≫ ·) h)

end SatakeTheory.MainEquivalence.RegluedRoot
