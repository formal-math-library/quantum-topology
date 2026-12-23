import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.Localisations
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineMorphism.PathFibreProductOpens
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.QuasiSmooth.Charts.BasicOpen

/-!
# Affine covers of fibre products of schemes almost of finite type

Over a Noetherian ring let `f : X ⟶ V` and `g : U ⟶ V` be maps of prestacks almost of finite
type with finite affine open covers.  Affine opens of `X` and `U` that map into one affine open of
`V` give an affine open of the fibre product, corepresented by a pushout, and finitely many of
these cover it.  So the fibre product of quasi-compact derived schemes almost of finite type is a
quasi-compact derived scheme.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Limits

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Zariski opens pull back along maps of prestacks. -/
theorem isZariskiOpen_preimage_map {W Z : Prestack k} (h : W ⟶ Z) {P : Set (Z.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P) :
    IsZariskiOpen (animatedAlgebras.piZero k) W.proj (h.hom.left.app _ ⁻¹' P) := by
  have H : IsZariskiOpen (animatedAlgebras.piZero k) (h.hom.left ≫ Z.proj)
      (h.hom.left.app _ ⁻¹' P) := fun z => by
    obtain ⟨O, hO⟩ := hP (h.hom.left.app _ z)
    exact ⟨O, fun y e => hO _ (e.map h.hom.left)⟩
  rwa [Over.w h.hom] at H

/-- A map of prestacks keeps the rings of points. -/
theorem isField_pointRing_map {W Z : Prestack k} (p : W ⟶ Z) (z : W.points _⦋0⦌)
    (hz : IsField (pointRing (animatedAlgebras.piZero k) W.proj z)) :
    IsField (pointRing (animatedAlgebras.piZero k) Z.proj (p.hom.left.app _ z)) := by
  unfold pointRing at hz ⊢
  rw [← NatTrans.comp_app_apply, Over.w_assoc p.hom]
  exact hz

end SatakeTheory.RankOne.DerivedGeometry.Prestack
