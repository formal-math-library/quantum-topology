import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction

/-!
# Bundles with fixed torus bundle that come from it

A bundle with fixed torus bundle is induced from this bundle if it has an equivariant section over
it.

## Main definitions

* `LanglandsStatement.BunUnipotentPoint.ofField`: bundles over the base field.
* `LanglandsStatement.BunUnipotentPoint.torusTorsor`: the fixed torus bundle over the base of a point.
* `LanglandsStatement.BunUnipotentPoint.IsTorusSection`
* `LanglandsStatement.BunUnipotentPoint.IsTorusSection.toGroup`: the reduction of the bundle of the
  group to the torus.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra HopfAlgebra.BorelTorus
open LanglandsSpectral (TorsorMapAlong)

namespace LanglandsStatement.BunUnipotentPoint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup X} (z : BunUnipotentPoint P X F)

/-- A bundle over the base field with fixed torus bundle. -/
abbrev ofField {E : SchemeTorsor P.borelGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
    {u : E.tot ⟶ F.tot} (hu : InducesTorusTorsor (fst X _) E F u)
    {G : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
    {w : E.tot ⟶ G.tot} (hw : InducesGroupTorsor (𝟙 _) E G w) : BunUnipotentPoint P X F :=
  ⟨⟨.of k k, E⟩, u, hu, G, w, hw⟩

/-- The fixed torus bundle over the base of a point. -/
abbrev torusTorsor : SchemeTorsor P.torusGroup
    (X ⊗ (algSpec (CommRingCat.of k)).obj (.op z.borel.algebra)) :=
  F.pullback (fst X _)

variable {z}

/-- An equivariant section of a bundle over its fixed torus bundle. -/
structure IsTorusSection (s : z.torusTorsor.tot ⟶ z.borel.torsor.tot) : Prop where
  comp_toFixed : s ≫ z.toFixed = (SchemeTorsor.MapOver.ofPullback F (fst X _)).hom
  comp_proj : s ≫ z.borel.torsor.proj = z.torusTorsor.proj
  act_comp : z.torusTorsor.act ≫ s =
    lift (fst _ _ ≫ s) (snd _ _ ≫ P.torusInclusion) ≫ z.borel.torsor.act

/-- The reduction of the bundle of the group to the torus that a section gives. -/
def IsTorusSection.toGroup {s : z.torusTorsor.tot ⟶ z.borel.torsor.tot} (hs : IsTorusSection s) :
    TorsorMapAlong P.torus z.torusTorsor z.group where
  hom := s ≫ z.toGroup
  hom_proj := by
    rw [Category.assoc, z.inducesGroup.comp_proj, Category.comp_id, hs.comp_proj]
  act_hom := by
    rw [reassoc_of% hs.act_comp, z.inducesGroup.equivariant, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, Category.assoc, Category.assoc]
    exact congrArg (fun f ↦ lift (fst _ _ ≫ s ≫ z.toGroup) (snd _ _ ≫ f) ≫ z.group.act)
      (Over.OverMorphism.ext (Spec.map_comp _ _).symm)

end LanglandsStatement.BunUnipotentPoint

end
