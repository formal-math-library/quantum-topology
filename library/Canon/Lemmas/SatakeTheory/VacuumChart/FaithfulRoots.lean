import Canon.LanglandsStatement.BunUnipotent
import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints

/-!
# Bundles with fixed torus bundle and their `G`-bundles

A map of `B`-bundles is determined by its map of induced `G`-bundles, so `Bun_{N,F}` is faithful
over the gerbe of square roots of a line on the stack of `G`-bundles.

## Main results

* `LanglandsStatement.BunUnipotentPoint.mono_toGroup`: a `B`-bundle embeds in its `G`-bundle.
* `SatakeTheory.CoarseFunctor.faithful_rootSection`: maps are determined by their maps of `G`-bundles.
-/

noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry HopfAlgebra
  HopfAlgebra.BorelTorus LanglandsStatement DerivedGeometry ClassicalLanglands
open scoped MonObj

universe u

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A `B`-bundle embeds in the induced `G`-bundle. -/
theorem LanglandsStatement.BunUnipotentPoint.mono_toGroup {P : BorelTorus k H Λ}
    {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}
    (y : BunUnipotentPoint P X F) : Mono y.toGroup := by
  refine ⟨fun {T} u v h => ?_⟩
  have hp := y.inducesGroup.comp_proj
  rw [Category.comp_id] at hp
  -- the element of `B` that takes `u` to `v`
  let w : T ⟶ y.borel.torsor.tot ⊗ P.borelGroup :=
    y.borel.torsor.isPullback.lift v u (by rw [← hp, reassoc_of% h])
  have hw : w ≫ y.borel.torsor.act = v := y.borel.torsor.isPullback.lift_fst _ _ _
  have hw' : w ≫ fst _ _ = u := y.borel.torsor.isPullback.lift_snd _ _ _
  have h₁ : lift (u ≫ y.toGroup) (w ≫ snd _ _ ≫ P.borelInclusion) = lift (u ≫ y.toGroup) 1 := by
    refine y.group.isPullback.hom_ext ?_ (by simp)
    have h₂ := w ≫= y.inducesGroup.equivariant
    rw [reassoc_of% hw, comp_lift_assoc, reassoc_of% hw'] at h₂
    exact h₂.symm.trans (h.symm.trans (y.group.action.act_one_point _).symm)
  have h₃ : w ≫ snd _ _ = 1 := borelInclusion_cancel (by
    rw [Category.assoc, MonObj.one_comp]
    exact (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) h₁).trans (lift_snd _ _)))
  rw [← hw, ← lift_comp_fst_snd w, hw', h₃]
  exact (y.borel.torsor.action.act_one_point u).symm

namespace SatakeTheory.CoarseFunctor

variable (P : BorelTorus k H Λ) (X : Over (Spec (CommRingCat.of k)))
  (F : SchemeTorsor P.torusGroup X) {L : StackLine (bunStack X P.ambientGroup)}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F)))

/-- A map in `Bun_{N,F}` is determined by its map of `G`-bundles. -/
theorem faithful_rootSection :
    (rootSection (bunUnipotentToBunGroup P X F) i).toFunctor.Faithful := by
  refine ⟨fun {y y'} g g' h => ?_⟩
  have h₁ : BunUnipotentPoint.Hom.group g = BunUnipotentPoint.Hom.group g' :=
    congrArg SquareRootPoint.Hom.point h
  have := BunUnipotentPoint.mono_toGroup y
  refine BunUnipotentPoint.Hom.ext (BunPoint.Hom.ext ?_ ?_) h₁
  · rw [← g.group_map, h₁, g'.group_map]
  · rw [← cancel_mono y.toGroup, g.hom_toGroup, h₁, g'.hom_toGroup]

end SatakeTheory.CoarseFunctor
