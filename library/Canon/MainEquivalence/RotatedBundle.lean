import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartFrame

/-!
# Rotations of bundles with a fixed torus bundle

A bundle for the Borel subgroup whose torus bundle is identified with a fixed one stays such a
bundle if the identification is multiplied by a point of the torus. The bundle of the group does
not change.

## Main definitions

* `LanglandsStatement.BunUnipotentPoint.rotate`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  HopfAlgebra.BorelTorus
open scoped MonObj

namespace LanglandsStatement.BunUnipotentPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}

/-- **The rotation of a bundle with a fixed torus bundle**: the identification of its torus bundle
is multiplied by a point of the torus. -/
def rotate (a : BunUnipotentPoint P X F) (t : Multiplicative Λ →* a.borel.algebra) :
    BunUnipotentPoint P X F where
  __ := a
  toFixed := lift a.toFixed (a.borel.torsor.proj ≫ snd _ _ ≫ BunUnipotent.charPoint t) ≫ F.act
  fixed :=
    { comp_proj := by rw [Category.assoc, F.act_proj, lift_fst_assoc, a.fixed.comp_proj]
      torus_equivariant := by
        let x := fst a.borel.torsor.tot P.torusGroup
        let τ : a.borel.torsor.tot ⊗ P.torusGroup ⟶ P.torusGroup :=
          x ≫ a.borel.torsor.proj ≫ snd _ _ ≫ BunUnipotent.charPoint t
        have h₁ := F.action.act_mul (x ≫ a.toFixed) (snd _ _) τ
        have h₂ := F.action.act_mul (x ≫ a.toFixed) τ (snd _ _)
        have h₃ : snd a.borel.torsor.tot P.torusGroup * τ = τ * snd _ _ :=
          mul_comm (G := _ ⟶ P.torusGroup) _ _
        rw [h₃, h₂] at h₁
        have h := a.fixed.torus_equivariant
        simp only [comp_lift_assoc, h, reassoc_of% a.borel.torsor.act_proj, lift_fst_assoc]
        exact h₁.symm
      radical_invariant := by
        simp only [comp_lift_assoc, a.fixed.radical_invariant,
          reassoc_of% a.borel.torsor.act_proj, lift_fst_assoc] }

end LanglandsStatement.BunUnipotentPoint

end
