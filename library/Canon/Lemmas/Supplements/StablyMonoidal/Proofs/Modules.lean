import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.Supplements.StablyMonoidal.Presentable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraFibreColimits

/-!
# Modules over a dg algebra form a stably symmetric monoidal ∞-category

The modules over a semifree commutative dg algebra over a field of characteristic zero form a
presentably symmetric monoidal and stable ∞-category, so a stably symmetric monoidal one.

## Main results

* `Supplements.StablyMonoidal.isStablySymmetricMonoidal_modules`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat DerivedGeometry

noncomputable section

namespace Supplements.StablyMonoidal

variable {k : Type u} [Field k] [CharZero k]

/-- **The modules over a semifree commutative dg algebra are stably symmetric monoidal**, with the
derived tensor product. -/
theorem isStablySymmetricMonoidal_modules (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsStablySymmetricMonoidal (modProj (algebraVertex R) ≫ nfinIso.hom) := by
  have e : (modProj (algebraVertex R) ≫ nfinIso.hom) ≫ nfinIso.inv = modProj (algebraVertex R) := by
    simp
  have hp : IsSymmetricMonoidalInfinityCategory (modProj (algebraVertex R) ≫ nfinIso.hom) :=
    Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff.1 (isSymmetricMonoidal_modProj R)
  have hs : IsStableCategory (underlyingCategory (modProj (algebraVertex R) ≫ nfinIso.hom)) := by
    refine isStableCategory_of_iso (underlyingIso _).symm ?_
    rw [e]
    exact isStableCategory_moduleCategory R
  have key : ∀ (q) (_ : q = modProj (algebraVertex R)) (h : IsSymmetricMonoidal q),
      SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u} ⟨_, q, h⟩ := by
    rintro _ rfl _
    exact LanglandsSpectral.isPresentablySymmetricMonoidal_modProj R
  exact isStablySymmetricMonoidal_of_presentable.{u} hp hs (key _ e _)

end Supplements.StablyMonoidal
