import Canon.NumberTheory.ArithmeticDuality.PerfectUnipotent
import Mathlib.CategoryTheory.Sites.Equivalence

universe u

open CategoryTheory

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.PerfectUnipotent

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

/-- Reduction: a small model of the perfect site `(Spec k)_pf` gives sheafification of abelian
sheaves on it, the first instance binder of `BreenSerreDual`. -/
theorem hasSheafify_perfectSite_of_essentiallySmall
    [EssentiallySmall.{u} (AlgebraicGeometry.PerfectSite p k)] :
    HasSheafify (AlgebraicGeometry.PerfectSite.topology p k) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

end NT.Witnesses.NumberTheory.ArithmeticDuality.PerfectUnipotent
