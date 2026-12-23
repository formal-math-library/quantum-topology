import Canon.AlgebraicGeometry.Adic.ProEtale.LisseSheaf
import Canon.AlgebraicGeometry.Adic.ProEtale.LisseSheaf.Sanity
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Adic.ProEtale.LisseSheaf

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The constant lisse `ℤ_2`-sheaf on `ℝ`: the inverse system of constant sheaves `ℤ/2^n` on the
site of open subsets of the real line, with the reductions `ℤ/2^{n+1} → ℤ/2^n` as transition maps
(the constant inverse system `L_n = ℤ/p^n` at `p = 2`, `X = ℝ`).
See more: scholze-padic-hodge-rigid, Definition 8.1, first paragraph.
Catalogue: nt-def-lisse-z-p-sheaf. -/
theorem isLisseZpSheaf_const_real :
    Sheaf.IsLisseZpSheaf (Opens.grothendieckTopology ℝ) 2
      (LisseSheafSanity.zmodPowAb 2 ⋙
        constantSheaf (Opens.grothendieckTopology ℝ) AddCommGrpCat.{0}) :=
  LisseSheafSanity.isLisseZpSheaf_zmodPow 2 _ isTerminalTop

end NT.Witnesses.AlgebraicGeometry.Adic.ProEtale.LisseSheaf
