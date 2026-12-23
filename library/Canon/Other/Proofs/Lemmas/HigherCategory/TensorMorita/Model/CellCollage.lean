import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleCode
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeRegular
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageMorita

/-!
# The collages of finite tensor categories and of their bimodule categories

A finite tensor category gives the collage of its code on `[0]`, a finite bimodule category that of
its code on `[1]` with these at its ends, and bimodule functors and transformations morphisms and
icons of collages that are trivial at the ends.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace Canon

universe w v u

variable {k : Type w} [Field k]

/-- The collage on `[0]` of a finite tensor category. -/
def FiniteTensorCat.collage (S : FiniteTensorCat.{w, v, u} k) : CollageData k ⦋0⦌ :=
  Collage.point S.code

/-- The collage of a finite tensor category is a diagram of the Morita 3-category. -/
theorem FiniteTensorCat.isMoritaDiagram_collage (S : FiniteTensorCat.{w, v, u} k) :
    S.collage.IsMoritaDiagram :=
  Collage.isMoritaDiagram_point S.code

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{w, v, u} k} (M : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)

/-- The collage on `[1]` of a finite bimodule category. -/
def collage : CollageData k ⦋1⦌ :=
  Collage.edge S.code T.code M.code

/-- The collage of a finite bimodule category is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_collage : M.collage.IsMoritaDiagram :=
  Collage.isMoritaDiagram_edge S.code T.code M.code

/-- The collage of a bimodule category begins at that of its source. -/
theorem collage_source : M.collage.pullback (SimplexCategory.δ 1) = S.collage := by
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The collage of a bimodule category ends at that of its target. -/
theorem collage_target : M.collage.pullback (SimplexCategory.δ 0) = T.collage := by
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- Bimodule functors and transformations as morphisms and icons of collages. -/
def collageMap (N : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier) :
    BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier ⥤
      CollageHom M.collage N.collage :=
  M.codeMap N ⋙ Collage.edgeFunctor S.code T.code M.code N.code

/-- The morphism of a bimodule functor is the identity at the source. -/
theorem collageMap_source (N : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    HEq (((M.collageMap N).obj F).pullback (SimplexCategory.δ 1)) (CollageHom.id S.collage) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact heq_of_eq (Collage.edgeMap_pullback_source ((M.codeMap N).obj F))

/-- The morphism of a bimodule functor is the identity at the target. -/
theorem collageMap_target (N : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    HEq (((M.collageMap N).obj F).pullback (SimplexCategory.δ 0)) (CollageHom.id T.collage) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact heq_of_eq (Collage.edgeMap_pullback_target ((M.codeMap N).obj F))

end FiniteBimoduleCat

end Canon

end
