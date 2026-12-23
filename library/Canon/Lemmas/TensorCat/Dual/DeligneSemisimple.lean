/-
Over a perfect field, a Deligne tensor product of finite semisimple linear categories is
semisimple.
-/
import Canon.Lemmas.Algebra.SemisimpleTensorPerfect
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple

/-!
# The Deligne tensor product of finite semisimple categories over a perfect field

Let `M` and `N` be finite linear abelian categories over a perfect field `k` and let
`T : M × N → P` exhibit `P` as their Deligne tensor product. If `M` and `N` are semisimple,
then so is `P`. Indeed `M`, `N` and `P` are the categories of finitely generated modules over
finite-dimensional algebras `A`, `B` and `A ⊗[k] B`; the algebras `A` and `B` are semisimple,
hence separable, because `k` is perfect, and the tensor product of two separable algebras is
separable, hence semisimple.

* `TensorCat.IsDeligneTensorProduct.isSemisimple`: the statement.

Over a field that is not perfect the statement fails: for a finite purely inseparable extension
`K` of `k` the category of modules over `K ⊗[k] K` is not semisimple.
-/

open CategoryTheory TensorProduct

universe w v

namespace TensorCat

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Over a perfect field, a Deligne tensor product of two finite semisimple linear categories
is semisimple. -/
theorem IsDeligneTensorProduct.isSemisimple [PerfectField k] {T : M ⥤ N ⥤ P}
    (h : IsDeligneTensorProduct k T) [IsSemisimple M] [IsSemisimple N] : IsSemisimple P := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, -, -⟩ := h.exists_equivalence_fgModuleCat
  have hNA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hNB : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hA : IsSemisimpleRing A :=
    FiniteModules.isSemisimple_iff_isSemisimpleRing.1 (IsSemisimple.of_isEquivalence e₁.functor)
  have hB : IsSemisimpleRing B :=
    FiniteModules.isSemisimple_iff_isSemisimpleRing.1 (IsSemisimple.of_isEquivalence e₂.functor)
  have hfin : Module.Finite k (A ⊗[k] B) := Module.Finite.tensorProduct k A B
  have hNAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  have hAB : IsSemisimpleRing (A ⊗[k] B) :=
    IsSemisimpleRing.tensorProduct_of_perfectField k A B
  have hss : IsSemisimple (FGModuleCat.{v} (A ⊗[k] B)) :=
    FiniteModules.isSemisimple_iff_isSemisimpleRing.2 hAB
  exact IsSemisimple.of_isEquivalence e.functor

end TensorCat
