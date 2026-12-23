import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dimension of rational singular cohomology

Over the field `ℚ` the functor `Hom(-, ℚ)` is exact, so the cohomology of the complex of rational
singular cochains of a space is the dual of its rational singular homology, and the two have the
same dimension.

* `ChainComplex.finrank_homology_linearYoneda`: for a complex `K` of rational vector spaces, the
  cohomology of `Hom(K, ℚ)` has the `finrank` of the homology of `K` in each degree.
* `TopCat.finrank_homology_singularCochainComplex`: `H^r(T; ℚ)` has the `finrank` of `H_r(T; ℚ)`.
* `TopCat.finrank_homology_zero_singularCochainComplex_of_totallyDisconnected`: for a totally
  disconnected space `X`, the `finrank` of `H^0(X; ℚ)` is the number of points of `X`.
-/

open CategoryTheory Limits Opposite AlgebraicTopology

/-- For a complex `K` of rational vector spaces, the cohomology of the dual complex
`Hom(K, ℚ)` has the dimension of the homology of `K` in each degree (both are `0` when the
dimension is infinite): the functor `Hom(-, ℚ)` is exact, because a linear form on a subspace
extends to the whole space, and a space and its dual have the same `finrank`. -/
theorem ChainComplex.finrank_homology_linearYoneda (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (r : ℕ) :
    Module.finrank ℚ (((((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).mapHomologicalComplex _).obj K.op).homology r) =
      Module.finrank ℚ (K.homology r) := by
  have h₁ : PreservesLimits ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)) :=
    have : PreservesLimits ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ) ⋙
        forget _) := (inferInstance : PreservesLimits (yoneda.obj (ModuleCat.of ℚ ℚ)))
    preservesLimits_of_reflects_of_preserves _ (forget _)
  have h₂ : ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).PreservesEpimorphisms := by
    refine ⟨fun {X Y} f hf => ?_⟩
    have hmono : Mono f.unop := inferInstance
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f.unop.hom
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 hmono))
    refine (ModuleCat.epi_iff_surjective _).2 fun φ => ?_
    let φ' : unop Y ⟶ ModuleCat.of ℚ ℚ := φ
    have key : f.unop ≫ ModuleCat.ofHom g = 𝟙 _ := by
      ext x
      exact LinearMap.congr_fun hg x
    refine ⟨(ModuleCat.ofHom g ≫ φ' : unop X ⟶ ModuleCat.of ℚ ℚ), ?_⟩
    change f.unop ≫ ModuleCat.ofHom g ≫ φ' = φ'
    rw [← Category.assoc, key, Category.id_comp]
  have h₃ : ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  let e₁ : ((((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).mapHomologicalComplex _).obj K.op).homology r ≅
      ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (K.op.homology r) :=
    (K.op.sc r).mapHomologyIso ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ))
  let e : ((((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).mapHomologicalComplex _).obj K.op).homology r ≅
      ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (op (K.homology r)) :=
    e₁ ≪≫ ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).mapIso (K.homologyOp r)
  rw [e.toLinearEquiv.finrank_eq]
  change Module.finrank ℚ (K.homology r ⟶ ModuleCat.of ℚ ℚ) = _
  rw [(ModuleCat.homLinearEquiv (S := ℚ)).finrank_eq]
  exact Subspace.dual_finrank_eq

/-- Universal coefficients over `ℚ`: the cohomology `H^r(T; ℚ)` of the complex of rational
singular cochains of a space `T` has the dimension of the rational singular homology
`H_r(T; ℚ)`. -/
theorem TopCat.finrank_homology_singularCochainComplex (T : TopCat.{0}) (r : ℕ) :
    Module.finrank ℚ ((TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ) T).homology r) =
      Module.finrank ℚ
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj (ModuleCat.of ℚ ℚ)).obj T) :=
  ChainComplex.finrank_homology_linearYoneda _ r

/-- For a totally disconnected space `X`, the dimension of `H^0(X; ℚ)` is the number of points
of `X` (`0` when there are infinitely many). -/
theorem TopCat.finrank_homology_zero_singularCochainComplex_of_totallyDisconnected (X : Type)
    [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    Module.finrank ℚ
      ((TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ) (TopCat.of X)).homology 0) =
      Nat.card X := by
  rw [TopCat.finrank_homology_singularCochainComplex,
    (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℚ ℚ) X).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℚ))
