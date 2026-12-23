import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StalkGerms
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Maps to stalks

A map from a module of finite presentation to a stalk of a sheaf comes from a map to the sections on
an étale neighbourhood.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- A module of finite presentation is a finitely presentable object. -/
theorem isFinitelyPresentable_of_finitePresentation {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    [Module.FinitePresentation R M] : IsFinitelyPresentable.{0} M := by
  have : (forget (ModuleCat.{0} R)).IsFinitelyAccessible :=
    Functor.isFinitelyAccessible_iff_preservesFilteredColimits.2 inferInstance
  have h₀ (n : ℕ) : IsFinitelyPresentable.{0} (ModuleCat.of R (Fin n → R)) := by
    have : IsCardinalPresentable (Fin n) Cardinal.aleph0.{0} :=
      HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 inferInstance)
    have := (ModuleCat.adj R).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{0} (Fin n)
    exact @isCardinalPresentable_of_iso _ _ _ _
      (Finsupp.linearEquivFunOnFinite R R (Fin n)).toModuleIso Cardinal.aleph0.{0} _ this
  obtain ⟨n, m, f, g, hf, hg⟩ := Module.FinitePresentation.exists_fin' R M
  have w : ModuleCat.ofHom g ≫ ModuleCat.ofHom f = 0 :=
    ModuleCat.hom_ext (LinearMap.ext hg.apply_apply_eq_zero)
  have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).2 hf
  have h : (ShortComplex.mk _ _ w).Exact :=
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ (hg x).1 hx
  have h₁ (k : WalkingParallelPair) : IsCardinalPresentable
      ((parallelPair (ShortComplex.mk _ _ w).f 0).obj k) Cardinal.aleph0.{0} := by
    obtain _ | _ := k
    exacts [h₀ _, h₀ _]
  exact isCardinalPresentable_of_isColimit _ h.gIsCokernel Cardinal.aleph0.{0}
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

open QuotientStack GrothendieckTopology.Point

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {P Q : GeometricPoint S F}
  {M : ModuleCat.{0} R} [Module.FinitePresentation R M]

instance [IsAlgClosed F] : PreservesColimitsOfShape (Over P)ᵒᵖ (coyoneda.obj (op M)) :=
  have := isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.{0}.1
    (isFinitelyPresentable_of_finitePresentation M)
  Functor.Final.preservesColimitsOfShape_of_final (FinallySmall.fromFilteredFinalModel.{0} _) _

/-- A map from a module of finite presentation to a stalk comes from a map to the sections on an
étale neighbourhood. -/
theorem exists_comp_germ_eq (u : M ⟶ P.toPoint.sheafFiber.obj K) :
    ∃ (Q : GeometricPoint S F) (a : Q ⟶ P) (σ : M ⟶ K.obj.obj (op Q.scheme)), σ ≫ germ K a = u := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨W, σ, h⟩ := exists_hom_of_preservesColimit_coyoneda
    (isColimitPresheafFiberOfIsCofilteredCocone (Over.forget P ⋙ GeometricPoint.forget)
      P.exists_mem_sieve K.obj) u
  exact ⟨W.unop.left, W.unop.hom, σ, h⟩

/-- Two maps to the sections on an étale neighbourhood are equal on all smaller neighbourhoods, if
the maps to the stalk are equal. -/
theorem exists_comp_map_eq (a : Q ⟶ P) {σ σ' : M ⟶ K.obj.obj (op Q.scheme)}
    (h : σ ≫ germ K a = σ' ≫ germ K a) : ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ Q),
      ∀ {q : LisseEtale S F} (c : q ⟶ Q'.scheme),
        σ ≫ K.obj.map (c ≫ b.1).op = σ' ≫ K.obj.map (c ≫ b.1).op := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨W, b, h⟩ := exists_eq_of_preservesColimit_coyoneda_self
    (isColimitPresheafFiberOfIsCofilteredCocone (Over.forget P ⋙ GeometricPoint.forget)
      P.exists_mem_sieve K.obj) (i := op (Over.mk a)) σ σ' h
  refine ⟨W.unop.left, b.unop.left, fun c ↦ ?_⟩
  have h' : σ ≫ K.obj.map b.unop.left.1.op = σ' ≫ K.obj.map b.unop.left.1.op := h
  rw [op_comp, Functor.map_comp, reassoc_of% h']

end WebsterWilliamson
