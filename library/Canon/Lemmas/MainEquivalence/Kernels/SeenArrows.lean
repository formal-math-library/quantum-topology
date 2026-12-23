import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.HandleCalculus.Dichromatic.ImageSliding
import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants
import Canon.Lemmas.MainEquivalence.Slice.HomologicalFunctors
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Arrows seen along a functor

Let `H : D ⥤ D'` be a functor and `θ : X' ⟶ H X` an arrow.  The arrows from `X` to `N` are seen
along `θ` if they are the same as the arrows from `X'` to `H N`.  For the values of a natural map
between exact functors this can be checked at compact generators, after universal arrows, and after
removing a factor with a dual.

See more: Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
representability*.

## Main results

* `SatakeTheory.MainEquivalence.bijective_comp_map_of_compact`: compact generators.
* `SatakeTheory.MainEquivalence.bijective_comp_map_of_universal`: universal arrows.
* `SatakeTheory.MainEquivalence.bijective_whiskerRight_comp_map`: factors with a dual.
-/

noncomputable section

universe w v

open CategoryTheory Limits MonoidalCategory Pretriangulated Opposite
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open Functor.LaxMonoidal (μ)

namespace SatakeTheory.MainEquivalence

section Generators

variable {C D D' : Type*} [Category* C] [Category.{v} D] [Category.{v} D'] {G : C ⥤ D}
  {G' : C ⥤ D'} {H : D ⥤ D'} (τ : G' ⟶ G ⋙ H) {N : D}

theorem map_comp_app_comp_map {A B : C} (f : A ⟶ B) (φ : G.obj B ⟶ N) :
    G'.map f ≫ τ.app B ≫ H.map φ = τ.app A ≫ H.map (G.map f ≫ φ) := by
  rw [τ.naturality_assoc, Functor.comp_map, H.map_comp]

/-- Arrows from a sum are seen along a natural map if those from its members are. -/
theorem bijective_comp_map_of_isColimit {J : Type*} [PreservesColimitsOfShape (Discrete J) G]
    [PreservesColimitsOfShape (Discrete J) G'] {K : Discrete J ⥤ C} {c : Cocone K}
    (hc : IsColimit c)
    (h : ∀ j, Function.Bijective fun φ : G.obj (K.obj j) ⟶ N => τ.app _ ≫ H.map φ) :
    Function.Bijective fun φ : G.obj c.pt ⟶ N => τ.app c.pt ≫ H.map φ := by
  have hn (j) := map_comp_app_comp_map τ (c.ι.app j) (N := N)
  refine ⟨fun φ ψ e => (isColimitOfPreserves G hc).hom_ext fun j => (h j).1 ?_, fun k => ?_⟩
  · exact (hn j φ).symm.trans ((congrArg (G'.map (c.ι.app j) ≫ ·) e).trans (hn j ψ))
  · choose f hf using fun j => (h j).2 (G'.map (c.ι.app j) ≫ k)
    exact ⟨(isColimitOfPreserves G hc).desc ⟨N, Discrete.natTrans f⟩,
      (isColimitOfPreserves G' hc).hom_ext fun j => (hn j _).trans ((congrArg (τ.app _ ≫ H.map ·)
        ((isColimitOfPreserves G hc).fac _ j)).trans (hf j))⟩

variable [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- Arrows to an object form a homological functor to the opposite of abelian groups. -/
theorem isHomological_rightOp_yoneda (N : D) :
    (preadditiveYoneda.obj N).rightOp.IsHomological where
  map_zero _ _ := by simp
  exact T hT := (preadditiveYoneda_map_distinguished T hT N).op

variable [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [CategoryTheory.IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C]
  [Preadditive D'] [HasShift D' ℤ] [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D'] [G.CommShift ℤ] [G.IsTriangulated] [G'.CommShift ℤ] [G'.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G'] [H.Additive]

/-- **Compact generators**: if the arrows to `N` from the values at compact generators are seen
along a natural map, so are the arrows from all values. -/
theorem bijective_comp_map_of_compact {ι : Type w} (S : ι → C)
    (hc : ∀ i, factorsFiniteSums.{w} C (S i))
    (hdet : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hS : ∀ (i : ι) (n : ℤ), Function.Bijective
      fun φ : G.obj ((S i)⟦n⟧) ⟶ N => τ.app _ ≫ H.map φ) (A : C) :
    Function.Bijective fun φ : G.obj A ⟶ N => τ.app A ≫ H.map φ := by
  have := isHomological_rightOp_yoneda N
  have := isHomological_rightOp_yoneda (H.obj N)
  let α : G' ⋙ (preadditiveYoneda.obj (H.obj N)).rightOp ⟶ G ⋙ (preadditiveYoneda.obj N).rightOp :=
    { app A := (AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun φ : G.obj A ⟶ N => τ.app A ≫ H.map φ)
        fun φ ψ => by rw [H.map_add, Preadditive.comp_add])).op
      naturality _ _ f := Quiver.Hom.unop_inj (AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun φ => map_comp_app_comp_map τ f φ)) }
  have hα (A) : IsIso (α.app A) ↔
      Function.Bijective fun φ : G.obj A ⟶ N => τ.app A ≫ H.map φ := by
    rw [← isIso_unop_iff, ConcreteCategory.isIso_iff_bijective]
    exact Iff.rfl
  have (J : Type w) : α.shiftInvertible.IsClosedUnderColimitsOfShape (Discrete J) :=
    ⟨fun X ⟨p⟩ n => (hα _).2 (bijective_comp_map_of_isColimit τ
      (isColimitOfPreserves (shiftFunctor C n) p.isColimit) fun j =>
        (hα _).1 (p.prop_diag_obj j n))⟩
  have h := CompactLocalizing.prop_of_compact_generators α.shiftInvertible S
    (fun i n => CompactLocalizing.finitelySupported_of_factorsFiniteSums
      (ObjectProperty.le_shift _ n _ (hc i))) (fun i n => (hα _).2 (hS i n)) hdet A 0
  exact (hα A).1 ((NatTrans.isIso_app_iff_of_iso α ((shiftFunctorZero C ℤ).app A)).1 h)

end Generators

section Squares

variable {B B' D D' : Type*} [Category* B] [Category* B'] [Category* D] [Category* D'] {H : D ⥤ D'}
  {K : D ⥤ B} {K' : D' ⥤ B'} {J : B ⥤ B'} {I : D ⥤ B'}

/-- **Universal arrows**: whether arrows are seen along an arrow can be checked after them. -/
theorem bijective_comp_map_of_universal (h₁ : H ⋙ K' = I) (h₂ : K ⋙ J = I) {X N : D} {X' : D'}
    {θ : X' ⟶ H.obj X} {M : B} {M' : B'} {u : M ⟶ K.obj X} {u' : M' ⟶ K'.obj X'}
    (hu : K.IsUniversalArrowTo u) (hu' : K'.IsUniversalArrowTo u') {θ' : M' ⟶ J.obj M}
    (h : u' ≫ restrictArrow K' h₁ θ = θ' ≫ restrictArrow J h₂ u)
    (hθ : Function.Bijective fun φ : M ⟶ K.obj N => θ' ≫ J.map φ) :
    Function.Bijective fun φ : X ⟶ N => θ ≫ H.map φ := by
  refine (Function.Bijective.of_comp_iff' (hu' _) _).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((eqToIso (Functor.congr_obj (h₂.trans h₁.symm) N)).homToEquiv.bijective.comp (hθ.comp (hu N)))
  have e : θ' ≫ restrictArrow J h₂ (u ≫ K.map φ) = u' ≫ restrictArrow K' h₁ (θ ≫ H.map φ) := by
    rw [restrictArrow_comp, restrictArrow_comp, reassoc_of% h]
  subst h₁
  simpa [restrictArrow] using e

variable {A A' : Type*} [Category* A] [Category* A'] {F : A ⥤ A'} {P : A ⥤ D} {P' : A' ⥤ D'}
  {Q : A ⥤ B} {Q' : A' ⥤ B'}

/-- Restrictions of an arrow along two squares, one on the other. -/
theorem eqToHom_comp_restrictArrow_squareArrow (h₁ : H ⋙ K' = I) (h₂ : K ⋙ J = I)
    (hP : F ⋙ P' = P ⋙ H) (hQ : P ⋙ K = Q) (hQ' : P' ⋙ K' = Q') (hF : F ⋙ Q' = Q ⋙ J) {E : A'}
    {y : A} (w : E ⟶ F.obj y) : eqToHom (Functor.congr_obj hQ' E).symm ≫ restrictArrow K' h₁
      (squareArrow hP w) = squareArrow hF w ≫ restrictArrow J h₂
        (eqToHom (Functor.congr_obj hQ y).symm) := by
  subst hQ hQ' h₁
  simp [restrictArrow, squareArrow, eqToHom_map]

end Squares

variable {D D' : Type*} [Category* D] [MonoidalCategory D] [Category* D'] [MonoidalCategory D']
  (H : D ⥤ D') [H.Monoidal]

/-- **Factors with a dual**: arrows from a product with an object with a dual are seen along an
arrow if those from the other factor are. -/
theorem bijective_whiskerRight_comp_map {X M : D} {X' : D'} (s : X' ⟶ H.obj X) (V V' : D)
    [ExactPairing V V'] (h : Function.Bijective fun ψ : X ⟶ M ⊗ V' => s ≫ H.map ψ) :
    Function.Bijective fun φ : X ⊗ V ⟶ M => (s ▷ H.obj V ≫ μ H X V) ≫ H.map φ := by
  let _ := Functor.Monoidal.mapExactPairing H V V'
  refine (Function.Bijective.of_comp_iff _ (tensorRightHomEquiv X V V' M).symm.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun ψ => ?_)).mp
    (((Functor.Monoidal.μIso H M V').symm.homToEquiv.trans
      (tensorRightHomEquiv X' (H.obj V) (H.obj V') (H.obj M)).symm).bijective.comp h)
  exact (congrArg _ (Category.assoc _ _ _)).trans ((tensorRightHomEquiv_symm_naturality s _).trans
    ((congrArg (s ▷ H.obj V ≫ ·) (HandleCalculus.tensorRightHomEquiv_symm_map H ψ)).trans
      (Category.assoc _ _ _).symm))

end SatakeTheory.MainEquivalence

end
