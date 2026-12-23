import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraAdjunction

/-!
# Universal arrows of algebras and of their underlying objects

Let `f` be a symmetric monoidal functor.  An arrow `A ⟶ f B` of commutative algebras has an
underlying arrow.  If one universal arrow of algebras out of `A` has a universal underlying arrow,
then an arrow of algebras out of `A` is universal exactly when its underlying arrow is.

## Main results

* `MainEquivalence.forgetEdge`: the underlying arrow.
* `MainEquivalence.isUniversalArrow_of_forgetEdge`, `MainEquivalence.isUniversalArrowTo_forgetEdge`.
-/

universe u

open CategoryTheory Simplicial SSet Opposite InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

/-- The underlying objects of the image of a simplex of algebras. -/
theorem algebrasMap_forget_app_op {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) {n : SimplexCategoryᵒᵖ}
    (x : (commutativeAlgebras C.proj : SSet.{u}).obj n) :
    (commutativeAlgebraForget D.proj).app _ ((algebrasMap hf).app _ x) =
      (underlyingMap f hf.1).app _ ((commutativeAlgebraForget C.proj).app _ x) := by
  have h := algebrasMap_comp_forget hf
  generalize commutativeAlgebraForget D.proj = pD, commutativeAlgebraForget C.proj = pC,
    algebrasMap hf = Φ, underlyingMap f hf.1 = g at h x ⊢
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) x

section

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {A : (commutativeAlgebras D.proj : SSet.{u}) _⦋0⦌}
  {B B' : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌} {e : Edge A ((algebrasMap hf).app _ B)}
  {g : Edge B B'} {e' : Edge A ((algebrasMap hf).app _ B')}

/-- The underlying arrow of an arrow to the image of an algebra. -/
def forgetEdge (e : Edge A ((algebrasMap hf).app _ B)) :
    Edge ((commutativeAlgebraForget D.proj).app _ A) ((underlyingMap f hf.1).app _
      ((commutativeAlgebraForget C.proj).app _ B)) :=
  Edge.mk (e.map (commutativeAlgebraForget D.proj)).edge
    (e.map (commutativeAlgebraForget D.proj)).src_eq
    ((e.map (commutativeAlgebraForget D.proj)).tgt_eq.trans (algebrasMap_forget_app_op hf B))

/-- The underlying composite of a factorisation of maps of algebras. -/
theorem homMk_forgetEdge [Quasicategory (commutativeAlgebras D.proj : SSet.{u})]
    (h : HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (g.map (algebrasMap hf)).toTruncated =
        HomotopyCategory.homMk e'.toTruncated) :
    HomotopyCategory.homMk (forgetEdge hf e).toTruncated ≫
      (mapHomotopyCategory ((truncation 2).map (underlyingMap f hf.1))).map
        (HomotopyCategory.homMk (g.map (commutativeAlgebraForget C.proj)).toTruncated) =
      HomotopyCategory.homMk (forgetEdge hf e').toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  have : Quasicategory (underlying D.proj : SSet.{u}) := (underlyingQCat D).property
  refine Eq.trans (congrArg (HomotopyCategory.homMk (forgetEdge hf e).toTruncated ≫ ·)
    (Truncated.mapHomotopyCategory_homMk _ _)) ((TwoCells.nonempty_compStruct_iff (forgetEdge hf e)
      ((g.map (commutativeAlgebraForget C.proj)).map (underlyingMap f hf.1))
        (forgetEdge hf e')).1 ⟨?_⟩)
  let t := s.map (commutativeAlgebraForget D.proj)
  exact Edge.CompStruct.mk t.simplex t.d₂ (t.d₀.trans (algebrasMap_forget_app_op hf g.edge)) t.d₁

/-- If one universal arrow of algebras has a universal underlying arrow, so have the others. -/
theorem isUniversalArrowTo_forgetEdge [Quasicategory (commutativeAlgebras C.proj : SSet.{u})]
    [Quasicategory (commutativeAlgebras D.proj : SSet.{u})]
    (he : InfinityCat.IsUniversalArrow (algebrasMap hf) e)
    (he' : InfinityCat.IsUniversalArrow (algebrasMap hf) e')
    (ha : (mapHomotopyCategory ((truncation 2).map (underlyingMap f hf.1))).IsUniversalArrowTo
      (N := HomotopyCategory.mk ((commutativeAlgebraForget C.proj).app _ B))
      (HomotopyCategory.homMk (forgetEdge hf e).toTruncated)) :
    (mapHomotopyCategory ((truncation 2).map (underlyingMap f hf.1))).IsUniversalArrowTo
      (N := HomotopyCategory.mk ((commutativeAlgebraForget C.proj).app _ B'))
      (HomotopyCategory.homMk (forgetEdge hf e').toTruncated) := by
  obtain ⟨g, _, h⟩ := he.exists_iso he'
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  have := isIso_homMk_map (commutativeAlgebraForget C.proj) g
  exact (congrArg _ (homMk_forgetEdge hf h)).mp
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 ha)

/-- An arrow of algebras is universal when its underlying arrow is, if there is one with this
property. -/
theorem isUniversalArrow_of_forgetEdge [Quasicategory (commutativeAlgebras C.proj : SSet.{u})]
    [Quasicategory (commutativeAlgebras D.proj : SSet.{u})]
    (he : InfinityCat.IsUniversalArrow (algebrasMap hf) e)
    (ha : (mapHomotopyCategory ((truncation 2).map (underlyingMap f hf.1))).IsUniversalArrowTo
      (N := HomotopyCategory.mk ((commutativeAlgebraForget C.proj).app _ B))
      (HomotopyCategory.homMk (forgetEdge hf e).toTruncated))
    (ha' : (mapHomotopyCategory ((truncation 2).map (underlyingMap f hf.1))).IsUniversalArrowTo
      (N := HomotopyCategory.mk ((commutativeAlgebraForget C.proj).app _ B'))
      (HomotopyCategory.homMk (forgetEdge hf e').toTruncated)) :
    InfinityCat.IsUniversalArrow (algebrasMap hf) e' := by
  obtain ⟨g, hg⟩ := he.exists_compStruct e'
  have h := (TwoCells.nonempty_compStruct_iff _ _ _).1 hg
  have : IsIso (HomotopyCategory.homMk g.toTruncated) := isIso_of_isIso_forget C g
    (Functor.IsUniversalArrowTo.isIso_of_comp ha
      ((congrArg _ (homMk_forgetEdge hf h)).mpr ha'))
  exact he.of_homMk_eq g h

end

/-- Universality to a functor depends on the simplex of an edge alone. -/
theorem isUniversalArrowTo_of_edge_eq {C D : SSet.{u}} {G : D ⟶ C} {M M' : C _⦋0⦌}
    {N N' : D _⦋0⦌} (hM : M = M') (hN : N = N') {a : Edge M (G.app _ N)}
    {a' : Edge M' (G.app _ N')} (h : a.edge = a'.edge)
    (ha : (mapHomotopyCategory ((truncation 2).map G)).IsUniversalArrowTo
      (M := HomotopyCategory.mk M) (N := HomotopyCategory.mk N)
      (HomotopyCategory.homMk a.toTruncated)) :
    (mapHomotopyCategory ((truncation 2).map G)).IsUniversalArrowTo
      (M := HomotopyCategory.mk M') (N := HomotopyCategory.mk N')
      (HomotopyCategory.homMk a'.toTruncated) := by
  subst hM hN
  rwa [← Edge.ext h]

end MainEquivalence

end
