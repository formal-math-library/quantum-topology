/-
Reedy cofibrant cosimplicial diagrams and the standard cosimplicial resolution.
-/
import Canon.Lemmas.ComplementaryLemmas.EilenbergZilber.Contraction
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Matching
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance
import Canon.Lemmas.TangleGeneral.Fibration.Cofree
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Maps from a Reedy cofibrant cosimplicial diagram

For a cosimplicial diagram `X` whose latching maps are monomorphisms, the simplicial set of maps
from `X` takes trivial fibrations to trivial fibrations. The diagrams `A ⊗ Δⁿ` are a cosimplicial
resolution of `A`, and the maps from it to `Z` are the mapping space from `A` to `Z`.

## Main definitions

* `simplexResolution`: the diagrams `A ⊗ Δⁿ`, functorial in `A`.
* `mapsSimplexResolutionIso`: the maps from them to `Z` are the
  mapping space from `A` to `Z`.

## Main results

* `hasLiftingProperty_unop_matchingMap_iff`: lifts against the latching maps.
* `rlp_mapsPostcomp`: the maps to a trivial fibration.
* `isCosimplicialResolution_simplexResolutionπ`: the diagrams
  `A ⊗ Δⁿ` are a cosimplicial resolution of `A`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherCat SimplicialPresheaf TangleGeneral

noncomputable section

universe v u

namespace FurtherNotions.HomotopyFunctionComplex

variable {C : Type u} [Category.{v} C]

/-- The maps from a cosimplicial object to a constant one, read in the opposite category. -/
def mapsOpIso (X : SimplexCategory ⥤ C) (E : C) :
    maps ((Functor.const _).obj (op E)) X.op ≅ maps X ((Functor.const _).obj E) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso (opEquiv (op E) (op (X.obj n.unop)))) fun {m n} f ↦
    ConcreteCategory.hom_ext _ _ fun (φ : op E ⟶ op (X.obj m.unop)) ↦
      show (𝟙 _ ≫ φ ≫ (X.map f.unop).op).unop = X.map f.unop ≫ φ.unop ≫ 𝟙 E by simp

/-- **Lifts of the latching map** `L_n X ⟶ Xⁿ` of a cosimplicial object `X` are lifts of the
boundary of the `n`-simplex against the map of simplicial sets of maps from `X`. -/
theorem hasLiftingProperty_unop_matchingMap_iff (X : SimplexCategory ⥤ C) (n : ℕ)
    [HasWeightedLimit (∂Δ[n] : SSet.{0}) X.op] {E F : C} (g : E ⟶ F) :
    HasLiftingProperty (SimplicialObject.matchingMap n X.op).unop g ↔
      HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι
        (mapsPostcomp X ((Functor.const _).map g)) := by
  rw [HasLiftingProperty.iff_op]
  refine (hasLiftingProperty_matchingMap_iff g.op).trans
    (HasLiftingProperty.iff_of_arrow_iso_right _ (Arrow.isoMk (mapsOpIso X E) (mapsOpIso X F) ?_))
  ext m φ
  rfl

end FurtherNotions.HomotopyFunctionComplex

namespace FurtherNotions.HomotopyFunctionComplex

variable {J : Type u} [SmallCategory J]

/-- For a cosimplicial diagram `X` whose latching maps are monomorphisms, the simplicial set of
maps from `X` takes trivial fibrations to trivial fibrations. -/
theorem rlp_mapsPostcomp {X : SimplexCategory ⥤ J ⥤ SSet.{u}}
    (hX : ∀ n : ℕ, injectiveCofibrations J (SimplicialObject.matchingMap n X.op).unop)
    {E F : J ⥤ SSet.{u}} (g : E ⟶ F) (hg : (injectiveCofibrations J).rlp g) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (mapsPostcomp X ((Functor.const SimplexCategoryᵒᵖ).map g)) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (hasLiftingProperty_unop_matchingMap_iff _ n g).1 (hg _ (hX n))

/-- A map of diagrams of simplicial sets is a monomorphism if the maps from its source to the
diagrams that receive extensions along monomorphisms extend along it. -/
theorem injectiveCofibrations_of_extension {P Q : J ⥤ SSet.{u}} (f : P ⟶ Q)
    (h : ∀ E : J ⥤ SSet.{u}, (injectiveCofibrations J).rlp (terminal.from E) →
      ∀ a : P ⟶ E, ∃ b : Q ⟶ E, f ≫ b = a) : injectiveCofibrations J f := by
  intro j
  have hT := rlp_monomorphisms_from_cofree (κ := ULift.{u} Prop)
  let adj := evaluationAdjunctionLeft SSet.{u} j
  have hE : (injectiveCofibrations J).rlp (terminal.from
      ((evaluationRightAdjoint SSet.{u} j).obj (cofree (ULift.{u} Prop)))) := fun A B i hi ↦
    ⟨fun {c _} _ ↦ by
      have := hT (i.app j) (hi j)
      have sq : CommSq ((adj.homEquiv _ _).symm c) (i.app j) (terminal.from _)
        (terminal.from _) := ⟨terminal.hom_ext _ _⟩
      exact CommSq.HasLift.mk' ⟨adj.homEquiv _ _ sq.lift,
        (adj.homEquiv_naturality_left i sq.lift).symm.trans
          ((adj.homEquiv _ _).symm_apply_eq.1 sq.fac_left.symm).symm, terminal.hom_ext _ _⟩⟩
  have key (a : P.obj j ⟶ cofree (ULift.{u} Prop)) : ∃ b, f.app j ≫ b = a := by
    obtain ⟨b, hb⟩ := h _ hE (adj.homEquiv _ _ a)
    refine ⟨(adj.homEquiv _ _).symm b, (adj.homEquiv _ _).injective ?_⟩
    rw [← hb]
    exact (adj.homEquiv_naturality_left f _).trans (by rw [Equiv.apply_symm_apply])
  have (m : SimplexCategoryᵒᵖ) : Mono ((f.app j).app m) := (mono_iff_injective _).2 fun x y hxy ↦ by
    let c : ∀ m' : SimplexCategory, (P.obj j).obj (op m') → ULift.{u} Prop := fun m' z ↦
      ⟨(⟨m', z⟩ : Σ m' : SimplexCategory, (P.obj j).obj (op m')) = ⟨m.unop, x⟩⟩
    obtain ⟨b, hb⟩ := key (cofreeLift c)
    have hc : c m.unop x = c m.unop y := by
      rw [← cofreeLift_app_id c, ← cofreeLift_app_id c, ← hb]
      exact congrArg (fun z ↦ b.app m z m.unop (𝟙 _)) hxy
    exact (eq_of_heq (Sigma.mk.inj ((congrArg ULift.down hc).mp rfl)).2).symm
  exact NatTrans.mono_of_mono_app _

/-- The **standard cosimplicial resolution** of a diagram `A` of simplicial sets: the diagrams
`A ⊗ Δⁿ`. It is functorial in `A`. -/
def simplexResolution (J : Type u) [SmallCategory J] :
    (J ⥤ SSet.{u}) ⥤ SimplexCategory ⥤ J ⥤ SSet.{u} :=
  Functor.whiskeringLeft J SSet.{u} SSet.{u} ⋙
    (Functor.whiskeringLeft SimplexCategory _ _).obj (SSet.stdSimplex ⋙ tensoringRight SSet.{u})

/-- The projection of the standard cosimplicial resolution. -/
def simplexResolutionπ (J : Type u) [SmallCategory J] :
    simplexResolution J ⟶ Functor.const SimplexCategory where
  app A := { app := fun n ↦ { app := fun j ↦ fst _ _ } }

/-- The maps from the standard cosimplicial resolution of `A` to `Z` are the mapping space from `A`
to `Z`. -/
def mapsSimplexResolutionIso (A Z : J ⥤ SSet.{u}) :
    maps ((simplexResolution J).obj A) ((Functor.const _).obj Z) ≅ mappingSpace A Z :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    ((homEquiv (K := SSet.stdSimplex.obj n.unop)).symm.trans SSet.yonedaEquiv)) fun {m n} f ↦ by
      refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
      obtain ⟨g, rfl⟩ := (homEquiv (X := A) (Y := Z) (K := SSet.stdSimplex.obj m.unop)).surjective φ
      change SSet.yonedaEquiv (homEquiv.symm (Functor.whiskerLeft A ((tensoringRight SSet.{u}).map
        (SSet.stdSimplex.map f.unop)) ≫ homEquiv g ≫ 𝟙 Z)) =
        (mappingSpace A Z).map f (SSet.yonedaEquiv (homEquiv.symm (homEquiv g)))
      rw [Category.comp_id, ← homEquiv_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (uliftYonedaEquiv_naturality g f).symm

/-- The comparison is natural in `A`. -/
theorem mapsPrecomp_simplexResolution {A B : J ⥤ SSet.{u}} (s : A ⟶ B) (Z : J ⥤ SSet.{u}) :
    mapsPrecomp ((simplexResolution J).map s) ((Functor.const _).obj Z) ≫
        (mapsSimplexResolutionIso A Z).hom =
      (mapsSimplexResolutionIso B Z).hom ≫ mappingSpacePrecomp s Z := by
  ext n φ
  obtain ⟨g, rfl⟩ := (homEquiv (X := B) (Y := Z) (K := SSet.stdSimplex.obj n.unop)).surjective φ
  change SSet.yonedaEquiv (homEquiv.symm (Functor.whiskerRight s (tensorRight _) ≫ homEquiv g)) =
    (mappingSpacePrecomp s Z).app n (SSet.yonedaEquiv (homEquiv.symm (homEquiv g)))
  rw [← homEquiv_precomp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The projection away from a simplex is a weak equivalence. -/
theorem isWeakEquivalence_fst_stdSimplex (K : SSet.{u}) (n : ℕ) :
    IsWeakEquivalence (fst K Δ[n]) := by
  rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
  refine (IsWeakEquivalence.tensor_left K ?_).comp (isWeakEquivalence_of_isIso _)
  exact isWeakEquivalence_of_homotopyInverse _ (SSet.const (SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)))
    (HomotopyClass.mk_eq_of_homotopy (ComplementaryLemmas.EilenbergZilber.simplexContraction n))
    (congrArg HomotopyClass.mk (toUnit_unique _ _))

/-- The diagrams `A ⊗ Δⁿ` are a cosimplicial resolution of `A`. -/
theorem isCosimplicialResolution_simplexResolutionπ (A : J ⥤ SSet.{u}) :
    IsCosimplicialResolution ((simplexResolutionπ J).app A) where
  weakEquivalence n j := (weakEquivalences_iff_isWeakEquivalence _).2
    (isWeakEquivalence_fst_stdSimplex (A.obj j) n.len)
  cofibration n := injectiveCofibrations_of_extension _ fun E hE a ↦ by
    have : HasLiftingProperty (SimplicialObject.matchingMap n ((simplexResolution J).obj A).op).unop
        (terminal.from E) := by
      refine (hasLiftingProperty_unop_matchingMap_iff _ n _).2 ⟨fun {a b} _ ↦ ?_⟩
      let i := Functor.whiskerLeft A
        ((tensoringRight SSet.{u}).map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
      have hi : injectiveCofibrations J i := fun j ↦ ⟨fun g h w ↦
        CartesianMonoidalCategory.hom_ext _ _
          (by simpa [i] using w =≫ fst _ _)
          ((cancel_mono (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι).1
            (by simpa [i] using w =≫ snd _ _))⟩
      have := hE i hi
      have sq : CommSq (homEquiv (a ≫ (mapsSimplexResolutionIso A E).hom)) i (terminal.from E)
        (terminal.from _) := ⟨terminal.hom_ext _ _⟩
      refine CommSq.HasLift.mk' ⟨homEquiv.symm sq.lift ≫ (mapsSimplexResolutionIso A E).inv, ?_, ?_⟩
      · rw [← Category.assoc, Iso.comp_inv_eq]
        apply homEquiv.injective
        rw [homEquiv_comp, Equiv.apply_symm_apply]
        exact sq.fac_left
      · ext m x
        exact terminal.hom_ext _ _
    have sq : CommSq a (SimplicialObject.matchingMap n ((simplexResolution J).obj A).op).unop
      (terminal.from E) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩

end FurtherNotions.HomotopyFunctionComplex
