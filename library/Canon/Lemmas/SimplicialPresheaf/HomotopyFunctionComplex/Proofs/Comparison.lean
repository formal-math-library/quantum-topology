import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Proofs.Columns

/-!
# Local diagrams by homotopy function complexes

A homotopy function complex `map(A, Z)` of diagrams of simplicial sets is formed with a cosimplicial
resolution of `A`, a simplicial resolution of `Z`, or both.  For each of these choices, a map
`s : A ⟶ B` induces a weak equivalence `map(B, Z) ⟶ map(A, Z)` exactly if restriction along `s` is a
weak equivalence of the mapping spaces into a fibrant replacement of `Z`.

## Main results

* `IsHomotopyFunctionMap.weakEquivalences_iff`: this comparison.
* `isLocal_iff_isHomotopyFunctionMap`: the local fibrant diagrams, in terms of homotopy function
  complexes.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial HigherCat SimplicialPresheaf
open ComparisonTheorems.LocalObject

noncomputable section

universe u

namespace FurtherNotions.HomotopyFunctionComplex

variable {J : Type u} [SmallCategory J] {A B Z Z' : J ⥤ SSet.{u}}

/-! ### The two-sided case -/

/-- The bisimplicial set of maps between a cosimplicial and a simplicial diagram. -/
def bimaps (X : SimplexCategory ⥤ J ⥤ SSet.{u}) (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q := maps X ((Functor.const _).obj (Y.obj q))
  map f := mapsPostcomp X ((Functor.const _).map (Y.map f))
  map_id q := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
    fun (φ : X.obj n.unop ⟶ Y.obj q) ↦ show φ ≫ Y.map (𝟙 q) = φ by
      rw [Y.map_id, Category.comp_id])
  map_comp {p q r} f g := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
    fun (φ : X.obj n.unop ⟶ Y.obj p) ↦ show φ ≫ Y.map (f ≫ g) = (φ ≫ Y.map f) ≫ Y.map g by
      rw [Y.map_comp, Category.assoc])

/-- Its diagonal is the simplicial set of maps. -/
def diagonalBimapsIso (X : SimplexCategory ⥤ J ⥤ SSet.{u})
    (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}) :
    BisSet.diagonal.obj (Functor.uncurry.obj (bimaps X Y)) ≅ maps X Y :=
  NatIso.ofComponents (fun n ↦ Iso.refl _) fun {m n} f ↦
    ConcreteCategory.hom_ext _ _ fun (φ : X.obj m.unop ⟶ Y.obj m) ↦
      show X.map f.unop ≫ (φ ≫ Y.map f) ≫ 𝟙 _ = X.map f.unop ≫ φ ≫ Y.map f by
        rw [Category.comp_id]

/-- Composition with a map of cosimplicial diagrams. -/
def bimapsPrecomp {X X' : SimplexCategory ⥤ J ⥤ SSet.{u}} (σ : X ⟶ X')
    (Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}) : bimaps X' Y ⟶ bimaps X Y where
  app q := mapsPrecomp σ ((Functor.const _).obj (Y.obj q))
  naturality p q f := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
    fun (φ : X'.obj n.unop ⟶ Y.obj p) ↦
      show σ.app n.unop ≫ φ ≫ Y.map f = (σ.app n.unop ≫ φ) ≫ Y.map f by rw [Category.assoc])

/-- Maps from a homotopically constant Reedy cofibrant cosimplicial diagram preserve weak
equivalences between injectively fibrant diagrams. -/
theorem isWeakEquivalence_mapsPostcomp_const {X : SimplexCategory ⥤ J ⥤ SSet.{u}}
    (hX : ∀ n : ℕ, injectiveCofibrations J (SimplicialObject.matchingMap n X.op).unop)
    (hr : ∀ ⦃m n : SimplexCategory⦄ (f : m ⟶ n), injectiveWeakEquivalences J (X.map f))
    {g : Z ⟶ Z'} (hg : injectiveWeakEquivalences J g)
    (hZ : injectiveFibrations J (terminal.from Z))
    (hZ' : injectiveFibrations J (terminal.from Z')) :
    IsWeakEquivalence (mapsPostcomp X ((Functor.const SimplexCategoryᵒᵖ).map g)) := by
  have hid : ∀ (Z : J ⥤ SSet.{u}) ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n),
      injectiveWeakEquivalences J (((Functor.const SimplexCategoryᵒᵖ).obj Z).map f) :=
    fun Z _ _ _ _ ↦ SSet.KanHomotopy.weakEquivalences_isIso (𝟙 _)
  have h := (weakEquivalences_iff_isWeakEquivalence _).1
    (weakEquivalences_postcomp (X.obj ⦋0⦌) hg hZ hZ')
  exact isWeakEquivalence_mapsPostcomp (isWeakEquivalence_row hr (hid Z) fun _ ↦ hZ)
    (isWeakEquivalence_row hr (hid Z') fun _ ↦ hZ')
    (isWeakEquivalence_column_of_cofibrant hX hZ) (isWeakEquivalence_column_of_cofibrant hX hZ')
    ((Functor.const SimplexCategoryᵒᵖ).map g) h

/-- A map of cosimplicial diagrams induces a weak equivalence of simplicial sets of maps to a
homotopically constant simplicial diagram exactly if it does so on the maps to its first term. -/
theorem isWeakEquivalence_mapsPrecomp_iff_zero {X X' : SimplexCategory ⥤ J ⥤ SSet.{u}}
    {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    (hX : ∀ n : ℕ, injectiveCofibrations J (SimplicialObject.matchingMap n X.op).unop)
    (hX' : ∀ n : ℕ, injectiveCofibrations J (SimplicialObject.matchingMap n X'.op).unop)
    (hr : ∀ ⦃m n : SimplexCategory⦄ (f : m ⟶ n), injectiveWeakEquivalences J (X.map f))
    (hr' : ∀ ⦃m n : SimplexCategory⦄ (f : m ⟶ n), injectiveWeakEquivalences J (X'.map f))
    (hY : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n), injectiveWeakEquivalences J (Y.map f))
    (hY' : ∀ n, injectiveFibrations J (terminal.from (Y.obj n))) (σ : X ⟶ X') :
    IsWeakEquivalence (mapsPrecomp σ Y) ↔
      IsWeakEquivalence (mapsPrecomp σ ((Functor.const _).obj (Y.obj (op ⦋0⦌)))) := by
  have h₀ := isWeakEquivalence_zero_iff_diagonal (V := bimaps X' Y) (W := bimaps X Y)
    (fun n ↦ isWeakEquivalence_mapsPostcomp_const hX' hr' (hY _) (hY' _) (hY' n))
    (fun n ↦ isWeakEquivalence_mapsPostcomp_const hX hr (hY _) (hY' _) (hY' n)) (bimapsPrecomp σ Y)
  refine Iff.trans ?_ h₀.symm
  have e : BisSet.diagonal.map (Functor.uncurry.map (bimapsPrecomp σ Y)) ≫
      (diagonalBimapsIso X Y).hom = (diagonalBimapsIso X' Y).hom ≫ mapsPrecomp σ Y := by
    ext n φ
    rfl
  refine ⟨fun h ↦ (isWeakEquivalence_of_isIso (diagonalBimapsIso X Y).hom).of_comp_right ?_,
    fun h ↦ (isWeakEquivalence_of_isIso (diagonalBimapsIso X' Y).hom).of_comp_left ?_⟩
  · rw [e]
    exact (isWeakEquivalence_of_isIso _).comp h
  · rw [← e]
    exact h.comp (isWeakEquivalence_of_isIso _)

/-! ### Homotopy function complexes -/

/-- Restriction along a map and along a map that resolves it are weak equivalences together. -/
theorem isWeakEquivalence_precomp_iff {X X' : J ⥤ SSet.{u}} {p : X ⟶ A} {p' : X' ⟶ B} {σ : X ⟶ X'}
    {s : A ⟶ B} (hp : injectiveWeakEquivalences J p) (hp' : injectiveWeakEquivalences J p')
    (hσ : σ ≫ p' = p ≫ s) (hZ : injectiveFibrations J (terminal.from Z)) :
    IsWeakEquivalence (mappingSpacePrecomp σ Z) ↔ IsWeakEquivalence (mappingSpacePrecomp s Z) := by
  have h := isWeakEquivalence_mappingSpacePrecomp_of_app
    (fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hp j)) hZ
  have h' := isWeakEquivalence_mappingSpacePrecomp_of_app
    (fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hp' j)) hZ
  have e : mappingSpacePrecomp p' Z ≫ mappingSpacePrecomp σ Z =
      mappingSpacePrecomp s Z ≫ mappingSpacePrecomp p Z := by
    rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, hσ, SSet.KanHomotopy.mappingSpacePrecomp_comp]
  exact ⟨fun k ↦ h.of_comp_right (e ▸ h'.comp k), fun k ↦ h'.of_comp_left (e ▸ k.comp h)⟩

/-- The constant diagram at an object is homotopically constant. -/
theorem injectiveWeakEquivalences_const_map {D : Type*} [Category* D] (Z : J ⥤ SSet.{u}) ⦃m n : D⦄
    (f : m ⟶ n) : injectiveWeakEquivalences J (((Functor.const D).obj Z).map f) := fun _ ↦
  SSet.KanHomotopy.weakEquivalences_isIso (𝟙 _)

/-- Maps from cosimplicial resolutions to a fibrant diagram: the case of the left homotopy function
complexes. -/
theorem isWeakEquivalence_mapsPrecomp_const_iff {s : A ⟶ B} {X X' : SimplexCategory ⥤ J ⥤ SSet.{u}}
    {π : X ⟶ (Functor.const _).obj A} (hπ : IsCosimplicialResolution π)
    {π' : X' ⟶ (Functor.const _).obj B} (hπ' : IsCosimplicialResolution π') (σ : X ⟶ X')
    (hσ : σ ≫ π' = π ≫ (Functor.const _).map s) (hZ : injectiveFibrations J (terminal.from Z)) :
    IsWeakEquivalence (mapsPrecomp σ ((Functor.const _).obj Z)) ↔
      IsWeakEquivalence (mappingSpacePrecomp s Z) :=
  (isWeakEquivalence_mapsPrecomp_iff
    (isWeakEquivalence_row hπ.injectiveWeakEquivalences_map
      (injectiveWeakEquivalences_const_map Z) fun _ ↦ hZ)
    (isWeakEquivalence_row hπ'.injectiveWeakEquivalences_map
      (injectiveWeakEquivalences_const_map Z) fun _ ↦ hZ)
    (isWeakEquivalence_column_of_cofibrant hπ.cofibration hZ)
    (isWeakEquivalence_column_of_cofibrant hπ'.cofibration hZ) σ).trans
    (isWeakEquivalence_precomp_iff (hπ.weakEquivalence ⦋0⦌) (hπ'.weakEquivalence ⦋0⦌)
      (NatTrans.congr_app hσ ⦋0⦌) hZ)

/-- A simplicial resolution is fibrant in every degree. -/
theorem IsSimplicialResolution.fibrant {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    {ι : (Functor.const _).obj Z ⟶ Y} (hι : IsSimplicialResolution ι) (n : SimplexCategoryᵒᵖ) :
    injectiveFibrations J (terminal.from (Y.obj n)) := by
  obtain ⟨⟨n⟩⟩ := n
  exact injectiveFibrations_obj hι.fibration n

/-- **The maps of homotopy function complexes** that `s : A ⟶ B` induces are weak equivalences
exactly if restriction along `s` is one of mapping spaces into a fibrant replacement. -/
theorem IsHomotopyFunctionMap.weakEquivalences_iff {s : A ⟶ B} {M N : SSet.{u}} {h : M ⟶ N}
    (hh : IsHomotopyFunctionMap s Z h) (R : FibrantReplacement Z) :
    SSet.weakEquivalences h ↔ SSet.weakEquivalences (mappingSpacePrecomp s R.obj) := by
  have hR : ∀ R' : FibrantReplacement Z, IsWeakEquivalence (mappingSpacePrecomp s R'.obj) ↔
      SSet.weakEquivalences (mappingSpacePrecomp s R.obj) := fun R' ↦ by
    obtain ⟨g, -, hg⟩ := exists_comparison R'.weakEquivalence R.weakEquivalence R'.fibrant R.fibrant
    exact (weakEquivalences_iff_isWeakEquivalence _).symm.trans (weakEquivalences_precomp_iff hg s)
  refine (weakEquivalences_iff_isWeakEquivalence h).trans ?_
  cases hh with
  | left hπ hπ' σ hσ R' =>
    exact (isWeakEquivalence_mapsPrecomp_const_iff hπ hπ' σ hσ R'.fibrant).trans (hR R')
  | @right X X' p hp p' hp' σ hσ Y ι hι =>
    refine Iff.trans ?_ (hR ⟨Y.obj (op ⦋0⦌), ι.app _, hι.weakEquivalence _, hι.fibrant _⟩)
    exact (isWeakEquivalence_mapsPrecomp_iff
      (isWeakEquivalence_row (injectiveWeakEquivalences_const_map X)
        hι.injectiveWeakEquivalences_map hι.fibrant)
      (isWeakEquivalence_row (injectiveWeakEquivalences_const_map X')
        hι.injectiveWeakEquivalences_map hι.fibrant)
      (isWeakEquivalence_column_of_fibrant hι.fibration X)
      (isWeakEquivalence_column_of_fibrant hι.fibration X') ((Functor.const _).map σ)).trans
      (isWeakEquivalence_precomp_iff hp hp' hσ (hι.fibrant _))
  | @twoSided X X' π hπ π' hπ' σ hσ Y ι hι =>
    refine Iff.trans ?_ (hR ⟨Y.obj (op ⦋0⦌), ι.app _, hι.weakEquivalence _, hι.fibrant _⟩)
    exact (isWeakEquivalence_mapsPrecomp_iff_zero hπ.cofibration hπ'.cofibration
      hπ.injectiveWeakEquivalences_map hπ'.injectiveWeakEquivalences_map
      hι.injectiveWeakEquivalences_map hι.fibrant σ).trans
      (isWeakEquivalence_mapsPrecomp_const_iff hπ hπ' σ hσ (hι.fibrant _))

/-- Every map induces maps of homotopy function complexes. -/
theorem exists_isHomotopyFunctionMap (s : A ⟶ B) (R : FibrantReplacement Z) :
    ∃ (M N : SSet.{u}) (h : M ⟶ N), IsHomotopyFunctionMap s Z h :=
  ⟨_, _, _, .left (isCosimplicialResolution_simplexResolutionπ A)
    (isCosimplicialResolution_simplexResolutionπ B) ((simplexResolution J).map s)
    ((simplexResolutionπ J).naturality s) R⟩

/-- **Local fibrant diagrams by homotopy function complexes**: `IsLocal S Z` says that `Z` is
injectively fibrant and that every `s : A ⟶ B` in `S` induces weak equivalences
`map(B, Z) ⟶ map(A, Z)` of homotopy function complexes, for all choices of these. -/
theorem isLocal_iff_isHomotopyFunctionMap (S : MorphismProperty (J ⥤ SSet.{u}))
    (Z : J ⥤ SSet.{u}) : IsLocal S Z ↔ injectiveFibrations J (terminal.from Z) ∧
      ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s → ∀ ⦃M N : SSet.{u}⦄ (h : M ⟶ N),
        IsHomotopyFunctionMap s Z h → SSet.weakEquivalences h := by
  refine and_congr_right fun hZ ↦ forall₄_congr fun A B s _ ↦ ?_
  let R : FibrantReplacement Z :=
    ⟨Z, 𝟙 Z, fun _ ↦ SSet.KanHomotopy.weakEquivalences_isIso _, hZ⟩
  refine ⟨fun k M N h hh ↦ (hh.weakEquivalences_iff R).2 k, fun k ↦ ?_⟩
  obtain ⟨M, N, h, hh⟩ := exists_isHomotopyFunctionMap s R
  exact (hh.weakEquivalences_iff R).1 (k h hh)

end FurtherNotions.HomotopyFunctionComplex
