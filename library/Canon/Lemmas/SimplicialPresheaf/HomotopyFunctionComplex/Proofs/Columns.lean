import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Left
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Proofs.Diagonal
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Spaces

/-!
# Rows and columns of the simplicial spaces of maps

The simplicial space of the mapping spaces `Map(Xⁿ, Yₙ)` has weakly equivalent columns if `X` is
Reedy cofibrant and `Y` constant at a fibrant diagram, and if `X` is constant and `Y` Reedy fibrant.
It has weakly equivalent rows if `X` and `Y` are homotopically constant.  The maps from `X` to `Y`,
which are its first column, can then be replaced by its first row, the mapping space in degree `0`.

## Main results

* `isWeakEquivalence_column_of_cofibrant`, `isWeakEquivalence_column_of_fibrant`: the columns.
* `isWeakEquivalence_row`: the rows.
* `isWeakEquivalence_mapsPrecomp_iff`, `isWeakEquivalence_mapsPostcomp`: maps between the simplicial
  sets of maps.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial HigherCat SimplicialPresheaf
open ComparisonTheorems.LocalObject
open SSet.MappingSpace

noncomputable section

universe u

namespace FurtherNotions.HomotopyFunctionComplex

variable {J : Type u} [SmallCategory J] {A B Z Z' : J ⥤ SSet.{u}} {K L : SSet.{u}}

/-! ### Columns -/

/-- The first vertex of a simplex is a weak equivalence. -/
theorem isWeakEquivalence_vertex (q : SimplexCategory) :
    IsWeakEquivalence (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ q 0)) := by
  obtain ⟨n⟩ := q
  have h : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    ext m x
    rfl
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.stdSimplex.isTerminalObj₀.from _)
    (congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) ?_
  exact HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (SSet.simplexContraction n)
      (SSet.ι₀_simplexContraction.trans (SSet.comp_const _ _).symm) SSet.ι₁_simplexContraction)

/-- The first vertex of a simplex is a monomorphism. -/
theorem mono_vertex (q : SimplexCategory) :
    Mono (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ q 0)) :=
  have : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ q 0) ≫
      SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 (SSet.stdSimplex.obj ⦋0⦌) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  mono_of_mono_fac this

/-- A map of cotensors lifts against a map of diagrams if restriction along the latter lifts against
the map of simplicial sets. -/
theorem hasLiftingProperty_cotensorMap (i : A ⟶ B) (k : K ⟶ L)
    [HasLiftingProperty k (mappingSpacePrecomp i Z)] : HasLiftingProperty i (cotensorMap k Z) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq ((curryEquiv K B Z).symm g) k (mappingSpacePrecomp i Z)
      ((curryEquiv L A Z).symm f) := ⟨(curryEquiv K A Z).injective (by
    rw [curryEquiv_precomp, curryEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, sq.w])⟩
  exact CommSq.HasLift.mk' ⟨curryEquiv L B Z sq'.lift,
    by rw [← curryEquiv_precomp, sq'.fac_right, Equiv.apply_symm_apply],
    by rw [← curryEquiv_comp, sq'.fac_left, Equiv.apply_symm_apply]⟩

/-- Restriction of a cotensor of an injectively fibrant diagram along an acyclic monomorphism is a
trivial fibration. -/
theorem rlp_cotensorMap (hZ : injectiveFibrations J (terminal.from Z)) (k : K ⟶ L) [Mono k]
    (hk : IsWeakEquivalence k) : (injectiveCofibrations J).rlp (cotensorMap k Z) := by
  intro A B i hi
  have : ∀ j, Mono (i.app j) := hi
  have : Mono i := NatTrans.mono_of_mono_app _
  have := mono_box i k
  have := hasLiftingProperty_of_box i k fun u ↦ exists_extension hZ _
    (isWeakEquivalence_box_app_right i hk) u
  exact hasLiftingProperty_cotensorMap i k

/-- The columns of the simplicial space of maps from a Reedy cofibrant cosimplicial diagram to an
injectively fibrant diagram are weakly equivalent. -/
theorem isWeakEquivalence_column_of_cofibrant {X : SimplexCategory ⥤ J ⥤ SSet.{u}}
    (hX : ∀ n : ℕ, injectiveCofibrations J (SimplicialObject.matchingMap n X.op).unop)
    (hZ : injectiveFibrations J (terminal.from Z)) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((fromZero (spaces X ((Functor.const _).obj Z)).flip).app n) := by
  refine isWeakEquivalence_fromZero (fun q ↦ ?_) n
  let v := SimplexCategory.const ⦋0⦌ q 0
  have := mono_vertex.{u} q
  have h := isWeakEquivalence_of_rlp_monomorphisms (rlp_mapsPostcomp hX _
    (rlp_cotensorMap hZ (SSet.stdSimplex.map v) (isWeakEquivalence_vertex q)))
  have e : (columnIsoConst X Z (op q)).inv ≫ (spaces X ((Functor.const _).obj Z)).flip.map v.op =
      mapsPostcomp X ((Functor.const SimplexCategoryᵒᵖ).map ((simplexPowers Z).map v.op)) ≫
        (columnIsoConst X Z (op ⦋0⦌)).inv :=
    NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      (simplexPowersEquiv_map Z v.op φ).symm)
  exact (isWeakEquivalence_of_isIso (columnIsoConst X Z (op q)).inv).of_comp_left
    (by rw [e]; exact h.comp (isWeakEquivalence_of_isIso (columnIsoConst X Z (op ⦋0⦌)).inv))

/-- The columns of the simplicial space of maps from a diagram to a Reedy fibrant simplicial diagram
are weakly equivalent. -/
theorem isWeakEquivalence_column_of_fibrant {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    (hY : ∀ n : ℕ, injectiveFibrations J (SimplicialObject.matchingMap n Y)) (A : J ⥤ SSet.{u})
    (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((fromZero (spaces ((Functor.const _).obj A) Y).flip).app n) := by
  refine isWeakEquivalence_fromZero (fun q ↦ ?_) n
  let v := SimplexCategory.const ⦋0⦌ q 0
  have := mono_vertex.{u} q
  let i := Functor.whiskerLeft A ((tensoringRight SSet.{u}).map (SSet.stdSimplex.map v))
  have h := isWeakEquivalence_of_rlp_monomorphisms (rlp_mapsPrecomp hY i
    (fun j ↦ ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa [i] using w =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono (SSet.stdSimplex.map v)).1
        (by simpa [i] using w =≫ CartesianMonoidalCategory.snd _ _))⟩)
    fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).2
      ((isWeakEquivalence_vertex q).tensor_left (A.obj j)))
  have e : (spaces ((Functor.const _).obj A) Y).flip.map v.op ≫ (constColumnIso A Y ⦋0⦌).hom =
      (constColumnIso A Y q).hom ≫ mapsPrecomp ((Functor.const SimplexCategory).map i) Y := by
    exact NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _
      fun (x : (mappingSpace A (Y.obj m)).obj (op q)) ↦
        show simplexEquiv ⦋0⦌ A (Y.obj m) ((mappingSpace A (Y.obj m)).map v.op x) =
          i ≫ simplexEquiv q A (Y.obj m) x from simplexEquiv_map v x)
  exact (isWeakEquivalence_of_isIso (constColumnIso A Y ⦋0⦌).hom).of_comp_right
    (e ▸ (isWeakEquivalence_of_isIso _).comp h)

/-! ### Rows -/

/-- The rows of the simplicial space of maps between homotopically constant diagrams are weakly
equivalent. -/
theorem isWeakEquivalence_row {X : SimplexCategory ⥤ J ⥤ SSet.{u}}
    {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    (hX : ∀ ⦃m n : SimplexCategory⦄ (f : m ⟶ n), injectiveWeakEquivalences J (X.map f))
    (hY : ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f : m ⟶ n), injectiveWeakEquivalences J (Y.map f))
    (hY' : ∀ n, injectiveFibrations J (terminal.from (Y.obj n))) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((fromZero (spaces X Y)).app n) :=
  (isWeakEquivalence_mappingSpacePrecomp_of_app
    (fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hX _ j)) (hY' _)).comp
    ((weakEquivalences_iff_isWeakEquivalence _).1
      (weakEquivalences_postcomp _ (hY _) (hY' _) (hY' _)))

/-- A cosimplicial resolution is homotopically constant. -/
theorem IsCosimplicialResolution.injectiveWeakEquivalences_map {X : SimplexCategory ⥤ J ⥤ SSet.{u}}
    {π : X ⟶ (Functor.const _).obj A} (hπ : IsCosimplicialResolution π) ⦃m n : SimplexCategory⦄
    (f : m ⟶ n) : injectiveWeakEquivalences J (X.map f) := fun j ↦ by
  have h := fun n ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hπ.weakEquivalence n j)
  refine (weakEquivalences_iff_isWeakEquivalence _).2 ((h n).of_comp_right ?_)
  rw [← NatTrans.comp_app, π.naturality]
  exact h m

/-- A simplicial resolution is homotopically constant. -/
theorem IsSimplicialResolution.injectiveWeakEquivalences_map
    {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}} {ι : (Functor.const _).obj Z ⟶ Y}
    (hι : IsSimplicialResolution ι) ⦃m n : SimplexCategoryᵒᵖ⦄
    (f : m ⟶ n) : injectiveWeakEquivalences J (Y.map f) := fun j ↦ by
  have h := fun n ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hι.weakEquivalence n j)
  refine (weakEquivalences_iff_isWeakEquivalence _).2 ((h m).of_comp_left ?_)
  rw [← NatTrans.comp_app, ← ι.naturality]
  exact h n

/-! ### Maps between simplicial sets of maps -/

/-- When rows and columns are weakly equivalent, a map of cosimplicial diagrams induces a weak
equivalence of simplicial sets of maps exactly if it does so on the mapping spaces in degree `0`. -/
theorem isWeakEquivalence_mapsPrecomp_iff {X X' : SimplexCategory ⥤ J ⥤ SSet.{u}}
    {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    (hr : ∀ n, IsWeakEquivalence ((fromZero (spaces X Y)).app n))
    (hr' : ∀ n, IsWeakEquivalence ((fromZero (spaces X' Y)).app n))
    (hc : ∀ n, IsWeakEquivalence ((fromZero (spaces X Y).flip).app n))
    (hc' : ∀ n, IsWeakEquivalence ((fromZero (spaces X' Y).flip).app n)) (σ : X ⟶ X') :
    IsWeakEquivalence (mapsPrecomp σ Y) ↔
      IsWeakEquivalence (mappingSpacePrecomp (σ.app ⦋0⦌) (Y.obj (op ⦋0⦌))) := by
  have e : mapsPrecomp σ Y ≫ (mapsIso X Y).hom = (mapsIso X' Y).hom ≫
      ((flipFunctor _ _ _).map (spacesPrecomp σ Y)).app (op ⦋0⦌) :=
    NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun (φ : X'.obj n.unop ⟶ Y.obj n) ↦
      show vertex (σ.app n.unop ≫ φ) =
        (mappingSpacePrecomp (σ.app n.unop) (Y.obj n)).app _ (vertex φ) from
      (precomp_vertex (σ.app n.unop) φ).symm)
  refine Iff.trans ?_ (isWeakEquivalence_zero_iff_flip hr' hr hc' hc (spacesPrecomp σ Y)).symm
  exact ⟨fun h ↦ (isWeakEquivalence_of_isIso (mapsIso X' Y).hom).of_comp_left
      (e ▸ h.comp (isWeakEquivalence_of_isIso _)),
    fun h ↦ (isWeakEquivalence_of_isIso (mapsIso X Y).hom).of_comp_right
      (e ▸ (isWeakEquivalence_of_isIso _).comp h)⟩

/-- When rows and columns are weakly equivalent, a map of simplicial diagrams induces a weak
equivalence of simplicial sets of maps if it does so on the mapping spaces in degree `0`. -/
theorem isWeakEquivalence_mapsPostcomp {X : SimplexCategory ⥤ J ⥤ SSet.{u}}
    {Y Y' : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    (hr : ∀ n, IsWeakEquivalence ((fromZero (spaces X Y)).app n))
    (hr' : ∀ n, IsWeakEquivalence ((fromZero (spaces X Y')).app n))
    (hc : ∀ n, IsWeakEquivalence ((fromZero (spaces X Y).flip).app n))
    (hc' : ∀ n, IsWeakEquivalence ((fromZero (spaces X Y').flip).app n)) (τ : Y ⟶ Y')
    (hτ : IsWeakEquivalence (Export.mappingSpacePostcomp (X.obj ⦋0⦌) (τ.app (op ⦋0⦌)))) :
    IsWeakEquivalence (mapsPostcomp X τ) := by
  have e : mapsPostcomp X τ ≫ (mapsIso X Y').hom = (mapsIso X Y).hom ≫
      ((flipFunctor _ _ _).map (spacesPostcomp X τ)).app (op ⦋0⦌) :=
    NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun (φ : X.obj n.unop ⟶ Y.obj n) ↦
      show vertex (φ ≫ τ.app n) =
        (Export.mappingSpacePostcomp (X.obj n.unop) (τ.app n)).app _ (vertex φ) from
      (postcomp_vertex φ (τ.app n)).symm)
  exact (isWeakEquivalence_of_isIso (mapsIso X Y').hom).of_comp_right
    (e ▸ (isWeakEquivalence_of_isIso _).comp
      ((isWeakEquivalence_zero_iff_flip hr hr' hc hc' (spacesPostcomp X τ)).1 hτ))

end FurtherNotions.HomotopyFunctionComplex
