import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.Lemmas.HigherCat.BarGammaInvertible
import Canon.Lemmas.HigherCat.BarHom
import Canon.Lemmas.HigherCat.DeloopGammaHoCat
import Canon.Lemmas.HigherFusion.GappedBoundary.BarTopCells
import Canon.Lemmas.HigherFusion.GappedBoundary.IdentityTensorFamily
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar.Cell

/-!
# Weights of the top cells of the bar construction

The n-fold bar construction of a commutative monoid `M` has one object and one cell in each
dimension below `n`; its n-morphisms are the elements of `M`, and their monoidal product is the sum.
This file compares its spaces of (n-1)-morphisms with the nerve of `M`. A map from a symmetric
monoidal Segal space to that nerve gives every arrow a weight in `M`, and the weights of the arrows
of a family of monoidal products add up.

## Main definitions and results

* `PrTensor.BarLabels.toNerveThree`, `toNerveFour`: the 2-morphisms of the threefold and the
  3-morphisms of the fourfold bar construction map to the nerve of the monoid.
* `PrTensor.BarLabels.weight_add_eq`: the weights of a family of monoidal products add up.
* `PrTensor.BarLabels.isSymmetricTensorFamily_idHom`: identity arrows are products of themselves.
* `PrTensor.BarLabels.exists_cell_three`, `exists_cellWeight_three_eq`, `exists_cell_four`,
  `exists_cellWeight_four_eq`: every element of the monoid is the weight of a top cell.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

noncomputable section

namespace PrTensor.BarLabels

variable (M : Type) [AddCommMonoid M] {n : ℕ}

/-- The labels of a grid with one step in the first direction, as labels of the grid of the other
directions. -/
def tail (K : Fin n → SimplexCategory) :
    boxSubmonoid M ((consFunctor n).obj (⦋1⦌, K)) →+ boxSubmonoid M K where
  toFun f := ⟨fun p q => f.1 (GridVertex.cons K 0 p) (GridVertex.cons K 1 q), f.2.tail K⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (n) in
/-- The arrows of the (n+1)-fold bar construction are the objects of the n-fold one. -/
def arrows : (barGamma (n + 1)).obj (AddCommMonCat.of M) ⋙ arrowsFunctor n ⟶
    (barGamma n).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K => discrete.map (↾fun c (β : Fin m) => tail M K.unop (c β))
      naturality := fun _ _ θ => discrete_hom_ext fun c => funext fun β => Subtype.ext <|
        funext fun p => funext fun q =>
          congrArg₂ (show boxSubmonoid M _ from c β).1 (GridVertex.map_cons θ.unop 0 p)
            (GridVertex.map_cons θ.unop 1 q) }
  naturality _ _ f := NatTrans.ext <| funext fun K => discrete_hom_ext fun c =>
    gammaPush_map (tail M K.unop) f.hom.toFun c

variable {M}

/-- The vertex of a grid with one direction. -/
abbrev at' {K : Fin 1 → SimplexCategory} (i : Fin ((K 0).len + 1)) : GridVertex K :=
  Fin.cases i fun j => j.elim0

/-- A labelling of a line of cells by tuples, as a string of composable tuples. -/
def chain {m : ℕ} {K : Fin 1 → SimplexCategory} (c : Fin m → boxSubmonoid M K) :
    ComposableArrows (SingleObj (Multiplicative (Fin m → M))) (K 0).len where
  obj _ := SingleObj.star _
  map {i j} _ := Multiplicative.ofAdd fun β => (c β).1 (at' i) (at' j)
  map_id i := congrArg Multiplicative.ofAdd (funext fun β => (c β).2.1 _ _ ⟨0, le_rfl⟩)
  map_comp {i j l} f g := by
    refine congrArg Multiplicative.ofAdd (funext fun β => ?_)
    have h := (c β).2.2 0 (at' i) (at' l) j (leOfHom f) (leOfHom g)
    have e : ∀ v w : Fin ((K 0).len + 1), Function.update (at' (K := K) v) 0 w = at' w := fun v w =>
      funext fun t => by
        obtain rfl : t = 0 := Subsingleton.elim _ _
        simp
    rw [e, e] at h
    rw [h, add_comm]
    rfl

/-- The image of a vertex of a grid with one direction. -/
theorem map_at {K K' : Fin 1 → SimplexCategory} (θ : K' ⟶ K) (i : Fin ((K' 0).len + 1)) :
    GridVertex.map θ (at' i) = at' ((θ 0).toOrderHom i) :=
  funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    rfl

variable (M) in
/-- The bar construction in one direction maps to the nerve of the monoid. -/
def toNerve : (barGamma 1).obj (AddCommMonCat.of M) ⟶ deloopGamma.obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K => discrete.map (↾fun c : Fin m → boxSubmonoid M K.unop => chain c)
      naturality := fun _ _ θ => discrete_hom_ext fun c => by
        refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
          Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact congrArg Multiplicative.ofAdd (funext fun β =>
          congrArg₂ (show boxSubmonoid M _ from c β).1 (map_at θ.unop i) (map_at θ.unop j)) }
  naturality _ _ f := NatTrans.ext <| funext fun K => discrete_hom_ext fun c => by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j g =>
      Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    have h := gammaPush_map (boxSubmonoid.eval (A := M) (m := K.unop) (at' i) (at' j)) f.hom.toFun c
    exact congrArg Multiplicative.ofAdd h

section Weight

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
  (w : B ⟶ deloopGamma.obj (AddCommMonCat.of M))

/-- The element of the monoid that a map to its nerve gives to a morphism of the homotopy
category. -/
def weight {p q : hoCat (B.obj (1 : ℕ))} (u : p ⟶ q) : M :=
  deloopGamma.hoTuple ((hoCat.map (w.app (1 : ℕ))).map u) 0

/-- The weight of a composite is the sum of the weights. -/
theorem weight_comp {p q r : hoCat (B.obj (1 : ℕ))} (u : p ⟶ q) (v : q ⟶ r) :
    weight w (u ≫ v) = weight w u + weight w v := by
  have h := (congrArg deloopGamma.hoTuple ((hoCat.map (w.app (1 : ℕ))).map_comp u v)).trans
    (deloopGamma.hoTuple_comp _ _)
  exact congrFun h 0

/-- The weight of the image of a morphism under a map of `Γ`. -/
theorem weight_map {m : SegalGamma} (f : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    {p q : hoCat (B.obj m)} (u : p ⟶ q) :
    weight w ((hoCat.map (B.map f)).map u) =
      gammaPush f.hom.toFun (deloopGamma.hoTuple ((hoCat.map (w.app m)).map u)) 0 := by
  have e : hoCat.map (B.map f) ⋙ hoCat.map (w.app (1 : ℕ)) =
      hoCat.map (w.app m) ⋙ hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map f) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp, w.naturality]
  have h := congrArg deloopGamma.hoTuple (Functor.congr_hom e u)
  rw [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_comp, deloopGamma.hoTuple_eqToHom,
    deloopGamma.hoTuple_eqToHom, zero_add, add_zero] at h
  exact congrFun (h.trans (deloopGamma.hoTuple_map f _)) 0

/-- The weight of a monoidal product is the sum of the weights of the factors. -/
theorem weight_fold {p q : hoCat (B.obj (2 : ℕ))} (u : p ⟶ q) :
    weight w ((hoCat.map (B.map foldMorphism)).map u) =
      weight w ((hoCat.map (B.map (SegalGamma.segalMorphism 2 0))).map u) +
        weight w ((hoCat.map (B.map (SegalGamma.segalMorphism 2 1))).map u) := by
  rw [weight_map, weight_map, weight_map, gammaPush_segalMorphism, gammaPush_segalMorphism]
  exact (Fin.sum_univ_two _).trans (by simp [foldMorphism])

/-- The weights of the arrows of a family of monoidal products add up. -/
theorem weight_add_eq [IsCancelAdd M] {T : Type*} {S : T → T → Type*} {β : Type*} {l r : β → T}
    {F G K : T → (B.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((B.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((B.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((B.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ b : β, ((B.obj (1 : ℕ)).homSpace (G (l b)) (F (r b))).Obj}
    {Gb : ∀ b : β, ((B.obj (1 : ℕ)).homSpace (F (l b)) (G (r b))).Obj}
    {Kb : ∀ b : β, ((B.obj (1 : ℕ)).homSpace (K (l b)) (K (r b))).Obj}
    (h : IsSymmetricTensorFamily B l r F G K Fm Gm Km Fb Gb Kb) {τ : T} (s : S τ τ) :
    weight w (hoCat.homMk (Fm s)) + weight w (hoCat.homMk (Gm s)) =
      weight w (hoCat.homMk (Km s)) := by
  obtain ⟨-, t, a, b, c, hm, -⟩ := h
  obtain ⟨u, h₁, h₂, h₃⟩ := hm s
  have key : ∀ {x y : hoCat (B.obj (1 : ℕ))} {v : x ⟶ x} {e : x ≅ y} {v' : y ⟶ y},
      v ≫ e.hom = e.hom ≫ v' → weight w v = weight w v' := fun {x y v e v'} h => by
    have h' := congrArg (weight w) h
    rw [weight_comp, weight_comp, add_comm] at h'
    exact add_left_cancel h'
  rw [← key h₁, ← key h₂, ← key h₃, weight_fold]

/-- The element of the monoid that a map to its nerve gives to a cell. -/
def cellWeight (c : ((B.obj (1 : ℕ)).curry _⦋1⦌).Obj) : M :=
  Multiplicative.toAdd (α := Fin 1 → M)
    (show ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) 1 from
      objMap ((curryMap (w.app (1 : ℕ))).app (op ⦋1⦌)) c).hom 0

/-- The weight of the class of an arrow is that of the cell underneath. -/
theorem weight_homMk {x y : (B.obj (1 : ℕ)).Obj} {a : ((B.obj (1 : ℕ)).homSpace x y).Obj}
    {c : ((B.obj (1 : ℕ)).curry _⦋1⦌).Obj} (hc : objMap (homSpaceArrow _ x y) a = c) :
    weight w (hoCat.homMk a) = cellWeight w c := by
  subst hc
  have h := (congrArg deloopGamma.hoTuple (hoCat.map_map_homMk (w.app (1 : ℕ)) a)).trans
    (deloopGamma.hoTuple_homMk _)
  refine (congrFun h 0).trans ?_
  have e : objMap (homSpaceMap (w.app (1 : ℕ)) x y ≫ homSpaceArrow _ _ _) a =
      objMap (homSpaceArrow _ x y ≫ (curryMap (w.app (1 : ℕ))).app (op ⦋1⦌)) a := by
    rw [HigherFusion.SplitBar.homSpaceMap_comp_homSpaceArrow]
  have h₁ : ∀ {x y : ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) 0}
      (e : (nerve (SingleObj (Multiplicative (Fin 1 → M)))).Edge x y),
        Multiplicative.toAdd (α := Fin 1 → M) (nerve.homEquiv e) =
          Multiplicative.toAdd (α := Fin 1 → M) (ComposableArrows.hom e.edge) := fun {x y} e => by
    have h := (Category.id_comp (ComposableArrows.hom e.edge ≫ 𝟙 _)).trans (Category.comp_id _)
    exact congrArg (Multiplicative.toAdd (α := Fin 1 → M)) h
  refine (congrFun (h₁ _) 0).trans ?_
  exact congrArg (fun c : ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) 1 =>
    Multiplicative.toAdd (α := Fin 1 → M) c.hom 0) e

end Weight

section Cells

/-- The levels with an index `0` of a simplicial space are points. -/
def IsPointed (X : NUpleSimplicialSpace.{0} n) : Prop :=
  ∀ (m : Fin n → SimplexCategory) (i : Fin n), (m i).len = 0 → ∀ l,
    Nonempty (Unique ((X.obj (op m)).obj l))

/-- Two simplices of a level with an index `0` are equal. -/
theorem IsPointed.subsingleton {X : NUpleSimplicialSpace.{0} n} (h : IsPointed X)
    {m : Fin n → SimplexCategory} {i : Fin n} (hi : (m i).len = 0) (l : SimplexCategoryᵒᵖ) :
    Subsingleton ((X.obj (op m)).obj l) :=
  (h m i hi l).elim fun _ => inferInstance

/-- In the space of arrows the levels with an index `0` are points too. -/
theorem IsPointed.curry {X : NUpleSimplicialSpace.{0} (n + 1)} (h : IsPointed X) :
    IsPointed (X.curry _⦋1⦌) :=
  fun _ i hi => h _ i.succ hi

variable (M) in
/-- The bar construction has one cell in every level with an index `0`. -/
theorem isPointed_barGamma (n m : ℕ) :
    IsPointed (((barGamma n).obj (AddCommMonCat.of M)).obj m) :=
  fun K _ hi _ => (unique_iff_subsingleton_and_nonempty _).2
    ⟨barGamma.subsingleton_obj (A := M) m hi, ⟨(fun _ => 0 : Fin m → boxSubmonoid M K)⟩⟩

/-- When the levels with an index `0` are points, the identity arrows of the object form a family
of monoidal products with their symmetry. -/
theorem isSymmetricTensorFamily_idHom {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hA : IsSymmetricMonoidal A) (hp : ∀ m : ℕ, IsPointed (A.obj m)) (p : (A.obj (2 : ℕ)).Obj)
    (x : (A.obj (1 : ℕ)).Obj) {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T)
    (Fm Gm Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace x x).Obj)
    (hFm : ∀ {τ τ'} (s : S τ τ'), Fm s = (A.obj (1 : ℕ)).idHom x)
    (hGm : ∀ {τ τ'} (s : S τ τ'), Gm s = (A.obj (1 : ℕ)).idHom x)
    (hKm : ∀ {τ τ'} (s : S τ τ'), Km s = (A.obj (1 : ℕ)).idHom x)
    (Fb Gb Kb : B → ((A.obj (1 : ℕ)).homSpace x x).Obj)
    (hF : ∀ β, Fb β = (A.obj (1 : ℕ)).idHom x) (hG : ∀ β, Gb β = (A.obj (1 : ℕ)).idHom x)
    (hK : ∀ β, Kb β = (A.obj (1 : ℕ)).idHom x) :
    IsSymmetricTensorFamily A (S := S) l r (fun _ => x) (fun _ => x) (fun _ => x)
      Fm Gm Km Fb Gb Kb :=
  have h : ∀ m : ℕ, Subsingleton (A.obj m).Obj := fun m => (hp m).subsingleton (i := 0) rfl _
  TensorCat.isSymmetricTensorFamily_idHom hA p ((h 1).elim _ _) ((h 1).elim _ _)
    ((h 1).elim _ _) ((h 2).elim _ _) l r Fm Gm Km hFm hGm hKm Fb Gb Kb hF hG hK

variable {Y Z : NUpleSimplicialSpace.{0} (n + 1)} (φ : Y ⟶ Z) [IsIso φ] (hZ : IsPointed Z)
include hZ

/-- Over a point of objects an isomorphism takes the arrows between two objects to all arrows. -/
theorem isIso_homSpaceMap_comp (y y' : Y.Obj) :
    IsIso (homSpaceMap φ y y' ≫ homSpaceArrow Z _ _) := by
  have := isIso_homSpaceMap φ y y'
  have := HigherFusion.BarNonzero.isIso_homSpaceArrow Z (objMap φ y) (objMap φ y') fun J l =>
    hZ.subsingleton (i := 0) rfl l
  infer_instance

/-- Over a point of objects the arrows between two objects, seen through an isomorphism, are all
arrows. -/
theorem isIso_homSpaceArrow_comp (y y' : Y.Obj) :
    IsIso (homSpaceArrow Y y y' ≫ (curryMap φ).app (op ⦋1⦌)) := by
  rw [← HigherFusion.SplitBar.homSpaceMap_comp_homSpaceArrow]
  exact isIso_homSpaceMap_comp φ hZ y y'

end Cells

/-- Every cell lies under an arrow. -/
theorem exists_cell {Y Z : NUpleSimplicialSpace.{0} 1} (φ : Y ⟶ Z) [IsIso φ] (hZ : IsPointed Z)
    (y y' : Y.Obj) (c : (Z.curry _⦋1⦌).Obj) :
    ∃ e : (Y.homSpace y y').Obj,
      objMap (homSpaceArrow Z _ _) (objMap (homSpaceMap φ y y') e) = c := by
  have := isIso_homSpaceMap_comp φ hZ y y'
  exact (HigherFusion.BarNonzero.bijective_objMap
    (homSpaceMap φ y y' ≫ homSpaceArrow Z _ _)).2 c

/-- Every cell of the level `(1, 1, 1)` lies under a 3-morphism. -/
theorem exists_cell_three {X : NUpleSimplicialSpace.{0} 3} (hX : IsPointed X) {x : X.Obj}
    {f : (X.homSpace x x).Obj} (θ : ((X.homSpace x x).homSpace f f).Obj)
    (c : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    ∃ e : (((X.homSpace x x).homSpace f f).homSpace θ θ).Obj,
      objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (homSpaceArrow _ f f ≫
        (curryMap (homSpaceArrow X x x)).app (op ⦋1⦌)) θ θ) e) = c := by
  have := HigherFusion.BarNonzero.isIso_homSpaceArrow X x x fun J l =>
    hX.subsingleton (i := 0) rfl l
  have := isIso_homSpaceArrow_comp (homSpaceArrow X x x) hX.curry f f
  exact exists_cell _ hX.curry.curry θ θ c

/-- Every cell of the level `(1, 1, 1, 1)` lies under a 4-morphism. -/
theorem exists_cell_four {X : NUpleSimplicialSpace.{0} 4} (hX : IsPointed X) {x : X.Obj}
    {f : (X.homSpace x x).Obj} {g : ((X.homSpace x x).homSpace f f).Obj}
    (θ : (((X.homSpace x x).homSpace f f).homSpace g g).Obj)
    (c : ((((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    ∃ e : ((((X.homSpace x x).homSpace f f).homSpace g g).homSpace θ θ).Obj,
      objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (homSpaceArrow _ g g ≫
        (curryMap (homSpaceArrow _ f f ≫
          (curryMap (homSpaceArrow X x x)).app (op ⦋1⦌))).app (op ⦋1⦌)) θ θ) e) = c := by
  have := HigherFusion.BarNonzero.isIso_homSpaceArrow X x x fun J l =>
    hX.subsingleton (i := 0) rfl l
  have := isIso_homSpaceArrow_comp (homSpaceArrow X x x) hX.curry f f
  have := isIso_homSpaceArrow_comp (homSpaceArrow _ f f ≫
    (curryMap (homSpaceArrow X x x)).app (op ⦋1⦌)) hX.curry.curry g g
  exact exists_cell _ hX.curry.curry.curry θ θ c

section TopCells

variable (M)

/-- The 2-morphisms of the threefold bar construction map to the nerve of the monoid: the
3-morphisms are its elements. -/
def toNerveThree : (barGamma 3).obj (AddCommMonCat.of M) ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1 ⟶
    deloopGamma.obj (AddCommMonCat.of M) :=
  Functor.whiskerRight (arrows M 2) (arrowsFunctor 1) ≫ arrows M 1 ≫ toNerve M

/-- The multi-index `(1, 1, 1)`, as the iterated currying gives it. -/
abbrev cube : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- Every element is the weight of a cell of the level `(1, 1, 1)`. -/
theorem exists_cellWeight_three_eq (a : M) :
    ∃ c : ((((((barGamma 3).obj (AddCommMonCat.of M)).obj (1 : ℕ)).curry _⦋1⦌).curry
      _⦋1⦌).curry _⦋1⦌).Obj, cellWeight (toNerveThree M) c = a := by
  have hK : cube = fun _ => ⦋1⦌ := funext fun i => by fin_cases i <;> rfl
  obtain ⟨c, rfl⟩ := (boxSubmonoid.eval_corner_bijective (A := M) hK).2 a
  refine ⟨(fun _ => c : Fin 1 → boxSubmonoid M cube), congrArg₂ c.1 ?_ ?_⟩ <;> funext i <;>
    fin_cases i <;> rfl

/-- The 3-morphisms of the fourfold bar construction map to the nerve of the monoid: the
4-morphisms are its elements. -/
def toNerveFour : (barGamma 4).obj (AddCommMonCat.of M) ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙
    arrowsFunctor 1 ⟶ deloopGamma.obj (AddCommMonCat.of M) :=
  Functor.whiskerRight (arrows M 3) (arrowsFunctor 2 ⋙ arrowsFunctor 1) ≫ toNerveThree M

/-- Every element is the weight of a cell of the level `(1, 1, 1, 1)`. -/
theorem exists_cellWeight_four_eq (a : M) :
    ∃ c : (((((((barGamma 4).obj (AddCommMonCat.of M)).obj (1 : ℕ)).curry _⦋1⦌).curry
      _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj, cellWeight (toNerveFour M) c = a := by
  have hK : (consFunctor 3).obj (⦋1⦌, cube) = fun _ => ⦋1⦌ := funext fun i => by
    fin_cases i <;> rfl
  obtain ⟨c, rfl⟩ := (boxSubmonoid.eval_corner_bijective (A := M) hK).2 a
  refine ⟨(fun _ => c : Fin 1 → boxSubmonoid M ((consFunctor 3).obj (⦋1⦌, cube))),
    congrArg₂ c.1 ?_ ?_⟩ <;> funext i <;> fin_cases i <;> rfl

end TopCells

end PrTensor.BarLabels
