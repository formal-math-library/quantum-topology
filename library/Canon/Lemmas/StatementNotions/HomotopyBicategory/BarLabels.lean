/-
The 2-morphisms of the twofold deloopings of a commutative monoid.
-/
import Canon.HigherCat.Gamma
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarBicategory
import Canon.Lemmas.HigherCat.BarGamma
import Canon.StatementNotions.HomotopyBicategoryMap.Diagram

/-!
# The 2-morphisms of the twofold deloopings of a commutative monoid

In the symmetric monoidal 2-category that is the twofold delooping of a commutative monoid `A`, the
2-morphisms between two strings of `m` objects are the `m`-tuples of elements of `A`. They are
composed by addition, and a map of pointed sets adds the entries of its fibres.

## Main definitions and results

* `StatementNotions.BarLabels.label`: the tuple of a 2-morphism.
* `StatementNotions.BarLabels.label_bijective`, `label_comp`, `label_map₂`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open CobordismLurie.LabelledSimplex Supplements

namespace StatementNotions.BarLabels

section General

/-- The arrow under the image of a point of a space of arrows. -/
theorem arrowMap_comp_fst {m : ℕ} {T T' : NUpleSimplicialSpace.{u} (m + 1)} (F : T ⟶ T')
    (p q : T.Obj) :
    FirstHoCat.arrowMap F p q ≫ (hoPullback.fst _ _ : mapSpace T'.zeroSlice _ _ ⟶ _) =
      (hoPullback.fst _ _ : mapSpace T.zeroSlice _ _ ⟶ _) ≫
        F.app (op ((consFunctor m).obj (⦋1⦌, zeroIndex m))) :=
  have h : homSpaceMap F p q ≫ (hoPullbackFunctor.fst _ _ : T'.homSpace _ _ ⟶ _) =
      (hoPullbackFunctor.fst _ _ : T.homSpace p q ⟶ _) ≫ (curryMap F).app (op ⦋1⦌) :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  congrArg (fun f => f.app (op (zeroIndex m))) h

variable {X Y : NUpleSimplicialSpace.{u} (0 + 2)} {N : ℕ} {x : Fin (N + 1) → X.Obj}

/-- The simplex under the image of a point of a space of simplices. -/
theorem simplexSpaceMap_comp_fst (φ : X ⟶ Y) {y : Fin (N + 1) → Y.Obj}
    (h : ∀ i, objMap φ (x i) = y i) :
    simplexSpaceMap (n := 0 + 1) φ h ≫
        (hoPullbackFunctor.fst _ _ : simplexSpace (n := 0 + 1) Y y ⟶ _) =
      (hoPullbackFunctor.fst _ _ : simplexSpace (n := 0 + 1) X x ⟶ _) ≫
        (curryMap (n := 0 + 1) φ).app (op ⦋N⦌) :=
  hoPullbackFunctor.map_fst _ _ _ _ _

/-- The projection of a space of 2-morphisms to the multi-simplices. -/
noncomputable def cellMap (x : Fin (N + 1) → X.Obj) (p q : (simplexSpace (n := 0 + 1) X x).Obj) :
    mapSpace (simplexSpace (n := 0 + 1) X x).zeroSlice ((simplexSpace (n := 0 + 1) X x).objZero p)
      ((simplexSpace (n := 0 + 1) X x).objZero q) ⟶ X.obj (op (gridIndex ⦋N⦌ ⦋1⦌)) :=
  hoPullback.fst _ _ ≫ (hoPullbackFunctor.fst _ _ : simplexSpace (n := 0 + 1) X x ⟶ _).app
    (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- The multi-simplex under an image is the image of the multi-simplex. -/
theorem cellMap_arrowMap (φ : X ⟶ Y) {y : Fin (N + 1) → Y.Obj} (h : ∀ i, objMap φ (x i) = y i)
    (p q : (simplexSpace (n := 0 + 1) X x).Obj) (z) :
    (cellMap y _ _).app (op ⦋0⦌)
        ((FirstHoCat.arrowMap (simplexSpaceMap (n := 0 + 1) φ h) p q).app (op ⦋0⦌) z) =
      (φ.app (op (gridIndex ⦋N⦌ ⦋1⦌))).app (op ⦋0⦌) ((cellMap x p q).app (op ⦋0⦌) z) := by
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  let ψ : simplexSpace (n := 0 + 1) Y y ⟶ _ := hoPullbackFunctor.fst _ _
  have h₁ := congrArg (fun f => f.app (op ⦋0⦌) z)
    (arrowMap_comp_fst (simplexSpaceMap (n := 0 + 1) φ h) p q)
  have h₂ := congrArg (fun f => (f.app K).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) z))
    (simplexSpaceMap_comp_fst φ h)
  exact (congrArg ((ψ.app K).app (op ⦋0⦌)) h₁).trans h₂

variable {hX : IsNFoldSegal X} {hY : IsNFoldSegal Y} {a b : HomotopyBicategory (n := 0) X hX}
  {f g : a ⟶ b}

/-- The component of the multi-simplex under a 2-morphism. -/
noncomputable def cellClass (u : f ⟶ g) : SSet.π₀ (X.obj (op (gridIndex ⦋1⦌ ⦋1⦌))) :=
  SSet.mapπ₀ (cellMap ![a.obj, b.obj] f.obj g.obj) u

/-- A map of 2-fold Segal spaces acts on the components under 2-morphisms. -/
theorem cellClass_map₂ (φ : X ⟶ Y) (u : f ⟶ g) :
    cellClass ((homotopyBicategoryMap (n := 0) (hX := hX) (hY := hY) φ).map₂ u) =
      SSet.mapπ₀ (φ.app _) (cellClass u) := by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
  exact congrArg SSet.π₀.mk
    (cellMap_arrowMap φ (DiagramMap.image_pair _ a.obj b.obj) f.obj g.obj z)

end General

variable {A : Type u} [AddCommMonoid A]

/-- The tuples of labellings of grids. -/
abbrev tuples (A : Type u) [AddCommMonoid A] (m : SegalGamma) :
    (Fin (0 + 2) → SimplexCategory)ᵒᵖ ⥤ Type u :=
  ((barMon (0 + 2)).obj (.of A) ⋙ gammaSet).flip.obj m

/-- A grid with a side `0` has one tuple of labellings. -/
theorem subsingleton_tuples {m : SegalGamma} {l : Fin (0 + 2) → SimplexCategory} {i : Fin (0 + 2)}
    (h : (l i).len = 0) : Subsingleton ((tuples A m).obj (op l)) :=
  ⟨fun c d => funext fun j => (boxSubmonoid.eq_zero_of_len_eq_zero h (c j)).trans
    (boxSubmonoid.eq_zero_of_len_eq_zero h (d j)).symm⟩

/-- A labelling as an element of the bar construction. -/
abbrev toBarSet {l : Fin (0 + 2) → SimplexCategory} (c : boxSubmonoid A l) :
    (barSet (0 + 2) A).obj (op l) :=
  ⟨c.1, c.2⟩

variable {hT : ∀ m, IsNFoldSegal (((barGamma (0 + 2)).obj (.of A)).obj m)} {m : ℕ}
  {a b : HomotopyBicategory (n := 0) (((barGamma (0 + 2)).obj (.of A)).obj m) (hT m)}
  {f g h : a ⟶ b}

/-- The labellings under a 2-morphism. -/
noncomputable def cell (u : f ⟶ g) : Fin m → boxSubmonoid A (gridIndex ⦋1⦌ ⦋1⦌) :=
  discreteCell (S := tuples A m) (hX := hT m) (s := pair a.obj b.obj) (p := f) (q := g) u

/-- The tuple of elements of `A` of a 2-morphism. -/
noncomputable def label (u : f ⟶ g) (i : Fin m) : A :=
  boxLabel (toBarSet (cell u i)) 0 1 0 1

/-- The 2-morphisms between two 1-morphisms are the tuples. -/
theorem label_bijective (f g : a ⟶ b) : Function.Bijective (label : (f ⟶ g) → Fin m → A) := by
  have h₁ : Function.Bijective
      (cell : (f ⟶ g) → Fin m → boxSubmonoid A (gridIndex ⦋1⦌ ⦋1⦌)) :=
    discreteCell_bijective (S := tuples A m) (hX := hT m)
      (fun _ => subsingleton_tuples (i := 0) rfl) a.obj b.obj
      (fun _ => subsingleton_tuples (i := 1) rfl) f g
  have h₂ : Function.Bijective fun c : boxSubmonoid A (gridIndex ⦋1⦌ ⦋1⦌) =>
    boxLabel (toBarSet c) 0 1 0 1 := boxLabel_bijective A
  exact (Function.Bijective.piMap fun _ : Fin m => h₂).comp h₁

/-- Vertical composition adds the tuples. -/
theorem label_comp (u : f ⟶ g) (v : g ⟶ h) : label (u ≫ v) = label u + label v := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_discreteCell_comp (S := tuples A m) (hX := hT m)
    (s := pair a.obj b.obj) (p := f) (q := g) (r := h) u v
  funext i
  let d : (barSet (0 + 2) A).obj (op (gridIndex ⦋1⦌ ⦋2⦌)) :=
    toBarSet ((show Fin m → boxSubmonoid A (gridIndex ⦋1⦌ ⦋2⦌) from c) i)
  have key {w : Fin m → boxSubmonoid A (gridIndex ⦋1⦌ ⦋1⦌)} (k : Fin 3)
      (e : (tuples A m).map (gridMapSecond ⦋1⦌ (SimplexCategory.δ k)).op c = w) :
      boxLabel (toBarSet (w i)) 0 1 0 1 = boxLabel d 0 1 ((SimplexCategory.δ k).toOrderHom 0)
        ((SimplexCategory.δ k).toOrderHom 1) := by
    subst e
    exact boxLabel_map_second d (SimplexCategory.δ k) 0 1 0 1
  exact (key 1 h₃).trans ((boxLabel_add_second d 0 1 (j := 0) (k := 1) (j' := 2) (by decide)
    (by decide)).trans (congrArg₂ (· + ·) (key 2 h₁).symm (key 0 h₂).symm))

theorem cellClass_eq (u : f ⟶ g) : cellClass u = SSet.π₀.mk (cell u) := by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
  rfl

/-- A map of pointed sets adds the labellings of its fibres. -/
theorem cell_map₂ (u : f ⟶ g) {k : ℕ} (φ : @Quiver.Hom SegalGamma _ m k) :
    cell (((homotopyBicategories (n := 0) ((barGamma (0 + 2)).obj (.of A)) hT).map φ).map₂ u) =
      gammaPush φ.hom.toFun (cell u) := by
  have h := cellClass_map₂ (hX := hT m) (hY := hT k) (((barGamma (0 + 2)).obj (.of A)).map φ) u
  rw [cellClass_eq u] at h
  exact eq_of_π₀_mk_discrete_eq ((cellClass_eq _).symm.trans h)

/-- A map of pointed sets adds the entries of its fibres. -/
theorem label_map₂ (u : f ⟶ g) {k : ℕ} (φ : @Quiver.Hom SegalGamma _ m k) :
    label (((homotopyBicategories (n := 0) ((barGamma (0 + 2)).obj (.of A)) hT).map φ).map₂ u) =
      gammaPush φ.hom.toFun (label u) :=
  (congrArg (fun (c : Fin k → boxSubmonoid A (gridIndex ⦋1⦌ ⦋1⦌)) i =>
    boxLabel (toBarSet (c i)) 0 1 0 1) (cell_map₂ u φ)).trans
    (gammaPush_map (boxSubmonoid.eval (A := A) (gridVertex 0 0) (gridVertex 1 1)) φ.hom.toFun
      (cell u))

end StatementNotions.BarLabels
