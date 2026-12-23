import Canon.Lemmas.Supplements.PresentableMorita.Duals.ModuleWords
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy

/-!
# The words of the bar construction and their parts

The words `(0, 1, …, 1, 2)` of the bar construction consist of a word `(0, 1, …, 1)` and a last
letter.  A face or degeneracy keeps the last letter, except for the last face, which joins the last
two.

## Main definitions

* `Supplements.firstWords`: the words `(0, 1, …, 1)`.
* `Supplements.firstPart`, `Supplements.lastPart`: the two parts of a word of the bar
  construction.
* `Supplements.lastTwoPart`: its last two letters.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open InfinityCat.DeltaN (barOver barMap barFun barFun_last barFun_mid two)

noncomputable section

namespace Supplements

/-- A map of vertices, with a first vertex added on both sides. -/
def addFirst {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.mkHom ⟨Fin.cases 0 fun i => (f.toOrderHom i).succ, fun i j h => by
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
      | succ j => exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))⟩

/-- The word `(0, 1, …, 1)`. -/
abbrev firstCell (a : SimplexCategory) : ⦋a.len + 1⦌ ⟶ ⦋1⦌ :=
  addFirst (SimplexCategory.const a ⦋0⦌ 0)

/-- Added vertices and composites. -/
theorem addFirst_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    addFirst (f ≫ g) = addFirst f ≫ addFirst g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    induction i using Fin.cases <;> rfl))

/-- Added vertices and identities. -/
theorem addFirst_id (a : SimplexCategory) : addFirst (𝟙 a) = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    induction i using Fin.cases <;> rfl))

/-- The word `(0, 1, …, 1)` of a simplex. -/
def firstWord (X : DeltaN.{u} 1) : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :=
  Over.mk (show (DeltaN.of.{u} fun _ : Fin 1 => ⦋(X.shape 0).len + 1⦌) ⟶
    DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌ from fun _ => firstCell (X.shape 0))

/-- **The words `(0, 1, …, 1)`.** -/
def firstWords : DeltaN.{u} 1 ⥤ Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) where
  obj X := firstWord X
  map {X Y} f := Over.homMk (show (DeltaN.of.{u} fun _ : Fin 1 => ⦋(X.shape 0).len + 1⦌) ⟶
    (DeltaN.of.{u} fun _ : Fin 1 => ⦋(Y.shape 0).len + 1⦌) from fun _ => addFirst (f 0))
    (funext fun _ =>
    show addFirst (f 0) ≫ firstCell (Y.shape 0) = firstCell (X.shape 0) from
      (addFirst_comp _ _).symm.trans
        (congrArg addFirst (SimplexCategory.isTerminalZero.hom_ext _ _)))
  map_id _ := Over.OverMorphism.ext (funext fun _ => addFirst_id _)
  map_comp _ _ := Over.OverMorphism.ext (funext fun _ => addFirst_comp _ _)

/-- The words over `[1]`, as words over `[2]`. -/
abbrev toTwo : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) ⥤ Over (DeltaN.of.{u} two) :=
  Over.map (fun _ => SimplexCategory.δ 2 :
    DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of two)

/-- The first letters, in a shifted map. -/
theorem addFirst_δ_last {a b : SimplexCategory} (f : a ⟶ b) :
    addFirst f ≫ SimplexCategory.δ (Fin.last (b.len + 2)) =
      SimplexCategory.δ (Fin.last (a.len + 2)) ≫ barMap f := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine (Fin.succAbove_last_apply _).trans (Eq.trans ?_
    (congrArg (barMap f).toOrderHom (Fin.succAbove_last_apply i)).symm)
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact (barFun_mid f.toOrderHom i).symm

/-- **The first letters** of the words of the bar construction. -/
def firstPart : firstWords.{u} ⋙ toTwo ⟶ barOver.{u} where
  app X := Over.homMk (fun _ => SimplexCategory.δ (Fin.last _)) (funext fun _ => by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    refine (congrArg (DeltaN.barCell (X.shape 0)).toOrderHom (Fin.succAbove_last_apply i)).trans ?_
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact DeltaN.barCellFun_mid _ i)
  naturality X Y f := Over.OverMorphism.ext (funext fun _ => addFirst_δ_last (f 0))

/-- **The last letter** of a word of the bar construction. -/
def lastPart (X : DeltaN.{u} 1) :
    (moduleWords.{u}.obj (HomotopyAction.ordinal 0)).unop ⟶ barOver.obj X :=
  Over.homMk (fun _ => SimplexCategory.mkOfSucc (Fin.last _)) (funext fun _ => by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i
    · exact (DeltaN.barCellFun_mid _ (Fin.last _)).trans rfl
    · exact (DeltaN.barCellFun_last _).trans rfl)

/-- A map that keeps the last vertex keeps the last letter. -/
theorem lastPart_comp {X Y : DeltaN.{u} 1} (f : X ⟶ Y)
    (hf : (f 0).toOrderHom (Fin.last _) = Fin.last _) :
    lastPart X ≫ barOver.map f = lastPart Y := by
  refine Over.OverMorphism.ext (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  fin_cases i
  · exact (barFun_mid (f 0).toOrderHom (Fin.last _)).trans
      (congrArg (fun x : Fin _ => x.castSucc.succ) hf)
  · exact barFun_last (f 0).toOrderHom

/-- The simplex with `b + 2` vertices. -/
abbrev nextOrdinal (b : ℕ) : DeltaN.{u} 1 := DeltaN.of fun _ : Fin 1 => ⦋b + 1⦌

/-- The last vertices of a simplex. -/
def lastVertices (m b : ℕ) : (⦋m⦌ : SimplexCategory) ⟶ ⦋b + m⦌ :=
  SimplexCategory.mkHom ⟨fun x => ⟨b + x, by omega⟩, fun _ _ h => Nat.add_le_add_left h b⟩

/-- **The last two letters** of a word of the bar construction. -/
def lastTwoPart (b : ℕ) : (moduleWords.{u}.obj (HomotopyAction.ordinal 1)).unop ⟶
    barOver.obj (nextOrdinal b) :=
  Over.homMk (fun _ => lastVertices 2 (b + 1)) (funext fun _ => by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i
    · exact (DeltaN.barCellFun_mid (b + 1) (Fin.last b).castSucc).trans rfl
    · exact (DeltaN.barCellFun_mid (b + 1) (Fin.last (b + 1))).trans rfl
    · exact (DeltaN.barCellFun_last (b + 1)).trans rfl)

/-- The last face. -/
abbrev lastBarFace (b : ℕ) : (DeltaN.of.{u} fun _ : Fin 1 => ⦋b⦌) ⟶ nextOrdinal b :=
  fun _ => SimplexCategory.δ (Fin.last (b + 1))

/-- The last face joins the last two letters. -/
theorem lastPart_comp_lastFace (b : ℕ) : lastPart.{u} _ ≫ barOver.map (lastBarFace b) =
    (moduleWords.{u}.map (HomotopyAction.vertexHom 1 0)).unop ≫ lastTwoPart b := by
  refine Over.OverMorphism.ext (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  fin_cases i
  · refine (barFun_mid (SimplexCategory.δ (Fin.last (b + 1))).toOrderHom (Fin.last b)).trans
      (Fin.ext ?_)
    exact congrArg (fun x : Fin (b + 2) => (x : ℕ) + 1) (Fin.succAbove_last_apply (Fin.last b))
  · exact (barFun_last (SimplexCategory.δ (Fin.last (b + 1))).toOrderHom).trans rfl

/-- The last of the last two letters. -/
theorem lastPart_nextOrdinal (b : ℕ) : lastPart.{u} (nextOrdinal b) =
    (moduleWords.{u}.map (HomotopyAction.vertexHom 1 1)).unop ≫ lastTwoPart b := by
  refine Over.OverMorphism.ext (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  fin_cases i <;> rfl

/-- The last of the first letters. -/
def lastFirst (b : ℕ) : (algebraWords.{u}.obj (HomotopyAction.ordinal 1)).unop ⟶
    firstWords.obj (nextOrdinal b) :=
  Over.homMk (fun _ => lastVertices 1 (b + 1)) (funext fun _ => by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl)

/-- The first of the last two letters is the last of the first letters. -/
theorem moduleToAlgebra_comp_lastTwoPart (b : ℕ) :
    (moduleToAlgebra.{u}.app (HomotopyAction.ordinal 1)).unop ≫ lastTwoPart b =
      toTwo.map (lastFirst b) ≫ firstPart.app (nextOrdinal b) := by
  refine Over.OverMorphism.ext (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => Fin.ext ?_)))
  fin_cases i
  · exact (congrArg Fin.val (Fin.succAbove_last_apply (⟨b + 1, by omega⟩ : Fin (b + 3)))).symm
  · exact (congrArg Fin.val (Fin.succAbove_last_apply (⟨b + 2, by omega⟩ : Fin (b + 3)))).symm

end Supplements

end
