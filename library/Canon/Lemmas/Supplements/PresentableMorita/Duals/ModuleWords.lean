import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.RelativeTensor

/-!
# The words of an algebra and of a module

## Main definitions

* `Supplements.algebraWords`: the words `(1, …, 1)` over `[1]`.
* `Supplements.moduleWords`: the words `(1, …, 1, 2)` over `[2]`.
* `Supplements.moduleCylinder`: the words `(1, …, 1, 2)` map to the words `(1, …, 1)`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace Supplements

/-- A map of vertices, with a last vertex added on both sides. -/
def addLastFun {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) fun i => (f i).castSucc

/-- The added vertex goes to the added vertex. -/
@[simp]
theorem addLastFun_last {m n : ℕ} (f : Fin m → Fin n) : addLastFun f (Fin.last m) = Fin.last n :=
  Fin.lastCases_last

/-- The other vertices go where they went. -/
@[simp]
theorem addLastFun_castSucc {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    addLastFun f i.castSucc = (f i).castSucc :=
  Fin.lastCases_castSucc _

/-- Adding a last vertex keeps identities. -/
theorem addLastFun_id (m : ℕ) : addLastFun (id : Fin m → Fin m) = id := by
  funext i
  induction i using Fin.lastCases <;> simp

/-- Adding a last vertex keeps composites. -/
theorem addLastFun_comp {l m n : ℕ} (g : Fin m → Fin n) (f : Fin l → Fin m) :
    addLastFun (g ∘ f) = addLastFun g ∘ addLastFun f := by
  funext i
  induction i using Fin.lastCases <;> simp

/-- Adding a last vertex keeps the order. -/
theorem monotone_addLastFun {m n : ℕ} {f : Fin m → Fin n} (hf : Monotone f) :
    Monotone (addLastFun f) := by
  intro i j h
  induction j using Fin.lastCases with
  | last => exact (addLastFun_last f).symm ▸ Fin.le_last _
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
    | cast i =>
      rw [addLastFun_castSucc, addLastFun_castSucc]
      exact hf h

/-- The simplices with a last vertex added. -/
def addLast : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map f := SimplexCategory.mkHom
    ⟨addLastFun f.toOrderHom, monotone_addLastFun f.toOrderHom.monotone⟩
  map_id a := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (addLastFun_id _))
  map_comp f g := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (addLastFun_comp g.toOrderHom f.toOrderHom))

/-- A simplex is the part of the old vertices. -/
theorem δ_last_addLast {a b : SimplexCategory} (f : a ⟶ b) :
    (SimplexCategory.δ (Fin.last (a.len + 1)) : a ⟶ addLast.obj a) ≫ addLast.map f =
      f ≫ (SimplexCategory.δ (Fin.last (b.len + 1)) : b ⟶ addLast.obj b) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine (congrArg (addLast.map f).toOrderHom (Fin.succAbove_last_apply i)).trans ?_
  exact (addLastFun_castSucc _ i).trans (Fin.succAbove_last_apply _).symm

/-- The words `(1, …, 1)` of the algebra at the last end of a module. -/
def algebraWords : (DeltaN.{u} 1)ᵒᵖ ⥤ (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ :=
  Functor.op
    { obj := fun X => Over.mk (Y := X)
        (fun k => (X.shape k).const ⦋1⦌ 1 : X ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)
      map := fun f => Over.homMk f rfl }

/-- The words `(1, …, 1, 2)` of a module. -/
def moduleWords : (DeltaN.{u} 1)ᵒᵖ ⥤ (Over (DeltaN.of.{u} DeltaN.two))ᵒᵖ :=
  Functor.op
    { obj := fun X => Over.mk (Y := DeltaN.of fun k => addLast.obj (X.shape k))
        (fun k => addLast.map ((X.shape k).const ⦋1⦌ 1) :
          DeltaN.of.{u} (fun k => addLast.obj (X.shape k)) ⟶ DeltaN.of DeltaN.two)
      map := fun f => Over.homMk (fun k => addLast.map (f k))
        (funext fun _ => (addLast.map_comp _ _).symm)
      map_id := fun _ => Over.OverMorphism.ext (funext fun _ => addLast.map_id _)
      map_comp := fun _ _ => Over.OverMorphism.ext (funext fun _ => addLast.map_comp _ _) }

/-- The words `(1, …, 1)`, over `[2]`. -/
abbrev algebraWordsTwo : (DeltaN.{u} 1)ᵒᵖ ⥤ (Over (DeltaN.of.{u} DeltaN.two))ᵒᵖ :=
  algebraWords ⋙ (Over.map (fun _ => SimplexCategory.δ 2 :
    DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of DeltaN.two)).op

/-- The last letter of a word is left out. -/
def moduleToAlgebra : moduleWords.{u} ⟶ algebraWordsTwo where
  app _ := Quiver.Hom.op (Over.homMk (fun _ => SimplexCategory.δ (Fin.last _))
    (funext fun _ => δ_last_addLast _))
  naturality _ _ f := Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun k =>
    δ_last_addLast (f.unop k)))

/-- The words `(1, …, 1, 2)` map to the words `(1, …, 1)`. -/
abbrev moduleCylinder : NDelta.{u} 1 ⊗ Δ[1] ⟶ NDelta.over.{u} DeltaN.two :=
  nerveHomotopy moduleToAlgebra

end Supplements

end
