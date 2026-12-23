/-
The unit object of a symmetric monoidal bicategory and its square.
-/
import Canon.Lemmas.StatementNotions.Functional.Evaluation
import Canon.Lemmas.StatementNotions.Functional.Unions

/-!
# The square of the unit object

The left unitor of the unit object `1` is an equivalence from `1 ⊗ 1` to `1`.  After its inverse,
the tensor product of two 1-cells out of `1` is their union.

## Main definitions

* `StatementNotions.Functional.diagonal`: the inverse of the left unitor.
* `StatementNotions.Functional.extUnit`: the image of a product with the generator under the unitor.
* `StatementNotions.Functional.diagonalIso`: the value of the diagonal.

## Main results

* `StatementNotions.Functional.unionValue_inverseCell`: the value of a union, read through the
  unitor.
* `StatementNotions.Functional.nonempty_union_one`: the square of the unit of a pseudomonoid.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

section Equivalence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type w} [Field k]
  (F : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {a b c : B}
  (e : Bicategory.Equivalence a b)

/-- An object that an equivalence takes to `p` is the image of `p` under the inverse. -/
def inverseIso {x : F.obj a} {p : F.obj b} (i : (image F e.hom).functor.obj x ≅ p) :
    x ≅ (image F e.inv).functor.obj p :=
  (appIso (F.mapId a) x).symm ≪≫ appIso (F.map₂Iso e.unit) x ≪≫ pointComp F x e.hom e.inv ≪≫
    (image F e.inv).functor.mapIso i

/-- The component of the left unitor of a 1-cell. -/
theorem cell_leftUnitor (x : F.obj a) (f : a ⟶ c) : cell F x (λ_ f).hom =
    (pointComp F x (𝟙 a) f).hom ≫ (image F f).functor.map (appIso (F.mapId a) x).hom := by
  have h : F.map₂ (λ_ f).hom = (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫
      (λ_ (F.map f)).hom := by
    simp
  refine (congrArg (fun t : image F (𝟙 a ≫ f) ⟶ image F f => NatTrans.app t x) h).trans ?_
  exact congrArg ((pointComp F x (𝟙 a) f).hom ≫ ·) (Category.comp_id _)

/-- A 2-cell into a composite with an equivalence, moved to the other side. -/
def inverseCell {f : a ⟶ c} {h : b ⟶ c} (σ : f ⟶ e.hom ≫ h) : e.inv ≫ f ⟶ h :=
  e.inv ◁ σ ≫ (α_ _ _ _).inv ≫ e.counit.hom ▷ h ≫ (λ_ h).hom

theorem unit_inverseCell {f : a ⟶ c} {h : b ⟶ c} (σ : f ⟶ e.hom ≫ h) :
    (λ_ f).inv ≫ e.unit.hom ▷ f ≫ (α_ _ _ _).hom ≫ e.hom ◁ inverseCell e σ = σ :=
  calc
    _ = 𝟙 f ⊗≫ (e.unit.hom ▷ f ≫ (e.hom ≫ e.inv) ◁ σ) ⊗≫ e.hom ◁ e.counit.hom ▷ h ⊗≫ 𝟙 _ := by
      simp only [inverseCell]
      bicategory
    _ = σ ⊗≫ leftZigzag e.unit.hom e.counit.hom ▷ h ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      simp only [leftZigzag]
      bicategory
    _ = σ := by
      rw [e.left_triangle_hom]
      bicategory

theorem map_inverseIso {x : F.obj a} {p : F.obj b} (i : (image F e.hom).functor.obj x ≅ p)
    {f : a ⟶ c} {h : b ⟶ c} (σ : f ⟶ e.hom ≫ h) :
    (image F f).functor.map (inverseIso F e i).hom ≫ (pointComp F p e.inv f).inv ≫
        cell F p (inverseCell e σ) =
      cell F x σ ≫ (pointComp F x e.hom h).hom ≫ (image F h).functor.map i.hom := by
  have h₁ := congrArg (cell F x) (unit_inverseCell e σ)
  have h₂ : cell F x (λ_ f).inv ≫ (pointComp F x (𝟙 a) f).hom =
      (image F f).functor.map (appIso (F.mapId a) x).inv := by
    have h := congrArg (cell F x (λ_ f).inv ≫ · ≫ (image F f).functor.map
      (appIso (F.mapId a) x).inv) (cell_leftUnitor F x f)
    simpa [← cell_comp_assoc, cell_id, ← Functor.map_comp] using h.symm
  have h₃ : (pointComp F x (e.hom ≫ e.inv) f).inv ≫ cell F x (α_ e.hom e.inv f).hom ≫
      (pointComp F x e.hom (e.inv ≫ f)).hom =
        (image F f).functor.map (pointComp F x e.hom e.inv).hom ≫
          (pointComp F ((image F e.hom).functor.obj x) e.inv f).inv := by
    have h := congrArg ((image F f).functor.map (pointComp F x e.hom e.inv).hom ≫ · ≫
      (pointComp F x e.hom (e.inv ≫ f)).hom) (pointComp_associator_hom F x e.hom e.inv f)
    simpa [← Functor.map_comp_assoc] using h
  simp only [cell_comp, cell_whiskerLeft, cell_whiskerRight, Category.assoc, reassoc_of% h₂,
    reassoc_of% h₃] at h₁
  rw [← h₁]
  simp only [inverseIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  have h₄ : (image F f).functor.map ((image F e.inv).functor.map i.hom) ≫
      (pointComp F p e.inv f).inv = (pointComp F ((image F e.hom).functor.obj x) e.inv f).inv ≫
        (image F (e.inv ≫ f)).functor.map i.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, map_pointComp, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₄, map_cell, Iso.inv_hom_id_assoc]
  rfl

end Equivalence

section Unit

variable (B : SymMonBicat.{w₁, v₁, u₁})

/-- The left unitor of the unit object, as an equivalence. -/
def squareUnit : Bicategory.Equivalence
    (B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit)
    B.monoidal.tensorUnit.unit :=
  B.monoidal.tensorUnit.leftUnitor.appEquivalence B.monoidal.tensorUnit.unit

/-- The 1-cell from the unit object to its square that is inverse to the left unitor. -/
abbrev diagonal : B.monoidal.tensorUnit.unit ⟶
    B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit :=
  (squareUnit B).inv

variable {B}

/-- The square of the unit of a pseudomonoid is the unit. -/
theorem nonempty_union_one (P : BalancedPseudomonoid B) :
    Nonempty (union (diagonal B) P.one P.one ≫ P.mul ≅ P.one) := by
  let M := B.monoidal
  let I := M.tensorUnit.unit
  let t : M.tensorHom (𝟙 I) P.one ≫ M.tensorHom P.one (𝟙 P.carrier) ≅
      M.tensorHom (𝟙 I ≫ P.one) (P.one ≫ 𝟙 P.carrier) :=
    tensorator M.tensor (𝟙 I) P.one P.one (𝟙 P.carrier)
  let s : M.tensorHom P.one P.one ≅ M.tensorHom (𝟙 I) P.one ≫ M.tensorHom P.one (𝟙 P.carrier) :=
    M.tensorHomIso (λ_ P.one).symm (ρ_ P.one).symm ≪≫ t.symm
  let n : M.tensorHom (𝟙 I) P.one ≫ M.tensorUnit.lApp P.carrier ≅ M.tensorUnit.lApp I ≫ P.one :=
    M.tensorUnit.lNat P.one
  let c : diagonal B ≫ M.tensorUnit.lApp I ≅ 𝟙 I := (squareUnit B).counit
  exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso s P.mul ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ P.leftUnit ≪≫ n) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c P.one ≪≫ λ_ P.one⟩

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) {a b : B.carrier}

/-- The image of an exterior product with the generator under the left unitor. -/
def extUnit (x : (linear Z).obj a) :
    (image (linear Z) (B.monoidal.tensorUnit.lApp a)).functor.obj (ext Z (generator Z) x) ≅ x :=
  let γ : V.monoidal.tensorUnit.lApp ((linear Z).obj a) ≅
      V.monoidal.tensorHom Z.ι.hom (𝟙 _) ≫ tensorFunctor Z B.monoidal.tensorUnit.unit a ≫
        image (linear Z) (B.monoidal.tensorUnit.lApp a) := Z.γ a
  (image (linear Z) (B.monoidal.tensorUnit.lApp a)).functor.mapIso
      ((tensorFunctor Z _ a).functor.mapIso (V.box.mapPure Z.ι.hom (𝟙 _) V.unitObj x).symm) ≪≫
    (appIso γ (V.box.pure V.unitObj x)).symm ≪≫ V.leftPure x

/-- The exterior square of the generator is the value of the diagonal. -/
def diagonalIso : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) (diagonal B) :=
  inverseIso (linear Z) (squareUnit B) (extUnit Z (generator Z))

/-- The value of a union, read through the left unitor. -/
theorem unionValue_inverseCell (f : B.monoidal.tensorUnit.unit ⟶ a)
    (g : B.monoidal.tensorUnit.unit ⟶ b)
    {h : B.monoidal.tensorUnit.unit ⟶ B.monoidal.tensorObj a b}
    (σ : B.monoidal.tensorHom f g ⟶ (squareUnit B).hom ≫ h) :
    (unionValue Z (diagonalIso Z) f g).hom ≫
        cell (linear Z) (generator Z) (inverseCell (squareUnit B) σ) =
      (extMap Z f g (generator Z) (generator Z)).inv ≫ cell (linear Z) _ σ ≫
        (pointComp (linear Z) _ (squareUnit B).hom h).hom ≫
          (image (linear Z) h).functor.map (extUnit Z (generator Z)).hom := by
  rw [← map_inverseIso (linear Z) (squareUnit B) (extUnit Z (generator Z)) σ]
  simp [unionValue, diagonalIso]

end Unit

end StatementNotions.Functional
