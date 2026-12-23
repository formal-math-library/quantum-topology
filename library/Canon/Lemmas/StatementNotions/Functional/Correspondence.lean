/-
Corresponding morphisms to the values of two homomorphisms, carried along 1-cells.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Corresponding morphisms to values

Let `F` and `F'` be pseudofunctors to linear categories.  The image of a 1-cell out of an object
`o`, at a fixed object of `F o`, is its value.  A correspondence of an object of `F a` with one of
`F' a` identifies their morphisms to the values of all 1-cells `o ⟶ a`, naturally in the 1-cell.
It is carried along every 1-cell `a ⟶ b` with a right adjoint.

## Main definitions

* `StatementNotions.Functional.point`, `cell`, `pointComp`: the value of a 1-cell, the component of
  a 2-cell and the value of a composite.
* `StatementNotions.Functional.Correspondence`: corresponding objects.
* `StatementNotions.Functional.Correspondence.push`: their images correspond.

## Main results

* `Correspondence.push_map`: images of corresponding morphisms correspond.
* `Correspondence.push_cell`: 2-cells between left adjoints act on corresponding morphisms.
* `Correspondence.push_comp`: images under a composite.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

/-- An adjunction of linear categories as one of functors. -/
def functorAdjunction {k : Type w} [Field k] {C D : FinSemisimpleLinCat.{w, v, u} k} {f : C ⟶ D}
    {g : D ⟶ C} (adj : Bicategory.Adjunction f g) : f.functor ⊣ g.functor :=
  Adjunction.mkOfUnitCounit
    { unit := adj.unit
      counit := adj.counit
      left_triangle := by
        ext X
        have h : adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
          simpa [leftZigzag, bicategoricalComp] using adj.left_triangle
        exact (congrArg (fun t : 𝟙 C ≫ f ⟶ f ≫ 𝟙 D => NatTrans.app t X) h).trans
          (Category.comp_id _)
      right_triangle := by
        ext X
        have h : g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := by
          simpa [rightZigzag, bicategoricalComp] using adj.right_triangle
        exact (congrArg (fun t : g ≫ 𝟙 C ⟶ 𝟙 D ≫ g => NatTrans.app t X) h).trans
          (Category.comp_id _) }

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type w} [Field k]
  (F F' : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {o a b c : B}

/-- The image of a 1-cell, as a linear functor. -/
abbrev image (f : a ⟶ b) : F.obj a ⟶ F.obj b := F.map f

variable (p : F.obj o) (p' : F'.obj o)

/-- The value at `p` of the image of a 1-cell. -/
abbrev point (f : o ⟶ a) : F.obj a := (image F f).functor.obj p

/-- The component at `p` of the image of a 2-cell. -/
def cell {f f' : o ⟶ a} (η : f ⟶ f') : point F p f ⟶ point F p f' :=
  let t : image F f ⟶ image F f' := F.map₂ η
  NatTrans.app t p

/-- The value at `p` of the image of a composite. -/
def pointComp (f : o ⟶ a) (h : a ⟶ b) :
    point F p (f ≫ h) ≅ (image F h).functor.obj (point F p f) :=
  appIso (F.mapComp f h) p

@[reassoc]
theorem cell_comp {f f' f'' : o ⟶ a} (η : f ⟶ f') (θ : f' ⟶ f'') :
    cell F p (η ≫ θ) = cell F p η ≫ cell F p θ :=
  congrArg (fun t : image F f ⟶ image F f'' => NatTrans.app t p) (F.map₂_comp η θ)

theorem cell_id (f : o ⟶ a) : cell F p (𝟙 f) = 𝟙 _ :=
  congrArg (fun t : image F f ⟶ image F f => NatTrans.app t p) (F.map₂_id f)

theorem cell_whiskerRight {f f' : o ⟶ a} (η : f ⟶ f') (h : a ⟶ b) :
    cell F p (η ▷ h) = (pointComp F p f h).hom ≫ (image F h).functor.map (cell F p η) ≫
      (pointComp F p f' h).inv :=
  congrArg (fun t : image F (f ≫ h) ⟶ image F (f' ≫ h) => NatTrans.app t p)
    (F.map₂_whisker_right η h)

theorem cell_whiskerLeft (f : o ⟶ a) {h h' : a ⟶ b} (η : h ⟶ h') :
    cell F p (f ◁ η) = (pointComp F p f h).hom ≫ cell F (point F p f) η ≫
      (pointComp F p f h').inv :=
  congrArg (fun t : image F (f ≫ h) ⟶ image F (f ≫ h') => NatTrans.app t p)
    (F.map₂_whisker_left f η)

/-- The components of the image of a 2-cell are natural. -/
@[reassoc]
theorem map_cell {x y : F.obj a} (ψ : x ⟶ y) {h h' : a ⟶ b} (γ : h ⟶ h') :
    (image F h).functor.map ψ ≫ cell F y γ = cell F x γ ≫ (image F h').functor.map ψ :=
  let t : image F h ⟶ image F h' := F.map₂ γ
  NatTrans.naturality t ψ

theorem pointComp_associator (f : o ⟶ a) (h : a ⟶ b) (r : b ⟶ c) :
    cell F p (α_ f h r).inv ≫ (pointComp F p (f ≫ h) r).hom ≫
        (image F r).functor.map (pointComp F p f h).hom =
      (pointComp F p f (h ≫ r)).hom ≫ (pointComp F (point F p f) h r).hom := by
  refine Eq.trans ?_ (congrArg (fun t : image F (f ≫ h ≫ r) ⟶ image F f ≫ image F h ≫ image F r =>
    NatTrans.app t p) (F.mapComp_assoc_right_hom f h r)).symm
  exact congrArg (cell F p (α_ f h r).inv ≫ (pointComp F p (f ≫ h) r).hom ≫ ·)
    (Category.comp_id _).symm

/-- The comparison of composites is natural. -/
@[reassoc]
theorem map_pointComp {x y : F.obj a} (ψ : x ⟶ y) (h : a ⟶ b) (r : b ⟶ c) :
    (image F (h ≫ r)).functor.map ψ ≫ (pointComp F y h r).hom =
      (pointComp F x h r).hom ≫ (image F r).functor.map ((image F h).functor.map ψ) :=
  let t : image F (h ≫ r) ⟶ image F h ≫ image F r := (F.mapComp h r).hom
  NatTrans.naturality t ψ

/-- The comparison `1 ⟶ F 1` at the value of a 1-cell. -/
theorem mapId_inv_app (f : o ⟶ a) : (appIso (F.mapId a) (point F p f)).inv =
    cell F p (ρ_ f).inv ≫ (pointComp F p f (𝟙 a)).hom := by
  refine (congrArg (fun t : image F f ≫ 𝟙 (F.obj a) ⟶ image F f ≫ image F (𝟙 a) =>
    NatTrans.app t p) (F.whiskerLeft_mapId_inv f)).trans ?_
  exact Category.id_comp _

variable {F p} in
/-- The unit of the image of an adjunction at the value of a 1-cell. -/
theorem unit_app_point {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) (f : o ⟶ a) :
    (functorAdjunction (F.mapAdjunction adj)).unit.app (point F p f) =
      cell F p ((ρ_ f).inv ≫ f ◁ adj.unit ≫ (α_ f h r).inv) ≫ (pointComp F p (f ≫ h) r).hom ≫
        (image F r).functor.map (pointComp F p f h).hom := by
  have h₁ : (functorAdjunction (F.mapAdjunction adj)).unit.app (point F p f) =
      (appIso (F.mapId a) (point F p f)).inv ≫ cell F (point F p f) adj.unit ≫
        (pointComp F (point F p f) h r).hom := rfl
  rw [h₁, mapId_inv_app, cell_comp, cell_comp, cell_whiskerLeft]
  simp only [Category.assoc]
  rw [pointComp_associator]
  simp

theorem mapId_hom_app (f : o ⟶ a) : (appIso (F.mapId a) (point F p f)).hom =
    (pointComp F p f (𝟙 a)).inv ≫ cell F p (ρ_ f).hom := by
  rw [← cancel_epi (appIso (F.mapId a) (point F p f)).inv, Iso.inv_hom_id, mapId_inv_app]
  simp [← cell_comp, cell_id]

theorem pointComp_associator_hom (f : o ⟶ a) (h : a ⟶ b) (r : b ⟶ c) :
    (image F r).functor.map (pointComp F p f h).inv ≫ (pointComp F p (f ≫ h) r).inv ≫
        cell F p (α_ f h r).hom =
      (pointComp F (point F p f) h r).inv ≫ (pointComp F p f (h ≫ r)).inv := by
  rw [← cancel_epi (pointComp F (point F p f) h r).hom,
    ← cancel_epi (pointComp F p f (h ≫ r)).hom, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    ← Category.assoc, ← pointComp_associator]
  simp [← Functor.map_comp_assoc, ← cell_comp, cell_id]

variable {F p} in
/-- The counit of the image of an adjunction at the value of a 1-cell. -/
theorem counit_app_point {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) (g : o ⟶ b) :
    (functorAdjunction (F.mapAdjunction adj)).counit.app (point F p g) =
      (image F h).functor.map (pointComp F p g r).inv ≫ (pointComp F p (g ≫ r) h).inv ≫
        cell F p ((α_ g r h).hom ≫ g ◁ adj.counit ≫ (ρ_ g).hom) := by
  have h₁ : (functorAdjunction (F.mapAdjunction adj)).counit.app (point F p g) =
      (pointComp F (point F p g) r h).inv ≫ cell F (point F p g) adj.counit ≫
        (appIso (F.mapId b) (point F p g)).hom := rfl
  rw [h₁, mapId_hom_app, cell_comp, cell_comp, cell_whiskerLeft]
  have h₂ := congrArg (· ≫ (pointComp F p g (r ≫ h)).hom ≫ cell F (point F p g) adj.counit ≫
    (pointComp F p g (𝟙 b)).inv ≫ cell F p (ρ_ g).hom) (pointComp_associator_hom F p g r h)
  simpa using h₂.symm

/-- Morphisms from the image of an object under a left adjoint, as morphisms from the object. -/
def homPoint {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) (x : F.obj a)
    (g : o ⟶ b) : ((image F h).functor.obj x ⟶ point F p g) ≃ₗ[k] (x ⟶ point F p (g ≫ r)) where
  toFun φ := (functorAdjunction (F.mapAdjunction adj)).homEquiv _ _ φ ≫ (pointComp F p g r).inv
  invFun ψ := ((functorAdjunction (F.mapAdjunction adj)).homEquiv _ _).symm
    (ψ ≫ (pointComp F p g r).hom)
  left_inv φ := by simp
  right_inv ψ := by simp
  map_add' φ ψ := by simp [Adjunction.homEquiv_unit, (image F r).functor.map_add]
  map_smul' t φ := by simp [Adjunction.homEquiv_unit, (image F r).functor.map_smul]

theorem homPoint_comp_cell {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) {x : F.obj a}
    {g g' : o ⟶ b} (η : g ⟶ g') (φ : (image F h).functor.obj x ⟶ point F p g) :
    homPoint F p adj x g' (φ ≫ cell F p η) = homPoint F p adj x g φ ≫ cell F p (η ▷ r) := by
  simp [homPoint, cell_whiskerRight, Adjunction.homEquiv_unit]

theorem homPoint_map {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) {x : F.obj a}
    {f : o ⟶ a} (φ : x ⟶ point F p f) :
    homPoint F p adj x (f ≫ h) ((image F h).functor.map φ ≫ (pointComp F p f h).inv) =
      φ ≫ cell F p ((ρ_ f).inv ≫ f ◁ adj.unit ≫ (α_ f h r).inv) := by
  have h₁ := (functorAdjunction (F.mapAdjunction adj)).unit.naturality φ
  have h₂ : homPoint F p adj x (f ≫ h) ((image F h).functor.map φ ≫ (pointComp F p f h).inv) =
      ((functorAdjunction (F.mapAdjunction adj)).unit.app x ≫
        (image F r).functor.map ((image F h).functor.map φ)) ≫
          (image F r).functor.map (pointComp F p f h).inv ≫ (pointComp F p (f ≫ h) r).inv := by
    simp [homPoint, Adjunction.homEquiv_unit]
  rw [h₂]
  refine (congrArg (· ≫ _) h₁.symm).trans ?_
  refine (congrArg (fun t => (φ ≫ t) ≫ _) (unit_app_point adj f)).trans ?_
  simp [← Functor.map_comp_assoc]

/-- Isomorphisms between the morphisms from two objects to the values of all 1-cells, natural in
the 1-cell. -/
structure Correspondence (x : F.obj a) (x' : F'.obj a) where
  /-- The isomorphism at a 1-cell. -/
  equiv (f : o ⟶ a) : (x ⟶ point F p f) ≃ₗ[k] (x' ⟶ point F' p' f)
  equiv_cell {f f' : o ⟶ a} (η : f ⟶ f') (φ : x ⟶ point F p f) :
    equiv f' (φ ≫ cell F p η) = equiv f φ ≫ cell F' p' η

namespace Correspondence

variable {F F' p p'} {x : F.obj a} {x' : F'.obj a} (T : Correspondence F F' p p' x x')

/-- The isomorphisms for the images under a 1-cell with a right adjoint. -/
def push {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) :
    Correspondence F F' p p' ((image F h).functor.obj x) ((image F' h).functor.obj x') where
  equiv g := homPoint F p adj x g ≪≫ₗ T.equiv (g ≫ r) ≪≫ₗ (homPoint F' p' adj x' g).symm
  equiv_cell η φ := by
    simp only [LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_eq, homPoint_comp_cell, homPoint_comp_cell, T.equiv_cell,
      LinearEquiv.apply_symm_apply]

/-- The images of corresponding morphisms correspond. -/
theorem push_map {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) {f : o ⟶ a}
    (φ : x ⟶ point F p f) :
    (T.push adj).equiv (f ≫ h) ((image F h).functor.map φ ≫ (pointComp F p f h).inv) =
      (image F' h).functor.map (T.equiv f φ) ≫ (pointComp F' p' f h).inv := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine (congrArg (T.equiv ((f ≫ h) ≫ r)) (homPoint_map F p adj φ)).trans ?_
  exact (T.equiv_cell _ φ).trans (homPoint_map F' p' adj (T.equiv f φ)).symm

end Correspondence

/-- Every morphism from the image of an object under a left adjoint to the value of a 1-cell
factors through the image of a morphism from the object. -/
theorem exists_factor {h : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction h r) {x : F.obj a}
    {g : o ⟶ b} (φ : (image F h).functor.obj x ⟶ point F p g) :
    ∃ (f : o ⟶ a) (ψ : x ⟶ point F p f) (η : f ≫ h ⟶ g),
      φ = (image F h).functor.map ψ ≫ (pointComp F p f h).inv ≫ cell F p η := by
  refine ⟨g ≫ r, homPoint F p adj x g φ, (α_ g r h).hom ≫ g ◁ adj.counit ≫ (ρ_ g).hom, ?_⟩
  refine (LinearEquiv.symm_apply_apply (homPoint F p adj x g) φ).symm.trans ?_
  change ((functorAdjunction (F.mapAdjunction adj)).homEquiv _ _).symm
    (homPoint F p adj x g φ ≫ (pointComp F p g r).hom) = _
  rw [Adjunction.homEquiv_counit, counit_app_point]
  simp [← Functor.map_comp_assoc]

namespace Correspondence

variable {F F' p p'} {x : F.obj a} {x' : F'.obj a} (T : Correspondence F F' p p' x x')

/-- 2-cells between left adjoints act on corresponding morphisms by their images. -/
theorem push_cell {h h' : a ⟶ b} {r r' : b ⟶ a} (adj : Bicategory.Adjunction h r)
    (adj' : Bicategory.Adjunction h' r') (γ : h ⟶ h') {g : o ⟶ b}
    (φ : (image F h').functor.obj x ⟶ point F p g) :
    (T.push adj).equiv g (cell F x γ ≫ φ) = cell F' x' γ ≫ (T.push adj').equiv g φ := by
  obtain ⟨f, ψ, η, rfl⟩ := exists_factor F p adj' φ
  have h₁ : ∀ (E : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) (q : E.obj o) {y : E.obj a}
      (χ : y ⟶ point E q f), cell E y γ ≫ (image E h').functor.map χ ≫ (pointComp E q f h').inv ≫
        cell E q η = ((image E h).functor.map χ ≫ (pointComp E q f h).inv) ≫
          cell E q (f ◁ γ ≫ η) := fun E q y χ => by
    rw [← Category.assoc, ← map_cell, cell_comp, cell_whiskerLeft]
    simp
  rw [h₁, equiv_cell, push_map, ← h₁, ← Category.assoc ((image F h').functor.map ψ), equiv_cell,
    push_map, Category.assoc]

/-- The isomorphisms for the image under a composite. -/
theorem push_comp {h : a ⟶ b} {r : b ⟶ a} {l : b ⟶ c} {s : c ⟶ b} {t : c ⟶ a}
    (adj : Bicategory.Adjunction h r) (adj' : Bicategory.Adjunction l s)
    (adj'' : Bicategory.Adjunction (h ≫ l) t) {g : o ⟶ c}
    (φ : (image F l).functor.obj ((image F h).functor.obj x) ⟶ point F p g) :
    (T.push adj'').equiv g ((pointComp F x h l).hom ≫ φ) =
      (pointComp F' x' h l).hom ≫ ((T.push adj).push adj').equiv g φ := by
  obtain ⟨f, ψ, η, rfl⟩ := exists_factor F p adj' φ
  obtain ⟨f', ψ', η', rfl⟩ := exists_factor F p adj ψ
  have h₁ : ∀ (E : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) (q : E.obj o) {y : E.obj a}
      (χ : y ⟶ point E q f'), (pointComp E y h l).hom ≫ (image E l).functor.map
        (((image E h).functor.map χ ≫ (pointComp E q f' h).inv) ≫ cell E q η') ≫
          (pointComp E q f l).inv ≫ cell E q η =
      ((image E (h ≫ l)).functor.map χ ≫ (pointComp E q f' (h ≫ l)).inv) ≫
        cell E q ((α_ f' h l).inv ≫ η' ▷ l ≫ η) := fun E q y χ => by
    have h₂ : (pointComp E q f' (h ≫ l)).inv ≫ cell E q (α_ f' h l).inv =
        (pointComp E (point E q f') h l).hom ≫ (image E l).functor.map (pointComp E q f' h).inv ≫
          (pointComp E q (f' ≫ h) l).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← pointComp_associator]
      simp [← Functor.map_comp_assoc]
    simp only [cell_comp, cell_whiskerRight, Functor.map_comp, Category.assoc, reassoc_of% h₂,
      map_pointComp_assoc, Iso.inv_hom_id_assoc]
  have h₂ : ((T.push adj).push adj').equiv g ((image F l).functor.map ((image F h).functor.map ψ' ≫
      (pointComp F p f' h).inv ≫ cell F p η') ≫ (pointComp F p f l).inv ≫ cell F p η) =
        (image F' l).functor.map (((image F' h).functor.map (T.equiv f' ψ') ≫
          (pointComp F' p' f' h).inv) ≫ cell F' p' η') ≫ (pointComp F' p' f l).inv ≫
            cell F' p' η := by
    rw [← Category.assoc, equiv_cell, push_map, ← Category.assoc ((image F h).functor.map ψ'),
      equiv_cell, push_map, Category.assoc]
  have h₃ := h₁ F p ψ'
  rw [Category.assoc ((image F h).functor.map ψ')] at h₃
  rw [h₂, h₁, h₃, equiv_cell, push_map]

end Correspondence

end StatementNotions.Functional
