/-
An indecomposable module category has no idempotent endomorphism of its identity module
functor but 0 and 1.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.Lemmas.TensorCat.LaxLineator
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Idempotents that commute with an action split a module category

Let `C` act on the left, additively in the morphisms of `M`, on a preadditive category `M` with
split idempotents and binary biproducts. An idempotent natural endomorphism `e` of the
identity functor of `M` which commutes with the action splits `M` into the objects fixed by `e`
and those killed by it, and gives an equivalence of module categories with the product of the
two. When `M` is indecomposable such an idempotent is `0` or `1`.

* `TensorCat.CentralIdempotent`: the idempotents.
* `TensorCat.CentralIdempotent.eq_zero_or_eq_id`: they are trivial when `M` is indecomposable.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- An idempotent natural endomorphism of the identity functor commuting with the action. -/
structure CentralIdempotent where
  /-- The components. -/
  app (n : M) : n ⟶ n
  /-- The components are natural. -/
  naturality {n n' : M} (f : n ⟶ n') : app n ≫ f = f ≫ app n'
  /-- The components are idempotent. -/
  idem (n : M) : app n ≫ app n = app n
  /-- The components commute with the action. -/
  comm (c : C) (n : M) : c ⊴ₗ app n = app (c ⊙ₗ n)

namespace CentralIdempotent

variable {C M}

/-- The objects fixed by the idempotent. -/
def fixed (e : CentralIdempotent C M) : ObjectProperty M := fun n => e.app n = 𝟙 n

/-- The action keeps the objects fixed by the idempotent. -/
theorem fixed_actionObj (e : CentralIdempotent C M) (c : C) {n : M} (hn : e.fixed n) :
    e.fixed (c ⊙ₗ n) := by
  change e.app (c ⊙ₗ n) = 𝟙 _
  rw [← e.comm, show e.app n = 𝟙 n from hn, actionHomRight_id]

/-- The action on the objects fixed by the idempotent. -/
@[instance_reducible]
def fixedAction (e : CentralIdempotent C M) :
    MonoidalLeftAction C e.fixed.FullSubcategory where
  actionObj c n := ⟨c ⊙ₗ n.obj, e.fixed_actionObj c n.property⟩
  actionHomLeft f n := ObjectProperty.homMk (f ⊵ₗ n.obj)
  actionHomRight c _ _ g := ObjectProperty.homMk (c ⊴ₗ g.hom)
  actionHom f g := ObjectProperty.homMk (f ⊙ₗₘ g.hom)
  actionAssocIso c c' n := e.fixed.isoMk (αₗ c c' n.obj)
  actionUnitIso n := e.fixed.isoMk (λₗ n.obj)
  actionHom_def f g := ObjectProperty.hom_ext _ (actionHom_def f g.hom)
  actionHomRight_id c n := ObjectProperty.hom_ext _ (actionHomRight_id c n.obj)
  id_actionHomLeft c n := ObjectProperty.hom_ext _ (id_actionHomLeft c n.obj)
  actionHom_comp f₁ f₂ g₁ g₂ := ObjectProperty.hom_ext _ (actionHom_comp f₁ f₂ g₁.hom g₂.hom)
  actionAssocIso_hom_naturality f g h :=
    ObjectProperty.hom_ext _ (actionAssocIso_hom_naturality f g h.hom)
  actionUnitIso_hom_naturality f :=
    ObjectProperty.hom_ext _ (actionUnitIso_hom_naturality f.hom)
  whiskerLeft_actionHomLeft c _ _ f n :=
    ObjectProperty.hom_ext _ (whiskerLeft_actionHomLeft c f n.obj)
  whiskerRight_actionHomLeft c f n :=
    ObjectProperty.hom_ext _ (whiskerRight_actionHomLeft c f n.obj)
  associator_actionHom c₁ c₂ c₃ n :=
    ObjectProperty.hom_ext _ (associator_actionHom c₁ c₂ c₃ n.obj)
  leftUnitor_actionHom c n := ObjectProperty.hom_ext _ (leftUnitor_actionHom c n.obj)
  rightUnitor_actionHom c n := ObjectProperty.hom_ext _ (rightUnitor_actionHom c n.obj)

attribute [local instance] fixedAction

variable [IsIdempotentComplete M] (e : CentralIdempotent C M)

/-- The image of the idempotent at `n`. -/
noncomputable def image (n : M) : M :=
  (IsIdempotentComplete.idempotents_split n (e.app n) (e.idem n)).choose

/-- The inclusion of the image. -/
noncomputable def imageι (n : M) : e.image n ⟶ n :=
  (IsIdempotentComplete.idempotents_split n (e.app n) (e.idem n)).choose_spec.choose

/-- The projection on the image. -/
noncomputable def imageπ (n : M) : n ⟶ e.image n :=
  (IsIdempotentComplete.idempotents_split n (e.app n) (e.idem n)).choose_spec.choose_spec.choose

/-- The projection retracts the inclusion. -/
@[reassoc]
theorem imageι_imageπ (n : M) : e.imageι n ≫ e.imageπ n = 𝟙 (e.image n) :=
  (IsIdempotentComplete.idempotents_split n (e.app n)
    (e.idem n)).choose_spec.choose_spec.choose_spec.1

/-- The composite of the projection and the inclusion is the idempotent. -/
@[reassoc]
theorem imageπ_imageι (n : M) : e.imageπ n ≫ e.imageι n = e.app n :=
  (IsIdempotentComplete.idempotents_split n (e.app n)
    (e.idem n)).choose_spec.choose_spec.choose_spec.2

/-- The idempotent is the identity after the inclusion. -/
@[reassoc]
theorem imageι_app (n : M) : e.imageι n ≫ e.app n = e.imageι n := by
  rw [← imageπ_imageι, imageι_imageπ_assoc]

/-- The idempotent is the identity before the projection. -/
@[reassoc]
theorem app_imageπ (n : M) : e.app n ≫ e.imageπ n = e.imageπ n := by
  rw [← imageπ_imageι, Category.assoc, imageι_imageπ, Category.comp_id]

/-- The idempotent fixes its image. -/
theorem fixed_image (n : M) : e.fixed (e.image n) := by
  change e.app _ = _
  rw [← Category.comp_id (e.app (e.image n)), ← imageι_imageπ, ← Category.assoc, e.naturality,
    imageι_app, imageι_imageπ]

/-- The projection of `M` onto the objects fixed by the idempotent. -/
noncomputable def project : M ⥤ e.fixed.FullSubcategory where
  obj n := ⟨e.image n, e.fixed_image n⟩
  map {n n'} f := ObjectProperty.homMk (e.imageι n ≫ f ≫ e.imageπ n')
  map_id n := ObjectProperty.hom_ext _ (by
    change e.imageι n ≫ 𝟙 n ≫ e.imageπ n = 𝟙 _
    rw [Category.id_comp, imageι_imageπ])
  map_comp {n₁ n₂ n₃} f g := ObjectProperty.hom_ext _ (by
    change e.imageι n₁ ≫ (f ≫ g) ≫ e.imageπ n₃ =
      (e.imageι n₁ ≫ f ≫ e.imageπ n₂) ≫ e.imageι n₂ ≫ g ≫ e.imageπ n₃
    simp only [Category.assoc, imageπ_imageι_assoc]
    rw [← Category.assoc f (e.app n₂), ← e.naturality]
    simp only [Category.assoc, imageι_app_assoc])

/-- The lineator of the projection. -/
noncomputable def projectLineator (c : C) (n : M) :
    c ⊙ₗ e.project.obj n ≅ e.project.obj (c ⊙ₗ n) :=
  e.fixed.isoMk
    { hom := c ⊴ₗ e.imageι n ≫ e.imageπ (c ⊙ₗ n)
      inv := e.imageι (c ⊙ₗ n) ≫ c ⊴ₗ e.imageπ n
      hom_inv_id := by
        change (c ⊴ₗ e.imageι n ≫ e.imageπ (c ⊙ₗ n)) ≫ e.imageι (c ⊙ₗ n) ≫ c ⊴ₗ e.imageπ n =
          𝟙 (c ⊙ₗ e.image n)
        rw [Category.assoc, imageπ_imageι_assoc, ← e.comm, ← actionHomRight_comp,
          ← actionHomRight_comp, app_imageπ, imageι_imageπ, actionHomRight_id]
      inv_hom_id := by
        change (e.imageι (c ⊙ₗ n) ≫ c ⊴ₗ e.imageπ n) ≫ c ⊴ₗ e.imageι n ≫ e.imageπ (c ⊙ₗ n) =
          𝟙 (e.image (c ⊙ₗ n))
        rw [Category.assoc, ← actionHomRight_comp_assoc, imageπ_imageι, e.comm, app_imageπ,
          imageι_imageπ] }

/-- The projection is a module functor. -/
@[instance_reducible]
noncomputable def projectLeftLinear : e.project.LeftLinear C :=
  leftLinearOfLaxLineator e.project e.projectLineator
    (fun {c c'} f n => ObjectProperty.hom_ext _ (by
      change f ⊵ₗ e.image n ≫ c' ⊴ₗ e.imageι n ≫ e.imageπ (c' ⊙ₗ n) =
        (c ⊴ₗ e.imageι n ≫ e.imageπ (c ⊙ₗ n)) ≫
          e.imageι (c ⊙ₗ n) ≫ f ⊵ₗ n ≫ e.imageπ (c' ⊙ₗ n)
      simp only [Category.assoc, imageπ_imageι_assoc]
      rw [← Category.assoc (e.app _), e.naturality, Category.assoc, app_imageπ,
        action_exchange_assoc]))
    (fun c {n n'} g => ObjectProperty.hom_ext _ (by
      change c ⊴ₗ (e.imageι n ≫ g ≫ e.imageπ n') ≫ c ⊴ₗ e.imageι n' ≫ e.imageπ (c ⊙ₗ n') =
        (c ⊴ₗ e.imageι n ≫ e.imageπ (c ⊙ₗ n)) ≫
          e.imageι (c ⊙ₗ n) ≫ c ⊴ₗ g ≫ e.imageπ (c ⊙ₗ n')
      simp only [Category.assoc, imageπ_imageι_assoc, ← actionHomRight_comp_assoc,
        imageπ_imageι]
      rw [← Category.assoc (e.app _), e.naturality, Category.assoc, app_imageπ]
      simp only [actionHomRight_comp, Category.assoc, e.comm, app_imageπ]))
    (fun c c' n => ObjectProperty.hom_ext _ (by
      change ((c ⊗ c') ⊴ₗ e.imageι n ≫ e.imageπ ((c ⊗ c') ⊙ₗ n)) ≫
          e.imageι ((c ⊗ c') ⊙ₗ n) ≫ (αₗ c c' n).hom ≫ e.imageπ (c ⊙ₗ c' ⊙ₗ n) =
        (αₗ c c' (e.image n)).hom ≫ c ⊴ₗ (c' ⊴ₗ e.imageι n ≫ e.imageπ (c' ⊙ₗ n)) ≫
          c ⊴ₗ e.imageι (c' ⊙ₗ n) ≫ e.imageπ (c ⊙ₗ c' ⊙ₗ n)
      simp only [Category.assoc, imageπ_imageι_assoc, actionHomRight_comp]
      rw [← Category.assoc (e.app _), e.naturality, Category.assoc, app_imageπ,
        ← actionHomRight_comp_assoc (f := e.imageπ _), imageπ_imageι, e.comm, app_imageπ,
        tensor_actionHomRight]
      simp))
    (fun n => ObjectProperty.hom_ext _ (by
      change (λₗ (e.image n)).hom =
        (𝟙_ C ⊴ₗ e.imageι n ≫ e.imageπ (𝟙_ C ⊙ₗ n)) ≫
          e.imageι (𝟙_ C ⊙ₗ n) ≫ (λₗ n).hom ≫ e.imageπ n
      simp only [Category.assoc, imageπ_imageι_assoc]
      rw [← Category.assoc (e.app _), e.naturality, Category.assoc, app_imageπ,
        ← Category.assoc, ← actionUnitIso_hom_naturality, Category.assoc, imageι_imageπ,
        Category.comp_id]))

section Complement

variable [Preadditive M]
  (hadd : ∀ (c : C) {n n' : M} (f g : n ⟶ n'), c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g)

/-- The complementary idempotent. -/
def compl : CentralIdempotent C M where
  app n := 𝟙 n - e.app n
  naturality f := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      e.naturality]
  idem n := by
    simp [e.idem]
  comm c n := by
    refine ((AddMonoidHom.mk' (fun f : n ⟶ n => c ⊴ₗ f) (hadd c)).map_sub (𝟙 n)
      (e.app n)).trans ?_
    change c ⊴ₗ 𝟙 n - c ⊴ₗ e.app n = _
    rw [actionHomRight_id, e.comm]

omit [IsIdempotentComplete M] in
/-- A morphism from an object fixed by an idempotent to one fixed by its complement is zero. -/
theorem hom_fixed_compl_eq_zero {p q : M} (hp : e.fixed p) (hq : (e.compl hadd).fixed q)
    (f : p ⟶ q) : f = 0 := by
  have hq' : e.app q = 0 := by
    have h : 𝟙 q - e.app q = 𝟙 q := hq
    simpa using h
  have := e.naturality f
  rw [show e.app p = 𝟙 p from hp, Category.id_comp, hq', comp_zero] at this
  exact this

omit [IsIdempotentComplete M] in
/-- A morphism from an object fixed by the complement to one fixed by the idempotent is
zero. -/
theorem hom_compl_fixed_eq_zero {p q : M} (hp : e.fixed p) (hq : (e.compl hadd).fixed q)
    (f : q ⟶ p) : f = 0 := by
  have hq' : e.app q = 0 := by
    have h : 𝟙 q - e.app q = 𝟙 q := hq
    simpa using h
  have := e.naturality f
  rw [show e.app p = 𝟙 p from hp, Category.comp_id, hq', zero_comp] at this
  exact this.symm

variable [HasBinaryBiproducts M]

/-- The functor to the two summands is an equivalence. -/
theorem isEquivalence_project_prod :
    (e.project.prod' (e.compl hadd).project).IsEquivalence := by
  let e' := e.compl hadd
  have hsum : ∀ n, e.imageπ n ≫ e.imageι n + e'.imageπ n ≫ e'.imageι n = 𝟙 n := fun n => by
    rw [imageπ_imageι, imageπ_imageι]
    exact add_sub_cancel _ _
  have hfaith : (e.project.prod' e'.project).Faithful := ⟨fun {n n'} f g h => by
    have h1 : e.imageι n ≫ f ≫ e.imageπ n' = e.imageι n ≫ g ≫ e.imageπ n' :=
      congrArg (fun t : e.project.obj n ⟶ e.project.obj n' => t.hom) (congrArg _root_.Prod.fst h)
    have h2 : e'.imageι n ≫ f ≫ e'.imageπ n' = e'.imageι n ≫ g ≫ e'.imageπ n' :=
      congrArg (fun t : e'.project.obj n ⟶ e'.project.obj n' => t.hom) (congrArg _root_.Prod.snd h)
    have key : ∀ (e₀ : CentralIdempotent C M) (x : n ⟶ n'),
        e₀.imageπ n ≫ (e₀.imageι n ≫ x ≫ e₀.imageπ n') ≫ e₀.imageι n' = e₀.app n ≫ x := by
      intro e₀ x
      simp only [Category.assoc, imageπ_imageι, imageπ_imageι_assoc]
      rw [← e₀.naturality, ← Category.assoc, e₀.idem]
    calc f = e.app n ≫ f + e'.app n ≫ f := by
          rw [← Preadditive.add_comp, ← imageπ_imageι, ← imageπ_imageι, hsum, Category.id_comp]
      _ = e.app n ≫ g + e'.app n ≫ g := by rw [← key e f, ← key e' f, h1, h2, key, key]
      _ = g := by
          rw [← Preadditive.add_comp, ← imageπ_imageι, ← imageπ_imageι, hsum, Category.id_comp]⟩
  have hfull : (e.project.prod' e'.project).Full := ⟨fun {n n'} φ => by
    refine ⟨e.imageπ n ≫ φ.1.hom ≫ e.imageι n' + e'.imageπ n ≫ φ.2.hom ≫ e'.imageι n',
      Prod.hom_ext (ObjectProperty.hom_ext _ ?_) (ObjectProperty.hom_ext _ ?_)⟩
    · change e.imageι n ≫ (_ + _) ≫ e.imageπ n' = φ.1.hom
      have h0 : e.imageι n ≫ e'.imageπ n = 0 :=
        e.hom_fixed_compl_eq_zero hadd (e.fixed_image n) (e'.fixed_image n) _
      rw [Preadditive.add_comp, Preadditive.comp_add]
      simp only [Category.assoc, imageι_imageπ_assoc, reassoc_of% h0, zero_comp, add_zero]
      exact (Category.assoc _ _ _).trans
        ((congrArg (φ.1.hom ≫ ·) (e.imageι_imageπ n')).trans (Category.comp_id _))
    · change e'.imageι n ≫ (_ + _) ≫ e'.imageπ n' = φ.2.hom
      have h0 : e'.imageι n ≫ e.imageπ n = 0 :=
        e.hom_compl_fixed_eq_zero hadd (e.fixed_image n) (e'.fixed_image n) _
      rw [Preadditive.add_comp, Preadditive.comp_add]
      simp only [Category.assoc, imageι_imageπ_assoc, reassoc_of% h0, zero_comp, zero_add]
      exact (Category.assoc _ _ _).trans
        ((congrArg (φ.2.hom ≫ ·) (e'.imageι_imageπ n')).trans (Category.comp_id _))⟩
  have hess : (e.project.prod' e'.project).EssSurj := ⟨fun ⟨p, q⟩ => by
    let n := p.obj ⊞ q.obj
    have hfst : e.app n = biprod.fst ≫ biprod.inl := by
      have h0 : e.app q.obj = 0 := by
        have h : 𝟙 q.obj - e.app q.obj = 𝟙 q.obj := q.property
        simpa using h
      calc e.app n = e.app n ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
            rw [biprod.total, Category.comp_id]
        _ = _ := by
            rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, e.naturality,
              e.naturality, show e.app p.obj = 𝟙 p.obj from p.property, h0]
            simp
    have hsnd : e'.app n = biprod.snd ≫ biprod.inr := by
      change 𝟙 n - e.app n = _
      rw [hfst, ← biprod.total, add_sub_cancel_left]
    let i₁ : (e.project.prod' e'.project).obj n ≅ (p, q) :=
      { hom := (ObjectProperty.homMk (e.imageι n ≫ biprod.fst),
          ObjectProperty.homMk (e'.imageι n ≫ biprod.snd))
        inv := (ObjectProperty.homMk (biprod.inl ≫ e.imageπ n),
          ObjectProperty.homMk (biprod.inr ≫ e'.imageπ n))
        hom_inv_id := Prod.hom_ext (ObjectProperty.hom_ext _ (by
            change (e.imageι n ≫ biprod.fst) ≫ biprod.inl ≫ e.imageπ n = 𝟙 (e.image n)
            rw [Category.assoc, ← reassoc_of% hfst, app_imageπ, imageι_imageπ]))
          (ObjectProperty.hom_ext _ (by
            change (e'.imageι n ≫ biprod.snd) ≫ biprod.inr ≫ e'.imageπ n = 𝟙 (e'.image n)
            rw [Category.assoc, ← reassoc_of% hsnd, app_imageπ, imageι_imageπ]))
        inv_hom_id := Prod.hom_ext (ObjectProperty.hom_ext _ (by
            change (biprod.inl ≫ e.imageπ n) ≫ e.imageι n ≫ biprod.fst = 𝟙 p.obj
            rw [Category.assoc, imageπ_imageι_assoc, hfst]
            simp))
          (ObjectProperty.hom_ext _ (by
            change (biprod.inr ≫ e'.imageπ n) ≫ e'.imageι n ≫ biprod.snd = 𝟙 q.obj
            rw [Category.assoc, imageπ_imageι_assoc, hsnd]
            simp)) }
    exact ⟨n, ⟨i₁⟩⟩⟩
  exact { }

include hadd in
/-- A central idempotent of an indecomposable module category is `0` or `1`. -/
theorem eq_zero_or_eq_id (hM : IsIndecomposableModuleCategory C M) :
    (∀ n, e.app n = 0) ∨ ∀ n, e.app n = 𝟙 n := by
  have := e.isEquivalence_project_prod hadd
  let _ := e.projectLeftLinear
  let _ := (e.compl hadd).projectLeftLinear
  let F := e.project.prod' (e.compl hadd).project
  let _ : F.LeftLinear C :=
    leftLinearOfLaxLineator F
      (fun c n => Iso.prod (e.projectLineator c n) ((e.compl hadd).projectLineator c n))
      (fun f n => Prod.hom_ext (Functor.LaxLeftLinear.μₗ_naturality_left e.project f n)
        (Functor.LaxLeftLinear.μₗ_naturality_left (e.compl hadd).project f n))
      (fun c _ _ g => Prod.hom_ext (Functor.LaxLeftLinear.μₗ_naturality_right e.project c g)
        (Functor.LaxLeftLinear.μₗ_naturality_right (e.compl hadd).project c g))
      (fun c c' n => Prod.hom_ext (Functor.LaxLeftLinear.μₗ_associativity e.project c c' n)
        (Functor.LaxLeftLinear.μₗ_associativity (e.compl hadd).project c c' n))
      (fun n => Prod.hom_ext (Functor.LaxLeftLinear.μₗ_unitality e.project n)
        (Functor.LaxLeftLinear.μₗ_unitality (e.compl hadd).project n))
  rcases hM.2 e.fixed.FullSubcategory (e.compl hadd).fixed.FullSubcategory F with h | h
  · refine Or.inl fun n => ?_
    have h0 : (𝟙 (e.image n) : e.image n ⟶ e.image n) = 0 :=
      congrArg (fun t : e.project.obj n ⟶ e.project.obj n => t.hom) ((h (e.project.obj n)).eq_of_src
        (𝟙 (e.project.obj n)) (ObjectProperty.homMk 0))
    rw [← imageπ_imageι, ← Category.id_comp (e.imageι n), h0, zero_comp, comp_zero]
  · refine Or.inr fun n => ?_
    have h0 : (𝟙 ((e.compl hadd).image n) : (e.compl hadd).image n ⟶ _) = 0 :=
      congrArg (fun t : (e.compl hadd).project.obj n ⟶ (e.compl hadd).project.obj n => t.hom)
        ((h ((e.compl hadd).project.obj n)).eq_of_src
        (𝟙 ((e.compl hadd).project.obj n)) (ObjectProperty.homMk 0))
    have h1 : (e.compl hadd).app n = 0 := by
      rw [← imageπ_imageι, ← Category.id_comp ((e.compl hadd).imageι n), h0, zero_comp, comp_zero]
    exact (sub_eq_zero.1 h1).symm

end Complement

end CentralIdempotent

end TensorCat
