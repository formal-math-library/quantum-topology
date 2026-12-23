import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.CoconeReindex
import Mathlib.CategoryTheory.Products.Basic

/-!
# Cylinders of natural transformations

The two ends of the prism on a nerve mapped by an arrow of diagrams are the nerves of the source
and of the target, and a natural transformation constant on one end of such prisms gives there
the map of one arrow.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {K D : Type} [SmallCategory K] [SmallCategory D] {A B : K ⥤ D}

/-- The start of a cylinder of an arrow of diagrams is the source. -/
theorem ι₀_nerveCylinder_mk₁ (α : A ⟶ B) :
    SSet.ι₀ ≫ nerveCylinder.{u} K ≫ SSet.uliftFunctor.{u, 0}.map
        (nerveMap (Functor.uncurry.obj (ComposableArrows.mk₁ α))) =
      SSet.uliftFunctor.{u, 0}.map (nerveMap A) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine ULift.ext _ _ (CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_)
  exact Category.id_comp _

/-- The end of a cylinder of an arrow of diagrams is the target. -/
theorem ι₁_nerveCylinder_mk₁ (α : A ⟶ B) :
    SSet.ι₁ ≫ nerveCylinder.{u} K ≫ SSet.uliftFunctor.{u, 0}.map
        (nerveMap (Functor.uncurry.obj (ComposableArrows.mk₁ α))) =
      SSet.uliftFunctor.{u, 0}.map (nerveMap B) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine ULift.ext _ _ (CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_)
  exact Category.id_comp _

/-- The slice at `1` of an arrow of diagrams is the target. -/
theorem sectR_one_uncurry_mk₁ (α : A ⟶ B) :
    Prod.sectR (1 : Fin 2) K ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α) = B :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Category.id_comp _)

/-- An arrow of diagrams into a constant one, as a natural transformation of its cylinder to that
constant. -/
def mk₁ToConst {p : D} (α : A ⟶ (Functor.const K).obj p) :
    Functor.uncurry.obj (ComposableArrows.mk₁ α) ⟶ (Functor.const (Fin 2 × K)).obj p where
  app x :=
    match x with
    | (0, y) => α.app y
    | (1, _) => 𝟙 p
  naturality := fun ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩ ↦ by
    match i, j with
    | 0, 0 =>
      show (𝟙 _ ≫ A.map f) ≫ α.app y = α.app x ≫ 𝟙 p
      rw [Category.id_comp]
      exact α.naturality f
    | 0, 1 =>
      show (α.app x ≫ 𝟙 p) ≫ 𝟙 p = α.app x ≫ 𝟙 p
      rw [Category.comp_id]
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 =>
      show (𝟙 p ≫ 𝟙 p) ≫ 𝟙 p = 𝟙 p ≫ 𝟙 p
      rw [Category.comp_id]

theorem uncurry_mk₁_const {a b : D} (t : a ⟶ b) :
    Functor.uncurry.obj (ComposableArrows.mk₁
        ((Functor.const K).map t : (Functor.const K).obj a ⟶ (Functor.const K).obj b)) =
      CategoryTheory.Prod.fst (Fin 2) K ⋙ ComposableArrows.mk₁ t := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => exact heq_of_eq (Category.comp_id _)
    | 0, 1 => exact heq_of_eq (Category.comp_id _)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (Category.comp_id _)

/-- At an end where two diagrams on prisms are constant and a natural transformation between them
is one arrow, its prism is the nerve of that arrow. -/
theorem ι₁_whiskerRight_nerveCylinder_mk₁ {T T' : Fin 2 × K ⥤ D} (θ : T ⟶ T') {a b : D}
    (t : a ⟶ b) (hT : Prod.sectR (1 : Fin 2) K ⋙ T = (Functor.const K).obj a)
    (hT' : Prod.sectR (1 : Fin 2) K ⋙ T' = (Functor.const K).obj b)
    (ht : ∀ x, HEq (θ.app (1, x)) t) :
    SSet.ι₁ ▷ Δ[1] ≫ nerveCylinder.{u} K ▷ Δ[1] ≫ nerveCylinder (Fin 2 × K) ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (Functor.uncurry.obj (ComposableArrows.mk₁ θ))) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (⟨ComposableArrows.mk₁ t⟩ :
        (SSet.uliftFunctor.{u, 0}.obj (nerve D)) _⦋1⦌) := by
  have key : ∀ {A' B' : K ⥤ D} (θ' : A' ⟶ B'), A' = (Functor.const K).obj a →
      B' = (Functor.const K).obj b → (∀ x, HEq (θ'.app x) t) →
      Functor.uncurry.obj (ComposableArrows.mk₁ θ') =
        CategoryTheory.Prod.fst (Fin 2) K ⋙ ComposableArrows.mk₁ t := by
    rintro _ _ θ' rfl rfl h
    rw [show θ' = (Functor.const K).map t from NatTrans.ext (funext fun x ↦ eq_of_heq (h x)),
      uncurry_mk₁_const]
  have e : (𝟭 (Fin 2)).prod (Prod.sectR (1 : Fin 2) K) ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ θ) =
        CategoryTheory.Prod.fst (Fin 2) K ⋙ ComposableArrows.mk₁ t := by
    refine Eq.trans ?_ (key (Functor.whiskerLeft (Prod.sectR (1 : Fin 2) K) θ) hT hT' fun x ↦ ht x)
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
    · obtain ⟨i, x⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => rfl
  have hι : (SSet.ι₁ : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ _) ≫ nerveCylinder.{u} K =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (1 : Fin 2) K)) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine ULift.ext _ _ (CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_)
    rfl
  rw [← comp_whiskerRight_assoc, hι]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, ε⟩ ↦ ?_
  refine ULift.ext _ _ ?_
  show (Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv ε)).toFunctor σ.down ⋙
      (𝟭 (Fin 2)).prod (Prod.sectR (1 : Fin 2) K) ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ θ)) = _
  refine (congrArg (Functor.prod' (SimplexCategory.toCat.map
    (SSet.stdSimplex.objEquiv ε)).toFunctor σ.down ⋙ ·) e).trans ?_
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- At an end where a natural transformation of diagrams on prisms is an identity, its prism is
constant. -/
theorem ι₀_whiskerRight_nerveCylinder_mk₁ {T T' : Fin 2 × K ⥤ D} (θ : T ⟶ T')
    (hT : Prod.sectR (0 : Fin 2) K ⋙ T = Prod.sectR (0 : Fin 2) K ⋙ T')
    (hθ : ∀ x, HEq (θ.app (0, x)) (𝟙 (T.obj (0, x)))) :
    SSet.ι₀ ▷ Δ[1] ≫ nerveCylinder.{u} K ▷ Δ[1] ≫ nerveCylinder (Fin 2 × K) ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (Functor.uncurry.obj (ComposableArrows.mk₁ θ))) =
      fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (0 : Fin 2) K ⋙ T)) := by
  have key : ∀ {A' B' : K ⥤ D} (θ' : A' ⟶ B'), A' = B' → (∀ x, HEq (θ'.app x) (𝟙 (A'.obj x))) →
      Functor.uncurry.obj (ComposableArrows.mk₁ θ') = CategoryTheory.Prod.snd (Fin 2) K ⋙ A' := by
    rintro A' _ θ' rfl h
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
    · obtain ⟨i, x⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, x⟩ ⟨l, y⟩ ⟨h', f⟩
      match i, l with
      | 0, 0 => exact heq_of_eq (Category.id_comp _)
      | 0, 1 => exact heq_of_eq ((congrArg (· ≫ A'.map f) (eq_of_heq (h x))).trans
          (Category.id_comp _))
      | 1, 0 => exact absurd (leOfHom h' : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => exact heq_of_eq (Category.id_comp _)
  have e : (𝟭 (Fin 2)).prod (Prod.sectR (0 : Fin 2) K) ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ θ) =
        CategoryTheory.Prod.snd (Fin 2) K ⋙ Prod.sectR (0 : Fin 2) K ⋙ T := by
    refine Eq.trans ?_ (key (Functor.whiskerLeft (Prod.sectR (0 : Fin 2) K) θ) hT hθ)
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
    · obtain ⟨i, x⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => rfl
  have hι : (SSet.ι₀ : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ _) ≫ nerveCylinder.{u} K =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (0 : Fin 2) K)) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine ULift.ext _ _ (CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_)
    rfl
  rw [← comp_whiskerRight_assoc, hι]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, ε⟩ ↦ ?_
  refine ULift.ext _ _ ?_
  show (Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv ε)).toFunctor σ.down ⋙
      (𝟭 (Fin 2)).prod (Prod.sectR (0 : Fin 2) K) ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ θ)) = σ.down ⋙ Prod.sectR (0 : Fin 2) K ⋙ T
  refine (congrArg (Functor.prod' (SimplexCategory.toCat.map
    (SSet.stdSimplex.objEquiv ε)).toFunctor σ.down ⋙ ·) e).trans ?_
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end Canon
