/-
The free module functor on an object of a module category: the functor `m ↦ Hom(d, m) ⊙ₗ n` and its
universal property.
-/
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.Lemmas.PrTensor.InternalHomAction
import Canon.TensorCat.BimoduleBalanced

/-!
# Free module functors

Let `A` be a monoidal category that acts on `M` and on `N`, and let `d` be an object of `M` for
which the functor `- ⊙ₗ d` has a right adjoint `R`, the internal homomorphisms out of `d`.  If `R`
commutes with the action of `A`, then for every object `n` of `N` the functor `m ↦ R m ⊙ₗ n` is a
module functor from `M` to `N`, and it is free: the module transformations from it to a module
functor `G` are the morphisms `n ⟶ G d`.

* `Published5.homTensor R n`: the functor `m ↦ R m ⊙ₗ n`.
* `Published5.homTensorLeftLinear`: it is a module functor.
* `Published5.homTensorUnit`: the universal morphism `n ⟶ R d ⊙ₗ n`.
* `Published5.homTensorDesc f`: the transformation given by a morphism `f : n ⟶ G d`.
* `Published5.homTensorUnit_homTensorDesc`, `Published5.isLeftModuleTransformation_homTensorDesc`,
  `Published5.eq_homTensorDesc`: the universal property.
-/

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction PrTensorLemmas

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Free

variable {A : Type*} [Category A] [MonoidalCategory A] {M : Type*} [Category M]
  [MonoidalLeftAction A M] {N : Type*} [Category N] [MonoidalLeftAction A N]
  {d : M} {R : M ⥤ A} (adj : (curriedAction A M).flip.obj d ⊣ R)

/-- The functor `m ↦ R m ⊙ₗ n`. -/
abbrev homTensor (R : M ⥤ A) (n : N) : M ⥤ N :=
  R ⋙ (curriedAction A N).flip.obj n

variable [∀ b m, IsIso (actionHomComparison adj b m)]

/-- The isomorphism `R (b ⊙ₗ m) ⊙ₗ n ≅ b ⊙ₗ R m ⊙ₗ n`. -/
@[simps]
noncomputable def homTensorLineator (n : N) (b : A) (m : M) :
    R.obj (b ⊙ₗ m) ⊙ₗ n ≅ b ⊙ₗ R.obj m ⊙ₗ n where
  hom := inv (actionHomComparison adj b m) ⊵ₗ n ≫ (αₗ b (R.obj m) n).hom
  inv := (αₗ b (R.obj m) n).inv ≫ actionHomComparison adj b m ⊵ₗ n
  hom_inv_id := by simp [← comp_actionHomLeft]
  inv_hom_id := by simp [← comp_actionHomLeft_assoc]

/-- The functor `m ↦ R m ⊙ₗ n` is a module functor. -/
@[reducible]
noncomputable def homTensorLeftLinear (n : N) : (homTensor R n).LeftLinear A :=
  TensorCat.leftLinearOfLineator _ (fun b m => homTensorLineator adj n b m)
    (fun {b b'} f m => by
      have h := actionHomComparison_naturality adj f (𝟙 m)
      rw [R.map_id, MonoidalCategory.tensorHom_id, actionHom_id] at h
      have h' : R.map (f ⊵ₗ m) ≫ inv (actionHomComparison adj b' m) =
          inv (actionHomComparison adj b m) ≫ f ▷ R.obj m := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, h]
      have h'' := congrArg (fun t => t ⊵ₗ n) h'
      simp only [comp_actionHomLeft] at h''
      change R.map (f ⊵ₗ m) ⊵ₗ n ≫ (homTensorLineator adj n b' m).hom =
        (homTensorLineator adj n b m).hom ≫ f ⊵ₗ (R.obj m ⊙ₗ n)
      simp [reassoc_of% h''])
    (fun b {m m'} f => by
      have h := actionHomComparison_naturality adj (𝟙 b) f
      rw [MonoidalCategory.id_tensorHom, id_actionHom] at h
      have h' : R.map (b ⊴ₗ f) ≫ inv (actionHomComparison adj b m') =
          inv (actionHomComparison adj b m) ≫ b ◁ R.map f := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, h]
      have h'' := congrArg (fun t => t ⊵ₗ n) h'
      simp only [comp_actionHomLeft] at h''
      change R.map (b ⊴ₗ f) ⊵ₗ n ≫ (homTensorLineator adj n b m').hom =
        (homTensorLineator adj n b m).hom ≫ b ⊴ₗ (R.map f ⊵ₗ n)
      simp [reassoc_of% h''])
    (fun b b' m => by
      have h := actionHomComparison_tensor adj b b' m
      have h' : R.map (αₗ b b' m).hom ≫ inv (actionHomComparison adj b (b' ⊙ₗ m)) ≫
          b ◁ inv (actionHomComparison adj b' m) =
          inv (actionHomComparison adj (b ⊗ b') m) ≫ (α_ b b' (R.obj m)).hom := by
        rw [IsIso.eq_inv_comp, reassoc_of% h]
        simp
      have h'' := congrArg (fun t => t ⊵ₗ n) h'
      simp only [comp_actionHomLeft] at h''
      change (homTensorLineator adj n (b ⊗ b') m).hom ≫ (αₗ b b' (R.obj m ⊙ₗ n)).hom =
        R.map (αₗ b b' m).hom ⊵ₗ n ≫ (homTensorLineator adj n b (b' ⊙ₗ m)).hom ≫
          b ⊴ₗ (homTensorLineator adj n b' m).hom
      have h₃ : (αₗ b (R.obj (b' ⊙ₗ m)) n).hom ≫
          b ⊴ₗ inv (actionHomComparison adj b' m) ⊵ₗ n =
            (b ◁ inv (actionHomComparison adj b' m)) ⊵ₗ n ≫ (αₗ b (b' ⊗ R.obj m) n).hom := by
        simp
      simp only [homTensorLineator_hom, Category.assoc, actionHomRight_comp]
      rw [reassoc_of% h₃, reassoc_of% h'', associator_actionHom])
    (fun m => by
      have h := actionHomComparison_unit adj m
      have h' : inv (actionHomComparison adj (𝟙_ A) m) ≫ (λ_ (R.obj m)).hom = R.map (λₗ m).hom := by
        rw [IsIso.inv_comp_eq, h]
      have h'' := congrArg (fun t => t ⊵ₗ n) h'
      simp only [comp_actionHomLeft] at h''
      change (homTensorLineator adj n (𝟙_ A) m).hom ≫ (λₗ (R.obj m ⊙ₗ n)).hom =
        R.map (λₗ m).hom ⊵ₗ n
      simp [← h''])

omit [∀ b m, IsIso (actionHomComparison adj b m)] in
/-- The identity of `d`, as a morphism from the unit object to the internal endomorphisms. -/
def unitHom : 𝟙_ A ⟶ R.obj d :=
  adj.homEquiv (𝟙_ A) d (λₗ d).hom

omit [∀ b m, IsIso (actionHomComparison adj b m)] in
/-- The universal morphism `n ⟶ R d ⊙ₗ n`. -/
def homTensorUnit (n : N) : n ⟶ R.obj d ⊙ₗ n :=
  (λₗ n).inv ≫ unitHom adj ⊵ₗ n

omit [∀ b m, IsIso (actionHomComparison adj b m)] in
/-- Evaluating the identity of `d`. -/
theorem unitHom_actionEval :
    unitHom adj ⊵ₗ d ≫ actionEval adj d = (λₗ d).hom :=
  (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)

variable {G : M ⥤ N} [G.LeftLinear A]

omit [∀ b m, IsIso (actionHomComparison adj b m)] in
/-- The transformation `R m ⊙ₗ n ⟶ G m` given by a morphism `n ⟶ G d`. -/
@[simps]
noncomputable def homTensorDesc {n : N} (f : n ⟶ G.obj d) : homTensor R n ⟶ G where
  app m := R.obj m ⊴ₗ f ≫ μₗ G (R.obj m) d ≫ G.map (actionEval adj m)
  naturality m m' g := by
    change R.map g ⊵ₗ n ≫ R.obj m' ⊴ₗ f ≫ μₗ G (R.obj m') d ≫ G.map (actionEval adj m') =
      (R.obj m ⊴ₗ f ≫ μₗ G (R.obj m) d ≫ G.map (actionEval adj m)) ≫ G.map g
    rw [← action_exchange_assoc, Category.assoc, Category.assoc, ← G.map_comp, ← map_counit,
      G.map_comp, μₗ_naturality_left_assoc]

omit [∀ b m, IsIso (actionHomComparison adj b m)] in
/-- The transformation given by `f : n ⟶ G d` has the value `f` on the universal morphism. -/
theorem homTensorUnit_homTensorDesc {n : N} (f : n ⟶ G.obj d) :
    homTensorUnit adj n ≫ (homTensorDesc adj f).app d = f := by
  change ((λₗ n).inv ≫ unitHom adj ⊵ₗ n) ≫
    R.obj d ⊴ₗ f ≫ μₗ G (R.obj d) d ≫ G.map (actionEval adj d) = f
  rw [Category.assoc, ← action_exchange_assoc, μₗ_naturality_left_assoc, ← G.map_comp,
    unitHom_actionEval, ← μₗ_unitality, ← actionUnitIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- The transformation given by `f : n ⟶ G d` is a module transformation. -/
theorem isLeftModuleTransformation_homTensorDesc {n : N} (f : n ⟶ G.obj d) :
    letI := homTensorLeftLinear adj n
    (homTensorDesc adj f).IsLeftModuleTransformation A := by
  intro b m
  change (homTensorLineator adj n b m).hom ≫
      b ⊴ₗ (R.obj m ⊴ₗ f ≫ μₗ G (R.obj m) d ≫ G.map (actionEval adj m)) =
    (R.obj (b ⊙ₗ m) ⊴ₗ f ≫ μₗ G (R.obj (b ⊙ₗ m)) d ≫ G.map (actionEval adj (b ⊙ₗ m))) ≫ δₗ G b m
  rw [← cancel_epi (actionHomComparison adj b m ⊵ₗ n)]
  have h₁ : actionHomComparison adj b m ⊵ₗ n ≫ (homTensorLineator adj n b m).hom =
      (αₗ b (R.obj m) n).hom := by
    simp [← comp_actionHomLeft_assoc]
  have h₂ := congrArg (fun t => G.map t) (actionHomComparison_counit adj b m)
  simp only [G.map_comp] at h₂
  rw [reassoc_of% h₁, Category.assoc, Category.assoc, ← action_exchange_assoc,
    μₗ_naturality_left_assoc, reassoc_of% h₂, μₗ_associativity_assoc]
  simp

omit [∀ b m, IsIso (actionHomComparison adj b m)] in
/-- Composing with the identity of `d` is the identity of `R m`. -/
theorem unitHom_comparison (m : M) :
    R.obj m ◁ unitHom adj ≫ actionHomComparison adj (R.obj m) d ≫
      R.map (actionEval adj m) = (ρ_ (R.obj m)).hom := by
  apply hom_ext_counit adj
  simp only [comp_actionHomLeft, Category.assoc]
  rw [map_counit, reassoc_of% actionHomComparison_counit adj (R.obj m) d]
  simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, unitHom_actionEval, rightUnitor_actionHom_assoc]

/-- A module transformation out of a free module functor is determined by its value on the
universal morphism. -/
theorem eq_homTensorDesc {n : N} (η : homTensor R n ⟶ G)
    (hη : letI := homTensorLeftLinear adj n; η.IsLeftModuleTransformation A) :
    η = homTensorDesc adj (homTensorUnit adj n ≫ η.app d) := by
  obtain ⟨e, he⟩ : ∃ e : ∀ m, R.obj m ⊙ₗ n ⟶ G.obj m, ∀ m, η.app m = e m := ⟨η.app, fun _ => rfl⟩
  have hn {m m' : M} (g : m ⟶ m') : R.map g ⊵ₗ n ≫ e m' = e m ≫ G.map g := by
    rw [← he, ← he]
    exact η.naturality g
  have hl (b : A) (m : M) :
      (homTensorLineator adj n b m).hom ≫ b ⊴ₗ e m = e (b ⊙ₗ m) ≫ δₗ G b m := by
    rw [← he, ← he]
    exact hη b m
  ext m
  have h' : R.obj m ⊴ₗ e d ≫ μₗ G (R.obj m) d =
      (homTensorLineator adj n (R.obj m) d).inv ≫ e (R.obj m ⊙ₗ d) := by
    rw [Iso.eq_inv_comp, reassoc_of% hl (R.obj m) d]
    simp
  have hu := congrArg (fun t => t ⊵ₗ n) (unitHom_comparison adj m)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc] at hu
  rw [he, he]
  change e m = R.obj m ⊴ₗ (((λₗ n).inv ≫ unitHom adj ⊵ₗ n) ≫ e d) ≫
    μₗ G (R.obj m) d ≫ G.map (actionEval adj m)
  rw [actionHomRight_comp, Category.assoc, reassoc_of% h', ← hn, homTensorLineator_inv,
    actionHomRight_comp]
  simp only [Category.assoc]
  rw [← Iso.inv_hom_id_assoc (αₗ (R.obj m) (𝟙_ A) n)
    (R.obj m ⊴ₗ unitHom adj ⊵ₗ n ≫ _), reassoc_of% hu, rightUnitor_actionHom]
  simp

end Free

end Published5
