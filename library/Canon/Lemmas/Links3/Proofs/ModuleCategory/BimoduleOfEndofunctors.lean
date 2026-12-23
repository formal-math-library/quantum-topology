import Canon.Lemmas.Links3.ModuleCategory.TransportStructure
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TwoSidedAction
import Canon.Published3.ModuleCategory.BimoduleFunctorAlong
import Canon.Published3.ModuleCategory.BimoduleOfEndofunctors

/-!
# Bimodule categories given by endofunctors

A monoidal functor from pairs of objects of `C` to the endofunctors of `C` makes `C` a bimodule
category over itself in a new way.  When pairs go to multiplication from both sides, the new
bimodule category is isomorphic to `C` with its own multiplication.  The proofs record only this
isomorphism, as a two-sided action.

## Main result

* `Published3.Links.BimoduleOfEndofunctors.exists_bimoduleFunctor`: the two-sided action of the
  proofs is an isomorphism of the official bimodule category with `C`.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.DrinfeldCenter (pairAssoc)

namespace Published3.Links.BimoduleOfEndofunctors

universe w v u v₁ u₁

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

/-- The exchange of the factors is monoidal. -/
@[instance_reducible]
def swapMonoidal (A B : Type*) [Category* A] [MonoidalCategory A] [Category* B]
    [MonoidalCategory B] : (CategoryTheory.Prod.swap A B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

attribute [local instance] swapMonoidal

section Carrier

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] (S : TensorCat.BimoduleStructure A B M)

/-- The category `M`, with a bimodule category structure on it. -/
def Carrier (_ : TensorCat.BimoduleStructure A B M) : Type u := M

instance : Category.{v} (Carrier S) := inferInstanceAs (Category M)

instance : MonoidalLeftAction A (Carrier S) := S.leftAction

instance : MonoidalRightAction B (Carrier S) := S.rightAction

instance : TensorCat.BimoduleCategory A B (Carrier S) := BimoduleStructure.toBimoduleCategory S

end Carrier

section Coherence

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Coherence for two multiplications on the left. -/
theorem left_coherence (c c' : C) {x y : C} (g : y ⟶ (c' ⊗ x) ⊗ 𝟙_ C) :
    (c ◁ g) ▷ 𝟙_ C ≫ (pairAssoc c c' (𝟙_ C) (𝟙_ C) x).inv ≫
      (𝟙 (c ⊗ c') ▷ x ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ ((c ⊗ c') ⊗ x)).hom ≫ (α_ c c' x).hom =
        (ρ_ (c ⊗ y)).hom ≫ c ◁ (g ≫ (ρ_ (c' ⊗ x)).hom) := by
  simp [tensorHom_def]

/-- Coherence for two multiplications on the right. -/
theorem right_coherence (d d' : C) {x y : C} (g : y ⟶ (𝟙_ C ⊗ x) ⊗ d) :
    (𝟙_ C ◁ g) ▷ d' ≫ (pairAssoc (𝟙_ C) (𝟙_ C) d' d x).inv ≫
      ((λ_ (𝟙_ C)).hom ▷ x ⊗ₘ 𝟙 (d ⊗ d')) ≫ (λ_ x).hom ▷ (d ⊗ d') ≫ (α_ x d d').inv =
        (λ_ y).hom ▷ d' ≫ (g ≫ (λ_ x).hom ▷ d) ▷ d' := by
  simp [tensorHom_def]
  monoidal

/-- Coherence for a multiplication on the right and then one on the left. -/
theorem middle_coherence₁ (c d : C) {x y : C} (g : y ⟶ (𝟙_ C ⊗ x) ⊗ d) :
    (c ◁ g) ▷ 𝟙_ C ≫ (pairAssoc c (𝟙_ C) (𝟙_ C) d x).inv ≫
      ((ρ_ c).hom ▷ x ⊗ₘ (ρ_ d).hom) ≫ (α_ c x d).hom =
        (ρ_ (c ⊗ y)).hom ≫ c ◁ (g ≫ (λ_ x).hom ▷ d) := by
  simp [tensorHom_def]
  monoidal

/-- Coherence for a multiplication on the left and then one on the right. -/
theorem middle_coherence₂ (c d : C) {x y : C} (g : y ⟶ (c ⊗ x) ⊗ 𝟙_ C) :
    (𝟙_ C ◁ g) ▷ d ≫ (pairAssoc (𝟙_ C) c d (𝟙_ C) x).inv ≫
      ((λ_ c).hom ▷ x ⊗ₘ (λ_ d).hom) = (λ_ y).hom ▷ d ≫ (g ≫ (ρ_ (c ⊗ x)).hom) ▷ d := by
  simp [tensorHom_def]
  monoidal

end Coherence

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Q : Type u₁} [Category.{v₁} Q]
  [MonoidalCategory Q] (J : Cᴹᵒᵖ × C ⥤ Q) [J.Monoidal] (H : Q ⥤ (C ⥤ C)ᴹᵒᵖ) [H.Monoidal]

/-- Pairs `(c, d)` as endofunctors, through the functors `J` and `H`. -/
abbrev pairs : C × Cᴹᵒᵖ ⥤ (C ⥤ C)ᴹᵒᵖ := CategoryTheory.Prod.swap C Cᴹᵒᵖ ⋙ J ⋙ H

variable {J H} (T : letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  Canon.TwoSidedAction J)

/-- The identification of the action of a product of pairs, followed by a morphism of pairs. -/
theorem fold_iso {p q r : C × Cᴹᵒᵖ} (f : p ⊗ q ⟶ r) (x : C) :
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
    (μ (pairs J H) p q ≫ (pairs J H).map f).unmop.app x ≫ (T.iso (r.2, r.1) x).hom =
      (T.iso (p.2, p.1) _).hom ≫ (p.1 ◁ (T.iso (q.2, q.1) x).hom) ▷ p.2.unmop ≫
        (pairAssoc p.1 q.1 p.2.unmop q.2.unmop x).inv ≫
          ((f.1 ▷ x) ⊗ₘ f.2.unmop) := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  have h₁ := T.naturality_left (p := ((p.2, p.1) : Cᴹᵒᵖ × C) ⊗ (q.2, q.1)) (q := (r.2, r.1))
    (Prod.mkHom f.2 f.1) x
  have h₂ := T.iso_tensor (p.2, p.1) (q.2, q.1) x
  have h₃ : μ (pairs J H) p q = μ H (J.obj (p.2, p.1)) (J.obj (q.2, q.1)) ≫
      H.map (μ J (p.2, p.1) (q.2, q.1)) := by
    change (μ H _ _ ≫ H.map (μ J _ _)) ≫ H.map (J.map (𝟙 _)) = _
    rw [J.map_id, H.map_id, Category.comp_id]
    rfl
  rw [h₃, Category.assoc]
  change ((MonoidalLeftAction.actionAssocIso (J.obj (p.2, p.1)) (J.obj (q.2, q.1)) x).inv ≫
    MonoidalLeftAction.actionHomLeft (μ J (p.2, p.1) (q.2, q.1)) x ≫
      MonoidalLeftAction.actionHomLeft (J.map (Prod.mkHom f.2 f.1)) x) ≫ _ = _
  rw [Category.assoc, Category.assoc, h₁, reassoc_of% h₂, Iso.inv_hom_id_assoc,
    reassoc_of% T.naturality_right]

/-- The left action of the pairs `(c, 𝟙)` is multiplication on the left. -/
def leftIso (c x : C) : (bimoduleOfEndofunctors (pairs J H)).leftAction.actionObj c x ≅ c ⊗ x :=
  letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  T.iso (𝟙_ Cᴹᵒᵖ, c) x ≪≫ ρ_ (c ⊗ x)

/-- The right action of the pairs `(𝟙, d)` is multiplication on the right. -/
def rightIso (x d : C) : (bimoduleOfEndofunctors (pairs J H)).rightAction.actionObj x d ≅ x ⊗ d :=
  letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  T.iso (mop d, 𝟙_ C) x ≪≫ whiskerRightIso (λ_ x) d

/-- The identification of the left actions is natural. -/
theorem leftIso_naturality {c c' x x' : C} (f : c ⟶ c') (g : x ⟶ x') :
    (bimoduleOfEndofunctors (pairs J H)).leftAction.actionHom f g ≫ (leftIso T c' x').hom =
      (leftIso T c x).hom ≫ (f ⊗ₘ g) := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  have h₁ := T.naturality_left (p := (𝟙_ Cᴹᵒᵖ, c)) (q := (𝟙_ Cᴹᵒᵖ, c')) (Prod.mkHom (𝟙 _) f) x
  have h₂ := T.naturality_right (𝟙_ Cᴹᵒᵖ, c') g
  rw [(bimoduleOfEndofunctors (pairs J H)).leftAction.actionHom_def]
  change (MonoidalLeftAction.actionHomLeft (J.map (Prod.mkHom (𝟙 _) f)) x ≫
    MonoidalLeftAction.actionHomRight (J.obj (𝟙_ Cᴹᵒᵖ, c')) g) ≫ (T.iso (𝟙_ Cᴹᵒᵖ, c') x').hom ≫
      (ρ_ (c' ⊗ x')).hom = ((T.iso (𝟙_ Cᴹᵒᵖ, c) x).hom ≫ (ρ_ (c ⊗ x)).hom) ≫ (f ⊗ₘ g)
  rw [Category.assoc, reassoc_of% h₂, reassoc_of% h₁, tensorHom_def f g]
  simp only [Category.assoc]
  refine congrArg ((T.iso (𝟙_ Cᴹᵒᵖ, c) x).hom ≫ ·) ?_
  change ((f ▷ x) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (c' ◁ g) ▷ 𝟙_ C ≫ (ρ_ (c' ⊗ x')).hom = _
  simp

/-- The identification of the right actions is natural. -/
theorem rightIso_naturality {x x' d d' : C} (g : x ⟶ x') (f : d ⟶ d') :
    (bimoduleOfEndofunctors (pairs J H)).rightAction.actionHom g f ≫ (rightIso T x' d').hom =
      (rightIso T x d).hom ≫ (g ⊗ₘ f) := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  have h₁ := T.naturality_left (p := (mop d, 𝟙_ C)) (q := (mop d', 𝟙_ C))
    (Prod.mkHom f.mop (𝟙 _)) x'
  have h₂ := T.naturality_right (mop d, 𝟙_ C) g
  rw [(bimoduleOfEndofunctors (pairs J H)).rightAction.actionHom_def]
  change (MonoidalLeftAction.actionHomRight (J.obj (mop d, 𝟙_ C)) g ≫
    MonoidalLeftAction.actionHomLeft (J.map (Prod.mkHom f.mop (𝟙 _))) x') ≫
      (T.iso (mop d', 𝟙_ C) x').hom ≫ (λ_ x').hom ▷ d' =
        ((T.iso (mop d, 𝟙_ C) x).hom ≫ (λ_ x).hom ▷ d) ≫ (g ⊗ₘ f)
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, tensorHom_def g f]
  simp only [Category.assoc]
  refine congrArg ((T.iso (mop d, 𝟙_ C) x).hom ≫ ·) ?_
  change (𝟙_ C ◁ g) ▷ d ≫ ((𝟙 (𝟙_ C) ▷ x') ⊗ₘ f) ≫ (λ_ x').hom ▷ d' = _
  simp [tensorHom_def]

/-- The identification respects the associators of the left actions. -/
theorem leftIso_assoc (c c' x : C) :
    ((bimoduleOfEndofunctors (pairs J H)).leftAction.actionAssocIso c c' x).hom ≫
        (leftIso T c _).hom ≫ c ◁ (leftIso T c' x).hom =
      (leftIso T (c ⊗ c') x).hom ≫ 𝟙 (c ⊗ c') ▷ x ≫ (α_ c c' x).hom := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  rw [id_whiskerRight, Category.id_comp, eq_comm, ← Iso.inv_comp_eq]
  change _ ≫ ((T.iso (𝟙_ Cᴹᵒᵖ, c ⊗ c') x).hom ≫ (ρ_ ((c ⊗ c') ⊗ x)).hom) ≫ (α_ c c' x).hom =
      ((T.iso (𝟙_ Cᴹᵒᵖ, c) _).hom ≫ (ρ_ (c ⊗ _)).hom) ≫
        c ◁ ((T.iso (𝟙_ Cᴹᵒᵖ, c') x).hom ≫ (ρ_ (c' ⊗ x)).hom)
  rw [Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fold_iso T (p := (c, 𝟙_ Cᴹᵒᵖ))
    (q := (c', 𝟙_ Cᴹᵒᵖ)) (Prod.mkHom (𝟙 _) (λ_ (𝟙_ Cᴹᵒᵖ)).hom) x)).trans ?_)
  simp only [Category.assoc]
  exact congrArg ((T.iso (𝟙_ Cᴹᵒᵖ, c) _).hom ≫ ·)
    (left_coherence c c' (T.iso (𝟙_ Cᴹᵒᵖ, c') x).hom)

/-- The identification respects the associators of the right actions. -/
theorem rightIso_assoc (x d d' : C) :
    ((bimoduleOfEndofunctors (pairs J H)).rightAction.actionAssocIso x d d').hom ≫
        (rightIso T _ d').hom ≫ (rightIso T x d).hom ▷ d' =
      (rightIso T x (d ⊗ d')).hom ≫ x ◁ 𝟙 (d ⊗ d') ≫ (α_ x d d').inv := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, eq_comm, ← Iso.inv_comp_eq]
  change _ ≫ ((T.iso (mop (d ⊗ d'), 𝟙_ C) x).hom ≫ (λ_ x).hom ▷ (d ⊗ d')) ≫ (α_ x d d').inv =
      ((T.iso (mop d', 𝟙_ C) _).hom ≫ (λ_ _).hom ▷ d') ≫
        ((T.iso (mop d, 𝟙_ C) x).hom ≫ (λ_ x).hom ▷ d) ▷ d'
  rw [Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fold_iso T (p := (𝟙_ C, mop d'))
    (q := (𝟙_ C, mop d)) (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 _)) x)).trans ?_)
  simp only [Category.assoc]
  exact congrArg ((T.iso (mop d', 𝟙_ C) _).hom ≫ ·)
    (right_coherence d d' (T.iso (mop d, 𝟙_ C) x).hom)

/-- The identifications respect the middle associators. -/
theorem middle_iso (c x d : C) :
    ((bimoduleOfEndofunctors (pairs J H)).middle c x d).hom ≫ (leftIso T c _).hom ≫
        c ◁ (rightIso T x d).hom =
      (rightIso T _ d).hom ≫ (leftIso T c x).hom ▷ d ≫ (α_ c x d).hom := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  have e : (exchangeIso (pairs J H) c d).hom ≫ μ (pairs J H) (c, 𝟙_ Cᴹᵒᵖ) (𝟙_ C, mop d) ≫
      (pairs J H).map (Prod.mkHom (ρ_ c).hom (λ_ (mop d)).hom) =
      μ (pairs J H) (𝟙_ C, mop d) (c, 𝟙_ Cᴹᵒᵖ) ≫
        (pairs J H).map (Prod.mkHom (λ_ c).hom (ρ_ (mop d)).hom) := by
    simp only [exchangeIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
      Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, Functor.Monoidal.δ_μ_assoc,
      Functor.mapIso_hom, ← (pairs J H).map_comp]
    congr 2
    ext <;> simp
  have h₁ := fold_iso T (p := (c, 𝟙_ Cᴹᵒᵖ)) (q := (𝟙_ C, mop d))
    (Prod.mkHom (ρ_ c).hom (λ_ (mop d)).hom) x
  have h₂ := fold_iso T (p := (𝟙_ C, mop d)) (q := (c, 𝟙_ Cᴹᵒᵖ))
    (Prod.mkHom (λ_ c).hom (ρ_ (mop d)).hom) x
  have k₁ : (leftIso T c _).hom ≫ c ◁ (rightIso T x d).hom =
      ((μ (pairs J H) (c, 𝟙_ Cᴹᵒᵖ) (𝟙_ C, mop d) ≫
        (pairs J H).map (Prod.mkHom (ρ_ c).hom (λ_ (mop d)).hom)).unmop.app x ≫
          (T.iso (mop d, c) x).hom) ≫ (α_ c x d).hom := by
    refine Eq.trans ?_ (congrArg (· ≫ (α_ c x d).hom) h₁).symm
    simp only [Category.assoc]
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg ((T.iso (𝟙_ Cᴹᵒᵖ, c) _).hom ≫ ·)
      (middle_coherence₁ c d (T.iso (mop d, 𝟙_ C) x).hom).symm
  have k₂ : (rightIso T _ d).hom ≫ (leftIso T c x).hom ▷ d =
      (μ (pairs J H) (𝟙_ C, mop d) (c, 𝟙_ Cᴹᵒᵖ) ≫
        (pairs J H).map (Prod.mkHom (λ_ c).hom (ρ_ (mop d)).hom)).unmop.app x ≫
          (T.iso (mop d, c) x).hom := by
    refine Eq.trans ?_ h₂.symm
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg ((T.iso (mop d, 𝟙_ C) _).hom ≫ ·)
      (middle_coherence₂ c d (T.iso (𝟙_ Cᴹᵒᵖ, c) x).hom).symm
  rw [k₁, reassoc_of% k₂]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (α_ c x d).hom)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (T.iso (mop d, c) x).hom)
      (congrArg (fun t => t.unmop.app x) e))))

/-- The identification respects the unitors of the left actions. -/
theorem leftIso_unit (x : C) : (leftIso T (𝟙_ C) x).hom ≫ 𝟙 (𝟙_ C) ▷ x ≫ (λ_ x).hom =
    ((bimoduleOfEndofunctors (pairs J H)).leftAction.actionUnitIso x).hom := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  have e : ε (Prod.sectL C (𝟙_ Cᴹᵒᵖ) ⋙ pairs J H) = ε H ≫ H.map (ε J) := by
    change ((ε H ≫ H.map (ε J)) ≫ H.map (J.map (𝟙 _))) ≫ H.map (J.map (𝟙 _)) = _
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  have h : ((bimoduleOfEndofunctors (pairs J H)).leftAction.actionUnitIso x).inv ≫
      (T.iso (𝟙_ (Cᴹᵒᵖ × C)) x).hom = (λ_ x).inv ≫ (ρ_ (𝟙_ C ⊗ x)).inv := by
    refine (congrArg (· ≫ _) (congrArg (fun t => t.unmop.app x) e)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.iso_unit x)).trans ?_)
    exact Iso.inv_hom_id_assoc (MonoidalLeftAction.actionUnitIso (C := Q) x) _
  rw [← Iso.inv_comp_eq_id]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  simp

/-- The identification respects the unitors of the right actions. -/
theorem rightIso_unit (x : C) : (rightIso T x (𝟙_ C)).hom ≫ x ◁ 𝟙 (𝟙_ C) ≫ (ρ_ x).hom =
    ((bimoduleOfEndofunctors (pairs J H)).rightAction.actionUnitIso x).hom := by
  let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop H
  have e : ε (Prod.sectR (𝟙_ C) Cᴹᵒᵖ ⋙ pairs J H) = ε H ≫ H.map (ε J) := by
    change ((ε H ≫ H.map (ε J)) ≫ H.map (J.map (𝟙 _))) ≫ H.map (J.map (𝟙 _)) = _
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  have h : ((bimoduleOfEndofunctors (pairs J H)).rightAction.actionUnitIso x).inv ≫
      (T.iso (𝟙_ (Cᴹᵒᵖ × C)) x).hom = (λ_ x).inv ≫ (ρ_ (𝟙_ C ⊗ x)).inv := by
    refine (congrArg (· ≫ _) (congrArg (fun t => t.unmop.app x) e)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.iso_unit x)).trans ?_)
    exact Iso.inv_hom_id_assoc (MonoidalLeftAction.actionUnitIso (C := Q) x) _
  rw [← Iso.inv_comp_eq_id]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  simp

/-- The isomorphism of the bimodule category of the functor with `C` and its multiplication. -/
def toRegular :
    BimoduleFunctorAlong (𝟭 C) (𝟭 C) (Carrier (bimoduleOfEndofunctors (pairs J H))) C where
  functor := 𝟭 C
  leftIso c m := leftIso (C := C) T c m
  rightIso m d := rightIso (C := C) T m d
  left_naturality := leftIso_naturality T
  right_naturality := rightIso_naturality T
  left_assoc := leftIso_assoc T
  right_assoc := rightIso_assoc T
  left_unit := leftIso_unit T
  right_unit := rightIso_unit T
  middle := middle_iso T

end General

variable {k : Type w} [CommRing k] (C : Canon.TensorCat.{w, v, u} k) {Q : Type u₁}
  [Category.{v₁} Q] [MonoidalCategory Q] (J : C.carrierᴹᵒᵖ × C.carrier ⥤ Q) [J.Monoidal]
  (G : Q ⥤ (Canon.CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G.Monoidal]
  (α : J ⋙ G ≅ C.twoSidedTensorMop) [NatTrans.IsMonoidal α.hom]

/-- **Bimodule categories of endofunctors.** Let the functor `G` to the endofunctors of `C` send
pairs to multiplication from both sides.  The official bimodule category of `G` on pairs is then
isomorphic to `C` with its multiplication from both sides, by the identity functor and the
isomorphisms of the two-sided action of the proofs at pairs with a unit object. -/
theorem exists_bimoduleFunctor :
    letI := Canon.leftActionOfCocontinuous G
    ∃ F : BimoduleFunctorAlong (𝟭 C.carrier) (𝟭 C.carrier) (Carrier (bimoduleOfEndofunctors
        (CategoryTheory.Prod.swap _ _ ⋙ J ⋙ G ⋙ Canon.cocontinuousMopι))) C.carrier,
      F.functor = 𝟭 C.carrier ∧
      (∀ c x : C.carrier, F.leftIso c x ≍
        (Canon.TwoSidedAction.ofEndofunctor C J G α).iso (𝟙_ _, c) x ≪≫ ρ_ (c ⊗ x)) ∧
      ∀ x d : C.carrier, F.rightIso x d ≍
        (Canon.TwoSidedAction.ofEndofunctor C J G α).iso (mop d, 𝟙_ _) x ≪≫
          whiskerRightIso (λ_ x) d :=
  ⟨toRegular (Canon.TwoSidedAction.ofEndofunctor C J G α), rfl, fun _ _ => HEq.rfl,
    fun _ _ => HEq.rfl⟩

end Published3.Links.BimoduleOfEndofunctors
