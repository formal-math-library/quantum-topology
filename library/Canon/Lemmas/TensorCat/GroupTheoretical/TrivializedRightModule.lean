/-
Central objects trivialized by the modules of a central algebra.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.RightModuleDual
import Canon.Lemmas.TensorCat.GroupTheoretical.TrivializedAction

/-!
# Trivializing the action of a central object on right modules

Let `B` be an algebra of a monoidal category `C` and `X` an object of the centre. A morphism
`u : X ⟶ B` that commutes with `B` through the half-braiding gives a natural projection
`X ⊗ N ⟶ N` for right modules `N`, and an element `w` of `X ⊗ B` that commutes with `B` a natural
inclusion `N ⟶ X ⊗ N`. When finitely many of these decompose the free module on `X`, the action
of `X` on right modules is a sum of copies of the identity.

* `TensorCat.GroupTheoretical.RightModuleDual.proj`,
  `TensorCat.GroupTheoretical.RightModuleDual.incl`: the two families.
* `TensorCat.GroupTheoretical.RightModuleDual.nonempty_trivialized`: the trivialization.
* `TensorCat.GroupTheoretical.RightModuleDual.nonempty_trivialized_of_central`: the same from
  morphisms of the centre and a central algebra map to `B`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

universe w v u

namespace TensorCat.GroupTheoretical.RightModuleDual

open scoped CategoryTheory.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : C} [MonObj B] (X : Center C)

/-- A morphism from a central object to `B`, applied through the half-braiding to a module. -/
def proj (u : X.1 ⟶ B) (N : CategoryTheory.RightMod C B) : X.1 ⊗ N.X ⟶ N.X :=
  (X.2.β N.X).hom ≫ N.X ◁ u ≫ act N

/-- The half-braiding of `X` at a module followed by the action. -/
def actBraid (N : CategoryTheory.RightMod C B) : N.X ⊗ (X.1 ⊗ B) ⟶ X.1 ⊗ N.X :=
  (α_ N.X X.1 B).inv ≫ (X.2.β N.X).inv ▷ B ≫ (α_ X.1 N.X B).hom ≫ X.1 ◁ act N

/-- An element of `X ⊗ B`, applied through the half-braiding to a module. -/
def incl (w : 𝟙_ C ⟶ X.1 ⊗ B) (N : CategoryTheory.RightMod C B) : N.X ⟶ X.1 ⊗ N.X :=
  (ρ_ N.X).inv ≫ N.X ◁ w ≫ actBraid X N

/-- The half-braiding at a tensor product, inverted. -/
theorem inv_β_tensor (U V : C) :
    (X.2.β (U ⊗ V)).inv = (α_ U V X.1).hom ≫ U ◁ (X.2.β V).inv ≫ (α_ U X.1 V).inv ≫
      (X.2.β U).inv ▷ V ≫ (α_ X.1 U V).hom := by
  rw [← cancel_epi (X.2.β (U ⊗ V)).hom, Iso.hom_inv_id, X.2.monoidal]
  simp

/-- A morphism commuting with the half-braiding, backwards. -/
theorem inv_β_naturality {U V : C} (f : U ⟶ V) :
    f ▷ X.1 ≫ (X.2.β V).inv = (X.2.β U).inv ≫ X.1 ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, X.2.naturality]

/-- Acting after `actBraid` is acting before. -/
theorem actBraid_act (N : CategoryTheory.RightMod C B) :
    actBraid X N ▷ B ≫ (α_ X.1 N.X B).hom ≫ X.1 ◁ act N =
      (α_ N.X (X.1 ⊗ B) B).hom ≫ N.X ◁ ((α_ X.1 B B).hom ≫ X.1 ◁ μ[B]) ≫ actBraid X N := by
  simp only [actBraid, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  rw [show act N ▷ B ≫ act N = (α_ N.X B B).hom ≫ N.X ◁ μ[B] ≫ act N from by
    rw [mul_act, Iso.hom_inv_id_assoc]]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  monoidal

/-- Acting before `actBraid` slides into the element. -/
theorem act_actBraid (N : CategoryTheory.RightMod C B) :
    act N ▷ (X.1 ⊗ B) ≫ actBraid X N = (α_ N.X B (X.1 ⊗ B)).hom ≫
      N.X ◁ ((α_ B X.1 B).inv ≫ (X.2.β B).inv ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B]) ≫
        actBraid X N := by
  simp only [actBraid]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, inv_β_naturality,
    inv_β_tensor, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, show act N ▷ B ≫ act N =
      (α_ N.X B B).hom ≫ N.X ◁ μ[B] ≫ act N from by rw [mul_act, Iso.hom_inv_id_assoc]]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  monoidal

/-- A projection is natural. -/
theorem proj_naturality (u : X.1 ⟶ B) {N N' : CategoryTheory.RightMod C B} (f : N ⟶ N') :
    X.1 ◁ f.hom ≫ proj X u N' = proj X u N ≫ f.hom := by
  simp only [proj, Category.assoc]
  rw [X.2.naturality_assoc, ← whisker_exchange_assoc, act_hom]

/-- An inclusion is natural. -/
theorem incl_naturality (w : 𝟙_ C ⟶ X.1 ⊗ B) {N N' : CategoryTheory.RightMod C B} (f : N ⟶ N') :
    f.hom ≫ incl X w N' = incl X w N ≫ X.1 ◁ f.hom := by
  simp only [incl, actBraid, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, act_hom, MonoidalCategory.whiskerLeft_comp,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, inv_β_naturality,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc]

/-- A projection commutes with the action of `B` when `u` commutes with `B`. -/
theorem act_proj {u : X.1 ⟶ B} (hu : (X.2.β B).hom ≫ B ◁ u ≫ μ[B] = u ▷ B ≫ μ[B])
    (N : CategoryTheory.RightMod C B) :
    ((α_ X.1 N.X B).hom ≫ X.1 ◁ act N) ≫ proj X u N = proj X u N ▷ B ≫ act N := by
  simp only [proj, Category.assoc, comp_whiskerRight]
  rw [X.2.naturality_assoc, ← whisker_exchange_assoc, X.2.monoidal,
    show act N ▷ B ≫ act N = (α_ N.X B B).hom ≫ N.X ◁ μ[B] ≫ act N from by
      rw [mul_act, Iso.hom_inv_id_assoc]]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hu,
    associator_naturality_right_assoc, Iso.inv_hom_id_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An inclusion commutes with the action of `B` when `w` commutes with `B`. -/
theorem act_incl {w : 𝟙_ C ⟶ X.1 ⊗ B}
    (hw : (ρ_ B).inv ≫ B ◁ w ≫ (α_ B X.1 B).inv ≫ (X.2.β B).inv ▷ B ≫ (α_ X.1 B B).hom ≫
      X.1 ◁ μ[B] = (λ_ B).inv ≫ w ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B])
    (N : CategoryTheory.RightMod C B) :
    act N ≫ incl X w N = incl X w N ▷ B ≫ (α_ X.1 N.X B).hom ≫ X.1 ◁ act N := by
  simp only [incl, comp_whiskerRight, Category.assoc, actBraid_act]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, act_actBraid]
  calc _ = N.X ◁ ((ρ_ B).inv ≫ B ◁ w ≫ (α_ B X.1 B).inv ≫ (X.2.β B).inv ▷ B ≫
        (α_ X.1 B B).hom ≫ X.1 ◁ μ[B]) ≫ actBraid X N := by monoidal
    _ = _ := by rw [hw]; monoidal

variable [Preadditive C] [MonoidalPreadditive C]

/-- Projections and inclusions decompose `X ⊗ N` when they decompose the free module on `X`. -/
theorem sum_proj_incl {n : ℕ} (u : Fin n → (X.1 ⟶ B)) (w : Fin n → (𝟙_ C ⟶ X.1 ⊗ B))
    (hw : ∀ i, (ρ_ B).inv ≫ B ◁ w i ≫ (α_ B X.1 B).inv ≫ (X.2.β B).inv ▷ B ≫
      (α_ X.1 B B).hom ≫ X.1 ◁ μ[B] = (λ_ B).inv ≫ w i ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B])
    (htot : ∑ i, u i ≫ (λ_ B).inv ≫ w i ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B] =
      (ρ_ X.1).inv ≫ X.1 ◁ η[B])
    (N : CategoryTheory.RightMod C B) :
    ∑ i, proj X (u i) N ≫ incl X (w i) N = 𝟙 (X.1 ⊗ N.X) := by
  have h : ∀ i, proj X (u i) N ≫ incl X (w i) N = (X.2.β N.X).hom ≫
      N.X ◁ (u i ≫ (λ_ B).inv ≫ w i ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B]) ≫ actBraid X N := by
    intro i
    rw [proj, Category.assoc, Category.assoc, act_incl X (hw i)]
    simp only [incl, comp_whiskerRight, Category.assoc, actBraid_act]
    monoidal
  simp only [h]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.whiskerLeft_sum,
    htot, actBraid]
  calc _ = (X.2.β N.X).hom ≫ (ρ_ (N.X ⊗ X.1)).inv ≫ (N.X ⊗ X.1) ◁ η[B] ≫
        (X.2.β N.X).inv ▷ B ≫ (α_ X.1 N.X B).hom ≫ X.1 ◁ act N := by monoidal
    _ = (X.2.β N.X).hom ≫ (ρ_ (N.X ⊗ X.1)).inv ≫ (X.2.β N.X).inv ▷ 𝟙_ C ≫
        (α_ X.1 N.X (𝟙_ C)).hom ≫ X.1 ◁ (N.X ◁ η[B] ≫ act N) := by
      rw [whisker_exchange_assoc]; monoidal
    _ = _ := by
      rw [one_act, ← rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]
      monoidal

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

attribute [local instance] actionLinear

variable [∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c)]

/-- A central object acts on the right `B`-modules as a sum of copies of the identity when its
free module decomposes by elements that commute with `B`. -/
theorem nonempty_trivialized {n : ℕ} (u : Fin n → (X.1 ⟶ B))
    (w : Fin n → (𝟙_ C ⟶ X.1 ⊗ B))
    (hu : ∀ i, (X.2.β B).hom ≫ B ◁ u i ≫ μ[B] = u i ▷ B ≫ μ[B])
    (hw : ∀ i, (ρ_ B).inv ≫ B ◁ w i ≫ (α_ B X.1 B).inv ≫ (X.2.β B).inv ▷ B ≫
      (α_ X.1 B B).hom ≫ X.1 ◁ μ[B] = (λ_ B).inv ≫ w i ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B])
    (htot : ∑ i, u i ≫ (λ_ B).inv ≫ w i ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B] =
      (ρ_ X.1).inv ≫ X.1 ◁ η[B]) :
    Nonempty (Trivialized k (CategoryTheory.RightMod C B) X) := by
  let t : Fin n → (centerObj k (CategoryTheory.RightMod C B) X ⟶
      𝟙_ (ModuleEnd k C (CategoryTheory.RightMod C B))) := fun i =>
    ⟨{ app := fun N => homMk (proj X (u i) N) (act_proj X (hu i) N)
       naturality := fun _ _ f => Mod.hom_ext _ _ (proj_naturality X (u i) f) }, fun c N => by
      apply Mod.hom_ext
      change ((α_ X.1 c N.X).inv ≫ (X.2.β c).hom ▷ N.X ≫ (α_ c X.1 N.X).hom) ≫
          c ◁ proj X (u i) N =
        ((X.2.β (c ⊗ N.X)).hom ≫ (c ⊗ N.X) ◁ u i ≫ (α_ c N.X B).hom ≫ c ◁ act N) ≫
          𝟙 (c ⊗ N.X)
      rw [X.2.monoidal, Category.comp_id, associator_naturality_right_assoc]
      simp [proj]⟩
  let s : Fin n → (𝟙_ (ModuleEnd k C (CategoryTheory.RightMod C B)) ⟶
      centerObj k (CategoryTheory.RightMod C B) X) := fun i =>
    ⟨{ app := fun N => homMk (incl X (w i) N) (act_incl X (hw i) N)
       naturality := fun _ _ f => Mod.hom_ext _ _ (incl_naturality X (w i) f) }, fun c N => by
      apply Mod.hom_ext
      change 𝟙 (c ⊗ N.X) ≫ c ◁ incl X (w i) N =
        ((ρ_ (c ⊗ N.X)).inv ≫ (c ⊗ N.X) ◁ w i ≫ (α_ (c ⊗ N.X) X.1 B).inv ≫
          (X.2.β (c ⊗ N.X)).inv ▷ B ≫ (α_ X.1 (c ⊗ N.X) B).hom ≫
            X.1 ◁ ((α_ c N.X B).hom ≫ c ◁ act N)) ≫
          (α_ X.1 c N.X).inv ≫ (X.2.β c).hom ▷ N.X ≫ (α_ c X.1 N.X).hom
      rw [Category.id_comp, inv_β_tensor, incl, actBraid]
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right]
      simp⟩
  refine ⟨⟨n, t, s, ?_⟩⟩
  apply ModuleEnd.hom_ext
  intro N
  let φ : (centerObj k (CategoryTheory.RightMod C B) X ⟶
      centerObj k (CategoryTheory.RightMod C B) X) →+ (X.1 ⊗ N.X ⟶ X.1 ⊗ N.X) :=
    AddMonoidHom.mk' (fun f => ((ModuleEnd.natTrans f).app N).hom) (fun _ _ => rfl)
  apply Mod.hom_ext
  exact (map_sum φ (fun i => t i ≫ s i) Finset.univ).trans (sum_proj_incl X u w hw htot N)

/-- The same from morphisms of the centre to a central object `A` and a map `φ : A ⟶ B` that
commutes with `B`. -/
theorem nonempty_trivialized_of_central {A : Center C} (φ : A.1 ⟶ B)
    (hφ : (A.2.β B).hom ≫ B ◁ φ ≫ μ[B] = φ ▷ B ≫ μ[B]) {n : ℕ} (p : Fin n → (X ⟶ A))
    (q : Fin n → (𝟙_ (Center C) ⟶ X ⊗ A))
    (htot : ∑ i, (p i).f ≫ φ ≫ (λ_ B).inv ≫ ((q i).f ≫ X.1 ◁ φ) ▷ B ≫ (α_ X.1 B B).hom ≫
      X.1 ◁ μ[B] = (ρ_ X.1).inv ≫ X.1 ◁ η[B]) :
    Nonempty (Trivialized k (CategoryTheory.RightMod C B) X) := by
  refine nonempty_trivialized X (fun i => (p i).f ≫ φ) (fun i => (q i).f ≫ X.1 ◁ φ)
    (fun i => ?_) (fun i => ?_) ?_
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← (p i).comm_assoc, hφ,
      comp_whiskerRight, Category.assoc]
  · have key : ∀ g : 𝟙_ C ⟶ X.1 ⊗ A.1,
        g ▷ B ≫ (α_ X.1 A.1 B).hom ≫ X.1 ◁ (A.2.β B).hom ≫ (α_ X.1 B A.1).inv ≫
          (X.2.β B).hom ▷ A.1 ≫ (α_ B X.1 A.1).hom = ((λ_ B).hom ≫ (ρ_ B).inv) ≫ B ◁ g →
        (ρ_ B).inv ≫ B ◁ (g ≫ X.1 ◁ φ) ≫ (α_ B X.1 B).inv ≫ (X.2.β B).inv ▷ B ≫
            (α_ X.1 B B).hom ≫ X.1 ◁ μ[B] =
          (λ_ B).inv ≫ (g ≫ X.1 ◁ φ) ▷ B ≫ (α_ X.1 B B).hom ≫ X.1 ◁ μ[B] := by
      intro g hg
      calc (ρ_ B).inv ≫ B ◁ (g ≫ X.1 ◁ φ) ≫ (α_ B X.1 B).inv ≫ (X.2.β B).inv ▷ B ≫
            (α_ X.1 B B).hom ≫ X.1 ◁ μ[B]
          = (λ_ B).inv ≫ (((λ_ B).hom ≫ (ρ_ B).inv) ≫ B ◁ g) ≫ (α_ B X.1 A.1).inv ≫
              (X.2.β B).inv ▷ A.1 ≫ (α_ X.1 B A.1).hom ≫ X.1 ◁ (B ◁ φ ≫ μ[B]) := by
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
            rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
              associator_naturality_right_assoc]
        _ = (λ_ B).inv ≫ g ▷ B ≫ (α_ X.1 A.1 B).hom ≫
              X.1 ◁ ((A.2.β B).hom ≫ B ◁ φ ≫ μ[B]) := by
            rw [← hg]
            simp
        _ = _ := by
            rw [hφ]
            simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
            rw [associator_naturality_middle_assoc]
    refine key (q i).f (Eq.trans ?_ ((q i).comm B))
    rfl
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) htot
    exact Category.assoc _ _ _

end TensorCat.GroupTheoretical.RightModuleDual
