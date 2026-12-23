/-
Moves of discs over the annulus, as balancings over a tensor category.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Transformations
import Canon.Lemmas.PrTensor.Tensor
import Canon.TensorCat.Balanced

/-!
# Moves of discs

The category `D` of the annulus acts on `N` from the right and on `M` from the left.  Isomorphisms
that move discs from the first argument of a functor on `N × M` to the second, and commute with the
loops, extend to a balancing over `D`.

* `Supplements.MovesDiscs I ν F θ`: the isomorphisms `θ` move discs.
* `Supplements.ExtendsMoves I θ β`: the isomorphisms `β` extend `θ` to all objects of `D`.
* `Supplements.MovesDiscs.exists_extendsMoves`: such an extension exists.
* `Supplements.ExtendsMoves.pentagon`: it obeys the laws of a balancing.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Supplements

section Moves

variable {A D M N L : Type*} [Category* A] [MonoidalCategory A] [Category* D] [MonoidalCategory D]
  [Category* M] [MonoidalLeftAction D M] [Category* N] [MonoidalRightAction D N] [Category* L]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I}

variable (I ν) in
/-- The isomorphisms `θ` move the discs of `D` from the first argument of `F` to the second. -/
structure MovesDiscs (F : N ⥤ M ⥤ L)
    (θ : ∀ (n : N) (a : A) (m : M), (F.obj (n ⊙ᵣ I.obj a)).obj m ≅ (F.obj n).obj (I.obj a ⊙ₗ m)) :
    Prop where
  /-- The moves are natural. -/
  naturality {n n' : N} {a a' : A} {m m' : M} (f : n ⟶ n') (g : a ⟶ a') (h : m ⟶ m') :
    (F.map (f ⊙ᵣₘ I.map g)).app m ≫ (F.obj (n' ⊙ᵣ I.obj a')).map h ≫ (θ n' a' m').hom =
      (θ n a m).hom ≫ (F.map f).app (I.obj a ⊙ₗ m) ≫ (F.obj n').map (I.map g ⊙ₗₘ h)
  /-- Two discs may be moved one by one. -/
  pentagon (n : N) (a b : A) (m : M) :
    (F.map (αᵣ n (I.obj a) (I.obj b)).hom).app m ≫ (θ (n ⊙ᵣ I.obj a) b m).hom ≫
        (θ n a (I.obj b ⊙ₗ m)).hom =
      (F.map (n ⊴ᵣ μ I a b)).app m ≫ (θ n (a ⊗ b) m).hom ≫
        (F.obj n).map (δ I a b ⊵ₗ m ≫ (αₗ (I.obj a) (I.obj b) m).hom)
  /-- The empty disc does not matter. -/
  triangle (n : N) (m : M) :
    (F.map (n ⊴ᵣ ε I)).app m ≫ (θ n (𝟙_ A) m).hom ≫ (F.obj n).map (η I ⊵ₗ m ≫ (λₗ m).hom) =
      (F.map (ρᵣ n).hom).app m
  /-- The moves commute with the loops. -/
  loop (n : N) (a : A) (m : M) :
    (F.map (n ⊴ᵣ ν.hom.app a)).app m ≫ (θ n a m).hom =
      (θ n a m).hom ≫ (F.obj n).map (ν.hom.app a ⊵ₗ m)

namespace MovesDiscs

variable {F : N ⥤ M ⥤ L}
  {θ : ∀ (n : N) (a : A) (m : M), (F.obj (n ⊙ᵣ I.obj a)).obj m ≅ (F.obj n).obj (I.obj a ⊙ₗ m)}
  (hθ : MovesDiscs I ν F θ)

include hθ

/-- The moves are natural in the first argument. -/
@[reassoc]
theorem naturality_left {n n' : N} (f : n ⟶ n') (a : A) (m : M) :
    (F.map (f ⊵ᵣ I.obj a)).app m ≫ (θ n' a m).hom =
      (θ n a m).hom ≫ (F.map f).app (I.obj a ⊙ₗ m) := by
  simpa using hθ.naturality f (𝟙 a) (𝟙 m)

/-- The moves are natural in the disc. -/
@[reassoc]
theorem naturality_middle (n : N) {a a' : A} (g : a ⟶ a') (m : M) :
    (F.map (n ⊴ᵣ I.map g)).app m ≫ (θ n a' m).hom =
      (θ n a m).hom ≫ (F.obj n).map (I.map g ⊵ₗ m) := by
  simpa using hθ.naturality (𝟙 n) g (𝟙 m)

/-- The moves are natural in the second argument. -/
@[reassoc]
theorem naturality_right (n : N) (a : A) {m m' : M} (h : m ⟶ m') :
    (F.obj (n ⊙ᵣ I.obj a)).map h ≫ (θ n a m').hom =
      (θ n a m).hom ≫ (F.obj n).map (I.obj a ⊴ₗ h) := by
  simpa using hθ.naturality (𝟙 n) (𝟙 a) h

/-- Two discs are moved one after the other. -/
theorem hom_tensor (n : N) (a b : A) (m : M) : (θ n (a ⊗ b) m).hom =
    (F.map (n ⊴ᵣ δ I a b ≫ (αᵣ n (I.obj a) (I.obj b)).hom)).app m ≫
      (θ (n ⊙ᵣ I.obj a) b m).hom ≫ (θ n a (I.obj b ⊙ₗ m)).hom ≫
        (F.obj n).map ((αₗ (I.obj a) (I.obj b) m).inv ≫ μ I a b ⊵ₗ m) := by
  have h := hθ.pentagon n a b m
  have e : n ⊴ᵣ δ I a b ≫ n ⊴ᵣ μ I a b = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.δ_μ,
      MonoidalRightAction.actionHomRight_id]
  have e' : (δ I a b ⊵ₗ m ≫ (αₗ (I.obj a) (I.obj b) m).hom) ≫
      (αₗ (I.obj a) (I.obj b) m).inv ≫ μ I a b ⊵ₗ m = 𝟙 _ := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft,
      Functor.Monoidal.δ_μ, MonoidalLeftAction.id_actionHomLeft]
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% h, ← Functor.map_comp, e',
    CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    e, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The move commutes with the loop of the second of two discs. -/
theorem besideLoop_comm (n : N) (a b : A) (m : M) :
    (F.map (n ⊴ᵣ besideLoop I ν a b)).app m ≫ (θ n (a ⊗ b) m).hom =
      (θ n (a ⊗ b) m).hom ≫ (F.obj n).map (besideLoop I ν a b ⊵ₗ m) := by
  have e : n ⊴ᵣ besideLoop I ν a b ≫ n ⊴ᵣ δ I a b ≫ (αᵣ n (I.obj a) (I.obj b)).hom =
      (n ⊴ᵣ δ I a b ≫ (αᵣ n (I.obj a) (I.obj b)).hom) ≫ (n ⊙ᵣ I.obj a) ⊴ᵣ ν.hom.app b := by
    rw [besideLoop, ← MonoidalRightAction.actionHomRight_comp_assoc]
    simp
  have e' : (αₗ (I.obj a) (I.obj b) m).inv ≫ μ I a b ⊵ₗ m ≫ besideLoop I ν a b ⊵ₗ m =
      I.obj a ⊴ₗ (ν.hom.app b ⊵ₗ m) ≫ (αₗ (I.obj a) (I.obj b) m).inv ≫ μ I a b ⊵ₗ m := by
    rw [besideLoop, ← MonoidalLeftAction.comp_actionHomLeft]
    simp
  rw [hθ.hom_tensor, ← NatTrans.comp_app_assoc, ← Functor.map_comp, e, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, reassoc_of% hθ.loop, hθ.naturality_right_assoc]
  simp only [Category.assoc, ← Functor.map_comp, e']

end MovesDiscs

/-- The isomorphisms `β`, natural in the objects of `D`, extend the moves `θ` of the discs. -/
structure ExtendsMoves (I : A ⥤ D) {F : N ⥤ M ⥤ L}
    (θ : ∀ (n : N) (a : A) (m : M), (F.obj (n ⊙ᵣ I.obj a)).obj m ≅ (F.obj n).obj (I.obj a ⊙ₗ m))
    (β : ∀ (n : N) (d : D) (m : M), (F.obj (n ⊙ᵣ d)).obj m ≅ (F.obj n).obj (d ⊙ₗ m)) : Prop where
  /-- At the discs, the isomorphisms are the moves. -/
  disc (n : N) (a : A) (m : M) : β n (I.obj a) m = θ n a m
  /-- The isomorphisms are natural. -/
  naturality (n : N) {d d' : D} (f : d ⟶ d') (m : M) :
    (F.map (n ⊴ᵣ f)).app m ≫ (β n d' m).hom = (β n d m).hom ≫ (F.obj n).map (f ⊵ₗ m)

/-- An extension of moves of the discs obeys the triangle. -/
theorem ExtendsMoves.triangle {F : N ⥤ M ⥤ L}
    {θ : ∀ (n : N) (a : A) (m : M), (F.obj (n ⊙ᵣ I.obj a)).obj m ≅ (F.obj n).obj (I.obj a ⊙ₗ m)}
    {β : ∀ (n : N) (d : D) (m : M), (F.obj (n ⊙ᵣ d)).obj m ≅ (F.obj n).obj (d ⊙ₗ m)}
    (hβ : ExtendsMoves I θ β) (hθ : MovesDiscs I ν F θ) (n : N) (m : M) :
    (β n (𝟙_ D) m).hom ≫ (F.obj n).map (λₗ m).hom = (F.map (ρᵣ n).hom).app m := by
  rw [← hθ.triangle, ← hβ.disc, reassoc_of% hβ.naturality, ← Functor.map_comp,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  simp

end Moves

section Balancing

variable {k : Type u} [Field k]
  {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalRightAction D N]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I} {F : N ⥤ M ⥤ L}
  {θ : ∀ (n : N) (a : A) (m : M), (F.obj (n ⊙ᵣ I.obj a)).obj m ≅ (F.obj n).obj (I.obj a ⊙ₗ m)}

variable (h : IsAnnulusCategory k I ν) (hF : IsCocontinuousBilinear k F)
  (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction D N))
  (hM : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction D M))

include h hF hN hM

/-- Moves of the discs extend to all objects. -/
theorem MovesDiscs.exists_extendsMoves (hθ : MovesDiscs I ν F θ) :
    ∃ β : ∀ (n : N) (d : D) (m : M), (F.obj (n ⊙ᵣ d)).obj m ≅ (F.obj n).obj (d ⊙ₗ m),
      ExtendsMoves I θ β := by
  have hγ (n : N) (m : M) := h.exists_natIso
    (G := MonoidalRightAction.actionLeft D n ⋙ F.flip.obj m)
    (H := MonoidalLeftAction.actionRight D m ⋙ F.obj n)
    ((hN.2 n).comp k (hF.2 m)) ((hM.2 m).comp k (hF.1 n)) (fun a => θ n a m)
    (fun f => hθ.naturality_middle n f m) (fun a b => hθ.besideLoop_comm n a b m)
  choose γ hγ using hγ
  exact ⟨fun n d m => (γ n m).app d, fun n a m => hγ n m a,
    fun n d d' f m => (γ n m).hom.naturality f⟩

namespace ExtendsMoves

variable {β : ∀ (n : N) (d : D) (m : M), (F.obj (n ⊙ᵣ d)).obj m ≅ (F.obj n).obj (d ⊙ₗ m)}
  (hβ : ExtendsMoves I θ β) (hθ : MovesDiscs I ν F θ)

include hβ hθ

/-- An extension of moves of the discs is natural in the first argument. -/
theorem naturality_left {n n' : N} (f : n ⟶ n') (d : D) (m : M) :
    (F.map (f ⊵ᵣ d)).app m ≫ (β n' d m).hom = (β n d m).hom ≫ (F.map f).app (d ⊙ₗ m) := by
  refine h.eq_of_forall_disc (G := MonoidalRightAction.actionLeft D n ⋙ F.flip.obj m)
    (H := MonoidalLeftAction.actionRight D m ⋙ F.obj n') ((hN.2 n).comp k (hF.2 m))
    ((hM.2 m).comp k (hF.1 n')) (γ := fun d => (F.map (f ⊵ᵣ d)).app m ≫ (β n' d m).hom)
    (γ' := fun d => (β n d m).hom ≫ (F.map f).app (d ⊙ₗ m)) ?_ ?_ ?_ d
  · intro d d' g
    change (F.map (n ⊴ᵣ g)).app m ≫ (F.map (f ⊵ᵣ d')).app m ≫ (β n' d' m).hom =
      ((F.map (f ⊵ᵣ d)).app m ≫ (β n' d m).hom) ≫ (F.obj n').map (g ⊵ₗ m)
    rw [Category.assoc, ← hβ.naturality, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← Functor.map_comp, MonoidalRightAction.action_exchange]
  · intro d d' g
    change (F.map (n ⊴ᵣ g)).app m ≫ (β n d' m).hom ≫ (F.map f).app (d' ⊙ₗ m) =
      ((β n d m).hom ≫ (F.map f).app (d ⊙ₗ m)) ≫ (F.obj n').map (g ⊵ₗ m)
    rw [Category.assoc, reassoc_of% hβ.naturality, ← (F.map f).naturality]
  · intro a
    rw [hβ.disc, hβ.disc]
    exact hθ.naturality_left f a m

/-- An extension of moves of the discs is natural in the second argument. -/
theorem naturality_right (n : N) (d : D) {m m' : M} (f : m ⟶ m') :
    (F.obj (n ⊙ᵣ d)).map f ≫ (β n d m').hom = (β n d m).hom ≫ (F.obj n).map (d ⊴ₗ f) := by
  refine h.eq_of_forall_disc (G := MonoidalRightAction.actionLeft D n ⋙ F.flip.obj m)
    (H := MonoidalLeftAction.actionRight D m' ⋙ F.obj n) ((hN.2 n).comp k (hF.2 m))
    ((hM.2 m').comp k (hF.1 n)) (γ := fun d => (F.obj (n ⊙ᵣ d)).map f ≫ (β n d m').hom)
    (γ' := fun d => (β n d m).hom ≫ (F.obj n).map (d ⊴ₗ f)) ?_ ?_ ?_ d
  · intro d d' g
    change (F.map (n ⊴ᵣ g)).app m ≫ (F.obj (n ⊙ᵣ d')).map f ≫ (β n d' m').hom =
      ((F.obj (n ⊙ᵣ d)).map f ≫ (β n d m').hom) ≫ (F.obj n).map (g ⊵ₗ m')
    rw [Category.assoc, ← hβ.naturality, ← NatTrans.naturality_assoc]
  · intro d d' g
    change (F.map (n ⊴ᵣ g)).app m ≫ (β n d' m).hom ≫ (F.obj n).map (d' ⊴ₗ f) =
      ((β n d m).hom ≫ (F.obj n).map (d ⊴ₗ f)) ≫ (F.obj n).map (g ⊵ₗ m')
    rw [Category.assoc, reassoc_of% hβ.naturality, ← Functor.map_comp, ← Functor.map_comp,
      MonoidalLeftAction.action_exchange]
  · intro a
    rw [hβ.disc, hβ.disc]
    exact hθ.naturality_right n a f

/-- An extension of moves of the discs obeys the pentagon when the first object is a disc. -/
theorem pentagon_disc (hD : IsCocontinuousBilinear k (curriedTensor D))
    (n : N) (a : A) (d : D) (m : M) :
    (F.map (αᵣ n (I.obj a) d).hom).app m ≫ (β (n ⊙ᵣ I.obj a) d m).hom ≫
        (β n (I.obj a) (d ⊙ₗ m)).hom =
      (β n (I.obj a ⊗ d) m).hom ≫ (F.obj n).map (αₗ (I.obj a) d m).hom := by
  refine h.eq_of_forall_disc
    (G := (curriedTensor D).obj (I.obj a) ⋙ MonoidalRightAction.actionLeft D n ⋙ F.flip.obj m)
    (H := MonoidalLeftAction.actionRight D m ⋙ MonoidalLeftAction.actionLeft M (I.obj a) ⋙ F.obj n)
    ((hD.1 _).comp k ((hN.2 n).comp k (hF.2 m))) ((hM.2 m).comp k ((hM.1 _).comp k (hF.1 n)))
    (γ := fun d => (F.map (αᵣ n (I.obj a) d).hom).app m ≫ (β (n ⊙ᵣ I.obj a) d m).hom ≫
        (β n (I.obj a) (d ⊙ₗ m)).hom)
    (γ' := fun d => (β n (I.obj a ⊗ d) m).hom ≫ (F.obj n).map (αₗ (I.obj a) d m).hom) ?_ ?_ ?_ d
  · intro d d' g
    change (F.map (n ⊴ᵣ (I.obj a ◁ g))).app m ≫ (F.map (αᵣ n (I.obj a) d').hom).app m ≫
      (β (n ⊙ᵣ I.obj a) d' m).hom ≫ (β n (I.obj a) (d' ⊙ₗ m)).hom =
        ((F.map (αᵣ n (I.obj a) d).hom).app m ≫ (β (n ⊙ᵣ I.obj a) d m).hom ≫
          (β n (I.obj a) (d ⊙ₗ m)).hom) ≫ (F.obj n).map (I.obj a ⊴ₗ (g ⊵ₗ m))
    rw [Category.assoc, Category.assoc, ← hβ.naturality_right h hF hN hM hθ,
      ← reassoc_of% hβ.naturality, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    simp
  · intro d d' g
    change (F.map (n ⊴ᵣ (I.obj a ◁ g))).app m ≫ (β n (I.obj a ⊗ d') m).hom ≫
      (F.obj n).map (αₗ (I.obj a) d' m).hom = ((β n (I.obj a ⊗ d) m).hom ≫
        (F.obj n).map (αₗ (I.obj a) d m).hom) ≫ (F.obj n).map (I.obj a ⊴ₗ (g ⊵ₗ m))
    rw [reassoc_of% hβ.naturality, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    simp
  · intro b
    change (F.map (αᵣ n (I.obj a) (I.obj b)).hom).app m ≫ (β (n ⊙ᵣ I.obj a) (I.obj b) m).hom ≫
      (β n (I.obj a) (I.obj b ⊙ₗ m)).hom =
        (β n (I.obj a ⊗ I.obj b) m).hom ≫ (F.obj n).map (αₗ (I.obj a) (I.obj b) m).hom
    rw [hβ.disc, hβ.disc, hθ.pentagon, ← hβ.disc, reassoc_of% hβ.naturality, ← Functor.map_comp,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp

/-- An extension of moves of the discs obeys the pentagon. -/
theorem pentagon (hD : IsCocontinuousBilinear k (curriedTensor D)) (n : N) (d d' : D) (m : M) :
    (F.map (αᵣ n d d').hom).app m ≫ (β (n ⊙ᵣ d) d' m).hom ≫ (β n d (d' ⊙ₗ m)).hom =
      (β n (d ⊗ d') m).hom ≫ (F.obj n).map (αₗ d d' m).hom := by
  refine h.eq_of_forall_disc
    (G := (curriedTensor D).flip.obj d' ⋙ MonoidalRightAction.actionLeft D n ⋙ F.flip.obj m)
    (H := MonoidalLeftAction.actionRight D (d' ⊙ₗ m) ⋙ F.obj n)
    ((hD.2 _).comp k ((hN.2 n).comp k (hF.2 m))) ((hM.2 _).comp k (hF.1 n))
    (γ := fun d => (F.map (αᵣ n d d').hom).app m ≫ (β (n ⊙ᵣ d) d' m).hom ≫
      (β n d (d' ⊙ₗ m)).hom)
    (γ' := fun d => (β n (d ⊗ d') m).hom ≫ (F.obj n).map (αₗ d d' m).hom) ?_ ?_ ?_ d
  · intro d d₁ g
    change (F.map (n ⊴ᵣ (g ▷ d'))).app m ≫ (F.map (αᵣ n d₁ d').hom).app m ≫
      (β (n ⊙ᵣ d₁) d' m).hom ≫ (β n d₁ (d' ⊙ₗ m)).hom =
        ((F.map (αᵣ n d d').hom).app m ≫ (β (n ⊙ᵣ d) d' m).hom ≫
          (β n d (d' ⊙ₗ m)).hom) ≫ (F.obj n).map (g ⊵ₗ (d' ⊙ₗ m))
    rw [Category.assoc, Category.assoc, ← hβ.naturality,
      ← reassoc_of% hβ.naturality_left h hF hN hM hθ, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp]
    simp
  · intro d d₁ g
    change (F.map (n ⊴ᵣ (g ▷ d'))).app m ≫ (β n (d₁ ⊗ d') m).hom ≫
      (F.obj n).map (αₗ d₁ d' m).hom = ((β n (d ⊗ d') m).hom ≫
        (F.obj n).map (αₗ d d' m).hom) ≫ (F.obj n).map (g ⊵ₗ (d' ⊙ₗ m))
    rw [reassoc_of% hβ.naturality, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    simp
  · exact fun a => hβ.pentagon_disc h hF hN hM hθ hD n a d' m

/-- Moves of the discs, extended to all objects, make a functor balanced. -/
def balancedFunctor (hD : IsCocontinuousBilinear k (curriedTensor D)) :
    TensorCat.BalancedFunctor k D N M L where
  functor := F
  isRightExactBilinear := hF.isRightExactBilinear
  balancing := β
  balancing_naturality {n n' d d' m m'} f g l := by
    rw [MonoidalRightAction.actionHom_def', MonoidalLeftAction.actionHom_def, Functor.map_comp,
      NatTrans.comp_app_assoc, hβ.naturality_right h hF hN hM hθ,
      reassoc_of% hβ.naturality_left h hF hN hM hθ, reassoc_of% hβ.naturality,
      Functor.map_comp, NatTrans.naturality_assoc]
  pentagon := hβ.pentagon h hF hN hM hθ hD
  triangle := hβ.triangle hθ

end ExtendsMoves

end Balancing

end Supplements
