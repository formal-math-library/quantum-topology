import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear

/-!
# Balanced functors restricted along monoidal and module functors

A functor balanced over a monoidal category `Q` is balanced over every monoidal category `A`
mapping to it, and may be precomposed in the first variable with an `A`-linear functor.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.1.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxRightLinear Functor.OplaxRightLinear

namespace Canon

universe w v u₁ u₂ u₃ u₄ u₅ u

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {Q : Type u₂} [Category.{v} Q] [MonoidalCategory Q]
  {X : Type u₃} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction A X]
  {T : Type u₄} [Category.{v} T] [Preadditive T] [Linear k T] [MonoidalRightAction Q T]
  {V : Type u₅} [Category.{v} V] [Preadditive V] [Linear k V] [MonoidalLeftAction Q V]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

namespace BalancedFunctor

/-- A functor balanced over `Q`, balanced over `A` through a monoidal functor `g : A ⥤ Q` and
precomposed in the first variable with an `A`-linear functor `j`. -/
def restrictAlong (F : BalancedFunctor k Q T V L) (g : A ⥤ Q) [g.Monoidal] (j : X ⥤ T)
    (hj : letI := restrictRightAction g T; j.RightLinear A) (hj' : IsRightExactLinear k j) :
    letI := restrictLeftAction g V
    BalancedFunctor k A X V L :=
  letI := restrictRightAction g T
  letI := restrictLeftAction g V
  letI := hj
  { toFunctor := j ⋙ F.toFunctor
    rightExactLinear_left := fun x ↦ F.rightExactLinear_left (j.obj x)
    rightExactLinear_right := fun v ↦ hj'.comp (F.rightExactLinear_right v)
    balance := fun x a v ↦
      (F.toFunctor.mapIso (Functor.RightLinear.μᵣIso j x a).symm).app v ≪≫
        F.balance (j.obj x) (g.obj a) v
    balance_naturality_left := fun {x x'} f a v ↦ by
      change (F.toFunctor.map (j.map (f ⊵ᵣ a))).app v ≫
          (F.toFunctor.map (δᵣ j x' a)).app v ≫ (F.balance (j.obj x') (g.obj a) v).hom =
        ((F.toFunctor.map (δᵣ j x a)).app v ≫ (F.balance (j.obj x) (g.obj a) v).hom) ≫
          (F.toFunctor.map (j.map f)).app (g.obj a ⊙ₗ v)
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, δᵣ_naturality_left, Functor.map_comp,
        NatTrans.comp_app_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (F.balance_naturality_left (j.map f) (g.obj a) v)
    balance_naturality_middle := fun x {a a'} f v ↦ by
      change (F.toFunctor.map (j.map (x ⊴ᵣ f))).app v ≫
          (F.toFunctor.map (δᵣ j x a')).app v ≫ (F.balance (j.obj x) (g.obj a') v).hom =
        ((F.toFunctor.map (δᵣ j x a)).app v ≫ (F.balance (j.obj x) (g.obj a) v).hom) ≫
          (F.toFunctor.obj (j.obj x)).map (g.map f ⊵ₗ v)
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, δᵣ_naturality_right, Functor.map_comp,
        NatTrans.comp_app_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (F.balance_naturality_middle (j.obj x) (g.map f) v)
    balance_naturality_right := fun x a {v v'} h ↦ by
      change (F.toFunctor.obj (j.obj (x ⊙ᵣ a))).map h ≫ (F.toFunctor.map (δᵣ j x a)).app v' ≫
          (F.balance (j.obj x) (g.obj a) v').hom =
        ((F.toFunctor.map (δᵣ j x a)).app v ≫ (F.balance (j.obj x) (g.obj a) v).hom) ≫
          (F.toFunctor.obj (j.obj x)).map (g.obj a ⊴ₗ h)
      rw [NatTrans.naturality_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (F.balance_naturality_right (j.obj x) (g.obj a) h)
    pentagon := fun x a b v ↦ by
      change ((F.toFunctor.map (δᵣ j x (a ⊗ b))).app v ≫
            (F.balance (j.obj x) (g.obj (a ⊗ b)) v).hom) ≫
          (F.toFunctor.obj (j.obj x)).map
            (δ g a b ⊵ₗ v ≫ (αₗ (g.obj a) (g.obj b) v).hom) =
        (F.toFunctor.map (j.map (αᵣ x a b).hom)).app v ≫
          ((F.toFunctor.map (δᵣ j (x ⊙ᵣ a) b)).app v ≫
            (F.balance (j.obj (x ⊙ᵣ a)) (g.obj b) v).hom) ≫
          (F.toFunctor.map (δᵣ j x a)).app _ ≫
            (F.balance (j.obj x) (g.obj a) (g.obj b ⊙ₗ v)).hom
      simp only [Category.assoc, Functor.map_comp]
      rw [← reassoc_of% (F.balance_naturality_middle (j.obj x) (δ g a b) v), F.pentagon,
        ← reassoc_of% (F.balance_naturality_left (δᵣ j x a) (g.obj b) v)]
      simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
      refine congrArg (fun t ↦ (F.toFunctor.map t).app v ≫ _) ?_
      exact δᵣ_associativity (F := j) x a b
    triangle := fun x v ↦ by
      change ((F.toFunctor.map (δᵣ j x (𝟙_ A))).app v ≫
            (F.balance (j.obj x) (g.obj (𝟙_ A)) v).hom) ≫
          (F.toFunctor.obj (j.obj x)).map (η g ⊵ₗ v ≫ (λₗ v).hom) =
        (F.toFunctor.map (j.map (ρᵣ x).hom)).app v
      simp only [Category.assoc, Functor.map_comp]
      rw [← reassoc_of% (F.balance_naturality_middle (j.obj x) (η g) v), F.triangle]
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      refine congrArg (fun t ↦ (F.toFunctor.map t).app v) ?_
      exact δᵣ_unitality_hom (F := j) x }

/-- Restriction and precomposition, functorially in balanced functors that are cocontinuous in
each variable. -/
def restrictAlongFunctor (g : A ⥤ Q) [g.Monoidal] (j : X ⥤ T)
    (hj : letI := restrictRightAction g T; j.RightLinear A) (hj' : IsCocontinuousLinear k j) :
    letI := restrictLeftAction g V
    CocontinuousBalancedFunctor k Q T V L ⥤ CocontinuousBalancedFunctor k A X V L :=
  letI := restrictRightAction g T
  letI := restrictLeftAction g V
  letI := hj
  { obj := fun F ↦ ⟨F.obj.restrictAlong g j hj hj'.isRightExactLinear,
      ⟨fun x ↦ F.property.cocontinuousLinear_left (j.obj x), fun v ↦
        have h := F.property.cocontinuousLinear_right v
        have := hj'.additive
        have := hj'.linear
        have := hj'.preservesColimits
        have := h.additive
        have := h.linear
        have := h.preservesColimits
        ⟨inferInstanceAs (j ⋙ F.obj.toFunctor.flip.obj v).Additive,
          inferInstanceAs ((j ⋙ F.obj.toFunctor.flip.obj v).Linear k),
          inferInstanceAs (PreservesColimitsOfSize.{v, v} (j ⋙ F.obj.toFunctor.flip.obj v))⟩⟩⟩
    map := fun {F G} η ↦ ObjectProperty.homMk
      { toNatTrans := Functor.whiskerLeft j η.hom.toNatTrans
        comm := fun x a v ↦ by
          change ((F.obj.toFunctor.map (δᵣ j x a)).app v ≫
                (F.obj.balance (j.obj x) (g.obj a) v).hom) ≫
              (η.hom.toNatTrans.app (j.obj x)).app (g.obj a ⊙ₗ v) =
            (η.hom.toNatTrans.app (j.obj (x ⊙ᵣ a))).app v ≫
              (G.obj.toFunctor.map (δᵣ j x a)).app v ≫
                (G.obj.balance (j.obj x) (g.obj a) v).hom
          rw [Category.assoc, η.hom.comm, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ _)
            (NatTrans.congr_app (η.hom.toNatTrans.naturality (δᵣ j x a)) v) }
    map_id := fun _ ↦ rfl
    map_comp := fun _ _ ↦ rfl }

end BalancedFunctor

end Canon
