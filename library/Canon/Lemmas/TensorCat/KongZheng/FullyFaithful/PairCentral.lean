/-
The action of a pair of central objects on a bimodule category.
-/
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingEnd
import Canon.Lemmas.TensorCat.KongZheng.ModuleEndRestrict

/-!
# Pairs of central objects acting on a bimodule category

For objects `z` of `C` and `w` of `D` the middle associator identifies `z ⊙ₗ (m ⊙ᵣ w)`, the
action of the pair on `m`, with `(z ⊙ₗ m) ⊙ᵣ w`. It carries an exchange with the action of a
further pair, the product of two pairs and the lineators of a bimodule functor to the same for
the composite of `z ⊙ₗ -` and `- ⊙ᵣ w`. The second half moves such identities along a monoidal
functor through which an action is restricted.

* `TensorCat.BimoduleCategory.pair_exchange_middle`,
  `TensorCat.BimoduleCategory.pair_tensor_middle`,
  `TensorCat.BimoduleCategory.pair_unit_middle`,
  `TensorCat.BimoduleCategory.pair_lineator_middle`.
* `TensorCat.LeftLinearOver.compareIso_exchange`, `TensorCat.LeftLinearOver.compareIso_tensor`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

universe w v v₁ u u₁

namespace BimoduleCategory

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]

/-- The first pentagon, with the middle associator of the product moved to the right. -/
@[reassoc]
theorem middle_inv_actionAssoc (c c' : C) (m : M) (d : D) :
    (middleAssocIso (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d ≫
        (middleAssocIso c (c' ⊙ₗ m) d).hom =
      (αₗ c c' (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (middleAssocIso c' m d).inv := by
  rw [← cancel_epi (αₗ c c' (m ⊙ᵣ d)).inv, ← pentagon_left_inv_assoc,
    MonoidalRightAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- The second pentagon, with the inverse middle associators. -/
@[reassoc]
theorem middle_inv_middle_inv (c : C) (m : M) (d d' : D) :
    (middleAssocIso c (m ⊙ᵣ d) d').inv ≫ (middleAssocIso c m d).inv ⊵ᵣ d' =
      c ⊴ₗ (αᵣ m d d').inv ≫ (middleAssocIso c m (d ⊗ d')).inv ≫ (αᵣ (c ⊙ₗ m) d d').hom := by
  rw [← pentagon_right_inv, ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp]

/-- The middle associator carries the exchange of a pair `(z, w)` with a pair `(c, d)` by
`f : z ⊗ c ⟶ c ⊗ z` and `g : d ⊗ w ⟶ w ⊗ d` to the exchanges of `z ⊙ₗ -` followed by `- ⊙ᵣ w`
with the two actions. -/
theorem pair_exchange_middle (z c : C) (w d : D) (f : z ⊗ c ⟶ c ⊗ z) (g : d ⊗ w ⟶ w ⊗ d)
    (p : M) :
    (prodAssocIso z c p w d).inv ≫ (f ⊵ₗ (p ⊙ᵣ (d ⊗ w)) ≫ (c ⊗ z) ⊴ₗ p ⊴ᵣ g) ≫
        (prodAssocIso c z p d w).hom ≫ c ⊴ₗ (middleAssocIso z p w).inv ⊵ᵣ d =
      (middleAssocIso z (c ⊙ₗ (p ⊙ᵣ d)) w).inv ≫
        (((αₗ z c (p ⊙ᵣ d)).inv ≫ f ⊵ₗ (p ⊙ᵣ d) ≫ (αₗ c z (p ⊙ᵣ d)).hom) ⊵ᵣ w ≫
          (middleAssocIso c (z ⊙ₗ (p ⊙ᵣ d)) w).hom) ≫
        c ⊴ₗ ((middleAssocIso z p d).inv ⊵ᵣ w ≫ (αᵣ (z ⊙ₗ p) d w).inv ≫
          (z ⊙ₗ p) ⊴ᵣ g ≫ (αᵣ (z ⊙ₗ p) w d).hom) := by
  have hL : (middleAssocIso z (c ⊙ₗ (p ⊙ᵣ d)) w).inv ≫
      ((αₗ z c (p ⊙ᵣ d)).inv ≫ f ⊵ₗ (p ⊙ᵣ d) ≫ (αₗ c z (p ⊙ᵣ d)).hom) ⊵ᵣ w ≫
        (middleAssocIso c (z ⊙ₗ (p ⊙ᵣ d)) w).hom =
      z ⊴ₗ (middleAssocIso c (p ⊙ᵣ d) w).hom ≫ (αₗ z c ((p ⊙ᵣ d) ⊙ᵣ w)).inv ≫
        f ⊵ₗ ((p ⊙ᵣ d) ⊙ᵣ w) ≫ (αₗ c z ((p ⊙ᵣ d) ⊙ᵣ w)).hom ≫
          c ⊴ₗ (middleAssocIso z (p ⊙ᵣ d) w).inv := by
    rw [← cancel_epi (z ⊴ₗ (middleAssocIso c (p ⊙ᵣ d) w).inv),
      MonoidalLeftAction.actionHomRight_inv_hom_assoc]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [pentagon_left_inv_assoc, ← middle_inv_natural_left_assoc, middle_inv_actionAssoc]
  simp only [Category.assoc]
  rw [reassoc_of% hL, ← MonoidalLeftAction.actionHomRight_comp, middle_inv_middle_inv_assoc,
    Iso.hom_inv_id_assoc, ← middle_inv_natural_right_assoc, ← pentagon_right_inv]
  simp only [prodAssocIso_hom, prodAssocIso_inv, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  have h1 := MonoidalLeftAction.action_exchange f (αᵣ p d w).inv
  simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc] at h1
  rw [← cancel_epi (αₗ z c ((p ⊙ᵣ d) ⊙ᵣ w)).hom, reassoc_of% h1, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc]

/-- The middle associator carries the product of two pairs, with the first coordinates exchanged
by `f : z' ⊗ z ⟶ z ⊗ z'`, to the product of the composites. -/
theorem pair_tensor_middle (z z' : C) (w w' : D) (f : z' ⊗ z ⟶ z ⊗ z') (n : M) :
    (middleAssocIso z' (z ⊙ₗ (n ⊙ᵣ w)) w').inv ≫
        (z' ⊴ₗ (middleAssocIso z n w).inv) ⊵ᵣ w' ≫
          (middleAssocIso z' (z ⊙ₗ n) w).inv ⊵ᵣ w' ≫
            (((αₗ z' z n).inv ≫ f ⊵ₗ n) ⊵ᵣ w) ⊵ᵣ w' ≫
              (αᵣ ((z ⊗ z') ⊙ₗ n) w w').inv =
      (prodAssocIso z' z n w' w).inv ≫ f ⊵ₗ (n ⊙ᵣ (w ⊗ w')) ≫
        (middleAssocIso (z ⊗ z') n (w ⊗ w')).inv := by
  have hA : (z' ⊴ₗ (middleAssocIso z n w).inv) ⊵ᵣ w' ≫
      (middleAssocIso z' (z ⊙ₗ n) w).inv ⊵ᵣ w' ≫ (((αₗ z' z n).inv ≫ f ⊵ₗ n) ⊵ᵣ w) ⊵ᵣ w' =
      (αₗ z' z (n ⊙ᵣ w)).inv ⊵ᵣ w' ≫ (f ⊵ₗ (n ⊙ᵣ w)) ⊵ᵣ w' ≫
        (middleAssocIso (z ⊗ z') n w).inv ⊵ᵣ w' := by
    simp only [← MonoidalRightAction.comp_actionHomLeft]
    congr 1
    simp only [MonoidalRightAction.comp_actionHomLeft]
    rw [pentagon_left_inv_assoc, ← middle_inv_natural_left]
  have hB : (middleAssocIso z' (z ⊙ₗ (n ⊙ᵣ w)) w').inv ≫ (αₗ z' z (n ⊙ᵣ w)).inv ⊵ᵣ w' =
      z' ⊴ₗ (middleAssocIso z (n ⊙ᵣ w) w').hom ≫ (αₗ z' z ((n ⊙ᵣ w) ⊙ᵣ w')).inv ≫
        (middleAssocIso (z' ⊗ z) (n ⊙ᵣ w) w').inv := by
    rw [← pentagon_left_inv, MonoidalLeftAction.actionHomRight_hom_inv_assoc]
  have h1 := MonoidalLeftAction.action_exchange f (αᵣ n w w').inv
  simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc] at h1
  rw [reassoc_of% hA, reassoc_of% hB, ← middle_inv_natural_left_assoc,
    middle_inv_middle_inv_assoc, Iso.hom_inv_id, Category.comp_id, prodAssocIso_inv]
  simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc]
  congr 1
  rw [← cancel_epi (αₗ z' z ((n ⊙ᵣ w) ⊙ᵣ w')).hom, Iso.hom_inv_id_assoc, reassoc_of% h1]

/-- The middle associator carries the unit of the action of pairs to those of the two actions. -/
theorem pair_unit_middle (n : M) :
    (λₗ[C] (n ⊙ᵣ 𝟙_ D)).inv ≫ (middleAssocIso (𝟙_ C) n (𝟙_ D)).inv =
      (λₗ[C] n).inv ⊵ᵣ 𝟙_ D := by
  rw [← cancel_mono ((middleAssocIso (𝟙_ C) n (𝟙_ D)).hom ≫ (λₗ[C] (n ⊙ᵣ 𝟙_ D)).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [triangle_left, MonoidalRightAction.inv_hom_actionHomLeft]

section Functor

variable {N : Type u} [Category.{v} N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory C D N] {k : Type w} [Field k] [Preadditive M] [Linear k M] [Preadditive N]
  [Linear k N]

/-- The middle associator carries the lineator of a bimodule functor at a pair to its two
lineators. -/
theorem pair_lineator_middle (G : BimoduleFunctor k C D M N) (z : C) (n : M) (w : D) :
    G.toFunctor.map (middleAssocIso z n w).inv ≫ δᵣ G.toFunctor (z ⊙ₗ n) w ≫
        δₗ G.toFunctor z n ⊵ᵣ w =
      δₗ G.toFunctor z (n ⊙ᵣ w) ≫ z ⊴ₗ δᵣ G.toFunctor n w ≫
        (middleAssocIso z (G.toFunctor.obj n) w).inv := by
  rw [← cancel_mono (middleAssocIso z (G.toFunctor.obj n) w).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← G.middle, ← G.toFunctor.map_comp_assoc, Iso.inv_hom_id, G.toFunctor.map_id,
    Category.id_comp]

end Functor

end BimoduleCategory

namespace LeftLinearOver

open scoped MonoidalLeftAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {X A P : Type u} [Category.{v} X] [MonoidalCategory X] [Category.{v} A]
  [MonoidalCategory A] [Category.{v} P] [MonoidalLeftAction X P] [MonoidalLeftAction A P]
  {U : X ⥤ A} [U.Monoidal] (l : LeftLinearOver U (𝟭 P))

/-- The comparison carries the exchange of two objects of `A` that is the image of one of `X`
to that one. -/
theorem compareIso_exchange (x y : X) (h : x ⊗ y ⟶ y ⊗ x) (p : P) :
    (l.compareIso x (y ⊙ₗ p)).hom ≫ U.obj x ⊴ₗ (l.compareIso y p).hom ≫
      (αₗ (U.obj x) (U.obj y) p).inv ≫ (μ U x y ≫ U.map h ≫ δ U y x) ⊵ₗ p ≫
        (αₗ (U.obj y) (U.obj x) p).hom ≫ U.obj y ⊴ₗ (l.compareIso x p).inv ≫
          (l.compareIso y (x ⊙ₗ p)).inv =
    (αₗ x y p).inv ≫ h ⊵ₗ p ≫ (αₗ y x p).hom := by
  have h1 : (l.compareIso x (y ⊙ₗ p)).hom ≫ U.obj x ⊴ₗ (l.compareIso y p).hom ≫
      (αₗ (U.obj x) (U.obj y) p).inv ≫ μ U x y ⊵ₗ p =
        (αₗ x y p).inv ≫ (l.compareIso (x ⊗ y) p).hom := by
    rw [← cancel_epi (αₗ x y p).hom, ← compareIso_associativity_assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.δ_μ,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% h1, ← compareIso_natural_left_assoc, ← compareIso_inv_associativity]
  simp only [Iso.hom_inv_id_assoc]

/-- The comparison carries the product of two objects of `A`, with a morphism that is the image
of one of `X`, to that of `X`. -/
theorem compareIso_tensor (x y z : X) (h : x ⊗ y ⟶ z) (p : P) :
    (l.compareIso x (y ⊙ₗ p)).hom ≫ U.obj x ⊴ₗ (l.compareIso y p).hom ≫
      (αₗ (U.obj x) (U.obj y) p).inv ≫ (μ U x y ≫ U.map h) ⊵ₗ p ≫ (l.compareIso z p).inv =
    (αₗ x y p).inv ≫ h ⊵ₗ p := by
  have h1 : (l.compareIso x (y ⊙ₗ p)).hom ≫ U.obj x ⊴ₗ (l.compareIso y p).hom ≫
      (αₗ (U.obj x) (U.obj y) p).inv ≫ μ U x y ⊵ₗ p =
        (αₗ x y p).inv ≫ (l.compareIso (x ⊗ y) p).hom := by
    rw [← cancel_epi (αₗ x y p).hom, ← compareIso_associativity_assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.δ_μ,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% h1, compareIso_inv_natural_left, Iso.hom_inv_id_assoc]

end LeftLinearOver

end TensorCat
