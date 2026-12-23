/-
Squares under the images of an action.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.TwistSquares
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinNatural

/-!
# Squares under the images of an action

The inverse associativities are natural in squares, and so are the images of 2-isomorphisms under
acting on a point and under the action by an object, in the acting object as well.

* `FarTopology.Fusion.squareComm_actInvNat`, `FarTopology.Fusion.squareComm_actBy_mapSquare`,
  `FarTopology.Fusion.squareComm_free_mapIso3`: the laws.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The image of three squares under the action of a tensor product. -/
theorem pairAct_mapSquare {a a' b b' d d' e e' : C} {z z' y y' : M} {p : a ⟶ a'} {q : b ⟶ b'}
    {r : z ⟶ z'} {p₁ : d ⟶ d'} {q₁ : e ⟶ e'} {r₁ : y ⟶ y'} {f : a ⟶ d} {f' : a' ⟶ d'}
    {g : b ⟶ e} {g' : b' ⟶ e'} {h : z ⟶ y} {h' : z' ⟶ y'} (σ : p ≫ f' ≅ f ≫ p₁)
    (τ : q ≫ g' ≅ g ≫ q₁) (υ : r ≫ h' ≅ h ≫ r₁) :
    (Twist.pairAct A).mapSquare (Twist.tripleSq σ τ υ) = A.actNat (MC.tensorNat σ τ) υ := by
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
  rw [actNat_eq_mapSquare]
  refine congrArg A.act.mapSquare (Iso.ext (Prod.ext ?_ ?_))
  · rfl
  · change 𝟙 _ ≫ υ.hom ≫ 𝟙 _ = υ.hom
    simp

/-- The inverse associativities are natural in squares. -/
theorem squareComm_actInvNat {a a' b b' d d' e e' : C} {z z' y y' : M} {p : a ⟶ a'}
    {q : b ⟶ b'} {r : z ⟶ z'} {p₁ : d ⟶ d'} {q₁ : e ⟶ e'} {r₁ : y ⟶ y'} {f : a ⟶ d}
    {f' : a' ⟶ d'} {g : b ⟶ e} {g' : b' ⟶ e'} {h : z ⟶ y} {h' : z' ⟶ y'}
    (σ : p ≫ f' ≅ f ≫ p₁) (τ : q ≫ g' ≅ g ≫ q₁) (υ : r ≫ h' ≅ h ≫ r₁) :
    SquareComm (pasteNat (A.actNat σ (A.actNat τ υ)) (actInvNat A p₁ q₁ r₁))
      (pasteNat (actInvNat A p q r) (A.actNat (MC.tensorNat σ τ) υ))
      (actInvNat A f g h).hom (actInvNat A f' g' h').hom := by
  have h := A.assoc.inv.naturality_squareComm (Twist.tripleSq σ τ υ)
  exact (Twist.iterAct_mapSquare A σ τ υ) ▸ (pairAct_mapSquare A σ τ υ) ▸ h

variable {a a' : C} (f : a ⟶ a')

/-- The image of a 2-isomorphism between composites of two under an object is natural in the
object. -/
theorem squareComm_actBy_mapSquare {m₁ m₂ m₂' m₃ n₁ n₂ n₂' n₃ : M} {u : m₁ ⟶ n₁}
    {v : m₂ ⟶ n₂} {v' : m₂' ⟶ n₂'} {w : m₃ ⟶ n₃} {x₁ : m₁ ⟶ m₂} {x₁' : n₁ ⟶ n₂}
    {x₂ : m₂ ⟶ m₃} {x₂' : n₂ ⟶ n₃} {y₁ : m₁ ⟶ m₂'} {y₁' : n₁ ⟶ n₂'} {y₂ : m₂' ⟶ m₃}
    {y₂' : n₂' ⟶ n₃} {s₁ : u ≫ x₁' ≅ x₁ ≫ v} {s₂ : v ≫ x₂' ≅ x₂ ≫ w}
    {t₁ : u ≫ y₁' ≅ y₁ ≫ v'} {t₂ : v' ≫ y₂' ≅ y₂ ≫ w} (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂)
    (e' : x₁' ≫ x₂' ≅ y₁' ≫ y₂')
    (h : SquareComm (pasteNat s₁ s₂) (pasteNat t₁ t₂) e.hom e'.hom) :
    SquareComm (pasteNat (A.actNat (idNat f) s₁) (A.actNat (idNat f) s₂))
      (pasteNat (A.actNat (idNat f) t₁) (A.actNat (idNat f) t₂))
      ((A.actBy a).mapSquare e).hom ((A.actBy a').mapSquare e').hom := by
  have hc : ∀ (c : C) {p q r : M} (x : p ⟶ q) (y : q ⟶ r),
      ((A.actBy c).mapComp x y).symm = A.mergeRight c x y := fun c _ _ _ x y =>
    A.actBy_mapComp c x y
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom]
  rw [hc, hc]
  exact (A.mergeRight_squareComm f s₁ s₂).comp <|
    (A.toActionData.actNat_squareComm₂ (idNat f) h).comp
    (SquareComm.inv ((A.actBy a).mapComp y₁ y₂).symm ((A.actBy a').mapComp y₁' y₂').symm
      (by rw [hc, hc]; exact A.mergeRight_squareComm f t₁ t₂))

variable {y y' : M} (x : y ⟶ y')

/-- The composition constraints of acting on a point are natural in the point. -/
theorem squareComm_free_mapComp {p q r p' q' r' : C} {u : p ⟶ p'} {v : q ⟶ q'} {z : r ⟶ r'}
    {k : p ⟶ q} {k' : p' ⟶ q'} {l : q ⟶ r} {l' : q' ⟶ r'} (σ : u ≫ k' ≅ k ≫ v)
    (τ : v ≫ l' ≅ l ≫ z) :
    SquareComm (A.actNat (pasteNat σ τ) (idNat x))
      (pasteNat (A.actNat σ (idNat x)) (A.actNat τ (idNat x)))
      ((A.freePseudofunctor y).mapComp k l).hom ((A.freePseudofunctor y').mapComp k' l').hom := by
  rw [A.freePseudofunctor_mapComp, A.freePseudofunctor_mapComp, actNat_eq_mapSquare,
    actNat_eq_mapSquare, actNat_eq_mapSquare]
  let P : (u ×ₘ x : (p, y) ⟶ (p', y')) ≫ (k' ×ₘ 𝟙 y') ≅ (k ×ₘ 𝟙 y) ≫ (v ×ₘ x) :=
    Iso.prod σ (idNat x)
  let Q : (v ×ₘ x : (q, y) ⟶ (q', y')) ≫ (l' ×ₘ 𝟙 y') ≅ (l ×ₘ 𝟙 y) ≫ (z ×ₘ x) :=
    Iso.prod τ (idNat x)
  let R : (u ×ₘ x : (p, y) ⟶ (p', y')) ≫ ((k' ≫ l') ×ₘ 𝟙 y') ≅
      ((k ≫ l) ×ₘ 𝟙 y) ≫ (z ×ₘ x) := Iso.prod (pasteNat σ τ) (idNat x)
  have h : SquareComm R (pasteNat P Q) (𝟙 (k ≫ l) ×ₘ (λ_ (𝟙 y)).inv)
      (𝟙 (k' ≫ l') ×ₘ (λ_ (𝟙 y')).inv) :=
    Prod.ext (SquareComm.refl (pasteNat σ τ)) (SquareComm.leftUnitor_inv (idNat x))
  exact (SquareComm.map A.act h).comp (SquareComm.mapComp_hom A.act P Q)

/-- The image of a natural 2-morphism at a point is natural in the point. -/
theorem squareComm_free_map₂ {p r p' r' : C} {u : p ⟶ p'} {z : r ⟶ r'} {k l : p ⟶ r}
    {k' l' : p' ⟶ r'} {σ : u ≫ k' ≅ k ≫ z} {σ₂ : u ≫ l' ≅ l ≫ z} {e : k ⟶ l} {e' : k' ⟶ l'}
    (h : SquareComm σ σ₂ e e') :
    SquareComm (A.actNat σ (idNat x)) (A.actNat σ₂ (idNat x))
      ((A.freePseudofunctor y).map₂ e) ((A.freePseudofunctor y').map₂ e') := by
  rw [actNat_eq_mapSquare, actNat_eq_mapSquare]
  exact SquareComm.map A.act (Prod.ext h (SquareComm.refl (idNat x)))

/-- The image of a 2-isomorphism between composites of three at a point is natural in the
point. -/
theorem squareComm_free_mapIso3 {o p q r p₂ q₂ o' p' q' r' p₂' q₂' : C} {t : o ⟶ o'}
    {u : p ⟶ p'} {v : q ⟶ q'} {z : r ⟶ r'} {u₂ : p₂ ⟶ p₂'} {v₂ : q₂ ⟶ q₂'} {k₁ : o ⟶ p}
    {k₂ : p ⟶ q} {k₃ : q ⟶ r} {k₁' : o' ⟶ p'} {k₂' : p' ⟶ q'} {k₃' : q' ⟶ r'}
    {l₁ : o ⟶ p₂} {l₂ : p₂ ⟶ q₂} {l₃ : q₂ ⟶ r} {l₁' : o' ⟶ p₂'} {l₂' : p₂' ⟶ q₂'}
    {l₃' : q₂' ⟶ r'} {s₁ : t ≫ k₁' ≅ k₁ ≫ u} {s₂ : u ≫ k₂' ≅ k₂ ≫ v}
    {s₃ : v ≫ k₃' ≅ k₃ ≫ z} {t₁ : t ≫ l₁' ≅ l₁ ≫ u₂} {t₂ : u₂ ≫ l₂' ≅ l₂ ≫ v₂}
    {t₃ : v₂ ≫ l₃' ≅ l₃ ≫ z} (e : k₁ ≫ k₂ ≫ k₃ ≅ l₁ ≫ l₂ ≫ l₃)
    (e' : k₁' ≫ k₂' ≫ k₃' ≅ l₁' ≫ l₂' ≫ l₃')
    (h : SquareComm (pasteNat s₁ (pasteNat s₂ s₃)) (pasteNat t₁ (pasteNat t₂ t₃)) e.hom e'.hom) :
    SquareComm
      (pasteNat (A.actNat s₁ (idNat x))
        (pasteNat (A.actNat s₂ (idNat x)) (A.actNat s₃ (idNat x))))
      (pasteNat (A.actNat t₁ (idNat x))
        (pasteNat (A.actNat t₂ (idNat x)) (A.actNat t₃ (idNat x))))
      (mapIso3 (A.freePseudofunctor y) e).hom (mapIso3 (A.freePseudofunctor y') e').hom := by
  have hs := (squareComm_free_mapComp A x s₁ (pasteNat s₂ s₃)).comp
    ((squareComm_free_mapComp A x s₂ s₃).whiskerLeft (A.actNat s₁ (idNat x)))
  have ht := (squareComm_free_mapComp A x t₁ (pasteNat t₂ t₃)).comp
    ((squareComm_free_mapComp A x t₂ t₃).whiskerLeft (A.actNat t₁ (idNat x)))
  simp only [mapIso3, Iso.trans_hom, Iso.symm_hom]
  exact (SquareComm.inv ((A.freePseudofunctor y).mapComp₃ k₁ k₂ k₃)
    ((A.freePseudofunctor y').mapComp₃ k₁' k₂' k₃') hs).comp ((squareComm_free_map₂ A x h).comp ht)

end FarTopology.Fusion

end
