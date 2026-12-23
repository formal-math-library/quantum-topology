/-
Associativity isomorphisms read through the reversed braiding in the other order.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.SwapProduct

/-!
# Exchanging the factors in associativity isomorphisms

When the factors of four products of module categories are exchanged, the inverse of an
associativity isomorphism is one between the exchanged products, and the pentagon holds for these
exactly when it holds for the given ones.

* `TensorCat.SemisimpleModuleCat.swapAssocIso`: the isomorphism.
* `TensorCat.SemisimpleModuleCat.swap_pentagon`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace CrossedGlue

variable {L : Type u} [Category.{v} L]

/-- A square with two isomorphisms, inverted. -/
theorem inv_square {A A' B B' : L} {p : A ⟶ A'} {q : B ⟶ B'} {a : A ≅ B} {a' : A' ≅ B'}
    (h : p ≫ a'.hom = a.hom ≫ q) : q ≫ a'.inv = a.inv ≫ p := by
  rw [← cancel_epi a.hom, ← reassoc_of% h, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]

/-- The right balancing law, inverted. -/
theorem inv_balancing_right {A A₁ A₂ B E : L} {p : A ⟶ A₁} {b : A₁ ≅ A₂} {a' : A₂ ≅ E}
    {a : A ≅ B} {c : B ≅ E} (h : p ≫ b.hom ≫ a'.hom = a.hom ≫ c.hom) :
    c.inv ≫ a.inv ≫ p = a'.inv ≫ b.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← reassoc_of% h]
  simp

/-- The left balancing law, inverted. -/
theorem inv_balancing_left {A A₁ B B₁ E : L} {p : A ≅ A₁} {a : A₁ ≅ B} {q : B ⟶ E}
    {a' : A ≅ B₁} {b : B₁ ≅ E} (h : p.hom ≫ a.hom ≫ q = a'.hom ≫ b.hom) :
    q ≫ b.inv ≫ a'.inv = a.inv ≫ p.inv := by
  rw [← cancel_epi a.hom, ← cancel_epi p.hom, reassoc_of% h]
  simp

/-- The law for an outer action, inverted. -/
theorem inv_outer {A A₁ B B₁ E : L} {r : A ⟶ A₁} {b : A₁ ≅ E} {a' : A ≅ B} {p : B ⟶ B₁}
    {q : B₁ ⟶ E} (h : r ≫ b.hom = a'.hom ≫ p ≫ q) : p ≫ q ≫ b.inv = a'.inv ≫ r := by
  rw [← cancel_epi a'.hom, ← reassoc_of% h]
  simp

/-- The law for an outer action read backwards, inverted. -/
theorem inv_outer' {A A₁ A₂ B E : L} {p : A ⟶ A₁} {q : A₁ ⟶ A₂} {b : A₂ ≅ E} {a' : A ≅ B}
    {r : B ⟶ E} (h : p ≫ q ≫ b.hom = a'.hom ≫ r) : r ≫ b.inv = a'.inv ≫ p ≫ q := by
  rw [← cancel_epi a'.hom, ← reassoc_of% h]
  simp

end CrossedGlue

open CrossedGlue

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M₁ M₂ M₃ M₁₂ M₂₃ X : SemisimpleModuleCat k C}

/-- The inverse of an associativity isomorphism, between the exchanged products. -/
def swapAssocIso {cP : FinBimodCat.Composite M₁.toBimod M₂.toBimod M₁₂.toBimod}
    {cX : FinBimodCat.Composite M₁₂.toBimod M₃.toBimod X.toBimod}
    {cQ : FinBimodCat.Composite M₂.toBimod M₃.toBimod M₂₃.toBimod}
    {cY : FinBimodCat.Composite M₁.toBimod M₂₃.toBimod X.toBimod}
    (a : BimodClass.AssocIso cP cX cQ cY) :
    BimodClass.AssocIso (swapComposite cQ) (swapComposite cY) (swapComposite cP)
      (swapComposite cX) where
  iso (x : M₃.toBimod.carrier) (n : M₂.toBimod.carrier) (m : M₁.toBimod.carrier) :=
    (a.iso m n x).symm
  iso_naturality {x x' : M₃.toBimod.carrier} {n n' : M₂.toBimod.carrier}
      {m m' : M₁.toBimod.carrier} (f : x ⟶ x') (g : n ⟶ n') (h : m ⟶ m') := by
    change (cY.functor.functor.obj m).map ((cQ.functor.functor.obj n).map f ≫
          (cQ.functor.functor.map g).app x') ≫
        (cY.functor.functor.map h).app ((cQ.functor.functor.obj n').obj x') ≫
          (a.iso m' n' x').inv =
      (a.iso m n x).inv ≫ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).map f ≫
        (cX.functor.functor.map ((cP.functor.functor.obj m).map g ≫
          (cP.functor.functor.map h).app n')).app x'
    have e := inv_square ((Category.assoc _ _ _).trans (a.iso_naturality h g f))
    simp only [Category.assoc, Functor.map_comp, NatTrans.comp_app, NatTrans.naturality,
      NatTrans.naturality_assoc] at e ⊢
    exact e
  iso_balancing_left (x : M₃.toBimod.carrier) β (n : M₂.toBimod.carrier)
      (m : M₁.toBimod.carrier) :=
    inv_balancing_right (b := cX.functor.balancing _ β x) (a' := a.iso m n (β ⊙ₗ x))
      (a := a.iso m (n ⊙ᵣ β) x)
      (c := (cY.functor.functor.obj m).mapIso (cQ.functor.balancing n β x))
      (a.iso_balancing_right m n β x)
  iso_balancing_right (x : M₃.toBimod.carrier) (n : M₂.toBimod.carrier) γ
      (m : M₁.toBimod.carrier) :=
    inv_balancing_left
      (p := (cX.functor.functor.mapIso (cP.functor.balancing m γ n)).app x)
      (a := a.iso m (γ ⊙ₗ n) x) (a' := a.iso (m ⊙ᵣ γ) n x)
      (b := cY.functor.balancing m γ _) (a.iso_balancing_left m γ n x)
  iso_left α (x : M₃.toBimod.carrier) (n : M₂.toBimod.carrier) (m : M₁.toBimod.carrier) :=
    inv_outer (a' := a.iso m n (x ⊙ᵣ α))
      (b := ((MonoidalRightAction.curriedAction C.carrier X.toBimod.carrier).obj α).mapIso
        (a.iso m n x))
      (a.iso_right m n x α)
  iso_right (x : M₃.toBimod.carrier) (n : M₂.toBimod.carrier) (m : M₁.toBimod.carrier) d :=
    inv_outer' (a' := a.iso (d ⊙ₗ m) n x)
      (b := ((MonoidalLeftAction.curriedAction C.carrier X.toBimod.carrier).obj d).mapIso
        (a.iso m n x))
      (a.iso_left d m n x)

variable {E₁ E₂ E₃ E₄ E₁₂ E₂₃ E₃₄ E₁₂₃ E₂₃₄ E : SemisimpleModuleCat k C}
  {T₁₂ : FinBimodCat.Composite E₁.toBimod E₂.toBimod E₁₂.toBimod}
  {T₂₃ : FinBimodCat.Composite E₂.toBimod E₃.toBimod E₂₃.toBimod}
  {T₃₄ : FinBimodCat.Composite E₃.toBimod E₄.toBimod E₃₄.toBimod}
  {L₁₂₃ : FinBimodCat.Composite E₁₂.toBimod E₃.toBimod E₁₂₃.toBimod}
  {R₁₂₃ : FinBimodCat.Composite E₁.toBimod E₂₃.toBimod E₁₂₃.toBimod}
  {L₂₃₄ : FinBimodCat.Composite E₂₃.toBimod E₄.toBimod E₂₃₄.toBimod}
  {R₂₃₄ : FinBimodCat.Composite E₂.toBimod E₃₄.toBimod E₂₃₄.toBimod}
  {L : FinBimodCat.Composite E₁₂₃.toBimod E₄.toBimod E.toBimod}
  {J : FinBimodCat.Composite E₁₂.toBimod E₃₄.toBimod E.toBimod}
  {R : FinBimodCat.Composite E₁.toBimod E₂₃₄.toBimod E.toBimod}

/-- A pentagon gives the pentagon of the exchanged isomorphisms. -/
theorem swap_pentagon (A₁ : BimodClass.AssocIso L₁₂₃ L T₃₄ J)
    (A₂ : BimodClass.AssocIso T₁₂ J R₂₃₄ R) (A₃ : BimodClass.AssocIso T₁₂ L₁₂₃ T₂₃ R₁₂₃)
    (A₄ : BimodClass.AssocIso R₁₂₃ L L₂₃₄ R) (A₅ : BimodClass.AssocIso T₂₃ L₂₃₄ T₃₄ R₂₃₄)
    (h : ∀ (a : E₁.toBimod.carrier) (b : E₂.toBimod.carrier) (c : E₃.toBimod.carrier)
      (d : E₄.toBimod.carrier),
      (A₁.iso ((T₁₂.functor.functor.obj a).obj b) c d).hom ≫
          (A₂.iso a b ((T₃₄.functor.functor.obj c).obj d)).hom =
        (L.functor.functor.map (A₃.iso a b c).hom).app d ≫
          (A₄.iso a ((T₂₃.functor.functor.obj b).obj c) d).hom ≫
            (R.functor.functor.obj a).map (A₅.iso b c d).hom)
    (d : E₄.revBimod.carrier) (c : E₃.revBimod.carrier) (b : E₂.revBimod.carrier)
    (a : E₁.revBimod.carrier) :
    ((swapAssocIso A₂).iso (((swapComposite T₃₄).functor.functor.obj d).obj c) b a).hom ≫
        ((swapAssocIso A₁).iso d c (((swapComposite T₁₂).functor.functor.obj b).obj a)).hom =
      ((swapComposite R).functor.functor.map ((swapAssocIso A₅).iso d c b).hom).app a ≫
        ((swapAssocIso A₄).iso d (((swapComposite T₂₃).functor.functor.obj c).obj b) a).hom ≫
          ((swapComposite L).functor.functor.obj d).map ((swapAssocIso A₃).iso c b a).hom := by
  have e := congrArg Iso.inv (Iso.ext (α := A₁.iso ((T₁₂.functor.functor.obj a).obj b) c d ≪≫
    A₂.iso a b ((T₃₄.functor.functor.obj c).obj d))
    (β := (L.functor.functor.mapIso (A₃.iso a b c)).app d ≪≫
      A₄.iso a ((T₂₃.functor.functor.obj b).obj c) d ≪≫
        (R.functor.functor.obj a).mapIso (A₅.iso b c d)) (h a b c d))
  exact e.trans (Category.assoc _ _ _)

end SemisimpleModuleCat

end TensorCat

end
