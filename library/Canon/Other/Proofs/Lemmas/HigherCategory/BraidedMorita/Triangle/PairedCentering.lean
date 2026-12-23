import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.RightExchange

/-!
# The commutation of a paired element on central objects

When one of the two agreements of a crossed element is multiplication by a morphism, the
commutation of the paired element is moving past the first element, balancing and moving past the
second, as centred structures do.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u u₁ u₂ u₃ u₄

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {T : Type u₂} [Category.{v} T] [MonoidalCategory T] [Preadditive T] [Linear k T]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction D M] [MonoidalRightAction T M] [BimoduleCategory k D T M]
  {N : Type u₄} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction T N] [MonoidalRightAction D N] [BimoduleCategory k T D N]
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction D Z] [MonoidalRightAction D Z] [BimoduleCategory k D D Z]
  (B : BimoduleBalancedFunctor k D T D M N Z) {e : M} {f : N} {F : CrossingFrame D T}
  (l : F.Left (BimoduleCategory.middle k) e) (r : F.Right (BimoduleCategory.middle k) f)
  {x : D} {t : T} (c : x ⊙ₗ e ⟶ e ⊙ᵣ t) (c' : t ⊙ₗ f ⟶ f ⊙ᵣ x)

/-- If the second element's agreement at `x` is multiplication by a morphism, the commutation at
`x` is composed of movements past the two elements. -/
theorem pairedCommutation_hom_of_agree_right (g : F.fst.obj x ⟶ F.mid.obj x)
    (hg : (r.agree x).hom = g ⊵ₗ f) (s : t ⟶ F.snd.obj x)
    (hc : c ≫ e ⊴ᵣ s ≫ (l.agree x).hom = (l.move x).hom ≫ e ⊴ᵣ g)
    (hc' : c' = s ⊵ₗ f ≫ (r.move x).hom) :
    (pairedCommutation B l r x).hom ≫ (B.rightIso e f x).hom =
      (B.leftIso x e f).hom ≫ (B.toFunctor.map c).app f ≫ (B.balance e t f).hom ≫
        (B.toFunctor.obj e).map c' := by
  have h : (l.move x).hom ≫ e ⊴ᵣ g ≫ (l.agree x).inv = c ≫ e ⊴ᵣ s := by
    rw [← reassoc_of% hc]
    simp
  simp only [pairedCommutation, rightGenerator, secondAgreeGenerator, leftGenerator,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id, hg,
    hc']
  rw [← reassoc_of% (B.balance_naturality_middle e g f), Iso.hom_inv_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, Category.assoc, h, Functor.map_comp (B.toFunctor.obj e),
    Functor.map_comp B.toFunctor, NatTrans.comp_app, Category.assoc,
    reassoc_of% (B.balance_naturality_middle e s f)]

/-- If the first element's agreement at `x` is multiplication by a morphism, the commutation at
`x` is composed of movements past the two elements. -/
theorem pairedCommutation_hom_of_agree_left (g : F.snd.obj x ≅ F.mid.obj x)
    (hg : (l.agree x).hom = e ⊴ᵣ g.hom) (s : t ⟶ F.fst.obj x)
    (hc : c ≫ e ⊴ᵣ s = (l.move x).hom)
    (hc' : c' = s ⊵ₗ f ≫ (r.agree x).hom ≫ g.inv ⊵ₗ f ≫ (r.move x).hom) :
    (pairedCommutation B l r x).hom ≫ (B.rightIso e f x).hom =
      (B.leftIso x e f).hom ≫ (B.toFunctor.map c).app f ≫ (B.balance e t f).hom ≫
        (B.toFunctor.obj e).map c' := by
  have h : (B.balance e (F.mid.obj x) f).inv ≫ (B.toFunctor.map (l.agree x).inv).app f ≫
      (B.balance e (F.snd.obj x) f).hom = (B.toFunctor.obj e).map (g.inv ⊵ₗ f) := by
    have e₁ : (l.agree x).inv = e ⊴ᵣ g.inv := by
      rw [← cancel_epi (l.agree x).hom, Iso.hom_inv_id, hg]
      simp
    rw [e₁, B.balance_naturality_middle, Iso.inv_hom_id_assoc]
  simp only [pairedCommutation, rightGenerator, secondAgreeGenerator, leftGenerator,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    hc', ← hc]
  rw [reassoc_of% h]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% (B.balance_naturality_middle e s f)]

end Canon
