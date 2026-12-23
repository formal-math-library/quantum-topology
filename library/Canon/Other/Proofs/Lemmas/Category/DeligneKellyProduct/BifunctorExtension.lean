import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Family

/-!
# Isomorphisms of bifunctors on two Deligne–Kelly products

An isomorphism between two bifunctors on two products, both cocontinuous and linear in each
variable, is determined by and may be given on the pairs of pairs.
-/

open CategoryTheory Limits

namespace Canon

universe w v u₁ u₂ u₃ u₄ u

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {C' : Type u₃} [Category.{v} C'] [Preadditive C'] [Linear k C']
  {D' : Type u₄} [Category.{v} D'] [Preadditive D'] [Linear k D']
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  {box : C × D ⥤ P} {box' : C' × D' ⥤ Q}

/-- An isomorphism given on pairs of pairs, natural in both, between bifunctors on two products
which are cocontinuous in each variable extends to an isomorphism of the bifunctors. -/
theorem IsDeligneKellyProduct.exists_bifunctor_natIso
    (h : IsDeligneKellyProduct k (Functor.curry.obj box))
    (h' : IsDeligneKellyProduct k (Functor.curry.obj box')) {T T' : P ⥤ Q ⥤ L}
    (hT : ∀ p, IsCocontinuousLinear k (T.obj p)) (hT₂ : ∀ q, IsCocontinuousLinear k (T.flip.obj q))
    (hT' : ∀ p, IsCocontinuousLinear k (T'.obj p))
    (hT'₂ : ∀ q, IsCocontinuousLinear k (T'.flip.obj q))
    (θ : ∀ x y, (T.obj (box.obj x)).obj (box'.obj y) ≅ (T'.obj (box.obj x)).obj (box'.obj y))
    (hθ₁ : ∀ {x x'} (f : x ⟶ x') y, (T.map (box.map f)).app (box'.obj y) ≫ (θ x' y).hom =
      (θ x y).hom ≫ (T'.map (box.map f)).app (box'.obj y))
    (hθ₂ : ∀ x {y y'} (g : y ⟶ y'), (T.obj (box.obj x)).map (box'.map g) ≫ (θ x y').hom =
      (θ x y).hom ≫ (T'.obj (box.obj x)).map (box'.map g)) :
    ∃ η : T ≅ T', ∀ x y, (η.hom.app (box.obj x)).app (box'.obj y) = (θ x y).hom := by
  -- the second variable, at a pair in the first
  choose α hα using fun x ↦ h'.exists_natIso_pairs (hT (box.obj x)) (hT' (box.obj x))
    (NatIso.ofComponents (θ x) fun g ↦ hθ₂ x g)
  have hnat : ∀ {x x'} (f : x ⟶ x'),
      T.map (box.map f) ≫ (α x').hom = (α x).hom ≫ T'.map (box.map f) := fun {x x'} f ↦
    h'.natTrans_ext_pairs (hT _) (hT' _) fun y ↦ by
      simp only [NatTrans.comp_app, hα, NatIso.ofComponents_hom_app]
      exact hθ₁ f y
  -- the first variable
  choose β hβ using fun q ↦ h.exists_natIso_pairs (hT₂ q) (hT'₂ q)
    (NatIso.ofComponents (fun x ↦ (α x).app q) fun f ↦ congr_app (hnat f) q)
  have hnat' : ∀ {q q'} (g : q ⟶ q'),
      T.flip.map g ≫ (β q').hom = (β q).hom ≫ T'.flip.map g := fun {q q'} g ↦
    h.natTrans_ext_pairs (hT₂ _) (hT'₂ _) fun x ↦ by
      simp only [NatTrans.comp_app, hβ]
      exact (α x).hom.naturality g
  refine ⟨NatIso.ofComponents (fun p ↦ NatIso.ofComponents (fun q ↦ (β q).app p)
    fun g ↦ congr_app (hnat' g) p) fun {p p'} f ↦ NatTrans.ext (funext fun q ↦
      (β q).hom.naturality f), fun x y ↦ ?_⟩
  exact (hβ (box'.obj y) x).trans (hα x y)

end Canon
