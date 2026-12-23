import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.Category.Action.CenteredDescent
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Middle

/-!
# Componentwise centred structures

Let `PA` be a product of two tensor categories whose central functors into two pairs of tensor
categories pair up to central functors into their products. Centred structures on two bimodules
then give one on a Deligne–Kelly product of them with componentwise actions, componentwise on
pairs.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.1.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A A' PA C D E C₁ D₁ E₁ : TensorCat.{w, v, u} k}
  {πA : TensorCatProduct A A' PA} {π : TensorCatProduct C D E} {π₁ : TensorCatProduct C₁ D₁ E₁}

/-- A central functor on a product of tensor categories which on pairs is the pair of two central
functors, tensor products and half-braidings included. -/
structure PairedCentral (πA : TensorCatProduct A A' PA) (π : TensorCatProduct C D E)
    (U : A.carrier ⥤ DrinfeldCenter C.carrier) [U.Monoidal]
    (U' : A'.carrier ⥤ DrinfeldCenter D.carrier) [U'.Monoidal]
    (H : PA.carrier ⥤ DrinfeldCenter E.carrier) [H.Monoidal] where
  /-- The comparison on pairs. -/
  iso (x : A.carrier × A'.carrier) :
    (H.obj (πA.box.obj x)).1 ≅ π.box.obj ((U.obj x.1).1, (U'.obj x.2).1)
  naturality {x x' : A.carrier × A'.carrier} (f : x ⟶ x') :
    (H.map (πA.box.map f)).f ≫ (iso x').hom =
      (iso x).hom ≫ π.box.map ((U.map f.1).f ×ₘ (U'.map f.2).f)
  tensor (x x' : A.carrier × A'.carrier) :
    (μ H (πA.box.obj x) (πA.box.obj x')).f ≫ (H.map (μ πA.box x x')).f ≫ (iso (x ⊗ x')).hom =
      ((iso x).hom ⊗ₘ (iso x').hom) ≫ μ π.box _ _ ≫
        π.box.map ((μ U x.1 x'.1).f ×ₘ (μ U' x.2 x'.2).f)
  crossing (x : A.carrier × A'.carrier) (p : C.carrier × D.carrier) :
    ((H.obj (πA.box.obj x)).2.β (π.box.obj p)).hom ≫ π.box.obj p ◁ (iso x).hom =
      (iso x).hom ▷ π.box.obj p ≫ pairCrossing π.box (U.obj x.1) (U'.obj x.2) p

variable {U : A.carrier ⥤ DrinfeldCenter C.carrier} [U.Monoidal]
  {U' : A'.carrier ⥤ DrinfeldCenter D.carrier} [U'.Monoidal]
  {H : PA.carrier ⥤ DrinfeldCenter E.carrier} [H.Monoidal]
  {V : A.carrier ⥤ DrinfeldCenter C₁.carrier} [V.Monoidal]
  {V' : A'.carrier ⥤ DrinfeldCenter D₁.carrier} [V'.Monoidal]
  {K : PA.carrier ⥤ DrinfeldCenter E₁.carrier} [K.Monoidal]
  {M : TensorCatBimodule C C₁} {N : TensorCatBimodule D D₁}
  {Z : PresentableLinearCategory.{w, v, u} k}
  [MonoidalLeftAction E.carrier Z.carrier] [MonoidalRightAction E₁.carrier Z.carrier]
  [BimoduleCategory k E.carrier E₁.carrier Z.carrier]
  {box : M.carrier × N.carrier ⥤ Z.carrier}

set_option backward.isDefEq.respectTransparency false in
/-- Centred structures on two bimodules give one on their product, componentwise on pairs. -/
theorem exists_centeredStructure_of_componentwise (θ : PairedCentral πA π U U' H)
    (θ₁ : PairedCentral πA π₁ V V' K) (L : ComponentwiseLeft π.box box)
    (R : ComponentwiseRight π₁.box box) (h : IsDeligneKellyProduct k (Functor.curry.obj box))
    (hl : ∀ p : E.carrier, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Z.carrier p))
    (hl' : ∀ z : Z.carrier, IsCocontinuousLinear k (MonoidalLeftAction.actionRight E.carrier z))
    (hr : ∀ q : E₁.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionRight Z.carrier q))
    (hr' : ∀ z : Z.carrier,
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft E₁.carrier z))
    (hH : IsCocontinuousLinear k (H ⋙ DrinfeldCenter.forget E.carrier))
    (hK : IsCocontinuousLinear k (K ⋙ DrinfeldCenter.forget E₁.carrier))
    (hmid : ∀ p m n q, (L.iso p m n).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom ≫
        box.map ((BimoduleCategory.middle k p.1 m q.1).hom ×ₘ
          (BimoduleCategory.middle k p.2 n q.2).hom) =
      (BimoduleCategory.middle k (π.box.obj p) _ (π₁.box.obj q)).hom ≫
        π.box.obj p ⊴ₗ (R.iso m n q).hom ≫ (L.iso p _ _).hom)
    (η : CenteredStructure k U V M.carrier) (η' : CenteredStructure k U' V' N.carrier) :
    ∃ ξ : CenteredStructure k H K Z.carrier, ∀ x m n,
      (ξ.iso (πA.box.obj x) (box.obj (m, n))).hom ≫ _ ⊴ᵣ (θ₁.iso x).hom ≫
          (R.iso m n ((V.obj x.1).1, (V'.obj x.2).1)).hom =
        (θ.iso x).hom ⊵ₗ _ ≫ (L.iso ((U.obj x.1).1, (U'.obj x.2).1) m n).hom ≫
          box.map ((η.iso x.1 m).hom ×ₘ (η'.iso x.2 n).hom) := by
  have := Z.isLocallyPresentable
  have bm : ∀ {a₁ a₂ a₃ : M.carrier} {b₁ b₂ b₃ : N.carrier} (f : a₁ ⟶ a₂) (f' : a₂ ⟶ a₃)
      (g : b₁ ⟶ b₂) (g' : b₂ ⟶ b₃),
      box.map ((f ≫ f') ×ₘ (g ≫ g')) = box.map (f ×ₘ g) ≫ box.map (f' ×ₘ g') :=
    fun f f' g g' ↦ box.map_comp (f ×ₘ g) (f' ×ₘ g')
  -- the isomorphism on pairs
  let e : ∀ x (y : M.carrier × N.carrier),
      (H.obj (πA.box.obj x)).1 ⊙ₗ box.obj y ≅ box.obj y ⊙ᵣ (K.obj (πA.box.obj x)).1 := fun x y ↦
    ((MonoidalLeftAction.curriedAction E.carrier Z.carrier).mapIso (θ.iso x)).app (box.obj y) ≪≫
      L.iso ((U.obj x.1).1, (U'.obj x.2).1) y.1 y.2 ≪≫
      box.mapIso (Iso.prod (η.iso x.1 y.1) (η'.iso x.2 y.2)) ≪≫
      (R.iso y.1 y.2 ((V.obj x.1).1, (V'.obj x.2).1)).symm ≪≫
      (MonoidalRightAction.actionLeft E₁.carrier (box.obj y)).mapIso (θ₁.iso x).symm
  have he : ∀ x y, (e x y).hom ≫ box.obj y ⊴ᵣ (θ₁.iso x).hom ≫
      (R.iso y.1 y.2 ((V.obj x.1).1, (V'.obj x.2).1)).hom =
      (θ.iso x).hom ⊵ₗ _ ≫ (L.iso ((U.obj x.1).1, (U'.obj x.2).1) y.1 y.2).hom ≫
        box.map ((η.iso x.1 y.1).hom ×ₘ (η'.iso x.2 y.2).hom) := fun x y ↦ by
    change ((θ.iso x).hom ⊵ₗ box.obj y ≫ (L.iso _ y.1 y.2).hom ≫
      box.map ((η.iso x.1 y.1).hom ×ₘ (η'.iso x.2 y.2).hom) ≫
      (R.iso y.1 y.2 ((V.obj x.1).1, (V'.obj x.2).1)).inv ≫
      box.obj y ⊴ᵣ (θ₁.iso x).inv) ≫ _ ≫ _ = _
    simp
  have henat : ∀ x {y y' : M.carrier × N.carrier} (f : y ⟶ y'),
      (H.obj (πA.box.obj x)).1 ⊴ₗ box.map f ≫ (e x y').hom =
        (e x y).hom ≫ box.map f ⊵ᵣ (K.obj (πA.box.obj x)).1 := fun x {y y'} f ↦ by
    rw [← cancel_mono (box.obj y' ⊴ᵣ (θ₁.iso x).hom ≫
        (R.iso y'.1 y'.2 ((V.obj x.1).1, (V'.obj x.2).1)).hom), Category.assoc, Category.assoc,
      he, MonoidalLeftAction.action_exchange_assoc]
    erw [L.naturality_right_assoc _ f.1 f.2]
    rw [← bm, η.naturality_right, η'.naturality_right, bm,
      ← MonoidalRightAction.action_exchange_assoc]
    erw [R.naturality_left f.1 f.2]
    rw [reassoc_of% he]
  choose ψ hψ using fun x ↦ h.exists_natIso_pairs (hl ((H.obj (πA.box.obj x)).1))
    (hr ((K.obj (πA.box.obj x)).1)) (NatIso.ofComponents (e x) (henat x))
  obtain ⟨σ, σnat, hσ⟩ : ∃ σ : ∀ x (z : Z.carrier),
      (H.obj (πA.box.obj x)).1 ⊙ₗ z ≅ z ⊙ᵣ (K.obj (πA.box.obj x)).1,
      (∀ x {z z' : Z.carrier} (u : z ⟶ z'), (H.obj (πA.box.obj x)).1 ⊴ₗ u ≫ (σ x z').hom =
        (σ x z).hom ≫ u ⊵ᵣ (K.obj (πA.box.obj x)).1) ∧
      ∀ x m n, (σ x (box.obj (m, n))).hom ≫ _ ⊴ᵣ (θ₁.iso x).hom ≫
          (R.iso m n ((V.obj x.1).1, (V'.obj x.2).1)).hom =
        (θ.iso x).hom ⊵ₗ _ ≫ (L.iso ((U.obj x.1).1, (U'.obj x.2).1) m n).hom ≫
          box.map ((η.iso x.1 m).hom ×ₘ (η'.iso x.2 n).hom) :=
    ⟨fun x z ↦ (ψ x).app z, fun x _ _ u ↦ (ψ x).hom.naturality u, fun x m n ↦ by
      rw [Iso.app_hom, hψ]
      exact he x (m, n)⟩
  -- reductions to pairs in each variable
  have extz : ∀ {F G : Z.carrier ⥤ Z.carrier}, IsCocontinuousLinear k F →
      IsCocontinuousLinear k G → ∀ f g : ∀ z, F.obj z ⟶ G.obj z,
      (∀ {z z'} (u : z ⟶ z'), F.map u ≫ f z' = f z ≫ G.map u) →
      (∀ {z z'} (u : z ⟶ z'), F.map u ≫ g z' = g z ≫ G.map u) →
      (∀ m n, f (box.obj (m, n)) = g (box.obj (m, n))) → ∀ z, f z = g z :=
    fun hF hG f g hf hg hfg z ↦ h.app_eq hF hG f g hf hg (fun y ↦ hfg y.1 y.2) z
  have σleft : ∀ {x x' : A.carrier × A'.carrier} (f : x ⟶ x') (z : Z.carrier),
      (H.map (πA.box.map f)).f ⊵ₗ z ≫ (σ x' z).hom =
        (σ x z).hom ≫ z ⊴ᵣ (K.map (πA.box.map f)).f := fun {x x'} f z ↦ by
    refine extz (hl ((H.obj (πA.box.obj x)).1)) (hr ((K.obj (πA.box.obj x')).1))
      (fun z ↦ (H.map (πA.box.map f)).f ⊵ₗ z ≫ (σ x' z).hom)
      (fun z ↦ (σ x z).hom ≫ z ⊴ᵣ (K.map (πA.box.map f)).f) (fun {z z'} u ↦ ?_)
      (fun {z z'} u ↦ ?_) (fun m n ↦ ?_) z
    · change (H.obj (πA.box.obj x)).1 ⊴ₗ u ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ᵣ (K.obj (πA.box.obj x')).1
      erw [MonoidalLeftAction.action_exchange_assoc, σnat]
      exact (Category.assoc _ _ _).symm
    · change (H.obj (πA.box.obj x)).1 ⊴ₗ u ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ᵣ (K.obj (πA.box.obj x')).1
      erw [reassoc_of% σnat, ← MonoidalRightAction.action_exchange]
      exact (Category.assoc _ _ _).symm
    · change ((H.map (πA.box.map f)).f ⊵ₗ box.obj (m, n) ≫ (σ x' (box.obj (m, n))).hom :
          (H.obj (πA.box.obj x)).1 ⊙ₗ box.obj (m, n) ⟶
            box.obj (m, n) ⊙ᵣ (K.obj (πA.box.obj x')).1) = _
      refine (cancel_mono (box.obj (m, n) ⊴ᵣ (θ₁.iso x').hom ≫
          (R.iso m n ((V.obj x'.1).1, (V'.obj x'.2).1)).hom)).1 ?_
      rw [Category.assoc, Category.assoc, hσ, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
        θ.naturality,
        MonoidalLeftAction.comp_actionHomLeft_assoc, L.naturality_left_assoc, ← bm,
        η.naturality_left, η'.naturality_left, bm,
        ← MonoidalRightAction.actionHomRight_comp_assoc, θ₁.naturality,
        MonoidalRightAction.actionHomRight_comp_assoc, R.naturality_right, reassoc_of% hσ]
  have hHz : ∀ z : Z.carrier, IsCocontinuousLinear k
      ((H ⋙ DrinfeldCenter.forget E.carrier) ⋙ MonoidalLeftAction.actionRight E.carrier z) :=
    fun z ↦ hH.comp (hl' z)
  have hKz : ∀ z : Z.carrier, IsCocontinuousLinear k
      ((K ⋙ DrinfeldCenter.forget E₁.carrier) ⋙
        MonoidalRightAction.actionLeft E₁.carrier z) := fun z ↦ hK.comp (hr' z)
  choose φ hφ using fun z ↦ πA.isDeligneKellyProduct.exists_natIso_pairs (hHz z) (hKz z)
    (NatIso.ofComponents (fun x ↦ σ x z) fun f ↦ σleft f z)
  obtain ⟨ι, ιleft, hι⟩ : ∃ ι : ∀ a (z : Z.carrier), (H.obj a).1 ⊙ₗ z ≅ z ⊙ᵣ (K.obj a).1,
      (∀ {a a'} (f : a ⟶ a') z,
        (H.map f).f ⊵ₗ z ≫ (ι a' z).hom = (ι a z).hom ≫ z ⊴ᵣ (K.map f).f) ∧
      ∀ x z, (ι (πA.box.obj x) z).hom = (σ x z).hom :=
    ⟨fun a z ↦ (φ z).app a, fun f z ↦ (φ z).hom.naturality f, fun x z ↦ hφ z x⟩
  have exta : ∀ {F G : PA.carrier ⥤ Z.carrier}, IsCocontinuousLinear k F →
      IsCocontinuousLinear k G → ∀ f g : ∀ a, F.obj a ⟶ G.obj a,
      (∀ {a a'} (u : a ⟶ a'), F.map u ≫ f a' = f a ≫ G.map u) →
      (∀ {a a'} (u : a ⟶ a'), F.map u ≫ g a' = g a ≫ G.map u) →
      (∀ x, f (πA.box.obj x) = g (πA.box.obj x)) → ∀ a, f a = g a :=
    fun hF hG f g hf hg hfg a ↦ πA.isDeligneKellyProduct.app_eq hF hG f g hf hg hfg a
  have ιright : ∀ a {z z' : Z.carrier} (u : z ⟶ z'),
      (H.obj a).1 ⊴ₗ u ≫ (ι a z').hom = (ι a z).hom ≫ u ⊵ᵣ (K.obj a).1 := fun a {z z'} u ↦ by
    refine exta (hHz z) (hKz z') (fun a ↦ (H.obj a).1 ⊴ₗ u ≫ (ι a z').hom)
      (fun a ↦ (ι a z).hom ≫ u ⊵ᵣ (K.obj a).1) (fun {a a'} f ↦ ?_) (fun {a a'} f ↦ ?_)
      (fun x ↦ ?_) a
    · change (H.map f).f ⊵ₗ z ≫ _ ≫ _ = (_ ≫ _) ≫ z' ⊴ᵣ (K.map f).f
      erw [← MonoidalLeftAction.action_exchange_assoc, ιleft]
      exact (Category.assoc _ _ _).symm
    · change (H.map f).f ⊵ₗ z ≫ _ ≫ _ = (_ ≫ _) ≫ z' ⊴ᵣ (K.map f).f
      erw [reassoc_of% ιleft, MonoidalRightAction.action_exchange]
      exact (Category.assoc _ _ _).symm
    · rw [hι, hι]
      exact σnat x u
  have left₀ : ∀ x p m n,
      (ι (πA.box.obj x) (π.box.obj p ⊙ₗ box.obj (m, n))).hom =
        (αₗ (H.obj (πA.box.obj x)).1 (π.box.obj p) (box.obj (m, n))).inv ≫
          ((H.obj (πA.box.obj x)).2.β (π.box.obj p)).hom ⊵ₗ box.obj (m, n) ≫
            (αₗ (π.box.obj p) (H.obj (πA.box.obj x)).1 (box.obj (m, n))).hom ≫
              π.box.obj p ⊴ₗ (ι (πA.box.obj x) (box.obj (m, n))).hom ≫
                (BimoduleCategory.middle k (π.box.obj p) (box.obj (m, n))
                  (K.obj (πA.box.obj x)).1).inv := fun x p m n ↦ by
    rw [hι, hι]
    refine (cancel_mono ((L.iso p m n).hom ⊵ᵣ (K.obj (πA.box.obj x)).1 ≫
      box.obj (p.1 ⊙ₗ m, p.2 ⊙ₗ n) ⊴ᵣ (θ₁.iso x).hom ≫
        (R.iso _ _ ((V.obj x.1).1, (V'.obj x.2).1)).hom)).1 ?_
    have h₁ : ∀ (c₀ : C.carrier × D.carrier), π.box.obj c₀ ⊴ₗ (L.iso p m n).hom ≫
        (L.iso c₀ _ _).hom = (αₗ (π.box.obj c₀) (π.box.obj p) (box.obj (m, n))).inv ≫
          μ π.box c₀ p ⊵ₗ box.obj (m, n) ≫ (L.iso (c₀ ⊗ p) m n).hom ≫
            box.map ((αₗ c₀.1 p.1 m).hom ×ₘ (αₗ c₀.2 p.2 n).hom) := fun c₀ ↦ by
      rw [L.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ]
      simp
    have h₂ : ∀ (q : C₁.carrier × D₁.carrier),
        (BimoduleCategory.middle k (π.box.obj p) (box.obj (m, n)) (π₁.box.obj q)).inv ≫
          (L.iso p m n).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom =
        π.box.obj p ⊴ₗ (R.iso m n q).hom ≫ (L.iso p _ _).hom ≫
          box.map ((BimoduleCategory.middle k p.1 m q.1).inv ×ₘ
            (BimoduleCategory.middle k p.2 n q.2).inv) := fun q ↦ by
      rw [Iso.inv_comp_eq, ← reassoc_of% hmid, ← bm]
      simp
    have h₃ : (BimoduleCategory.middle k (π.box.obj p) (box.obj (m, n))
          (K.obj (πA.box.obj x)).1).inv ≫
          (π.box.obj p ⊙ₗ box.obj (m, n)) ⊴ᵣ (θ₁.iso x).hom =
        π.box.obj p ⊴ₗ (box.obj (m, n) ⊴ᵣ (θ₁.iso x).hom) ≫
          (BimoduleCategory.middle k (π.box.obj p) (box.obj (m, n)) _).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← BimoduleCategory.middle_naturality_right]
      simp
    have h₄ : (αₗ (π.box.obj p) (H.obj (πA.box.obj x)).1 (box.obj (m, n))).hom ≫
        π.box.obj p ⊴ₗ ((θ.iso x).hom ⊵ₗ box.obj (m, n)) =
        (π.box.obj p ◁ (θ.iso x).hom) ⊵ₗ box.obj (m, n) ≫ (αₗ _ _ _).hom := by
      simp
    have h₅ : (αₗ (H.obj (πA.box.obj x)).1 (π.box.obj p) (box.obj (m, n))).inv ≫
        ((θ.iso x).hom ▷ π.box.obj p) ⊵ₗ box.obj (m, n) =
        (θ.iso x).hom ⊵ₗ (π.box.obj p ⊙ₗ box.obj (m, n)) ≫ (αₗ _ _ _).inv := by
      simp
    simp only [Category.assoc]
    rw [← reassoc_of% σnat, hσ, η.iso_left_action, η'.iso_left_action,
      ← MonoidalRightAction.action_exchange_assoc, reassoc_of% h₃, h₂,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, hσ,
      MonoidalLeftAction.actionHomRight_comp_assoc, MonoidalLeftAction.actionHomRight_comp_assoc,
      L.naturality_right_assoc, reassoc_of% h₄, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      θ.crossing, MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% h₅,
      pairCrossing, MonoidalLeftAction.comp_actionHomLeft_assoc,
      MonoidalLeftAction.comp_actionHomLeft_assoc, ← reassoc_of% L.assoc]
    erw [L.naturality_left_assoc]
    simp only [bm]
    rw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% h₁]
    simp only [← bm]
    simp
  have right₀ : ∀ x m n q,
      (ι (πA.box.obj x) (box.obj (m, n) ⊙ᵣ π₁.box.obj q)).hom =
        (BimoduleCategory.middle k (H.obj (πA.box.obj x)).1 (box.obj (m, n))
            (π₁.box.obj q)).inv ≫
          (ι (πA.box.obj x) (box.obj (m, n))).hom ⊵ᵣ π₁.box.obj q ≫
            (αᵣ (box.obj (m, n)) (K.obj (πA.box.obj x)).1 (π₁.box.obj q)).inv ≫
              box.obj (m, n) ⊴ᵣ ((K.obj (πA.box.obj x)).2.β (π₁.box.obj q)).hom ≫
                (αᵣ (box.obj (m, n)) (π₁.box.obj q) (K.obj (πA.box.obj x)).1).hom :=
      fun x m n q ↦ by
    rw [hι, hι]
    refine (cancel_mono ((R.iso m n q).hom ⊵ᵣ (K.obj (πA.box.obj x)).1 ≫
      box.obj (m ⊙ᵣ q.1, n ⊙ᵣ q.2) ⊴ᵣ (θ₁.iso x).hom ≫
        (R.iso _ _ ((V.obj x.1).1, (V'.obj x.2).1)).hom)).1 ?_
    have h₁ : ∀ (r : C₁.carrier × D₁.carrier), (R.iso m n r).hom ⊵ᵣ π₁.box.obj q ≫
        (R.iso _ _ q).hom = (αᵣ (box.obj (m, n)) (π₁.box.obj r) (π₁.box.obj q)).inv ≫
          box.obj (m, n) ⊴ᵣ μ π₁.box r q ≫ (R.iso m n (r ⊗ q)).hom ≫
            box.map ((αᵣ m r.1 q.1).hom ×ₘ (αᵣ n r.2 q.2).hom) := fun r ↦ by
      rw [R.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.μ_δ]
      simp
    have h₂ : ∀ (c₀ : C.carrier × D.carrier),
        π.box.obj c₀ ⊴ₗ (R.iso m n q).hom ≫ (L.iso c₀ _ _).hom ≫
            box.map ((BimoduleCategory.middle k c₀.1 m q.1).inv ×ₘ
              (BimoduleCategory.middle k c₀.2 n q.2).inv) =
          (BimoduleCategory.middle k (π.box.obj c₀) (box.obj (m, n)) (π₁.box.obj q)).inv ≫
            (L.iso c₀ m n).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom := fun c₀ ↦ by
      rw [Iso.eq_inv_comp, ← reassoc_of% hmid, ← bm]
      simp
    have h₃ : (θ.iso x).hom ⊵ₗ (box.obj (m, n) ⊙ᵣ π₁.box.obj q) ≫
          (BimoduleCategory.middle k _ (box.obj (m, n)) (π₁.box.obj q)).inv =
        (BimoduleCategory.middle k (H.obj (πA.box.obj x)).1 (box.obj (m, n))
            (π₁.box.obj q)).inv ≫
          ((θ.iso x).hom ⊵ₗ box.obj (m, n)) ⊵ᵣ π₁.box.obj q := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← BimoduleCategory.middle_naturality_left]
      simp
    have h₄ : (box.obj (m, n) ⊴ᵣ (θ₁.iso x).hom) ⊵ᵣ π₁.box.obj q ≫
          (αᵣ (box.obj (m, n)) _ (π₁.box.obj q)).inv =
        (αᵣ (box.obj (m, n)) (K.obj (πA.box.obj x)).1 (π₁.box.obj q)).inv ≫
          box.obj (m, n) ⊴ᵣ ((θ₁.iso x).hom ▷ π₁.box.obj q) := by
      simp
    have h₅ : box.obj (m, n) ⊴ᵣ (π₁.box.obj q ◁ (θ₁.iso x).hom) ≫ (αᵣ _ _ _).hom =
        (αᵣ (box.obj (m, n)) (π₁.box.obj q) (K.obj (πA.box.obj x)).1).hom ≫
          (box.obj (m, n) ⊙ᵣ π₁.box.obj q) ⊴ᵣ (θ₁.iso x).hom := by
      simp
    simp only [Category.assoc]
    rw [← reassoc_of% σnat, hσ, η.iso_right_action, η'.iso_right_action]
    simp only [bm]
    rw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% h₂, reassoc_of% h₃]
    erw [← R.naturality_left_assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, ← hσ,
      MonoidalRightAction.comp_actionHomLeft_assoc,
      MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% h₁, reassoc_of% h₄]
    simp only [← bm]
    simp only [Iso.hom_inv_id_assoc, bm]
    erw [← R.naturality_right_assoc m n (q := ((V.obj x.1).1, (V'.obj x.2).1) ⊗ q)
      (q' := q ⊗ ((V.obj x.1).1, (V'.obj x.2).1))
      (((V.obj x.1).2.β q.1).hom ×ₘ ((V'.obj x.2).2.β q.2).hom), R.assoc]
    rw [← MonoidalRightAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc]
    simp only [Category.assoc]
    erw [← θ₁.crossing]
    rw [MonoidalRightAction.actionHomRight_comp_assoc, reassoc_of% h₅,
      MonoidalRightAction.action_exchange_assoc]
  have tensor₀ : ∀ x x' m n,
      (ι (πA.box.obj x ⊗ πA.box.obj x') (box.obj (m, n))).hom =
        (δ H (πA.box.obj x) (πA.box.obj x')).f ⊵ₗ box.obj (m, n) ≫
          (αₗ (H.obj (πA.box.obj x)).1 (H.obj (πA.box.obj x')).1 (box.obj (m, n))).hom ≫
            (H.obj (πA.box.obj x)).1 ⊴ₗ (ι (πA.box.obj x') (box.obj (m, n))).hom ≫
              (BimoduleCategory.middle k (H.obj (πA.box.obj x)).1 (box.obj (m, n))
                  (K.obj (πA.box.obj x')).1).inv ≫
                (ι (πA.box.obj x) (box.obj (m, n))).hom ⊵ᵣ (K.obj (πA.box.obj x')).1 ≫
                  (αᵣ (box.obj (m, n)) (K.obj (πA.box.obj x)).1
                      (K.obj (πA.box.obj x')).1).inv ≫
                    box.obj (m, n) ⊴ᵣ (μ K (πA.box.obj x) (πA.box.obj x')).f := fun x x' m n ↦ by
    have : IsIso (K.map (μ πA.box x x')).f :=
      inferInstanceAs (IsIso ((DrinfeldCenter.forget E₁.carrier).map (K.map (μ πA.box x x'))))
    refine (cancel_mono (box.obj (m, n) ⊴ᵣ (K.map (μ πA.box x x')).f ≫
      box.obj (m, n) ⊴ᵣ (θ₁.iso (x ⊗ x')).hom ≫
        (R.iso m n ((V.obj (x ⊗ x').1).1, (V'.obj (x ⊗ x').2).1)).hom)).1 ?_
    have hδμ : (δ H (πA.box.obj x) (πA.box.obj x')).f ≫
        (μ H (πA.box.obj x) (πA.box.obj x')).f = 𝟙 _ :=
      congrArg Center.Hom.f (Functor.Monoidal.δ_μ H _ _)
    have eH : (H.map (μ πA.box x x')).f ≫ (θ.iso (x ⊗ x')).hom =
        (δ H (πA.box.obj x) (πA.box.obj x')).f ≫ ((θ.iso x).hom ⊗ₘ (θ.iso x').hom) ≫
          μ π.box _ _ ≫ π.box.map ((μ U x.1 x'.1).f ×ₘ (μ U' x.2 x'.2).f) := by
      rw [← θ.tensor, reassoc_of% hδμ]
    have hμδU : (μ U x.1 x'.1).f ≫ (δ U x.1 x'.1).f = 𝟙 _ :=
      congrArg Center.Hom.f (Functor.Monoidal.μ_δ U _ _)
    have hμδU' : (μ U' x.2 x'.2).f ≫ (δ U' x.2 x'.2).f = 𝟙 _ :=
      congrArg Center.Hom.f (Functor.Monoidal.μ_δ U' _ _)
    have h₁ : ∀ (a c : C.carrier × D.carrier), μ π.box a c ⊵ₗ box.obj (m, n) ≫
        (L.iso (a ⊗ c) m n).hom ≫ box.map ((αₗ a.1 c.1 m).hom ×ₘ (αₗ a.2 c.2 n).hom) =
        (αₗ (π.box.obj a) (π.box.obj c) (box.obj (m, n))).hom ≫
          π.box.obj a ⊴ₗ (L.iso c m n).hom ≫ (L.iso a _ _).hom := fun a c ↦ by
      rw [L.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ]
      simp
    have h₂ : ∀ (a : C.carrier × D.carrier) (q : C₁.carrier × D₁.carrier),
        π.box.obj a ⊴ₗ (R.iso m n q).hom ≫ (L.iso a _ _).hom ≫
            box.map ((BimoduleCategory.middle k a.1 m q.1).inv ×ₘ
              (BimoduleCategory.middle k a.2 n q.2).inv) =
          (BimoduleCategory.middle k (π.box.obj a) (box.obj (m, n)) (π₁.box.obj q)).inv ≫
            (L.iso a m n).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom := fun a q ↦ by
      rw [Iso.eq_inv_comp, ← reassoc_of% hmid, ← bm]
      simp
    have h₃ : ∀ (a q : C₁.carrier × D₁.carrier), (R.iso m n a).hom ⊵ᵣ π₁.box.obj q ≫
        (R.iso _ _ q).hom ≫ box.map ((αᵣ m a.1 q.1).inv ×ₘ (αᵣ n a.2 q.2).inv) =
        (αᵣ (box.obj (m, n)) (π₁.box.obj a) (π₁.box.obj q)).inv ≫
          box.obj (m, n) ⊴ᵣ μ π₁.box a q ≫ (R.iso m n (a ⊗ q)).hom := fun a q ↦ by
      have e : (R.iso m n a).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom =
          (αᵣ (box.obj (m, n)) (π₁.box.obj a) (π₁.box.obj q)).inv ≫
            box.obj (m, n) ⊴ᵣ μ π₁.box a q ≫ (R.iso m n (a ⊗ q)).hom ≫
              box.map ((αᵣ m a.1 q.1).hom ×ₘ (αᵣ n a.2 q.2).hom) := by
        rw [R.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.μ_δ]
        simp
      rw [reassoc_of% e, ← bm]
      simp
    have h₄ : ((θ.iso x).hom ⊗ₘ (θ.iso x').hom) ⊵ₗ box.obj (m, n) ≫ (αₗ _ _ _).hom =
        (αₗ (H.obj (πA.box.obj x)).1 (H.obj (πA.box.obj x')).1 (box.obj (m, n))).hom ≫
          (H.obj (πA.box.obj x)).1 ⊴ₗ ((θ.iso x').hom ⊵ₗ box.obj (m, n)) ≫
            (θ.iso x).hom ⊵ₗ _ := by
      simp [MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [← reassoc_of% ιleft, hι, hι, hι, hσ, ← MonoidalLeftAction.comp_actionHomLeft_assoc, eH]
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    erw [L.naturality_left_assoc (p := ((U.obj x.1).1, (U'.obj x.2).1) ⊗
        ((U.obj x'.1).1, (U'.obj x'.2).1))
      (p' := ((U.obj (x ⊗ x').1).1, (U'.obj (x ⊗ x').2).1))
      ((μ U x.1 x'.1).f ×ₘ (μ U' x.2 x'.2).f)]
    have hU : ∀ {Y} (g : _ ⟶ Y),
        (μ U x.1 x'.1).f ⊵ₗ m ≫ (δ U x.1 x'.1).f ⊵ₗ m ≫ g = g := fun g ↦ by
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc]
      erw [hμδU]
      simp
    have hU' : ∀ {Y} (g : _ ⟶ Y),
        (μ U' x.2 x'.2).f ⊵ₗ n ≫ (δ U' x.2 x'.2).f ⊵ₗ n ≫ g = g := fun g ↦ by
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc]
      erw [hμδU']
      simp
    erw [← bm, η.iso_tensor, η'.iso_tensor, hU, hU']
    simp only [bm]
    erw [reassoc_of% h₁]
    rw [reassoc_of% h₄, ← MonoidalLeftAction.action_exchange_assoc]
    have h₅ : (θ.iso x).hom ⊵ₗ (box.obj (m, n) ⊙ᵣ π₁.box.obj ((V.obj x'.1).1, (V'.obj x'.2).1)) ≫
          (BimoduleCategory.middle k _ (box.obj (m, n)) _).inv =
        (BimoduleCategory.middle k (H.obj (πA.box.obj x)).1 (box.obj (m, n)) _).inv ≫
          ((θ.iso x).hom ⊵ₗ box.obj (m, n)) ⊵ᵣ _ := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← BimoduleCategory.middle_naturality_left]
      simp
    have h₆ : (H.obj (πA.box.obj x)).1 ⊴ₗ (box.obj (m, n) ⊴ᵣ (θ₁.iso x').hom) ≫
          (BimoduleCategory.middle k _ (box.obj (m, n)) _).inv =
        (BimoduleCategory.middle k (H.obj (πA.box.obj x)).1 (box.obj (m, n))
            (K.obj (πA.box.obj x')).1).inv ≫
          ((H.obj (πA.box.obj x)).1 ⊙ₗ box.obj (m, n)) ⊴ᵣ (θ₁.iso x').hom := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← BimoduleCategory.middle_naturality_right]
      simp
    have h₇ : (box.obj (m, n) ⊙ᵣ (K.obj (πA.box.obj x)).1) ⊴ᵣ (θ₁.iso x').hom ≫
          (box.obj (m, n) ⊴ᵣ (θ₁.iso x).hom) ⊵ᵣ _ ≫ (αᵣ (box.obj (m, n)) _ _).inv =
        (αᵣ (box.obj (m, n)) (K.obj (πA.box.obj x)).1 (K.obj (πA.box.obj x')).1).inv ≫
          box.obj (m, n) ⊴ᵣ ((θ₁.iso x).hom ⊗ₘ (θ₁.iso x').hom) := by
      simp [MonoidalCategory.tensorHom_def']
    erw [← L.naturality_right_assoc ((U.obj x.1).1, (U'.obj x.2).1) (η.iso x'.1 m).hom
      (η'.iso x'.2 n).hom]
    rw [← MonoidalLeftAction.action_exchange_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc]
    simp only [Category.assoc]
    erw [← hσ]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    erw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% h₂, reassoc_of% h₅,
      ← R.naturality_left_assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc]
    erw [← hσ]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    erw [reassoc_of% h₃]
    erw [← R.naturality_right m n
      (q := ((V.obj x.1).1, (V'.obj x.2).1) ⊗ ((V.obj x'.1).1, (V'.obj x'.2).1))
      (q' := ((V.obj (x ⊗ x').1).1, (V'.obj (x ⊗ x').2).1))
      ((μ V x.1 x'.1).f ×ₘ (μ V' x.2 x'.2).f)]
    rw [reassoc_of% h₆, MonoidalRightAction.action_exchange_assoc, reassoc_of% h₇,
      ← MonoidalRightAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc]
    simp only [Category.assoc]
    erw [← θ₁.tensor]
    simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
  have mi : ∀ (c : E.carrier) {z z' : Z.carrier} (u : z ⟶ z') (d : E₁.carrier),
      c ⊴ₗ (u ⊵ᵣ d) ≫ (BimoduleCategory.middle k c z' d).inv =
        (BimoduleCategory.middle k c z d).inv ≫ (c ⊴ₗ u) ⊵ᵣ d := fun c z z' u d ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← BimoduleCategory.middle_naturality]
    simp
  have ml : ∀ {c c' : E.carrier} (f : c ⟶ c') (z : Z.carrier) (d : E₁.carrier),
      f ⊵ₗ (z ⊙ᵣ d) ≫ (BimoduleCategory.middle k c' z d).inv =
        (BimoduleCategory.middle k c z d).inv ≫ (f ⊵ₗ z) ⊵ᵣ d := fun f z d ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← BimoduleCategory.middle_naturality_left]
    simp
  have mr : ∀ (c : E.carrier) (z : Z.carrier) {d d' : E₁.carrier} (g : d ⟶ d'),
      c ⊴ₗ (z ⊴ᵣ g) ≫ (BimoduleCategory.middle k c z d').inv =
        (BimoduleCategory.middle k c z d).inv ≫ (c ⊙ₗ z) ⊴ᵣ g := fun c z d d' g ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← BimoduleCategory.middle_naturality_right]
    simp
  have δl : ∀ {a a' : PA.carrier} (f : a ⟶ a') (b : PA.carrier),
      (H.map (f ▷ b)).f ≫ (δ H a' b).f = (δ H a b).f ≫ (H.map f).f ▷ (H.obj b).1 :=
    fun f b ↦ (congrArg Center.Hom.f (δ_natural_left H f b)).symm
  have δr : ∀ (a : PA.carrier) {b b' : PA.carrier} (f : b ⟶ b'),
      (H.map (a ◁ f)).f ≫ (δ H a b').f = (δ H a b).f ≫ (H.obj a).1 ◁ (H.map f).f :=
    fun a _ _ f ↦ (congrArg Center.Hom.f (δ_natural_right H a f)).symm
  have μl : ∀ {a a' : PA.carrier} (f : a ⟶ a') (b : PA.carrier),
      (K.map f).f ▷ (K.obj b).1 ≫ (μ K a' b).f = (μ K a b).f ≫ (K.map (f ▷ b)).f :=
    fun f b ↦ congrArg Center.Hom.f (μ_natural_left K f b)
  have μr : ∀ (a : PA.carrier) {b b' : PA.carrier} (f : b ⟶ b'),
      (K.obj a).1 ◁ (K.map f).f ≫ (μ K a b').f = (μ K a b).f ≫ (K.map (a ◁ f)).f :=
    fun a _ _ f ↦ congrArg Center.Hom.f (μ_natural_right K a f)
  refine ⟨{
    iso := ι
    naturality_left := ιleft
    naturality_right := ιright
    iso_left_action := fun a c z ↦ ?_
    iso_right_action := fun a z d ↦ ?_
    iso_tensor := fun a b z ↦ ?_ }, fun x m n ↦ ?_⟩
  · refine exta (hHz (c ⊙ₗ z)) (hKz (c ⊙ₗ z)) (fun a ↦ (ι a (c ⊙ₗ z)).hom)
      (fun a ↦ (αₗ (H.obj a).1 c z).inv ≫ ((H.obj a).2.β c).hom ⊵ₗ z ≫
        (αₗ c (H.obj a).1 z).hom ≫ c ⊴ₗ (ι a z).hom ≫
          (BimoduleCategory.middle k c z (K.obj a).1).inv)
      (fun f ↦ ιleft f _) (fun {a a'} f ↦ ?_) (fun x ↦ ?_) a
    · change (H.map f).f ⊵ₗ (c ⊙ₗ z) ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ =
        (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (c ⊙ₗ z) ⊴ᵣ (K.map f).f
      have e₁ : (H.map f).f ⊵ₗ (c ⊙ₗ z) ≫ (αₗ (H.obj a').1 c z).inv =
          (αₗ (H.obj a).1 c z).inv ≫ ((H.map f).f ▷ c) ⊵ₗ z := by simp
      have e₂ : (c ◁ (H.map f).f) ⊵ₗ z ≫ (αₗ c (H.obj a').1 z).hom =
          (αₗ c (H.obj a).1 z).hom ≫ c ⊴ₗ ((H.map f).f ⊵ₗ z) := by simp
      rw [reassoc_of% e₁, ← MonoidalLeftAction.comp_actionHomLeft_assoc, (H.map f).comm,
        MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% e₂,
        ← MonoidalLeftAction.actionHomRight_comp_assoc, ιleft,
        MonoidalLeftAction.actionHomRight_comp_assoc, mr]
      simp only [Category.assoc]
    refine centering_leftAction_of_values π.descendsAlong hl' hl hr (H.obj (πA.box.obj x)).2
      (ι (πA.box.obj x)) (ιright _) (fun p z ↦ ?_) c z
    exact extz ((hl (π.box.obj p)).comp (hl (H.obj (πA.box.obj x)).1))
      ((hl (π.box.obj p)).comp (hr (K.obj (πA.box.obj x)).1))
      (fun z ↦ (ι (πA.box.obj x) (π.box.obj p ⊙ₗ z)).hom)
      (fun z ↦ (αₗ (H.obj (πA.box.obj x)).1 (π.box.obj p) z).inv ≫
        ((H.obj (πA.box.obj x)).2.β (π.box.obj p)).hom ⊵ₗ z ≫
          (αₗ (π.box.obj p) (H.obj (πA.box.obj x)).1 z).hom ≫
            π.box.obj p ⊴ₗ (ι (πA.box.obj x) z).hom ≫
              (BimoduleCategory.middle k (π.box.obj p) z (K.obj (πA.box.obj x)).1).inv)
      (fun u ↦ ιright _ _) (fun {z z'} u ↦ by
        change (H.obj (πA.box.obj x)).1 ⊴ₗ (π.box.obj p ⊴ₗ u) ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ =
          (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (π.box.obj p ⊴ₗ u) ⊵ᵣ (K.obj (πA.box.obj x)).1
        have e₁ : (H.obj (πA.box.obj x)).1 ⊴ₗ (π.box.obj p ⊴ₗ u) ≫
            (αₗ (H.obj (πA.box.obj x)).1 (π.box.obj p) z').inv =
            (αₗ (H.obj (πA.box.obj x)).1 (π.box.obj p) z).inv ≫ _ ⊴ₗ u := by simp
        have e₂ : (π.box.obj p ⊗ (H.obj (πA.box.obj x)).1) ⊴ₗ u ≫
            (αₗ (π.box.obj p) (H.obj (πA.box.obj x)).1 z').hom =
            (αₗ (π.box.obj p) (H.obj (πA.box.obj x)).1 z).hom ≫ π.box.obj p ⊴ₗ (_ ⊴ₗ u) := by
          simp
        rw [reassoc_of% e₁, MonoidalLeftAction.action_exchange_assoc, reassoc_of% e₂,
          ← MonoidalLeftAction.actionHomRight_comp_assoc, ιright,
          MonoidalLeftAction.actionHomRight_comp_assoc, mi]
        simp only [Category.assoc]) (left₀ x p) z
  · refine exta (hHz (z ⊙ᵣ d)) (hKz (z ⊙ᵣ d)) (fun a ↦ (ι a (z ⊙ᵣ d)).hom)
      (fun a ↦ (BimoduleCategory.middle k (H.obj a).1 z d).inv ≫ (ι a z).hom ⊵ᵣ d ≫
        (αᵣ z (K.obj a).1 d).inv ≫ z ⊴ᵣ ((K.obj a).2.β d).hom ≫ (αᵣ z d (K.obj a).1).hom)
      (fun f ↦ ιleft f _) (fun {a a'} f ↦ ?_) (fun x ↦ ?_) a
    · change (H.map f).f ⊵ₗ (z ⊙ᵣ d) ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ =
        (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (z ⊙ᵣ d) ⊴ᵣ (K.map f).f
      have e₁ : (z ⊴ᵣ (K.map f).f) ⊵ᵣ d ≫ (αᵣ z (K.obj a').1 d).inv =
          (αᵣ z (K.obj a).1 d).inv ≫ z ⊴ᵣ ((K.map f).f ▷ d) := by simp
      have e₂ : z ⊴ᵣ (d ◁ (K.map f).f) ≫ (αᵣ z d (K.obj a').1).hom =
          (αᵣ z d (K.obj a).1).hom ≫ (z ⊙ᵣ d) ⊴ᵣ (K.map f).f := by simp
      rw [reassoc_of% (ml (H.map f).f z d), ← MonoidalRightAction.comp_actionHomLeft_assoc,
        ιleft, MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% e₁,
        ← MonoidalRightAction.actionHomRight_comp_assoc, (K.map f).comm,
        MonoidalRightAction.actionHomRight_comp_assoc, e₂]
      simp only [Category.assoc]
    refine centering_rightAction_of_values π₁.descendsAlong hr' hl hr (K.obj (πA.box.obj x)).2
      (ι (πA.box.obj x)) (ιright _) (fun z q ↦ ?_) z d
    exact extz ((hr (π₁.box.obj q)).comp (hl (H.obj (πA.box.obj x)).1))
      ((hr (π₁.box.obj q)).comp (hr (K.obj (πA.box.obj x)).1))
      (fun z ↦ (ι (πA.box.obj x) (z ⊙ᵣ π₁.box.obj q)).hom)
      (fun z ↦ (BimoduleCategory.middle k (H.obj (πA.box.obj x)).1 z (π₁.box.obj q)).inv ≫
        (ι (πA.box.obj x) z).hom ⊵ᵣ π₁.box.obj q ≫
          (αᵣ z (K.obj (πA.box.obj x)).1 (π₁.box.obj q)).inv ≫
            z ⊴ᵣ ((K.obj (πA.box.obj x)).2.β (π₁.box.obj q)).hom ≫
              (αᵣ z (π₁.box.obj q) (K.obj (πA.box.obj x)).1).hom)
      (fun u ↦ ιright _ _) (fun {z z'} u ↦ by
        change (H.obj (πA.box.obj x)).1 ⊴ₗ (u ⊵ᵣ π₁.box.obj q) ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ =
          (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (u ⊵ᵣ π₁.box.obj q) ⊵ᵣ (K.obj (πA.box.obj x)).1
        have e₁ : (u ⊵ᵣ (K.obj (πA.box.obj x)).1) ⊵ᵣ π₁.box.obj q ≫
            (αᵣ z' (K.obj (πA.box.obj x)).1 (π₁.box.obj q)).inv =
            (αᵣ z (K.obj (πA.box.obj x)).1 (π₁.box.obj q)).inv ≫ u ⊵ᵣ _ := by simp
        have e₂ : u ⊵ᵣ (π₁.box.obj q ⊗ (K.obj (πA.box.obj x)).1) ≫
            (αᵣ z' (π₁.box.obj q) (K.obj (πA.box.obj x)).1).hom =
            (αᵣ z (π₁.box.obj q) (K.obj (πA.box.obj x)).1).hom ≫ (u ⊵ᵣ _) ⊵ᵣ _ := by simp
        rw [reassoc_of% (mi (H.obj (πA.box.obj x)).1 u (π₁.box.obj q)),
          ← MonoidalRightAction.comp_actionHomLeft_assoc, ιright,
          MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% e₁,
          ← MonoidalRightAction.action_exchange_assoc, e₂]
        simp only [Category.assoc]) (fun m n ↦ right₀ x m n q) z
  · refine exta ((PA.isCocontinuousLinear_tensorLeft a).comp (hHz z))
      ((PA.isCocontinuousLinear_tensorLeft a).comp (hKz z)) (fun b ↦ (ι (a ⊗ b) z).hom)
      (fun b ↦ (δ H a b).f ⊵ₗ z ≫ (αₗ (H.obj a).1 (H.obj b).1 z).hom ≫
        (H.obj a).1 ⊴ₗ (ι b z).hom ≫ (BimoduleCategory.middle k (H.obj a).1 z (K.obj b).1).inv ≫
          (ι a z).hom ⊵ᵣ (K.obj b).1 ≫ (αᵣ z (K.obj a).1 (K.obj b).1).inv ≫ z ⊴ᵣ (μ K a b).f)
      (fun f ↦ ιleft _ _) (fun {b b'} f ↦ ?_) (fun x' ↦ ?_) b
    · change (H.map (a ◁ f)).f ⊵ₗ z ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ =
        (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _) ≫ z ⊴ᵣ (K.map (a ◁ f)).f
      have e₁ : ((H.obj a).1 ◁ (H.map f).f) ⊵ₗ z ≫ (αₗ (H.obj a).1 (H.obj b').1 z).hom =
          (αₗ (H.obj a).1 (H.obj b).1 z).hom ≫ (H.obj a).1 ⊴ₗ ((H.map f).f ⊵ₗ z) := by simp
      have e₂ : (z ⊙ᵣ (K.obj a).1) ⊴ᵣ (K.map f).f ≫ (αᵣ z (K.obj a).1 (K.obj b').1).inv =
          (αᵣ z (K.obj a).1 (K.obj b).1).inv ≫ z ⊴ᵣ ((K.obj a).1 ◁ (K.map f).f) := by simp
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, δr,
        MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% e₁,
        ← MonoidalLeftAction.actionHomRight_comp_assoc, ιleft,
        MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% (mr (H.obj a).1 z (K.map f).f),
        MonoidalRightAction.action_exchange_assoc, reassoc_of% e₂,
        ← MonoidalRightAction.actionHomRight_comp, μr,
        MonoidalRightAction.actionHomRight_comp]
      simp only [Category.assoc]
    refine exta ((PA.isCocontinuousLinear_tensorRight (πA.box.obj x')).comp (hHz z))
      ((PA.isCocontinuousLinear_tensorRight (πA.box.obj x')).comp (hKz z))
      (fun a ↦ (ι (a ⊗ πA.box.obj x') z).hom)
      (fun a ↦ (δ H a (πA.box.obj x')).f ⊵ₗ z ≫ (αₗ (H.obj a).1 _ z).hom ≫
        (H.obj a).1 ⊴ₗ (ι (πA.box.obj x') z).hom ≫
          (BimoduleCategory.middle k (H.obj a).1 z (K.obj (πA.box.obj x')).1).inv ≫
            (ι a z).hom ⊵ᵣ (K.obj (πA.box.obj x')).1 ≫ (αᵣ z (K.obj a).1 _).inv ≫
              z ⊴ᵣ (μ K a (πA.box.obj x')).f)
      (fun f ↦ ιleft _ _) (fun {a a'} f ↦ ?_) (fun x ↦ ?_) a
    · change (H.map (f ▷ πA.box.obj x')).f ⊵ₗ z ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ =
        (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _) ≫ z ⊴ᵣ (K.map (f ▷ πA.box.obj x')).f
      have e₁ : ((H.map f).f ▷ (H.obj (πA.box.obj x')).1) ⊵ₗ z ≫ (αₗ (H.obj a').1 _ z).hom =
          (αₗ (H.obj a).1 (H.obj (πA.box.obj x')).1 z).hom ≫ (H.map f).f ⊵ₗ _ := by simp
      have e₂ : (z ⊴ᵣ (K.map f).f) ⊵ᵣ (K.obj (πA.box.obj x')).1 ≫ (αᵣ z (K.obj a').1 _).inv =
          (αᵣ z (K.obj a).1 (K.obj (πA.box.obj x')).1).inv ≫ z ⊴ᵣ ((K.map f).f ▷ _) := by simp
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, δl,
        MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% e₁,
        ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% (ml (H.map f).f),
        ← MonoidalRightAction.comp_actionHomLeft_assoc, ιleft,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% e₂,
        ← MonoidalRightAction.actionHomRight_comp, μl,
        MonoidalRightAction.actionHomRight_comp]
      simp only [Category.assoc]
    exact extz (hl _) (hr _)
      (fun z ↦ (ι (πA.box.obj x ⊗ πA.box.obj x') z).hom)
      (fun z ↦ (δ H (πA.box.obj x) (πA.box.obj x')).f ⊵ₗ z ≫
        (αₗ (H.obj (πA.box.obj x)).1 (H.obj (πA.box.obj x')).1 z).hom ≫
          (H.obj (πA.box.obj x)).1 ⊴ₗ (ι (πA.box.obj x') z).hom ≫
            (BimoduleCategory.middle k (H.obj (πA.box.obj x)).1 z
                (K.obj (πA.box.obj x')).1).inv ≫
              (ι (πA.box.obj x) z).hom ⊵ᵣ (K.obj (πA.box.obj x')).1 ≫
                (αᵣ z (K.obj (πA.box.obj x)).1 (K.obj (πA.box.obj x')).1).inv ≫
                  z ⊴ᵣ (μ K (πA.box.obj x) (πA.box.obj x')).f)
      (fun u ↦ ιright _ _) (fun {z z'} u ↦ by
        change (H.obj (πA.box.obj x ⊗ πA.box.obj x')).1 ⊴ₗ u ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ =
          (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _) ≫ u ⊵ᵣ (K.obj (πA.box.obj x ⊗ πA.box.obj x')).1
        have e₁ : ((H.obj (πA.box.obj x)).1 ⊗ (H.obj (πA.box.obj x')).1) ⊴ₗ u ≫
            (αₗ (H.obj (πA.box.obj x)).1 (H.obj (πA.box.obj x')).1 z').hom =
            (αₗ (H.obj (πA.box.obj x)).1 (H.obj (πA.box.obj x')).1 z).hom ≫ _ ⊴ₗ (_ ⊴ₗ u) := by
          simp
        have e₂ : (u ⊵ᵣ (K.obj (πA.box.obj x)).1) ⊵ᵣ (K.obj (πA.box.obj x')).1 ≫
            (αᵣ z' (K.obj (πA.box.obj x)).1 (K.obj (πA.box.obj x')).1).inv =
            (αᵣ z (K.obj (πA.box.obj x)).1 (K.obj (πA.box.obj x')).1).inv ≫ u ⊵ᵣ _ := by simp
        erw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% e₁,
          ← MonoidalLeftAction.actionHomRight_comp_assoc, ιright,
          MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% (mi _ u),
          ← MonoidalRightAction.comp_actionHomLeft_assoc, ιright,
          MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% e₂,
          ← MonoidalRightAction.action_exchange]
        simp only [Category.assoc]) (tensor₀ x x') z
  · rw [hι]
    exact hσ x m n

end Canon
