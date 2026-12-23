import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeExtension
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Actions of a composite of central algebras

A monoidal functor from pairs to cocontinuous linear endofunctors, cocontinuous in each variable,
with a monoidal isomorphism between the two images of the middle category crossing pairs by the
half-braidings, extends to a monoidal functor on a composite of the two central algebras. So an
action of pairs balanced in this way is an action of the composite, from either side.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}

namespace CentralAlgebraComposition

variable (γ : CentralAlgebraComposition C D T) (M : PresentableLinearCategory.{w, v, u} k)

/-- The value at an object of a functor to cocontinuous linear endofunctors. -/
abbrev evalAt (Φ : C.carrier × D.carrier ⥤ CocontinuousLinearFunctor k M.carrier M.carrier)
    (m : M.carrier) : C.carrier × D.carrier ⥤ M.carrier :=
  Φ ⋙ ObjectProperty.ι _ ⋙ (evaluation M.carrier M.carrier).obj m

/-- A functor from pairs to cocontinuous linear endofunctors, cocontinuous at every object and
balanced over the middle category, extends to the composite. -/
theorem exists_pointwiseExtension
    (Φ : C.carrier × D.carrier ⥤ CocontinuousLinearFunctor k M.carrier M.carrier)
    (hΦ : ∀ m, IsCocontinuousBilinear k (Functor.curry.obj (evalAt M Φ m)))
    (bal : ∀ c b d, Φ.obj (c ⊗ C.rightFunctor.obj b, d) ≅ Φ.obj (c, D.leftFunctor.obj b ⊗ d))
    (naturality_left : ∀ {c c' : C.carrier} (f : c ⟶ c') b d,
      Φ.map (f ▷ C.rightFunctor.obj b ×ₘ 𝟙 d) ≫ (bal c' b d).hom =
        (bal c b d).hom ≫ Φ.map (f ×ₘ 𝟙 (D.leftFunctor.obj b ⊗ d)))
    (naturality_middle : ∀ c {b b' : B.carrier} (g : b ⟶ b') d,
      Φ.map (c ◁ C.rightFunctor.map g ×ₘ 𝟙 d) ≫ (bal c b' d).hom =
        (bal c b d).hom ≫ Φ.map (𝟙 c ×ₘ D.leftFunctor.map g ▷ d))
    (naturality_right : ∀ c b {d d' : D.carrier} (h : d ⟶ d'),
      Φ.map (𝟙 (c ⊗ C.rightFunctor.obj b) ×ₘ h) ≫ (bal c b d').hom =
        (bal c b d).hom ≫ Φ.map (𝟙 c ×ₘ D.leftFunctor.obj b ◁ h))
    (pentagon : ∀ c b b' d, (bal c (b ⊗ b') d).hom ≫
        Φ.map (𝟙 c ×ₘ (δ D.leftFunctor b b' ▷ d ≫ (α_ _ _ d).hom)) =
      Φ.map ((c ◁ δ C.rightFunctor b b' ≫ (α_ c _ _).inv) ×ₘ 𝟙 d) ≫
        (bal (c ⊗ C.rightFunctor.obj b) b' d).hom ≫
          (bal c b (D.leftFunctor.obj b' ⊗ d)).hom)
    (triangle : ∀ c d, (bal c (𝟙_ B.carrier) d).hom ≫
        Φ.map (𝟙 c ×ₘ (η D.leftFunctor ▷ d ≫ (λ_ d).hom)) =
      Φ.map ((c ◁ η C.rightFunctor ≫ (ρ_ c).hom) ×ₘ 𝟙 d)) :
    ∃ (G : T.carrier ⥤ CocontinuousLinearFunctor k M.carrier M.carrier) (α : γ.proj ⋙ G ≅ Φ),
      (∀ m, IsCocontinuousLinear k ((G ⋙ ObjectProperty.ι _).flip.obj m)) ∧
        ∀ c b d, G.map (middleBalance γ.middle c b d).hom ≫
            α.hom.app (c, D.leftFunctor.obj b ⊗ d) =
          α.hom.app (c ⊗ C.rightFunctor.obj b, d) ≫ (bal c b d).hom := by
  have := M.isLocallyPresentable
  let := restrictRightAction C.rightFunctor C.carrier
  let := restrictLeftAction D.leftFunctor D.carrier
  let J := ObjectProperty.ι (cocontinuousLinearFunctors k M.carrier M.carrier)
  let Fobj (m : M.carrier) :
      CocontinuousBalancedFunctor k B.carrier C.carrier D.carrier M.carrier :=
    { obj :=
        { toFunctor := Functor.curry.obj (evalAt M Φ m)
          rightExactLinear_left := fun c ↦
            ((hΦ m).cocontinuousLinear_left c).isRightExactLinear k
          rightExactLinear_right := fun d ↦
            ((hΦ m).cocontinuousLinear_right d).isRightExactLinear k
          balance := fun c b d ↦ (J.mapIso (bal c b d)).app m
          balance_naturality_left := fun f b d ↦
            congr_app (congrArg J.map (naturality_left f b d)) m
          balance_naturality_middle := fun c _ _ g d ↦
            congr_app (congrArg J.map (naturality_middle c g d)) m
          balance_naturality_right := fun c b _ _ g ↦
            congr_app (congrArg J.map (naturality_right c b g)) m
          pentagon := fun c b b' d ↦
            congr_app (congrArg J.map (pentagon c b b' d)) m
          triangle := fun c d ↦ congr_app (congrArg J.map (triangle c d)) m }
      property := hΦ m }
  let F : M.carrier ⥤
      CocontinuousBalancedFunctor k B.carrier C.carrier D.carrier M.carrier :=
    { obj := Fobj
      map := fun {x y} f ↦ ObjectProperty.homMk
        { toNatTrans := Functor.curry.map
            (Functor.whiskerLeft Φ (Functor.whiskerLeft J ((evaluation _ _).map f)))
          comm := fun c b d ↦ ((J.mapIso (bal c b d)).hom.naturality f).symm }
      map_id := fun m ↦ ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext
        (NatTrans.ext (funext fun c ↦ NatTrans.ext (funext fun d ↦ (Φ.obj (c, d)).obj.map_id m))))
      map_comp := fun f g ↦ ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext
        (NatTrans.ext (funext fun c ↦ NatTrans.ext (funext fun d ↦
          (Φ.obj (c, d)).obj.map_comp f g)))) }
  let S := γ.universal.liftFamily F
  let e (m : M.carrier) (c : C.carrier) (d : D.carrier) := γ.universal.liftFamilyIso F m c d
  have hS : ∀ m, IsCocontinuousLinear k (S.obj m) :=
    fun m ↦ γ.universal.isCocontinuousLinear_liftFamily_obj F m
  have hS' : ∀ p, IsCocontinuousLinear k (S.flip.obj p) :=
    fun p ↦ γ.universal.isCocontinuousLinear_liftFamily_flip F
      (fun c d ↦ (Φ.obj (c, d)).obj) (fun c d ↦ (Φ.obj (c, d)).property) e
      (fun f c d ↦ γ.universal.liftFamilyIso_naturality_param F f c d) p
  let G : T.carrier ⥤ CocontinuousLinearFunctor k M.carrier M.carrier :=
    ObjectProperty.lift _ S.flip hS'
  let a (x : C.carrier × D.carrier) : G.obj (γ.proj.obj x) ≅ Φ.obj x :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun m ↦ e m x.1 x.2)
      fun f ↦ γ.universal.liftFamilyIso_naturality_param F f x.1 x.2)
  let α : γ.proj ⋙ G ≅ Φ := NatIso.ofComponents a fun {x y} f ↦ by
    have hl : G.map (γ.proj.map (f.1 ×ₘ 𝟙 x.2)) ≫ (a (y.1, x.2)).hom =
        (a x).hom ≫ Φ.map (f.1 ×ₘ 𝟙 x.2) := J.map_injective (NatTrans.ext (funext fun m ↦
      γ.universal.liftFamilyIso_naturality_left F m f.1 x.2))
    have hr : G.map (γ.proj.map (𝟙 y.1 ×ₘ f.2)) ≫ (a y).hom =
        (a (y.1, x.2)).hom ≫ Φ.map (𝟙 y.1 ×ₘ f.2) := J.map_injective (NatTrans.ext (funext fun m ↦
      γ.universal.liftFamilyIso_naturality_right F m y.1 f.2))
    have hf : f = (f.1 ×ₘ 𝟙 x.2 : x ⟶ (y.1, x.2)) ≫ (𝟙 y.1 ×ₘ f.2 : (y.1, x.2) ⟶ y) :=
      Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
    rw [hf]
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    rw [hr, reassoc_of% hl]
  exact ⟨G, α, fun m ↦ hS m, fun c b d ↦ J.map_injective (NatTrans.ext (funext fun m ↦
    γ.universal.liftFamilyIso_balance F m c b d))⟩

/-- A functor that carries the balancings to those of a monoidal functor on pairs carries the
middle isomorphisms tensored with pairs to the corresponding ones. -/
theorem map_whiskeredMiddle {L : Type*} [Category L] [MonoidalCategory L]
    {Φ : C.carrier × D.carrier ⥤ L} [Φ.Monoidal]
    {θ : C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ Φ ≅
      D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ Φ}
    (hθ : ∀ b y, δ Φ ((C.central.right.obj b).1, 𝟙_ D.carrier) y ≫ θ.hom.app b ▷ Φ.obj y ≫
        μ Φ (𝟙_ C.carrier, (D.central.left.obj b).1) y =
      Φ.map (crossLeft b y) ≫
        whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
          (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) Φ (fun b ↦ θ.hom.app b) y b ≫
            Φ.map (crossRight b y))
    {G : T.carrier ⥤ L} (α : γ.proj ⋙ G ≅ Φ)
    (hbal : ∀ c b d, G.map (middleBalance γ.middle c b d).hom ≫
        α.hom.app (c, D.leftFunctor.obj b ⊗ d) =
      α.hom.app (c ⊗ C.rightFunctor.obj b, d) ≫ (middleBalance θ c b d).hom) :
    ∀ z b, G.map (whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
        (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) γ.proj
        (fun b ↦ γ.middle.hom.app b) z b) ≫ α.hom.app _ =
      α.hom.app _ ≫ whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
        (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) Φ (fun b ↦ θ.hom.app b) z b := by
  rintro ⟨c, d⟩ b
  have i₁ : ∀ b y, IsIso (crossLeft (C := C) (D := D) b y) := fun b y ↦
    (isIso_prod_iff C.carrier D.carrier).2 ⟨Iso.isIso_hom _, Iso.isIso_hom _⟩
  have i₂ : ∀ b y, IsIso (crossRight (C := C) (D := D) b y) := fun b y ↦
    (isIso_prod_iff C.carrier D.carrier).2 ⟨Iso.isIso_inv _, Iso.isIso_inv _⟩
  have := @isIso_middleSplit C.carrier _ _ D.carrier _ _ B.carrier _ C.rightFunctor crossLeft i₁
    c b d
  have := @isIso_middleJoin C.carrier _ _ D.carrier _ _ B.carrier _ D.leftFunctor crossRight i₂
    c b d
  have h := hbal c b d
  rw [middleBalance_eq γ.middle crossLeft crossRight
      (fun b y ↦ γ.middle_whiskerRight b y) c b d] at h
  have h' := middleBalance_eq θ crossLeft crossRight hθ c b d
  exact map_conj_cancel α (middleSplit (F := C.rightFunctor) crossLeft c b d)
    (middleJoin (G := D.leftFunctor) crossRight c b d) _ _
    (h.trans (congrArg (α.hom.app _ ≫ ·) h'))

/-- A functor that carries the middle isomorphisms tensored with pairs to the corresponding ones
carries the middle isomorphisms to the given ones. -/
theorem map_middle {L : Type*} [Category L] [MonoidalCategory L]
    {Φ : C.carrier × D.carrier ⥤ L} [Φ.Monoidal]
    (θ : ∀ b, Φ.obj ((C.central.right.obj b).1, 𝟙_ D.carrier) ⟶
      Φ.obj (𝟙_ C.carrier, (D.central.left.obj b).1))
    {G : T.carrier ⥤ L} (α : γ.proj ⋙ G ≅ Φ)
    (hα : ∀ z b, G.map (whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
        (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) γ.proj
        (fun b ↦ γ.middle.hom.app b) z b) ≫ α.hom.app _ =
      α.hom.app _ ≫ whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
        (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) Φ θ z b) (b : B.carrier) :
    G.map (γ.middle.hom.app b) ≫ α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ θ b := by
  let l (b : B.carrier) : C.carrier × D.carrier := ((C.central.right.obj b).1, 𝟙_ D.carrier)
  let r (b : B.carrier) : C.carrier × D.carrier := (𝟙_ C.carrier, (D.central.left.obj b).1)
  have h₁ := whiskeredMiddle_unit (l := l) (r := r) γ.proj (fun b ↦ γ.middle.hom.app b) b
  have h₂ := whiskeredMiddle_unit (l := l) (r := r) Φ θ b
  exact map_conj_cancel α (λ_ (l b)).hom (λ_ (r b)).inv _ _
    ((congrArg (fun t ↦ G.map t ≫ α.hom.app _) h₁.symm).trans
      ((hα (𝟙_ _) b).trans (congrArg (_ ≫ ·) h₂)))

/-- A monoidal functor from pairs to cocontinuous linear endofunctors extends to a monoidal
functor on the composite, carrying the middle isomorphism to the given one. -/
theorem exists_endofunctorExtension
    (Φ : C.carrier × D.carrier ⥤ CocontinuousLinearFunctor k M.carrier M.carrier)
    [Φ.Monoidal]
    (θ : C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ Φ ≅
      D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ Φ) [NatTrans.IsMonoidal θ.hom]
    (hΦ : ∀ m, IsCocontinuousBilinear k (Functor.curry.obj (evalAt M Φ m)))
    (hθ : ∀ b y, δ Φ ((C.central.right.obj b).1, 𝟙_ D.carrier) y ≫ θ.hom.app b ▷ Φ.obj y ≫
        μ Φ (𝟙_ C.carrier, (D.central.left.obj b).1) y =
      Φ.map (crossLeft b y) ≫
        whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
          (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) Φ (fun b ↦ θ.hom.app b) y b ≫
            Φ.map (crossRight b y)) :
    ∃ (G : T.carrier ⥤ CocontinuousLinearFunctor k M.carrier M.carrier)
      (_ : G.Monoidal) (α : γ.proj ⋙ G ≅ Φ), NatTrans.IsMonoidal α.hom ∧
        (∀ m, IsCocontinuousLinear k ((G ⋙ ObjectProperty.ι _).flip.obj m)) ∧
          ∀ b, G.map (γ.middle.hom.app b) ≫
              α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
            α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ θ.hom.app b := by
  obtain ⟨G₀, α₀, hG₀, hbal⟩ := γ.exists_pointwiseExtension M Φ hΦ
    (fun c b d ↦ middleBalance θ c b d) (fun f b d ↦ middleBalance_naturality_left θ f b d)
    (fun c _ _ g d ↦ middleBalance_naturality_middle θ c g d)
    (fun c b _ _ g ↦ middleBalance_naturality_right θ c b g)
    (fun c b b' d ↦ middleBalance_pentagon θ c b b' d) (fun c d ↦ middleBalance_triangle θ c d)
  have hα := γ.map_whiskeredMiddle hθ α₀ hbal
  obtain ⟨hG, hμ, hε⟩ := (γ.extendsAlong_endofunctors M).exists_monoidal_middle
    (fun b y ↦ γ.middle_whiskerRight b y) hθ (G := G₀) hG₀ α₀ hα
  refine ⟨G₀, hG, α₀, ⟨?_, fun x y ↦ ?_⟩, hG₀, γ.map_middle _ α₀ hα⟩
  · exact (Category.assoc _ _ _).trans hε
  · exact (Category.assoc _ _ _).trans (hμ x y)

/-- A monoidal functor from pairs to cocontinuous linear endofunctors composed in the opposite order
extends to one on the composite: an action of pairs from the left gives one of the composite. -/
theorem exists_endofunctorExtension_mop
    (Φ : C.carrier × D.carrier ⥤ (CocontinuousLinearFunctor k M.carrier M.carrier)ᴹᵒᵖ)
    [Φ.Monoidal]
    (θ : C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ Φ ≅
      D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ Φ) [NatTrans.IsMonoidal θ.hom]
    (hΦ : ∀ m, IsCocontinuousBilinear k (Functor.curry.obj (evalAt M (Φ ⋙ unmopFunctor _) m)))
    (hθ : ∀ b y, δ Φ ((C.central.right.obj b).1, 𝟙_ D.carrier) y ≫ θ.hom.app b ▷ Φ.obj y ≫
        μ Φ (𝟙_ C.carrier, (D.central.left.obj b).1) y =
      Φ.map (crossLeft b y) ≫
        whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
          (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) Φ (fun b ↦ θ.hom.app b) y b ≫
            Φ.map (crossRight b y)) :
    ∃ (G : T.carrier ⥤ (CocontinuousLinearFunctor k M.carrier M.carrier)ᴹᵒᵖ)
      (_ : G.Monoidal) (α : γ.proj ⋙ G ≅ Φ), NatTrans.IsMonoidal α.hom ∧
        (∀ m, IsCocontinuousLinear k ((G ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m)) ∧
          ∀ b, G.map (γ.middle.hom.app b) ≫
              α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
            α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ θ.hom.app b := by
  obtain ⟨G₀, α₀, hG₀, hbal⟩ := γ.exists_pointwiseExtension M (Φ ⋙ unmopFunctor _) hΦ
    (fun c b d ↦ (middleBalance θ c b d).unmop)
    (fun f b d ↦ congrArg (unmopFunctor _).map (middleBalance_naturality_left θ f b d))
    (fun c _ _ g d ↦ congrArg (unmopFunctor _).map (middleBalance_naturality_middle θ c g d))
    (fun c b _ _ g ↦ congrArg (unmopFunctor _).map (middleBalance_naturality_right θ c b g))
    (fun c b b' d ↦ congrArg (unmopFunctor _).map (middleBalance_pentagon θ c b b' d))
    (fun c d ↦ congrArg (unmopFunctor _).map (middleBalance_triangle θ c d))
  let G := G₀ ⋙ CategoryTheory.mopFunctor _
  let α : γ.proj ⋙ G ≅ Φ := NatIso.ofComponents (fun x ↦ (α₀.app x).mop)
    fun f ↦ MonoidalOpposite.hom_ext (α₀.hom.naturality f)
  have hα := γ.map_whiskeredMiddle hθ α fun c b d ↦ MonoidalOpposite.hom_ext (hbal c b d)
  obtain ⟨hG, hμ, hε⟩ := (γ.extendsAlong_endofunctors M).mop.exists_monoidal_middle
    (fun b y ↦ γ.middle_whiskerRight b y) hθ (G := G) hG₀ α hα
  refine ⟨G, hG, α, ⟨?_, fun x y ↦ ?_⟩, hG₀, γ.map_middle _ α hα⟩
  · exact (Category.assoc _ _ _).trans hε
  · exact (Category.assoc _ _ _).trans (hμ x y)

end CentralAlgebraComposition

end Canon
