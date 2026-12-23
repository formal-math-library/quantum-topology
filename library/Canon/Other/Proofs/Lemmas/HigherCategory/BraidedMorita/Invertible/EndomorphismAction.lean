import Canon.Other.Proofs.Lemmas.Category.BijectiveMap
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Decomposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.UnitEndomorphisms
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Unit

/-!
# Morphisms of a composite as transformations of its action

Let `C` and `D` be multifusion central algebras over a braided fusion category `B`, paired by an
equivalence of `D` with the opposite of `C`, so that a composite of `C` and `D` acts on `C` from
both sides. If each compact object of `C` is a summand of an image of `B`, and each transformation
from multiplication by a compact object to the identity crosses past the image of the object of `B`
that represents morphisms of images to the unit, then the action is fully faithful on compact
objects: the morphisms of the composite are the transformations of the endofunctors.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w

attribute [local instance] endofunctorMonoidalCategory Cardinal.fact_isRegular_aleph0

/-- Rewriting the composite of a morphism, a crossing and an evaluation around the unit. -/
private theorem crossing_around_unit {V : Type*} [Category V] [MonoidalCategory V] {U P R m : V}
    (u : U ≅ 𝟙_ V) (f : m ⟶ R) (x : V) (b : x ⊗ R ⟶ R ⊗ x) (p : R ⟶ P) (q : P ⟶ U) :
    (U ⊗ x) ◁ f ≫ ((u.hom ▷ x ⊗ₘ 𝟙 R) ≫ ((λ_ x).hom ▷ R ≫ b ≫ (ρ_ _).inv) ≫
        (p ▷ x ⊗ₘ 𝟙 (𝟙_ V))) ≫ (q ▷ x ⊗ₘ 𝟙 (𝟙_ V)) =
      (u.hom ▷ x ≫ (λ_ x).hom) ▷ m ≫
        (x ◁ f ≫ b ≫ (p ≫ q ≫ u.hom) ▷ x ≫ (λ_ x).hom) ≫
          (ρ_ x).inv ≫ ((λ_ x).inv ≫ u.inv ▷ x) ▷ 𝟙_ V := by
  simp only [tensorHom_id, Category.assoc, comp_whiskerRight, whisker_exchange_assoc]
  simp

namespace CentralAlgebra.MopPairing

variable {k : Type w} [Field k] [CharZero k] {E B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra E B} {D : CentralAlgebra B E} (h : MopPairing C D) {Y : CentralAlgebra E E}
  {γ : CentralAlgebraComposition C D Y}
  (G : Y.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier)
  (α : γ.proj ⋙ G ≅ h.pairAction)

omit [CharZero k] in
/-- The morphism to the unit given by `f` and the crossing past `K` acts by crossing past the
image of `K`. -/
theorem pairAction_map_crossing {m : C.carrier} {K : B.carrier} (f : m ⟶ C.rightFunctor.obj K)
    (eps : D.leftFunctor.obj K ⟶ 𝟙_ D.carrier) (x : C.carrier) :
    (h.pairAction.map (Prod.mkHom f (𝟙 (𝟙_ D.carrier))) ≫
        h.middle.hom.app K ≫
          h.pairAction.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) eps)).hom.app x =
      (h.pairActionTensorRight m).hom.app x ≫
        (x ◁ f ≫ ((C.central.right.obj K).2.β x).inv ≫
          (h.leftIso.inv.app K ≫ h.functor.map eps ≫ η h.functor).unmop ▷ x ≫ (λ_ x).hom) ≫
            (ρ_ x).inv ≫ (h.pairActionTensorRight (𝟙_ C.carrier)).inv.app x := by
  rw [h.middle_hom_app]
  change ((h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ x ⊗ₘ f) ≫
      (((η h.functor).unmop ▷ x ⊗ₘ 𝟙 (C.central.right.obj K).1) ≫
        ((λ_ x).hom ▷ (C.central.right.obj K).1 ≫ ((C.central.right.obj K).2.β x).inv ≫
          (ρ_ _).inv) ≫
            (((h.leftIso.inv.app K) ≫ 𝟙 _).unmop ▷ x ⊗ₘ (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _))) ≫
          ((h.functor.map eps).unmop ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) =
    ((η h.functor).unmop ▷ x ≫ (λ_ x).hom) ▷ m ≫
      (x ◁ f ≫ ((C.central.right.obj K).2.β x).inv ≫
        ((h.leftIso.inv.app K).unmop ≫ (h.functor.map eps).unmop ≫ (η h.functor).unmop) ▷ x ≫
          (λ_ x).hom) ≫
        (ρ_ x).inv ≫ ((λ_ x).inv ≫ (ε h.functor).unmop ▷ x) ▷ 𝟙_ C.carrier
  have hf : (h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ x ⊗ₘ f = _ ◁ f := by
    rw [h.functor.map_id]
    exact (congrArg (· ⊗ₘ f) (id_whiskerRight _ _)).trans (id_tensorHom _ _)
  rw [hf]
  simp only [Category.comp_id]
  exact crossing_around_unit (Functor.Monoidal.εIso h.functor).symm.unmop
    f x ((C.central.right.obj K).2.β x).inv (h.leftIso.inv.app K).unmop (h.functor.map eps).unmop

variable [G.Monoidal]

/-- A composite of paired multifusion algebras with equivalent underlying categories acts fully
faithfully on compact objects if the transformations to the identity are crossings. -/
theorem bijective_map_rightEndofunctor (hB : B.IsBraidedFusion) (hC : C.IsMultifusion)
    (hD : D.IsMultifusion) [h.functor.IsEquivalence]
    (hmid : ∀ b, G.map (γ.middle.hom.app b) ≫ α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ h.middle.hom.app b)
    (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
    (hsurj : ∀ x : C.carrier, IsFinitelyPresentable.{w} x → ∃ b : B.carrier,
      IsFinitelyPresentable.{w} b ∧ Nonempty (Retract x (C.rightFunctor.obj b)))
    (hcross : ∀ (K : B.carrier) (e : C.rightFunctor.obj K ⟶ 𝟙_ C.carrier),
      IsFinitelyPresentable.{w} K →
      (∀ b, Function.Bijective fun g : b ⟶ K ↦ C.rightFunctor.map g ≫ e) →
      ∀ m : C.carrier, IsFinitelyPresentable.{w} m →
        ∀ η : tensorRight m ⟶ 𝟭 C.carrier, ∃! f : m ⟶ C.rightFunctor.obj K,
          ∀ x, η.app x = x ◁ f ≫ ((C.central.right.obj K).2.β x).inv ≫ e ▷ x ≫ (λ_ x).hom)
    (d d' : Y.carrier) [IsFinitelyPresentable.{w} d] [IsFinitelyPresentable.{w} d'] :
    Function.Bijective fun g : d ⟶ d' ↦ (rightEndofunctor G).map g := by
  obtain ⟨iY, hY⟩ := γ.isMultifusion hB hC hD
  let R := C.rightFunctor
  let F := rightEndofunctor G
  -- each compact object of `D` is a summand of an image
  have hDsurj : ∀ d : D.carrier, IsFinitelyPresentable.{w} d →
      ∃ b, IsFinitelyPresentable.{w} b ∧ Nonempty (Retract d (D.leftFunctor.obj b)) := fun d hd ↦ by
    let e := h.functor.asEquivalence.trans (MonoidalOpposite.unmopEquiv C.carrier)
    have : IsFinitelyPresentable.{w} (h.functor.obj d).unmop :=
      isCardinalPresentable_of_equivalence d _ e
    obtain ⟨b, hb, ⟨r⟩⟩ := hsurj _ this
    let r' : Retract (h.functor.obj d) (h.functor.obj (D.leftFunctor.obj b)) :=
        (r.map (CategoryTheory.mopFunctor C.carrier)).trans
      (Retract.ofIso (h.leftIso.app b).symm)
    exact ⟨b, hb, ⟨{ i := h.functor.preimage r'.i, r := h.functor.preimage r'.r,
                     retract := h.functor.map_injective (by
                       rw [h.functor.map_comp, h.functor.map_preimage, h.functor.map_preimage,
                         h.functor.map_id]
                       exact r'.retract) }⟩⟩
  obtain ⟨K, eps, hK, huniv, hfree⟩ := γ.exists_linearEquiv_hom_proj_unit hB hC hD fun d hd ↦
    (hDsurj d hd).imp fun _ hb ↦ hb.2
  let e : R.obj K ⟶ 𝟙_ C.carrier :=
    (h.leftIso.inv.app K ≫ h.functor.map eps ≫ η h.functor).unmop
  have he : ∀ b, Function.Bijective fun g : b ⟶ K ↦ R.map g ≫ e := fun b ↦ by
    have h1 : Function.Bijective fun t : D.leftFunctor.obj b ⟶ 𝟙_ D.carrier ↦ h.functor.map t :=
      ⟨h.functor.map_injective, h.functor.map_surjective⟩
    have hu : Function.Bijective fun t : MonoidalOpposite.mop (R.obj b) ⟶
        𝟙_ C.carrierᴹᵒᵖ ↦ t.unmop :=
      ⟨fun _ _ e ↦ MonoidalOpposite.hom_ext e, fun t ↦ ⟨t.mop, rfl⟩⟩
    have h2 := hu.comp
      (Iso.homCongr (h.leftIso.app b) (Functor.Monoidal.εIso h.functor).symm).bijective
    refine Eq.mp (congrArg Function.Bijective (funext fun g ↦ ?_)) ((h2.comp h1).comp (huniv b))
    change (h.leftIso.inv.app b ≫ h.functor.map (D.leftFunctor.map g ≫ eps) ≫ η h.functor).unmop =
      R.map g ≫ e
    rw [h.functor.map_comp, Category.assoc]
    exact congrArg Quiver.Hom.unmop (((Category.assoc _ _ _).symm.trans
      (h.leftIso.inv.naturality g =≫ (h.functor.map eps ≫ η h.functor)).symm).trans
        (Category.assoc _ _ _))
  have hcr := hcross K e hK he
  obtain ⟨iB, hB'⟩ := _root_.id hB
  obtain ⟨iC, hC'⟩ := _root_.id hC
  obtain ⟨iD, hD'⟩ := _root_.id hD
  let _ := iB.abelian
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := iY.abelian
  have := IsIndMultifusionCategory.isMonoidal_compact k (C := C.carrier)
  have : F.Additive := ⟨fun {p q f g} ↦ NatTrans.ext (funext fun x ↦ by
    have := (hG x).additive
    exact ((rightEndofunctor G).flip.obj x).map_add)⟩
  have hRc : ∀ b : B.carrier, IsFinitelyPresentable.{w} b → IsFinitelyPresentable.{w} (R.obj b) :=
    fun b hb ↦ by
      obtain ⟨⟨_⟩, -⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) b hb
      let := mapExactPairing R (ᘁb) b
      let : HasRightDual (R.obj (ᘁb)) := { rightDual := R.obj b }
      exact IsIndFiniteSemisimple.isFinitelyPresentable_rightDual k
        (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
        (fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2) (R.obj (ᘁb))
  have hRK := hRc K hK
  -- morphisms from a free object to the unit
  have hunit : ∀ m : C.carrier, IsFinitelyPresentable.{w} m → Function.Bijective
      fun g : γ.proj.obj (m, 𝟙_ D.carrier) ⟶ γ.proj.obj (𝟙_ C.carrier, 𝟙_ D.carrier) ↦
        F.map g := fun m hm ↦ by
    obtain ⟨eq⟩ := hfree m
    have := (γ.cocontinuousBilinear.cocontinuousLinear_right (𝟙_ D.carrier)).additive
    have := (γ.cocontinuousBilinear.cocontinuousLinear_right (𝟙_ D.carrier)).linear
    let P := (Functor.curry.obj γ.proj).flip.obj (𝟙_ D.carrier)
    let L : (m ⟶ R.obj K) →ₗ[k]
        (γ.proj.obj (m, 𝟙_ D.carrier) ⟶ γ.proj.obj (𝟙_ C.carrier, 𝟙_ D.carrier)) :=
      Linear.rightComp k _ (γ.middle.hom.app K ≫
          γ.proj.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) eps)) ∘ₗ
        P.mapLinearMap k
    let e₁ : ∀ c, F.obj (γ.proj.obj (c, 𝟙_ D.carrier)) ≅ tensorRight c := fun c ↦
      (ObjectProperty.ι _).mapIso (α.app (c, 𝟙_ D.carrier)) ≪≫ h.pairActionTensorRight c
    have hFL : Function.Bijective fun f ↦ F.map (L f) := by
      let Φ := Iso.homCongr (e₁ m) (e₁ (𝟙_ C.carrier) ≪≫ rightUnitorNatIso C.carrier)
      have hΦ : ∀ f x, (Φ (F.map (L f))).app x = x ◁ f ≫
          ((C.central.right.obj K).2.β x).inv ≫ e ▷ x ≫ (λ_ x).hom := fun f x ↦ by
        have hmap : G.map (L f) = α.hom.app (m, 𝟙_ D.carrier) ≫
            (h.pairAction.map (Prod.mkHom f (𝟙 (𝟙_ D.carrier))) ≫ h.middle.hom.app K ≫
              h.pairAction.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) eps)) ≫
                α.inv.app (𝟙_ C.carrier, 𝟙_ D.carrier) := by
          have hn : ∀ {p q : C.carrier × D.carrier} (a : p ⟶ q),
              G.map (γ.proj.map a) = α.hom.app p ≫ h.pairAction.map a ≫ α.inv.app q := fun a ↦
            (NatIso.naturality_2 α a).symm
          have key : ∀ {X X₁ X₂ X₃ Z Z₁ Z₂ Z₃ : CocontinuousLinearFunctor k C.carrier C.carrier}
              {g₁ : X ⟶ X₁} {g₂ : X₁ ⟶ X₂} {g₃ : X₂ ⟶ X₃} {a : X ⟶ Z} (a₁ : X₁ ≅ Z₁)
              (a₂ : X₂ ≅ Z₂) {a₃ : Z₃ ⟶ X₃} {p₁ : Z ⟶ Z₁} {p₂ : Z₁ ⟶ Z₂} {p₃ : Z₂ ⟶ Z₃},
              g₁ = a ≫ p₁ ≫ a₁.inv → g₂ ≫ a₂.hom = a₁.hom ≫ p₂ → g₃ = a₂.hom ≫ p₃ ≫ a₃ →
                g₁ ≫ g₂ ≫ g₃ = a ≫ (p₁ ≫ p₂ ≫ p₃) ≫ a₃ := by
            rintro X X₁ X₂ X₃ Z Z₁ Z₂ Z₃ g₁ g₂ g₃ a a₁ a₂ a₃ p₁ p₂ p₃ rfl h₂ rfl
            simp [reassoc_of% h₂]
          exact ((G.map_comp _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _))).trans
            (key (α.app _) (α.app _) (hn _) (hmid K) (hn _))
        change (e₁ m).inv.app x ≫ (G.map (L f)).hom.app x ≫ (e₁ (𝟙_ C.carrier)).hom.app x ≫
          (ρ_ x).hom = _
        rw [hmap]
        let am := ((ObjectProperty.ι _).mapIso (α.app (m, 𝟙_ D.carrier))).app x
        let a₁ := ((ObjectProperty.ι _).mapIso (α.app (𝟙_ C.carrier, 𝟙_ D.carrier))).app x
        have key : ∀ {T T' : C.carrier} (P : _ ≅ T) (Q : _ ≅ T') {i : _} {t : T ⟶ T'},
            i = P.hom ≫ t ≫ Q.inv →
              (P.inv ≫ am.inv) ≫ (am.hom ≫ i ≫ a₁.inv) ≫ a₁.hom ≫ Q.hom = t := by
          rintro T T' P Q i t rfl
          simp
        exact Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
          (key ((h.pairActionTensorRight m).app x)
            ((h.pairActionTensorRight (𝟙_ C.carrier)).app x ≪≫ ρ_ x)
            (h.pairAction_map_crossing f eps x))
      refine (Function.Bijective.of_comp_iff' Φ.bijective _).1 ⟨fun f f' hff ↦ ?_, fun η ↦ ?_⟩
      · obtain ⟨g, -, hg⟩ := hcr m hm (Φ (F.map (L f)))
        exact (hg f (hΦ f)).trans (hg f' fun x ↦
            (congrArg (fun t ↦ t.app x) hff).trans (hΦ f' x)).symm
      · obtain ⟨g, hg, -⟩ := hcr m hm η
        exact ⟨g, NatTrans.ext (funext fun x ↦ (hΦ g x).trans (hg x).symm)⟩
    have : Module.Finite k (m ⟶ R.obj K) := IsIndFiniteSemisimple.finite_hom k _ _
    have hL : Function.Bijective L := by
      have := Module.Finite.equiv eq.symm
      have hi : Function.Injective L := fun f f' e ↦ hFL.1 (congrArg F.map e)
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq.finrank_eq.symm).1 hi⟩
    exact (Function.Bijective.of_comp_iff _ hL).1 hFL
  -- morphisms between free objects
  have hfr : ∀ c c' : C.carrier, IsFinitelyPresentable.{w} c → IsFinitelyPresentable.{w} c' →
      Function.Bijective fun g : γ.proj.obj (c, 𝟙_ D.carrier) ⟶ γ.proj.obj (c', 𝟙_ D.carrier) ↦
        F.map g := fun c c' hc hc' ↦ by
    let := (IsIndMultifusionCategory.hasDuals_of_compact (k := k) c' hc').2.some
    let := prodExactPairing c' c'ᘁ (𝟙_ D.carrier) (𝟙_ D.carrier)
    let := mapExactPairing γ.proj (c', 𝟙_ D.carrier) (c'ᘁ, 𝟙_ D.carrier)
    refine bijective_map_of_exactPairing F _ _ (γ.proj.obj (c'ᘁ, 𝟙_ D.carrier))
      (bijective_map_of_iso F (Functor.Monoidal.μIso γ.proj _ _ ≪≫
        γ.proj.mapIso (Iso.prod (Iso.refl _) (λ_ (𝟙_ D.carrier))))
        (Functor.Monoidal.εIso γ.proj) (hunit _ ?_))
    exact (ObjectProperty.prop_tensor (P₁ := isCardinalPresentable C.carrier Cardinal.aleph0.{w})
        (P₂ := isCardinalPresentable C.carrier Cardinal.aleph0.{w})
        (Q := isCardinalPresentable C.carrier Cardinal.aleph0.{w}))
      (IsIndFiniteSemisimple.isFinitelyPresentable_rightDual k
        (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
        (fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2) c') hc
  -- each simple object is a summand of a free one
  have hsimple : ∀ S : Y.carrier, Simple S → ∃ c : C.carrier, IsFinitelyPresentable.{w} c ∧
      Nonempty (Retract S (γ.proj.obj (c, 𝟙_ D.carrier))) := fun S hS ↦ by
    let _ := restrictRightAction C.rightFunctor C.carrier
    let _ := restrictLeftAction D.leftFunctor D.carrier
    have hR : IsCocontinuousLinear k C.rightFunctor :=
      ⟨C.central.right_additive, C.central.right_linear, C.central.right_preservesColimits⟩
    have hL : IsCocontinuousLinear k D.leftFunctor :=
      ⟨D.central.left_additive, D.central.left_linear, D.central.left_preservesColimits⟩
    obtain ⟨c, d, hc, hd, ⟨r⟩⟩ := γ.universal.exists_retract_simple
      (fun d ↦ hL.comp (D.isCocontinuousLinear_tensorRight d))
      (fun b ↦ D.isCocontinuousLinear_tensorLeft (D.leftFunctor.obj b))
      (fun b ↦ C.isCocontinuousLinear_tensorRight (C.rightFunctor.obj b))
      (fun c ↦ hR.comp (C.isCocontinuousLinear_tensorLeft c)) S
    obtain ⟨b, hb, ⟨s⟩⟩ := hDsurj d hd
    let e₁ : γ.proj.obj (c, D.leftFunctor.obj b) ≅
        γ.proj.obj (c ⊗ C.rightFunctor.obj b, 𝟙_ D.carrier) :=
      γ.proj.mapIso (Iso.prod (ρ_ c).symm (λ_ _).symm) ≪≫
        (Functor.Monoidal.μIso γ.proj (c, 𝟙_ D.carrier) (𝟙_ C.carrier, _)).symm ≪≫
          whiskerLeftIso _ (γ.middle.app b).symm ≪≫
            Functor.Monoidal.μIso γ.proj (c, 𝟙_ D.carrier) (_, 𝟙_ D.carrier) ≪≫
              γ.proj.mapIso (Iso.prod (Iso.refl _) (λ_ _))
    refine ⟨c ⊗ C.rightFunctor.obj b,
      (ObjectProperty.prop_tensor (P₁ := isCardinalPresentable C.carrier Cardinal.aleph0.{w})
        (P₂ := isCardinalPresentable C.carrier Cardinal.aleph0.{w})
        (Q := isCardinalPresentable C.carrier Cardinal.aleph0.{w})) hc (hRc b hb), ⟨?_⟩⟩
    exact (r.trans (s.map ((Functor.curry.obj γ.proj).obj c))).trans (Retract.ofIso e₁)
  -- decompose into summands of free objects
  obtain ⟨ι, _, S, hS, p, q, hpq⟩ := IsIndFiniteSemisimple.exists_simple_decomposition k d
  obtain ⟨ι', _, S', hS', p', q', hpq'⟩ := IsIndFiniteSemisimple.exists_simple_decomposition k d'
  choose c hc r using fun i ↦ hsimple (S i) (hS i)
  choose c' hc' r' using fun i ↦ hsimple (S' i) (hS' i)
  refine bijective_map_of_decomposition F (fun i ↦ p i ≫ (r i).some.i)
    (fun i ↦ (r i).some.r ≫ q i) ?_ (fun i ↦ p' i ≫ (r' i).some.i)
    (fun i ↦ (r' i).some.r ≫ q' i) ?_ fun i j ↦ hfr _ _ (hc i) (hc' j)
  all_goals simp [*]

end CentralAlgebra.MopPairing

end Canon
