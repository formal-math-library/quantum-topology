import Canon.Other.Proofs.HigherCategory.TensorMorita.External
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.DeligneSquare.Rigid
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.SeparableOpposite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.InvertibleTransformation

/-!
# Deligne products in the Morita 3-category

Over a perfect field any two finite tensor categories have a Deligne product, a finite tensor
category receiving a monoidal functor of pairs. The regular bimodule category of a product is the
product of the regular ones. Products of bimodule transformations exist uniquely, so products of
bimodule functors are unique up to a comparable isomorphism.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w

variable {k : Type w} [Field k] {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}

attribute [local instance] mopPreadditive mopLinear mopAbelian in
/-- Over a perfect field two finite tensor categories have a Deligne product. -/
theorem FiniteTensorCat.exists_externalProduct [PerfectField k]
    (C D : FiniteTensorCat.{w, w, w + 1} k) :
    ∃ P : FiniteTensorCat.{w, w, w + 1} k, Nonempty (FiniteTensorCat.ExternalProduct C D P) := by
  obtain ⟨P, box, hm, h, -⟩ := exists_deligneSquare C D.reversed
  let box' : C.carrier × D.carrierᴹᵒᵖᴹᵒᵖ ⥤ P.carrier := box
  let : box'.Monoidal := hm
  have : (mopFunctor D.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv D.carrier).isEquivalence_inverse
  have : (mopFunctor D.carrier).Additive := ⟨rfl⟩
  have : (mopFunctor D.carrier).Linear k := ⟨fun _ _ ↦ rfl⟩
  have h₀ : IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrierᴹᵒᵖ) ⋙ box')) := h
  exact ⟨P, ⟨
    { box := (𝟭 C.carrier).prod (MonoidalOpposite.mopMopEquivalence D.carrier).inverse ⋙ box'
      monoidal := inferInstanceAs ((𝟭 C.carrier).prod
        (MonoidalOpposite.mopMopEquivalence D.carrier).inverse ⋙ box').Monoidal
      isDeligneProduct := (h₀.swap.precomp (mopFunctor D.carrier)
        (B' := Functor.curry.obj (CategoryTheory.Prod.swap D.carrier C.carrier ⋙
          (𝟭 C.carrier).prod (MonoidalOpposite.mopMopEquivalence D.carrier).inverse ⋙ box'))
        (NatIso.ofComponents
          (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
            fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
          fun _ ↦ NatTrans.ext (funext fun _ ↦
            (Category.comp_id _).trans (Category.id_comp _).symm))).swap }⟩⟩

section Uniqueness

variable {A B X Y : Type (w + 1)} [Category.{w} A] [Abelian A] [Linear k A]
  [Category.{w} B] [Abelian B] [Linear k B] [Category.{w} X] [Abelian X] [Linear k X]
  [Category.{w} Y] [Abelian Y] [Linear k Y] {p : A × B ⥤ X} {q : A × B ⥤ Y}

/-- Natural transformations of right exact linear functors out of a Deligne product agree if they
agree on the images of the pairs. -/
theorem IsDeligneProduct.natTrans_ext_pair (hp : IsDeligneProduct k (Functor.curry.obj p))
    {T T' : X ⥤ Y} (hT : IsRightExactLinear k T) (hT' : IsRightExactLinear k T') {α β : T ⟶ T'}
    (e : ∀ m, α.app (p.obj m) = β.app (p.obj m)) : α = β :=
  (hp.map_bijective Y T T' hT hT').1
    (NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => e (a, b))))

/-- An endofunctor of a Deligne product which fixes the pairs is isomorphic to the identity. -/
theorem IsDeligneProduct.nonempty_iso_id (hp : IsDeligneProduct k (Functor.curry.obj p))
    {T : X ⥤ X} (hT : IsRightExactLinear k T) (e : p ⋙ T ≅ p) : Nonempty (T ≅ 𝟭 X) := by
  have hid : IsRightExactLinear k (𝟭 X) := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨α, hα⟩ := (hp.map_bijective X T (𝟭 X) hT hid).2
    { app := fun a => { app := fun b => e.hom.app (a, b)
                        naturality := fun _ _ g => e.hom.naturality _ }
      naturality := fun _ _ f => NatTrans.ext (funext fun b => e.hom.naturality _) }
  obtain ⟨β, hβ⟩ := (hp.map_bijective X (𝟭 X) T hid hT).2
    { app := fun a => { app := fun b => e.inv.app (a, b)
                        naturality := fun _ _ g => e.inv.naturality _ }
      naturality := fun _ _ f => NatTrans.ext (funext fun b => e.inv.naturality _) }
  have ha : ∀ a b, α.app (p.obj (a, b)) = e.hom.app (a, b) := fun a b =>
    congr_app (congr_app hα a) b
  have hb : ∀ a b, β.app (p.obj (a, b)) = e.inv.app (a, b) := fun a b =>
    congr_app (congr_app hβ a) b
  exact ⟨⟨α, β,
    (hp.map_bijective X T T hT hT).1 (NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => by
      change α.app _ ≫ β.app _ = 𝟙 _
      erw [ha, hb]
      exact e.hom_inv_id_app (a, b)))),
    (hp.map_bijective X (𝟭 X) (𝟭 X) hid hid).1
      (NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => by
        change β.app _ ≫ α.app _ = 𝟙 _
        erw [ha, hb]
        exact e.inv_hom_id_app (a, b))))⟩⟩

/-- A Deligne product is unique up to a right exact linear equivalence commuting with the functors
of pairs. -/
theorem IsDeligneProduct.exists_equivalence (hp : IsDeligneProduct k (Functor.curry.obj p))
    (hq : IsDeligneProduct k (Functor.curry.obj q)) :
    ∃ T : X ⥤ Y, IsRightExactLinear k T ∧ T.IsEquivalence ∧ Nonempty (p ⋙ T ≅ q) := by
  obtain ⟨T, hT, ⟨i⟩⟩ := hp.exists_iso Y _ hq.isRightExactBilinear
  obtain ⟨U, hU, ⟨j⟩⟩ := hq.exists_iso X _ hp.isRightExactBilinear
  let i' : p ⋙ T ≅ q := Functor.currying.fullyFaithfulInverse.preimageIso
    (NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => (i.app a).app b)
        fun g => (i.hom.app a).naturality g)
      fun f => NatTrans.ext (funext fun b => congr_app (i.hom.naturality f) b))
  let j' : q ⋙ U ≅ p := Functor.currying.fullyFaithfulInverse.preimageIso
    (NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => (j.app a).app b)
        fun g => (j.hom.app a).naturality g)
      fun f => NatTrans.ext (funext fun b => congr_app (j.hom.naturality f) b))
  obtain ⟨u⟩ := hp.nonempty_iso_id (hT.comp hU) (Functor.isoWhiskerRight i' U ≪≫ j')
  obtain ⟨v⟩ := hq.nonempty_iso_id (hU.comp hT) (Functor.isoWhiskerRight j' T ≪≫ i')
  exact ⟨T, hT, (CategoryTheory.Equivalence.mk T U u.symm v).isEquivalence_functor, ⟨i'⟩⟩

end Uniqueness

/-- The regular bimodule category of a Deligne product is the product of the regular ones. -/
noncomputable def FiniteBimoduleCat.ExternalProduct.regular
    (e : FiniteTensorCat.ExternalProduct C C' P) :
    FiniteBimoduleCat.ExternalProduct e e (FiniteTensorCat.regularBimodule k C)
      (FiniteTensorCat.regularBimodule k C') (FiniteTensorCat.regularBimodule k P) where
  box := e.box
  isDeligneProduct := e.isDeligneProduct
  leftIso c m := (Functor.Monoidal.μIso e.box c m :)
  leftIso_naturality := fun {_ _} f {_ _} g =>
    (Functor.LaxMonoidal.μ_natural e.box f g :)
  leftIso_assoc c c' m := (Functor.LaxMonoidal.associativity e.box c c' m :)
  leftIso_unit m := ((Functor.LaxMonoidal.left_unitality e.box m).symm :)
  rightIso m d := (Functor.Monoidal.μIso e.box m d :)
  rightIso_naturality := fun {_ _} g {_ _} f =>
    (Functor.LaxMonoidal.μ_natural e.box g f :)
  rightIso_assoc m d d' := (Functor.LaxMonoidal.associativity_inv e.box m d d' :)
  rightIso_unit m := ((Functor.LaxMonoidal.right_unitality e.box m).symm :)
  middle c m d := (Functor.LaxMonoidal.associativity e.box c m d :)

variable {eC : FiniteTensorCat.ExternalProduct C C' P}
  {eD : FiniteTensorCat.ExternalProduct D D' Q}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
  {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
  {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
  {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
  {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
  {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
  {h : BimoduleFunctor.ExternalProduct eM eN F F' H}
  {h' : BimoduleFunctor.ExternalProduct eM eN G G' K} {η : F ⟶ G} {η' : F' ⟶ G'}

/-- The Deligne product of two bimodule transformations exists and is unique. -/
theorem BimoduleFunctor.existsUnique_isExternalTransformation
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN G G' K) (η : F ⟶ G) (η' : F' ⟶ G') :
    ∃! ζ : H ⟶ K, h.IsExternalTransformation h' η η' ζ := by
  let t : eM.box ⋙ H.toFunctor ⟶ eM.box ⋙ K.toFunctor :=
    h.iso.hom ≫ Functor.whiskerRight (NatTrans.prod η.toNatTrans η'.toNatTrans) eN.box ≫ h'.iso.inv
  obtain ⟨α, hα⟩ := (eM.isDeligneProduct.map_bijective S.carrier H.toFunctor K.toFunctor
    H.rightExactLinear K.rightExactLinear).2
      { app := fun a =>
          { app := fun b => t.app (a, b)
            naturality := fun _ _ g => t.naturality _ }
        naturality := fun _ _ f => NatTrans.ext (funext fun b => t.naturality _) }
  have hα₀ : ∀ m, α.app (eM.box.obj m) = t.app m := fun m =>
    congr_app (congr_app hα m.1) m.2
  have hα' : ∀ m, α.app (eM.box.obj m) ≫ h'.iso.hom.app m =
      h.iso.hom.app m ≫ eN.box.map ((η.toNatTrans.app m.1, η'.toNatTrans.app m.2) :
        (F.toFunctor.obj m.1, F'.toFunctor.obj m.2) ⟶
          (G.toFunctor.obj m.1, G'.toFunctor.obj m.2)) := fun m => by
    rw [hα₀]
    simp [t]
    rfl
  have hl : ∀ (p : P.carrier) (r : R.carrier), μₗ H.toFunctor p r ≫ α.app (p ⊙ₗ r) =
      p ⊴ₗ α.app r ≫ μₗ K.toFunctor p r := by
    intro p r
    let T : P.carrier ⥤ S.carrier := MonoidalLeftAction.actionRight P.carrier (H.toFunctor.obj r)
    let T' : P.carrier ⥤ S.carrier :=
      MonoidalLeftAction.actionRight P.carrier r ⋙ K.toFunctor
    let a : T ⟶ T' :=
      { app := fun p => μₗ H.toFunctor p r ≫ α.app (p ⊙ₗ r)
        naturality := fun p p' f => by
          change f ⊵ₗ H.toFunctor.obj r ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (f ⊵ₗ r)
          simp }
    let b : T ⟶ T' :=
      { app := fun p => p ⊴ₗ α.app r ≫ μₗ K.toFunctor p r
        naturality := fun p p' f => by
          change f ⊵ₗ H.toFunctor.obj r ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (f ⊵ₗ r)
          rw [← MonoidalLeftAction.action_exchange_assoc]
          simp }
    suffices a = b from congr_app this p
    refine (eC.isDeligneProduct.map_bijective S.carrier T T'
      (BimoduleCategory.left_actionRight (D := Q.carrier) _)
      ((BimoduleCategory.left_actionRight (D := Q.carrier) r).comp K.rightExactLinear)).1
        (NatTrans.ext (funext fun c₁ => NatTrans.ext (funext fun c₂ => ?_)))
    change μₗ H.toFunctor (eC.box.obj (c₁, c₂)) r ≫ α.app _ =
      eC.box.obj (c₁, c₂) ⊴ₗ α.app r ≫ μₗ K.toFunctor (eC.box.obj (c₁, c₂)) r
    generalize (c₁, c₂) = c
    let p := eC.box.obj c
    let U : R.carrier ⥤ S.carrier := H.toFunctor ⋙ actionLeft S.carrier p
    let U' : R.carrier ⥤ S.carrier := actionLeft R.carrier p ⋙ K.toFunctor
    let a' : U ⟶ U' :=
      { app := fun r => μₗ H.toFunctor p r ≫ α.app (p ⊙ₗ r)
        naturality := fun r r' f => by
          change p ⊴ₗ H.toFunctor.map f ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (p ⊴ₗ f)
          simp }
    let b' : U ⟶ U' :=
      { app := fun r => p ⊴ₗ α.app r ≫ μₗ K.toFunctor p r
        naturality := fun r r' f => by
          change p ⊴ₗ H.toFunctor.map f ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (p ⊴ₗ f)
          simp [← MonoidalLeftAction.actionHomRight_comp_assoc] }
    refine congr_app (eM.isDeligneProduct.natTrans_ext_pair
      (H.rightExactLinear.comp (BimoduleCategory.left_actionLeft (D := Q.carrier) p))
      ((BimoduleCategory.left_actionLeft (D := Q.carrier) p).comp K.rightExactLinear)
      (α := a') (β := b') fun m => ?_) r
    change μₗ H.toFunctor (eC.box.obj c) _ ≫ α.app (eC.box.obj c ⊙ₗ eM.box.obj m) =
      eC.box.obj c ⊴ₗ α.app _ ≫ μₗ K.toFunctor (eC.box.obj c) _
    rw [← cancel_mono (K.toFunctor.map (eM.leftIso c m).hom ≫
      h'.iso.hom.app (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2))]
    simp only [Category.assoc, h'.leftAction]
    rw [← NatTrans.naturality_assoc, hα', reassoc_of% (h.leftAction c m),
      ← Category.assoc (eC.box.obj c ⊴ₗ α.app _), ← MonoidalLeftAction.actionHomRight_comp, hα',
      MonoidalLeftAction.actionHomRight_comp]
    have hn := eN.leftIso_naturality (𝟙 c)
      ((η.toNatTrans.app m.1, η'.toNatTrans.app m.2) :
        (F.toFunctor.obj m.1, F'.toFunctor.obj m.2) ⟶ (G.toFunctor.obj m.1, G'.toFunctor.obj m.2))
    rw [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHom] at hn
    simp only [Category.assoc]
    rw [reassoc_of% hn, ← Functor.map_comp, ← Functor.map_comp]
    congr 3
    ext
    · simpa using η.left_comm c.1 m.1
    · simpa using η'.left_comm c.2 m.2
  have hr : ∀ (r : R.carrier) (q : Q.carrier), μᵣ H.toFunctor r q ≫ α.app (r ⊙ᵣ q) =
      α.app r ⊵ᵣ q ≫ μᵣ K.toFunctor r q := by
    intro r q
    let T : Q.carrier ⥤ S.carrier := MonoidalRightAction.actionLeft Q.carrier (H.toFunctor.obj r)
    let T' : Q.carrier ⥤ S.carrier :=
      MonoidalRightAction.actionLeft Q.carrier r ⋙ K.toFunctor
    let a : T ⟶ T' :=
      { app := fun q => μᵣ H.toFunctor r q ≫ α.app (r ⊙ᵣ q)
        naturality := fun q q' f => by
          change H.toFunctor.obj r ⊴ᵣ f ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (r ⊴ᵣ f)
          simp }
    let b : T ⟶ T' :=
      { app := fun q => α.app r ⊵ᵣ q ≫ μᵣ K.toFunctor r q
        naturality := fun q q' f => by
          change H.toFunctor.obj r ⊴ᵣ f ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (r ⊴ᵣ f)
          rw [MonoidalRightAction.action_exchange_assoc]
          simp }
    suffices a = b from congr_app this q
    refine (eD.isDeligneProduct.map_bijective S.carrier T T'
      (BimoduleCategory.right_actionLeft (C := P.carrier) _)
      ((BimoduleCategory.right_actionLeft (C := P.carrier) r).comp K.rightExactLinear)).1
        (NatTrans.ext (funext fun d₁ => NatTrans.ext (funext fun d₂ => ?_)))
    change μᵣ H.toFunctor r (eD.box.obj (d₁, d₂)) ≫ α.app _ =
      α.app r ⊵ᵣ eD.box.obj (d₁, d₂) ≫ μᵣ K.toFunctor r (eD.box.obj (d₁, d₂))
    generalize (d₁, d₂) = d
    let q := eD.box.obj d
    let U : R.carrier ⥤ S.carrier := H.toFunctor ⋙ MonoidalRightAction.actionRight S.carrier q
    let U' : R.carrier ⥤ S.carrier := MonoidalRightAction.actionRight R.carrier q ⋙ K.toFunctor
    let a' : U ⟶ U' :=
      { app := fun r => μᵣ H.toFunctor r q ≫ α.app (r ⊙ᵣ q)
        naturality := fun r r' f => by
          change H.toFunctor.map f ⊵ᵣ q ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (f ⊵ᵣ q)
          simp }
    let b' : U ⟶ U' :=
      { app := fun r => α.app r ⊵ᵣ q ≫ μᵣ K.toFunctor r q
        naturality := fun r r' f => by
          change H.toFunctor.map f ⊵ᵣ q ≫ _ ≫ _ = (_ ≫ _) ≫ K.toFunctor.map (f ⊵ᵣ q)
          simp [← MonoidalRightAction.comp_actionHomLeft_assoc] }
    refine congr_app (eM.isDeligneProduct.natTrans_ext_pair
      (H.rightExactLinear.comp (BimoduleCategory.right_actionRight (C := P.carrier) q))
      ((BimoduleCategory.right_actionRight (C := P.carrier) q).comp K.rightExactLinear)
      (α := a') (β := b') fun m => ?_) r
    change μᵣ H.toFunctor _ (eD.box.obj d) ≫ α.app (eM.box.obj m ⊙ᵣ eD.box.obj d) =
      α.app _ ⊵ᵣ eD.box.obj d ≫ μᵣ K.toFunctor _ (eD.box.obj d)
    rw [← cancel_mono (K.toFunctor.map (eM.rightIso m d).hom ≫
      h'.iso.hom.app (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2))]
    simp only [Category.assoc, h'.rightAction]
    rw [← NatTrans.naturality_assoc, hα', reassoc_of% (h.rightAction m d),
      ← Category.assoc (α.app _ ⊵ᵣ eD.box.obj d), ← MonoidalRightAction.comp_actionHomLeft, hα',
      MonoidalRightAction.comp_actionHomLeft]
    have hn := eN.rightIso_naturality
      ((η.toNatTrans.app m.1, η'.toNatTrans.app m.2) :
        (F.toFunctor.obj m.1, F'.toFunctor.obj m.2) ⟶ (G.toFunctor.obj m.1, G'.toFunctor.obj m.2))
      (𝟙 d)
    rw [CategoryTheory.Functor.map_id, MonoidalRightAction.actionHom_id] at hn
    simp only [Category.assoc]
    rw [reassoc_of% hn, ← Functor.map_comp, ← Functor.map_comp]
    congr 3
    ext
    · simpa using η.right_comm m.1 d.1
    · simpa using η'.right_comm m.2 d.2
  refine ⟨{ toNatTrans := α, left_comm := hl, right_comm := hr }, hα', fun ζ hζ => ?_⟩
  apply BimoduleFunctor.hom_ext
  refine eM.isDeligneProduct.natTrans_ext_pair H.rightExactLinear K.rightExactLinear fun m => ?_
  rw [← cancel_mono (h'.iso.hom.app m)]
  exact (hζ m).trans (hα' m).symm

/-- Products of transformations compose. -/
theorem BimoduleFunctor.ExternalProduct.IsExternalTransformation.comp
    {F₂ : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F₂' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {L : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
    {h'' : BimoduleFunctor.ExternalProduct eM eN F₂ F₂' L}
    {θ : G ⟶ F₂} {θ' : G' ⟶ F₂'} {ζ : H ⟶ K} {ζ' : K ⟶ L}
    (hζ : h.IsExternalTransformation h' η η' ζ) (hζ' : h'.IsExternalTransformation h'' θ θ' ζ') :
    h.IsExternalTransformation h'' (η ≫ θ) (η' ≫ θ') (ζ ≫ ζ') := by
  intro m
  change (ζ.toNatTrans.app _ ≫ ζ'.toNatTrans.app _) ≫ _ = _
  rw [Category.assoc, hζ' m, reassoc_of% (hζ m), ← Functor.map_comp]
  rfl

/-- The identity is the product of identities. -/
theorem BimoduleFunctor.ExternalProduct.isExternalTransformation_id
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H) :
    h.IsExternalTransformation h (𝟙 F) (𝟙 F') (𝟙 H) := by
  intro m
  change 𝟙 _ ≫ _ = _ ≫ eN.box.map (𝟙 _)
  rw [Category.id_comp, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- Deligne products of two bimodule functors are isomorphic, by an isomorphism which is a
product of identities. -/
theorem BimoduleFunctor.exists_iso_of_externalProduct
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN F F' K) :
    ∃ ι : H ≅ K, h.IsExternalTransformation h' (𝟙 F) (𝟙 F') ι.hom := by
  obtain ⟨a, ha, -⟩ := existsUnique_isExternalTransformation h h' (𝟙 F) (𝟙 F')
  obtain ⟨b, hb, -⟩ := existsUnique_isExternalTransformation h' h (𝟙 F) (𝟙 F')
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (existsUnique_isExternalTransformation h h (𝟙 F) (𝟙 F')).unique ?_
      h.isExternalTransformation_id
    simpa using ha.comp hb
  · refine (existsUnique_isExternalTransformation h' h' (𝟙 F) (𝟙 F')).unique ?_
      h'.isExternalTransformation_id
    simpa using hb.comp ha

end Canon
