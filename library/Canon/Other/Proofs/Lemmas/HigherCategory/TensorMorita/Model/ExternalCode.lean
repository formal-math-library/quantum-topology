import Canon.Other.Proofs.HigherCategory.TensorMorita.External
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.SmallModel
import Canon.Other.Proofs.Lemmas.Category.Action.Prod
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ActionMapSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CodeComposition

/-!
# Deligne products of tensor and bimodule categories on codes

The Deligne products of finite tensor categories and of bimodule categories move to their codes:
the coded product of tensor categories is a monoidal functor of pairs, that of bimodule categories
is compatible with the componentwise actions, and both are Deligne products. Deligne products of
bimodule functors give squares between coded products.

## Main definitions

* `Canon.FiniteTensorCat.ExternalProduct.codedBox`: the coded product of tensor categories;
* `Canon.FiniteBimoduleCat.ExternalProduct.codedActionMap`: the coded product of bimodule
  categories with its comparisons of actions;
* `Canon.BimoduleFunctor.ExternalProduct.codedSquare`: the coded product of bimodule functors.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace ActionMap

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {P : Type u₃} [Category.{v₃} P] [MonoidalCategory P]
  {Q : Type u₄} [Category.{v₄} Q] [MonoidalCategory Q]

variable {X R : Type*} [Category X] [Category R]
  [MonoidalLeftAction C X] [MonoidalRightAction D X]
  [MonoidalLeftAction P R] [MonoidalRightAction Q R]

/-- A functor linear for actions restricted along monoidal functors is compatible along them. -/
def ofRestricted (J : C ⥤ P) [J.Monoidal] (K : D ⥤ Q) [K.Monoidal] (G : X ⥤ R)
    {β : ∀ (c : C) (x : X) (d : D), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d)}
    {γ : ∀ (p : P) (r : R) (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
    (hG : letI := restrictLeftAction J R; G.LeftLinear C)
    (hG' : letI := restrictRightAction K R; G.RightLinear D)
    (hm : letI := restrictLeftAction J R; letI := restrictRightAction K R
      ∀ c x d, μₗ G c x ⊵ᵣ d ≫ μᵣ G (c ⊙ₗ x) d ≫ G.map (β c x d).hom =
        (γ (J.obj c) (G.obj x) (K.obj d)).hom ≫ c ⊴ₗ μᵣ G x d ≫ μₗ G c (x ⊙ᵣ d)) :
    ActionMap J K β γ G :=
  letI := restrictLeftAction J R
  letI := restrictRightAction K R
  { left := fun c x ↦ Functor.LeftLinear.μₗIso G c x
    left_naturality := fun {c c'} f {x x'} g ↦ by
      rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, G.map_comp,
        Category.assoc]
      change J.map f ⊵ₗ G.obj x ≫ c' ⊴ₗ G.map g ≫ μₗ G c' x' = μₗ G c x ≫ _
      rw [μₗ_naturality_right, ← Category.assoc]
      exact (congrArg (· ≫ _) (μₗ_naturality_left G f x)).trans (Category.assoc _ _ _)
    left_assoc := fun c c' x ↦ by
      change μ J c c' ⊵ₗ G.obj x ≫ μₗ G (c ⊗ c') x ≫ G.map (αₗ c c' x).hom =
        (αₗ (J.obj c) (J.obj c') (G.obj x)).hom ≫ c ⊴ₗ μₗ G c' x ≫ μₗ G c (c' ⊙ₗ x)
      rw [μₗ_associativity]
      change μ J c c' ⊵ₗ G.obj x ≫ (δ J c c' ⊵ₗ G.obj x ≫ _) ≫ _ = _
      rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ]
      simp
    left_unit := fun x ↦ by
      change ε J ⊵ₗ G.obj x ≫ μₗ G (𝟙_ C) x ≫ G.map (λₗ x).hom = _
      rw [← μₗ_unitality]
      change ε J ⊵ₗ G.obj x ≫ η J ⊵ₗ G.obj x ≫ _ = _
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.ε_η]
      simp
    right := fun x d ↦ Functor.RightLinear.μᵣIso G x d
    right_naturality := fun {x x'} g {d d'} f ↦ by
      rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, G.map_comp,
        Category.assoc]
      change G.map g ⊵ᵣ d ≫ G.obj x' ⊴ᵣ f ≫ μᵣ G x' d' = μᵣ G x d ≫ _
      rw [μᵣ_naturality_right, μᵣ_naturality_left_assoc]
    right_assoc := fun x d d' ↦ by
      change G.obj x ⊴ᵣ μ K d d' ≫ μᵣ G x (d ⊗ d') ≫ G.map (αᵣ x d d').hom =
        (αᵣ (G.obj x) (K.obj d) (K.obj d')).hom ≫ μᵣ G x d ⊵ᵣ d' ≫ μᵣ G (x ⊙ᵣ d) d'
      rw [μᵣ_associativity]
      change G.obj x ⊴ᵣ μ K d d' ≫ (G.obj x ⊴ᵣ δ K d d' ≫ _) ≫ _ = _
      rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
        Functor.Monoidal.μ_δ]
      simp
    right_unit := fun x ↦ by
      change G.obj x ⊴ᵣ ε K ≫ μᵣ G x (𝟙_ D) ≫ G.map (ρᵣ x).hom = _
      rw [← μᵣ_unitality]
      change G.obj x ⊴ᵣ ε K ≫ G.obj x ⊴ᵣ η K ≫ _ = _
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.ε_η]
      simp
    middle := hm }

end ActionMap

attribute [local instance] prodLeftAction prodRightAction

variable {k : Type w} [Field k]

namespace FiniteTensorCat.ExternalProduct

variable {C C' P : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' P)

/-- The product of tensor categories on codes, a monoidal functor. -/
abbrev codedBox : C.code.Obj × C'.code.Obj ⥤ P.code.Obj :=
  (C.decode.prod C'.decode ⋙ e.box) ⋙ P.encode

/-- The coded product decodes to the product. -/
def codedBoxIso : e.codedBox ⋙ P.decode ≅ C.decode.prod C'.decode ⋙ e.box :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ P.encodeDecodeIso ≪≫
    Functor.rightUnitor _

instance : NatTrans.IsMonoidal e.codedBoxIso.hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (C.decode.prod C'.decode ⋙ e.box) P.encodeDecodeIso.hom ≫
      (Functor.rightUnitor _).hom))

/-- The coded product is a Deligne product. -/
theorem isDeligneProduct_codedBox : IsDeligneProduct k (Functor.curry.obj e.codedBox) :=
  IsDeligneProduct.of_equivalence e.isDeligneProduct C.codeEquivalence C'.codeEquivalence
    P.codeEquivalence e.codedBoxIso

end FiniteTensorCat.ExternalProduct

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{w, v, u} k} (M : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)

/-- Decoding is compatible with the actions along decoding. -/
def decodeActionMap :
    ActionMap S.decode T.decode
      (fun (c : S.code.Obj) (x : M.code.Obj) (d : T.code.Obj) ↦ BimoduleCategory.middle k c x d)
      (fun p m q ↦ BimoduleCategory.middle k p m q) M.decode.toFunctor :=
  ActionMap.ofRestricted S.decode T.decode M.decode.toFunctor M.decode.leftLinear
    M.decode.rightLinear M.decode.μ_middle

variable {M} {N : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier}
  (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)

/-- A bimodule functor and its coded functor form a square with decoding. -/
def decodeSquare :
    ActionMap.Square M.decodeActionMap N.decodeActionMap ((M.codeMap N).obj F).toFunctor
      (μₗ ((M.codeMap N).obj F).toFunctor) (μᵣ ((M.codeMap N).obj F).toFunctor)
      F.toFunctor (μₗ F.toFunctor) (μᵣ F.toFunctor) where
  iso := Functor.isoWhiskerLeft (M.decode.toFunctor ⋙ F.toFunctor)
    N.codeEquivalence.counitIso.symm
  left c x := by
    let i := N.encodeDecodeIso.inv
    let f := μₗ F.toFunctor (S.decode.obj c) (M.decode.toFunctor.obj x) ≫
      F.toFunctor.map (μₗ M.decode.toFunctor c x)
    have n := i.toNatTrans.naturality f
    have l := i.left_comm c (F.toFunctor.obj (M.decode.toFunctor.obj x))
    change μₗ F.toFunctor (S.decode.obj c) _ ≫ F.toFunctor.map (μₗ M.decode.toFunctor c x) ≫
        i.toNatTrans.app _ =
      S.decode.obj c ⊴ₗ i.toNatTrans.app (F.toFunctor.obj (M.decode.toFunctor.obj x)) ≫
        μₗ N.decode.toFunctor c _ ≫
          N.decode.toFunctor.map (μₗ N.encode.toFunctor c _ ≫ N.encode.toFunctor.map f)
    refine (Category.assoc _ _ _).symm.trans (n.trans ?_)
    refine (congrArg (· ≫ _) ((Category.id_comp _).symm.trans l)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (N.decode.toFunctor.map_comp _ _).symm)))
  right x d := by
    let i := N.encodeDecodeIso.inv
    let f := μᵣ F.toFunctor (M.decode.toFunctor.obj x) (T.decode.obj d) ≫
      F.toFunctor.map (μᵣ M.decode.toFunctor x d)
    have n := i.toNatTrans.naturality f
    have r := i.right_comm (F.toFunctor.obj (M.decode.toFunctor.obj x)) d
    change μᵣ F.toFunctor _ (T.decode.obj d) ≫ F.toFunctor.map (μᵣ M.decode.toFunctor x d) ≫
        i.toNatTrans.app _ =
      i.toNatTrans.app (F.toFunctor.obj (M.decode.toFunctor.obj x)) ⊵ᵣ T.decode.obj d ≫
        μᵣ N.decode.toFunctor _ d ≫
          N.decode.toFunctor.map (μᵣ N.encode.toFunctor _ d ≫ N.encode.toFunctor.map f)
    refine (Category.assoc _ _ _).symm.trans (n.trans ?_)
    refine (congrArg (· ≫ _) ((Category.id_comp _).symm.trans r)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (N.decode.toFunctor.map_comp _ _).symm)))

end FiniteBimoduleCat

namespace FiniteBimoduleCat.ExternalProduct

variable {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
  {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
  {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
  {R : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
  (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R)

/-- The product of bimodule categories, compatible with the componentwise actions. -/
def actionMap : ActionMap eC.box eD.box
    (fun c (m : M.carrier × M'.carrier) d ↦ Iso.prod (BimoduleCategory.middle k c.1 m.1 d.1)
      (BimoduleCategory.middle k c.2 m.2 d.2))
    (fun p r q ↦ BimoduleCategory.middle k p r q) e.box where
  left := e.leftIso
  left_naturality := e.leftIso_naturality
  left_assoc := e.leftIso_assoc
  left_unit := e.leftIso_unit
  right := e.rightIso
  right_naturality := e.rightIso_naturality
  right_assoc := e.rightIso_assoc
  right_unit := e.rightIso_unit
  middle := e.middle

/-- The product of bimodule categories on codes. -/
abbrev codedBox : M.code.Obj × M'.code.Obj ⥤ R.code.Obj :=
  (M.decode.toFunctor.prod M'.decode.toFunctor ⋙ e.box) ⋙ R.encode.toFunctor

/-- The coded product of bimodule categories is compatible with the componentwise actions. -/
def codedActionMap : ActionMap eC.codedBox eD.codedBox
    (fun c (m : M.code.Obj × M'.code.Obj) d ↦ Iso.prod (BimoduleCategory.middle k c.1 m.1 d.1)
      (BimoduleCategory.middle k c.2 m.2 d.2))
    (fun (p : P.code.Obj) (r : R.code.Obj) (q : Q.code.Obj) ↦ BimoduleCategory.middle k p r q)
    e.codedBox :=
  (((M.decodeActionMap.prod M'.decodeActionMap).comp e.actionMap).change eC.codedBoxIso
      eD.codedBoxIso (fun f r q ↦ BimoduleCategory.middle_naturality_left f r q)
      (fun p r _ _ g ↦ BimoduleCategory.middle_naturality_right p r g)).restrictTarget.postcomp
    R.encode.toFunctor R.encode.μ_middle

/-- The coded product of bimodule categories is a Deligne product. -/
theorem isDeligneProduct_codedBox : IsDeligneProduct k (Functor.curry.obj e.codedBox) :=
  IsDeligneProduct.of_equivalence e.isDeligneProduct M.codeEquivalence M'.codeEquivalence
    R.codeEquivalence
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ R.codeEquivalence.counitIso ≪≫
      Functor.rightUnitor _)

end FiniteBimoduleCat.ExternalProduct

namespace BimoduleFunctor.ExternalProduct

variable {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
  {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
  {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
  {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
  {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
  {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
  {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
  (h : BimoduleFunctor.ExternalProduct eM eN F F' H)

/-- A product of bimodule functors, as a square. -/
def square :
    ActionMap.Square eM.actionMap eN.actionMap (F.toFunctor.prod F'.toFunctor)
      (fun c m ↦ (μₗ F.toFunctor c.1 m.1, μₗ F'.toFunctor c.2 m.2))
      (fun m d ↦ (μᵣ F.toFunctor m.1 d.1, μᵣ F'.toFunctor m.2 d.2))
      H.toFunctor (μₗ H.toFunctor) (μᵣ H.toFunctor) where
  iso := h.iso
  left := h.leftAction
  right := h.rightAction

/-- A product of bimodule functors on codes, as a square. -/
def codedSquare :
    ActionMap.Square eM.codedActionMap eN.codedActionMap
      (((M.codeMap N).obj F).toFunctor.prod ((M'.codeMap N').obj F').toFunctor)
      (fun c m ↦ (μₗ ((M.codeMap N).obj F).toFunctor c.1 m.1,
        μₗ ((M'.codeMap N').obj F').toFunctor c.2 m.2))
      (fun m d ↦ (μᵣ ((M.codeMap N).obj F).toFunctor m.1 d.1,
        μᵣ ((M'.codeMap N').obj F').toFunctor m.2 d.2))
      ((R.codeMap S).obj H).toFunctor (μₗ ((R.codeMap S).obj H).toFunctor)
      (μᵣ ((R.codeMap S).obj H).toFunctor) :=
  ((((FiniteBimoduleCat.decodeSquare F).prod (FiniteBimoduleCat.decodeSquare F')).comp
      h.square).change eC.codedBoxIso eD.codedBoxIso
        (fun f r q ↦ BimoduleCategory.middle_naturality_left f r q)
        (fun p r _ _ g ↦ BimoduleCategory.middle_naturality_right p r g)
        (fun f r q ↦ BimoduleCategory.middle_naturality_left f r q)
        (fun p r _ _ g ↦ BimoduleCategory.middle_naturality_right p r g)
        (fun f r ↦ μₗ_naturality_left H.toFunctor f r)
        (fun r _ _ g ↦ μᵣ_naturality_right H.toFunctor r g)).restrictTarget.postcomp
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight R.codeEquivalence.counitIso H.toFunctor)
      S.encode.toFunctor :)
    (fun p r ↦ by
      have l := R.encodeDecodeIso.hom.left_comm p r
      let a := μₗ R.decode.toFunctor p (R.encode.toFunctor.obj r)
      let b := R.decode.toFunctor.map (μₗ R.encode.toFunctor p r)
      let i := R.encodeDecodeIso.hom.toNatTrans
      change (μₗ S.encode.toFunctor p _ ≫ S.encode.toFunctor.map
          (μₗ H.toFunctor (P.decode.obj p) _ ≫ H.toFunctor.map a)) ≫
          S.encode.toFunctor.map (H.toFunctor.map b) ≫
            S.encode.toFunctor.map (H.toFunctor.map (i.app _)) =
        p ⊴ₗ S.encode.toFunctor.map (H.toFunctor.map (i.app r)) ≫
          μₗ S.encode.toFunctor p _ ≫ S.encode.toFunctor.map (μₗ H.toFunctor (P.decode.obj p) r)
      rw [μₗ_naturality_right_assoc, Category.assoc]
      simp only [← Functor.map_comp, Category.assoc]
      refine congrArg (_ ≫ ·) ((congrArg _ ?_).trans (S.encode.toFunctor.map_comp _ _))
      refine Eq.trans ?_ (μₗ_naturality_right H.toFunctor (P.decode.obj p) (i.app r)).symm
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (H.toFunctor.map_comp _ _).symm).trans
        ((H.toFunctor.map_comp _ _).symm.trans (congrArg H.toFunctor.map
          ((Category.assoc _ _ _).symm.trans (l.trans (Category.comp_id _)))))))
    (fun r q ↦ by
      have l := R.encodeDecodeIso.hom.right_comm r q
      let a := μᵣ R.decode.toFunctor (R.encode.toFunctor.obj r) q
      let b := R.decode.toFunctor.map (μᵣ R.encode.toFunctor r q)
      let i := R.encodeDecodeIso.hom.toNatTrans
      change (μᵣ S.encode.toFunctor _ q ≫ S.encode.toFunctor.map
          (μᵣ H.toFunctor _ (Q.decode.obj q) ≫ H.toFunctor.map a)) ≫
          S.encode.toFunctor.map (H.toFunctor.map b) ≫
            S.encode.toFunctor.map (H.toFunctor.map (i.app _)) =
        S.encode.toFunctor.map (H.toFunctor.map (i.app r)) ⊵ᵣ q ≫
          μᵣ S.encode.toFunctor _ q ≫ S.encode.toFunctor.map (μᵣ H.toFunctor r (Q.decode.obj q))
      rw [μᵣ_naturality_left_assoc, Category.assoc]
      simp only [← Functor.map_comp, Category.assoc]
      refine congrArg (_ ≫ ·) ((congrArg _ ?_).trans (S.encode.toFunctor.map_comp _ _))
      refine Eq.trans ?_ (μᵣ_naturality_left H.toFunctor (i.app r) (Q.decode.obj q)).symm
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (H.toFunctor.map_comp _ _).symm).trans
        ((H.toFunctor.map_comp _ _).symm.trans (congrArg H.toFunctor.map
          ((Category.assoc _ _ _).symm.trans (l.trans (Category.comp_id _)))))))

variable {G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
  {G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
  {K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
  {h} {h' : BimoduleFunctor.ExternalProduct eM eN G G' K} {η : F ⟶ G} {η' : F' ⟶ G'} {ζ : H ⟶ K}

variable (h h') in
/-- A product of bimodule transformations commutes with the coded squares. -/
theorem codedSquare_comm (hζ : h.IsExternalTransformation h' η η' ζ)
    (x : M.code.Obj × M'.code.Obj) :
    ((R.codeMap S).map ζ).toNatTrans.app (eM.codedBox.obj x) ≫ h'.codedSquare.iso.hom.app x =
      h.codedSquare.iso.hom.app x ≫ eN.codedBox.map
        ((((M.codeMap N).map η).toNatTrans.app x.1, ((M'.codeMap N').map η').toNatTrans.app x.2) :
          (((M.codeMap N).obj F).toFunctor.obj x.1, ((M'.codeMap N').obj F').toFunctor.obj x.2) ⟶
          (((M.codeMap N).obj G).toFunctor.obj x.1,
            ((M'.codeMap N').obj G').toFunctor.obj x.2)) := by
  let y := (M.decode.toFunctor.obj x.1, M'.decode.toFunctor.obj x.2)
  let i := R.encodeDecodeIso.hom.toNatTrans.app (eM.box.obj y)
  let j := N.encodeDecodeIso.inv.toNatTrans
  let j' := N'.encodeDecodeIso.inv.toNatTrans
  have n₁ := ζ.toNatTrans.naturality i
  have n₂ : η.toNatTrans.app y.1 ≫ j.app (G.toFunctor.obj y.1) =
      j.app (F.toFunctor.obj y.1) ≫ N.decode.toFunctor.map
        (N.encode.toFunctor.map (η.toNatTrans.app y.1)) :=
    j.naturality (η.toNatTrans.app y.1)
  have n₂' : η'.toNatTrans.app y.2 ≫ j'.app (G'.toFunctor.obj y.2) =
      j'.app (F'.toFunctor.obj y.2) ≫ N'.decode.toFunctor.map
        (N'.encode.toFunctor.map (η'.toNatTrans.app y.2)) :=
    j'.naturality (η'.toNatTrans.app y.2)
  change S.encode.toFunctor.map (ζ.toNatTrans.app _) ≫
      (𝟙 _ ≫ S.encode.toFunctor.map (K.toFunctor.map i) ≫ 𝟙 _ ≫
        S.encode.toFunctor.map (𝟙 _ ≫ h'.iso.hom.app y ≫ 𝟙 _ ≫
          eN.box.map (j.app (G.toFunctor.obj y.1) ×ₘ j'.app (G'.toFunctor.obj y.2)) ≫ 𝟙 _) ≫
            𝟙 _) =
    (𝟙 _ ≫ S.encode.toFunctor.map (H.toFunctor.map i) ≫ 𝟙 _ ≫
        S.encode.toFunctor.map (𝟙 _ ≫ h.iso.hom.app y ≫ 𝟙 _ ≫
          eN.box.map (j.app (F.toFunctor.obj y.1) ×ₘ j'.app (F'.toFunctor.obj y.2)) ≫ 𝟙 _) ≫
            𝟙 _) ≫
      S.encode.toFunctor.map (eN.box.map
        (N.decode.toFunctor.map (N.encode.toFunctor.map (η.toNatTrans.app y.1)) ×ₘ
          N'.decode.toFunctor.map (N'.encode.toFunctor.map (η'.toNatTrans.app y.2))))
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Functor.map_comp_assoc, ← n₁, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg S.encode.toFunctor.map ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hζ y)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
  refine (eN.box.map_comp _ _).symm.trans (Eq.trans ?_ (eN.box.map_comp _ _))
  exact congrArg eN.box.map (Prod.ext n₂ n₂')

end BimoduleFunctor.ExternalProduct

end Canon

end
