import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.OppositeBimodules
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightUnit

/-!
# The zigzags of a tensor category and its opposite

Multiplication exhibits `C` as the composite of `C` over `C.mop.mop`, and `C.mop.mop` as the
composite of `C` over `C`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u u'

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

namespace TensorCat

/-- Multiplication of a tensor category, as a balanced functor compatible with the outer
actions. -/
def multiplicationBalanced :
    BimoduleBalancedFunctor k C.carrier C.carrier C.carrier C.regularBimodule.carrier
      C.regularBimodule.carrier C.regularBimodule.carrier :=
  letI := MonoidalCategory.selfLeftAction C.carrier
  letI := MonoidalCategory.selRightfAction C.carrier
  letI := BimoduleCategory.regular k C.carrier
  rightActionBimoduleBalanced k C.carrier C.carrier C.carrier

/-- Multiplication, balanced over the double opposite. -/
def evCoevBalanced :
    BimoduleBalancedFunctor k C.carrier C.mop.mop.carrier C.carrier C.oppositeEv.carrier
      C.oppositeCoev.carrier C.regularBimodule.carrier :=
  let T := C.multiplicationBalanced
  { toFunctor := T.toFunctor
    rightExactLinear_left := T.rightExactLinear_left
    rightExactLinear_right := T.rightExactLinear_right
    balance := fun m d n ↦ T.balance m d.unmop.unmop n
    balance_naturality_left := fun f d n ↦ T.balance_naturality_left f d.unmop.unmop n
    balance_naturality_middle := fun m _ _ g n ↦ T.balance_naturality_middle m g.unmop.unmop n
    balance_naturality_right := fun m d _ _ h ↦ T.balance_naturality_right m d.unmop.unmop h
    pentagon := fun m d d' n ↦ T.pentagon m d.unmop.unmop d'.unmop.unmop n
    triangle := T.triangle
    leftIso := T.leftIso
    rightIso := T.rightIso
    leftIso_naturality_left := T.leftIso_naturality_left
    leftIso_naturality_middle := T.leftIso_naturality_middle
    leftIso_naturality_right := T.leftIso_naturality_right
    rightIso_naturality_left := T.rightIso_naturality_left
    rightIso_naturality_middle := T.rightIso_naturality_middle
    rightIso_naturality_right := T.rightIso_naturality_right
    leftIso_assoc := T.leftIso_assoc
    leftIso_unit := T.leftIso_unit
    rightIso_assoc := T.rightIso_assoc
    rightIso_unit := T.rightIso_unit
    leftIso_balance := fun c m d n ↦ T.leftIso_balance c m d.unmop.unmop n
    rightIso_balance := fun m d n e ↦ T.rightIso_balance m d.unmop.unmop n e
    leftIso_rightIso := T.leftIso_rightIso }

/-- Multiplication followed by the passage to the double opposite. -/
def coevEvBalanced :
    BimoduleBalancedFunctor k C.mop.mop.carrier C.carrier C.mop.mop.carrier C.oppositeCoev.carrier
      C.oppositeEv.carrier C.mop.mop.regularBimodule.carrier :=
  let T := C.multiplicationBalanced
  let J := mopMop C.carrier
  { toBalancedFunctor := BalancedFunctor.postcompObj
      { toFunctor := T.toFunctor
        rightExactLinear_left := T.rightExactLinear_left
        rightExactLinear_right := T.rightExactLinear_right
        balance := T.balance
        balance_naturality_left := T.balance_naturality_left
        balance_naturality_middle := T.balance_naturality_middle
        balance_naturality_right := T.balance_naturality_right
        pentagon := T.pentagon
        triangle := T.triangle }
      ⟨J, (isCocontinuousLinear_mopMop C).isRightExactLinear k⟩
    leftIso := fun c m n ↦ J.mapIso (T.leftIso c.unmop.unmop m n)
    rightIso := fun m n e ↦ J.mapIso (T.rightIso m n e.unmop.unmop)
    leftIso_naturality_left := fun f m n ↦
      congrArg J.map (T.leftIso_naturality_left f.unmop.unmop m n)
    leftIso_naturality_middle := fun c _ _ g n ↦
      congrArg J.map (T.leftIso_naturality_middle c.unmop.unmop g n)
    leftIso_naturality_right := fun c m _ _ h ↦
      congrArg J.map (T.leftIso_naturality_right c.unmop.unmop m h)
    rightIso_naturality_left := fun g n e ↦
      congrArg J.map (T.rightIso_naturality_left g n e.unmop.unmop)
    rightIso_naturality_middle := fun m _ _ h e ↦
      congrArg J.map (T.rightIso_naturality_middle m h e.unmop.unmop)
    rightIso_naturality_right := fun m n _ _ f ↦
      congrArg J.map (T.rightIso_naturality_right m n f.unmop.unmop)
    leftIso_assoc := fun c c' m n ↦
      congrArg J.map (T.leftIso_assoc c.unmop.unmop c'.unmop.unmop m n)
    leftIso_unit := fun m n ↦ congrArg J.map (T.leftIso_unit m n)
    rightIso_assoc := fun m n e e' ↦
      congrArg J.map (T.rightIso_assoc m n e.unmop.unmop e'.unmop.unmop)
    rightIso_unit := fun m n ↦ congrArg J.map (T.rightIso_unit m n)
    leftIso_balance := fun c m d n ↦ congrArg J.map (T.leftIso_balance c.unmop.unmop m d n)
    rightIso_balance := fun m d n e ↦ congrArg J.map (T.rightIso_balance m d n e.unmop.unmop)
    leftIso_rightIso := fun c m n e ↦
      congrArg J.map (T.leftIso_rightIso c.unmop.unmop m n e.unmop.unmop) }

variable (L : Type u') [Category.{v} L] [Preadditive L] [Linear k L]

/-- Balanced functors over `C` are balanced functors over the double opposite. -/
def balancedMopMop :
    CocontinuousBalancedFunctor k C.carrier C.regularBimodule.carrier
        C.regularBimodule.carrier L ⥤
      CocontinuousBalancedFunctor k C.mop.mop.carrier C.oppositeEv.carrier
        C.oppositeCoev.carrier L where
  obj F :=
    ⟨{ toFunctor := F.obj.toFunctor
       rightExactLinear_left := F.obj.rightExactLinear_left
       rightExactLinear_right := F.obj.rightExactLinear_right
       balance := fun m d n ↦ F.obj.balance m d.unmop.unmop n
       balance_naturality_left := fun f d n ↦ F.obj.balance_naturality_left f d.unmop.unmop n
       balance_naturality_middle := fun m _ _ g n ↦
         F.obj.balance_naturality_middle m g.unmop.unmop n
       balance_naturality_right := fun m d _ _ h ↦
         F.obj.balance_naturality_right m d.unmop.unmop h
       pentagon := fun m d d' n ↦ F.obj.pentagon m d.unmop.unmop d'.unmop.unmop n
       triangle := F.obj.triangle }, F.property⟩
  map η := ObjectProperty.homMk
    { toNatTrans := η.hom.toNatTrans
      comm := fun m d n ↦ η.hom.comm m d.unmop.unmop n }

instance : (C.balancedMopMop L).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ ObjectProperty.hom_ext _
    (BalancedFunctor.hom_ext congr(($h).hom.toNatTrans))⟩
  full := ⟨fun {_ _} τ ↦ ⟨ObjectProperty.homMk
    { toNatTrans := τ.hom.toNatTrans
      comm := fun m c n ↦ τ.hom.comm m (MonoidalOpposite.mop (MonoidalOpposite.mop c)) n }, rfl⟩⟩
  essSurj := ⟨fun F ↦ ⟨
    ⟨{ toFunctor := F.obj.toFunctor
       rightExactLinear_left := F.obj.rightExactLinear_left
       rightExactLinear_right := F.obj.rightExactLinear_right
       balance := fun m c n ↦ F.obj.balance m (MonoidalOpposite.mop (MonoidalOpposite.mop c)) n
       balance_naturality_left := fun f c n ↦ F.obj.balance_naturality_left f
           (MonoidalOpposite.mop (MonoidalOpposite.mop c)) n
       balance_naturality_middle := fun m _ _ g n ↦
         F.obj.balance_naturality_middle m g.mop.mop n
       balance_naturality_right := fun m c _ _ h ↦
         F.obj.balance_naturality_right m (MonoidalOpposite.mop (MonoidalOpposite.mop c)) h
       pentagon := fun m c c' n ↦ F.obj.pentagon m (MonoidalOpposite.mop (MonoidalOpposite.mop c))
           (MonoidalOpposite.mop (MonoidalOpposite.mop c')) n
       triangle := F.obj.triangle }, F.property⟩, ⟨Iso.refl _⟩⟩⟩

/-- Precomposition with the passage to the double opposite. -/
def precompMopMop :
    CocontinuousLinearFunctor k C.mop.mop.regularBimodule.carrier L ⥤
      CocontinuousLinearFunctor k C.regularBimodule.carrier L :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ L).obj (mopMop C.carrier)) fun G ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := G.property
      obtain ⟨_, _, _⟩ := isCocontinuousLinear_mopMop C
      let H : (C.carrierᴹᵒᵖ)ᴹᵒᵖ ⥤ L := G.obj
      have : H.Additive := h₁
      have : H.Linear k := h₂
      have : PreservesColimitsOfSize.{v, v} H := h₃
      exact ⟨inferInstanceAs (mopMop C.carrier ⋙ H).Additive,
        inferInstanceAs ((mopMop C.carrier ⋙ H).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopMop C.carrier ⋙ H))⟩

instance : (C.precompMopMop L).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ ObjectProperty.hom_ext _ <| by
    ext X
    exact congr(($h).hom.app X.unmop.unmop)⟩
  full := ⟨fun {_ _} τ ↦ ⟨ObjectProperty.homMk
    { app := fun X ↦ τ.hom.app X.unmop.unmop
      naturality := fun _ _ f ↦ τ.hom.naturality f.unmop.unmop }, rfl⟩⟩
  essSurj := ⟨fun G ↦ ⟨⟨unmopUnmop C.carrier ⋙ G.obj, by
    obtain ⟨h₁, h₂, h₃⟩ := G.property
    obtain ⟨_, _, _⟩ := isCocontinuousLinear_unmopUnmop C
    let H : C.carrier ⥤ L := G.obj
    have : H.Additive := h₁
    have : H.Linear k := h₂
    have : PreservesColimitsOfSize.{v, v} H := h₃
    exact ⟨inferInstanceAs (unmopUnmop C.carrier ⋙ H).Additive,
      inferInstanceAs ((unmopUnmop C.carrier ⋙ H).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (unmopUnmop C.carrier ⋙ H))⟩⟩,
    ⟨Iso.refl _⟩⟩⟩

/-- Multiplication is a balanced Deligne–Kelly product over the category itself. -/
lemma isBalancedDeligneKellyProduct_multiplication :
    C.multiplicationBalanced.toBalancedFunctor.IsBalancedDeligneKellyProduct := by
  let := MonoidalCategory.selfLeftAction C.carrier
  let := MonoidalCategory.selRightfAction C.carrier
  let := BimoduleCategory.regular k C.carrier
  have := C.isLocallyPresentable
  refine isBalancedDeligneKellyProduct_rightAction (k := k) (C := C.carrier) (D := C.carrier)
    (M := C.carrier) ⟨fun m ↦ ?_, fun d ↦ ?_⟩
  · exact ⟨inferInstanceAs (tensorLeft m).Additive, inferInstanceAs ((tensorLeft m).Linear k),
      C.preservesColimits_tensorLeft m⟩
  · exact ⟨inferInstanceAs (tensorRight d).Additive, inferInstanceAs ((tensorRight d).Linear k),
      C.preservesColimits_tensorRight d⟩

/-- The composite of `C` and `C` over the double opposite is `C`. -/
theorem isComposite_oppositeEv_oppositeCoev :
    C.oppositeEv.IsComposite C.oppositeCoev C.regularBimodule := by
  have h := C.isBalancedDeligneKellyProduct_multiplication
  refine ⟨C.evCoevBalanced, h.isLocallyPresentable, h.isCocontinuousBilinear, fun L _ _ _ _ ↦ ?_⟩
  have := h.isEquivalence L
  exact Functor.isEquivalence_of_iso (Iso.refl
    (BalancedFunctor.cocontinuousPostcomp h.isCocontinuousBilinear L ⋙ C.balancedMopMop L))

/-- The composite of `C` and `C` over `C` is the double opposite. -/
theorem isComposite_oppositeCoev_oppositeEv :
    C.oppositeCoev.IsComposite C.oppositeEv C.mop.mop.regularBimodule := by
  have h := C.isBalancedDeligneKellyProduct_multiplication
  refine ⟨C.coevEvBalanced, C.mop.mop.isLocallyPresentable,
    h.isCocontinuousBilinear.comp k (isCocontinuousLinear_mopMop C), fun L _ _ _ _ ↦ ?_⟩
  have := h.isEquivalence L
  have h' := @Functor.isEquivalence_trans _ _ _ _ _ _ (C.precompMopMop L)
    (BalancedFunctor.cocontinuousPostcomp h.isCocontinuousBilinear L) inferInstance this
  exact h'

end TensorCat

end Canon
