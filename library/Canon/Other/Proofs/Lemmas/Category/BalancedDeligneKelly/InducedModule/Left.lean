import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeGenerator
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeMap
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Balanced

/-!
# Balanced functors into an induced left module category

The mirror image of restriction along an induced right module category: if the left module
category `T` over `Q` is induced from `X` along `g : A ⥤ Q`, a balanced functor over `Q` out of a
right module category and `T` is a balanced Deligne–Kelly product exactly when its restriction
over `A` to `X` is one.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Canon

universe w v u₁ u u'

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  MonoidalLeftAction.monoidalOppositeLeftAction MonoidalRightAction.monoidalOppositeRightAction

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [Preadditive Q] [Linear k Q]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction Q M]
  {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalLeftAction A X]
  {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T] [MonoidalLeftAction Q T]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]
  (g : A ⥤ Q) [g.Monoidal] (j : X ⥤ T)
  (hj : letI := restrictLeftAction g T; j.LeftLinear A)

/-- An `A`-linear functor read between the reversed module categories. -/
@[instance_reducible]
def leftLinearMop : letI := restrictRightAction (mopMap g) T; j.RightLinear Aᴹᵒᵖ :=
  letI := restrictLeftAction g T
  letI := restrictRightAction (mopMap g) T
  letI := hj
  { μᵣ := fun x a ↦ μₗ j a.unmop x
    δᵣ := fun x a ↦ δₗ j a.unmop x
    μᵣ_naturality_right := fun x _ _ f ↦ μₗ_naturality_left j f.unmop x
    μᵣ_naturality_left := fun f a ↦ μₗ_naturality_right j a.unmop f
    μᵣ_associativity := fun x a b ↦ μₗ_associativity j b.unmop a.unmop x
    μᵣ_unitality := fun x ↦ μₗ_unitality (C := A) j x
    δᵣ_naturality_right := fun x _ _ f ↦ δₗ_naturality_left j f.unmop x
    δᵣ_naturality_left := fun f a ↦ δₗ_naturality_right j a.unmop f
    δᵣ_associativity := fun x a b ↦ δₗ_associativity j b.unmop a.unmop x
    δᵣ_unitality_inv := fun x ↦ δₗ_unitality_inv (C := A) j x
    μᵣ_comp_δᵣ := fun x a ↦ Functor.LeftLinear.μₗ_comp_δₗ (F := j) a.unmop x
    δᵣ_comp_μᵣ := fun x a ↦ Functor.LeftLinear.δₗ_comp_μₗ (F := j) a.unmop x }

namespace BalancedFunctor

omit [MonoidalCategory Q] in
/-- The unmopping functor is cocontinuous linear. -/
theorem isCocontinuousLinear_unmopFunctor :
    IsCocontinuousLinear k (unmopFunctor Q) :=
  have h := isRightExactLinear_unmopFunctor (k := k) Q
  have : (unmopFunctor Q).IsEquivalence := (MonoidalOpposite.unmopEquiv Q).isEquivalence_functor
  ⟨h.additive, h.linear, inferInstance⟩

/-- Balanced functors out of the reversed regular module category of `Q`, read on `Qᴹᵒᵖ`. -/
def onMop [MonoidalRightAction Aᴹᵒᵖ X] :
    letI := MonoidalCategory.selRightfAction Q; letI := restrictRightAction g Q
    letI := restrictLeftAction (mopMap g) Qᴹᵒᵖ
    CocontinuousBalancedFunctor k Aᴹᵒᵖ X Q L ⥤ CocontinuousBalancedFunctor k Aᴹᵒᵖ X Qᴹᵒᵖ L :=
  letI := MonoidalCategory.selRightfAction Q
  letI := restrictRightAction g Q
  letI := restrictLeftAction (mopMap g) Qᴹᵒᵖ
  { obj := fun F ↦ ⟨
      { toFunctor := F.obj.toFunctor ⋙ (Functor.whiskeringLeft Qᴹᵒᵖ Q L).obj (unmopFunctor Q)
        rightExactLinear_left := fun x ↦
          (isRightExactLinear_unmopFunctor Q).comp (F.obj.rightExactLinear_left x)
        rightExactLinear_right := fun q ↦ F.obj.rightExactLinear_right q.unmop
        balance := fun x a q ↦ F.obj.balance x a q.unmop
        balance_naturality_left := fun f a q ↦ F.obj.balance_naturality_left f a q.unmop
        balance_naturality_middle := fun x _ _ f q ↦ F.obj.balance_naturality_middle x f q.unmop
        balance_naturality_right := fun x a _ _ f ↦ F.obj.balance_naturality_right x a f.unmop
        pentagon := fun x a b q ↦ F.obj.pentagon x a b q.unmop
        triangle := fun x q ↦ F.obj.triangle x q.unmop },
      ⟨fun x ↦ isCocontinuousLinear_unmopFunctor.comp (F.property.cocontinuousLinear_left x),
          fun q ↦ F.property.cocontinuousLinear_right q.unmop⟩⟩
    map := fun η ↦ ObjectProperty.homMk
      { toNatTrans := Functor.whiskerRight η.hom.toNatTrans _
        comm := fun x a q ↦ η.hom.comm x a q.unmop }
    map_id := fun _ ↦ rfl
    map_comp := fun _ _ ↦ rfl }

/-- Reading on `Qᴹᵒᵖ` is an equivalence of categories of balanced functors. -/
instance isEquivalence_onMop [MonoidalRightAction Aᴹᵒᵖ X] :
    letI := MonoidalCategory.selRightfAction Q; letI := restrictRightAction g Q
    letI := restrictLeftAction (mopMap g) Qᴹᵒᵖ
    (onMop g : _ ⥤ CocontinuousBalancedFunctor k Aᴹᵒᵖ X Qᴹᵒᵖ L).IsEquivalence := by
  let := MonoidalCategory.selRightfAction Q
  let := restrictRightAction g Q
  let := restrictLeftAction (mopMap g) Qᴹᵒᵖ
  have : (mopFunctor Q).IsEquivalence := (MonoidalOpposite.mopEquiv Q).isEquivalence_functor
  have hmop : IsCocontinuousLinear k (mopFunctor Q) :=
    have h := isRightExactLinear_mopFunctor (k := k) Q
    ⟨h.additive, h.linear, inferInstance⟩
  refine { faithful := ⟨fun {F G η θ} h ↦ ?_⟩, full := ⟨fun {F G} τ ↦ ?_⟩,
           essSurj := ⟨fun G ↦ ?_⟩ }
  · refine ObjectProperty.hom_ext _ (hom_ext (NatTrans.ext (funext fun x ↦ NatTrans.ext
      (funext fun q ↦ ?_))))
    exact congrArg (fun t ↦ (t.hom.toNatTrans.app x).app (MonoidalOpposite.mop q)) h
  · exact ⟨ObjectProperty.homMk
      { toNatTrans :=
          { app := fun x ↦
              { app := fun q ↦ (τ.hom.toNatTrans.app x).app (MonoidalOpposite.mop q)
                naturality := fun _ _ f ↦ (τ.hom.toNatTrans.app x).naturality f.mop }
            naturality := fun _ _ f ↦ NatTrans.ext (funext fun q ↦
              NatTrans.congr_app (τ.hom.toNatTrans.naturality f) (MonoidalOpposite.mop q)) }
        comm := fun x a q ↦ τ.hom.comm x a (MonoidalOpposite.mop q) }, rfl⟩
  · exact ⟨⟨
      { toFunctor := G.obj.toFunctor ⋙
          (Functor.whiskeringLeft Q Qᴹᵒᵖ L).obj (mopFunctor Q)
        rightExactLinear_left := fun x ↦
          hmop.isRightExactLinear.comp (G.obj.rightExactLinear_left x)
        rightExactLinear_right := fun q ↦
          G.obj.rightExactLinear_right (MonoidalOpposite.mop q)
        balance := fun x a q ↦ G.obj.balance x a (MonoidalOpposite.mop q)
        balance_naturality_left := fun f a q ↦
          G.obj.balance_naturality_left f a (MonoidalOpposite.mop q)
        balance_naturality_middle := fun x _ _ f q ↦
          G.obj.balance_naturality_middle x f (MonoidalOpposite.mop q)
        balance_naturality_right := fun x a _ _ f ↦ G.obj.balance_naturality_right x a f.mop
        pentagon := fun x a b q ↦ G.obj.pentagon x a b (MonoidalOpposite.mop q)
        triangle := fun x q ↦ G.obj.triangle x (MonoidalOpposite.mop q) },
      ⟨fun x ↦ hmop.comp (G.property.cocontinuousLinear_left x),
        fun q ↦ G.property.cocontinuousLinear_right (MonoidalOpposite.mop q)⟩⟩, ⟨Iso.refl _⟩⟩

omit [Preadditive Q] [Linear k Q] in
/-- Exchanging the variables backwards keeps being a balanced Deligne–Kelly product. -/
theorem IsBalancedDeligneKellyProduct.unflip {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
    [MonoidalRightAction D M] [MonoidalLeftAction D T] {B : BalancedFunctor k D M T L}
    (h : B.IsBalancedDeligneKellyProduct) : B.unflip.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear :=
    ⟨h.isCocontinuousBilinear.cocontinuousLinear_right,
      h.isCocontinuousBilinear.cocontinuousLinear_left⟩
  isEquivalence L' _ _ _ _ := by
    have := h.isEquivalence L'
    have : (cocontinuousPostcomp (B := B.unflip)
        ⟨h.isCocontinuousBilinear.cocontinuousLinear_right,
          h.isCocontinuousBilinear.cocontinuousLinear_left⟩ L' ⋙
        flipCocontinuous k D M T L').IsEquivalence :=
      Functor.isEquivalence_of_iso (F := cocontinuousPostcomp h.isCocontinuousBilinear L')
        (NatIso.ofComponents (fun G ↦ Iso.refl _) fun f ↦
          (Category.comp_id _).trans (Category.id_comp _).symm)
    exact Functor.isEquivalence_of_comp_right _ (flipCocontinuous k D M T L')

/-- A functor balanced over `Q`, balanced over `A` through `g` and precomposed in the second
variable with an `A`-linear functor `j`. -/
def restrictAlongRight (F : BalancedFunctor k Q M T L) (hj' : IsRightExactLinear k j) :
    letI := restrictRightAction g M
    BalancedFunctor k A M X L :=
  letI := restrictRightAction g M
  (F.unflip.restrictAlong (mopMap g) j (leftLinearMop g j hj) hj').flip

variable {g j hj}

/-- Restriction along an induced left module category preserves and reflects balanced
Deligne–Kelly products. -/
theorem isBalancedDeligneKellyProduct_restrictAlongRight_iff
    (hj' : IsCocontinuousLinear k j)
    (h₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft T q))
    (h₂ : ∀ t : T, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q t : Q ⥤ T))
    (hG : letI := MonoidalCategory.selRightfAction Q; letI := restrictRightAction g Q
      ((ofLeftAction (fun q ↦ (h₁ q).isRightExactLinear) fun t ↦
        (h₂ t).isRightExactLinear).restrictAlongRight g j hj
          hj'.isRightExactLinear).IsBalancedDeligneKellyProduct)
    (hM : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight M q))
    (hM' : ∀ m : M, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q m : Q ⥤ M))
    {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (B : CocontinuousBalancedFunctor k Q M T L) :
    letI := restrictRightAction g M
    (B.obj.restrictAlongRight g j hj hj'.isRightExactLinear).IsBalancedDeligneKellyProduct ↔
      B.obj.IsBalancedDeligneKellyProduct := by
  let := restrictLeftAction (mopMap g) Qᴹᵒᵖ
  have hG' : (inducedBalanced (mopMap g) j (leftLinearMop g j hj)
      (fun q ↦ (h₁ q.unmop).isRightExactLinear)
      (fun t ↦ (isCocontinuousLinear_unmopFunctor.comp (h₂ t)).isRightExactLinear)
      hj'.isRightExactLinear).IsBalancedDeligneKellyProduct := by
    let := MonoidalCategory.selRightfAction Q
    let := restrictRightAction g Q
    have h := hG.unflip
    refine ⟨h.isLocallyPresentable, ((onMop g).obj ⟨_, h.isCocontinuousBilinear⟩).property,
      fun L' _ _ _ _ ↦ ?_⟩
    have := h.isEquivalence L'
    exact Functor.isEquivalence_of_iso
      (F := cocontinuousPostcomp h.isCocontinuousBilinear L' ⋙ onMop g)
      (NatIso.ofComponents (fun G ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)
  have hiff := isBalancedDeligneKellyProduct_restrictAlong_iff (V := M) (hj' := hj') hG'
    (fun q ↦ h₁ q.unmop) (fun m ↦ isCocontinuousLinear_unmopFunctor.comp (hM' m))
    (fun q ↦ hM q.unmop)
    ⟨B.obj.unflip,
      B.property.cocontinuousLinear_right, B.property.cocontinuousLinear_left⟩
  let := restrictRightAction g M
  exact ⟨fun h ↦ (hiff.1 h.unflip).flip, fun h ↦ (hiff.2 h.unflip).flip⟩

end BalancedFunctor

end Canon
