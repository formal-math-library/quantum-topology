/-
Right exact bilinear functors on two categories and cocontinuous bilinear functors on their
ind-completions.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Extension
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.PrTensor.BalancedFamily
import Canon.Lemmas.TensorCat.Finite.DeligneExistence

/-!
# Functors of two variables on ind-completions

Let `I : M₀ ⥤ M` and `J : N₀ ⥤ N` exhibit ind-completions of linear categories with finite
colimits.

* `prop_obj_of_isIndCompletion`: a property of functors that is closed under colimits need only be
  checked at the completed objects of a cocontinuous family.
* `exists_isCocontinuousBilinear`: a functor on `M₀ × N₀` that is right exact and linear in each
  variable extends to a functor on `M × N` that is cocontinuous and linear in each.
* `whiskerLeft₂_bijective`: transformations out of a functor that is cocontinuous in each variable
  are the transformations of the restrictions.
* `restrictCocontinuousBilinear`, `isEquivalence_restrictCocontinuousBilinear`: restriction is an
  equivalence between the categories of these functors, for every cocomplete linear target.
* `postcompRestrictIso`: restriction takes composition with a functor `M × N → P` to composition
  with a functor `M₀ × N₀ → P₀` that it extends.
-/

universe u v₁ u₁

open CategoryTheory CategoryTheory.Limits PrTensor TensorCat
open HigherFusion.IsInvertibleBraidedCategory

namespace SharedLemmasB.IndCompletions

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)} [Category.{u} M] {I : M₀ ⥤ M}
variable {N₀ : Type (u + 1)} [Category.{u} N₀] {N : Type (u + 1)} [Category.{u} N] {J : N₀ ⥤ N}
variable {L : Type (u + 1)} [Category.{u} L]

/-- A property of functors that is closed under colimits holds for a family that is cocontinuous in
a variable of an ind-completion as soon as it holds at the completed objects. -/
theorem prop_obj_of_isIndCompletion [HasColimitsOfSize.{u, u} L] {X : Type u₁} [Category.{v₁} X]
    (hI : IsIndCompletion I) (Q : ObjectProperty (X ⥤ L)) [Q.IsClosedUnderIsomorphisms]
    (hQ : ∀ (S : Type u) [SmallCategory S] (Φ : S ⥤ X ⥤ L), (∀ s, Q (Φ.obj s)) → Q (colimit Φ))
    (G : M ⥤ X ⥤ L) (hG : ∀ x, PreservesColimitsOfSize.{u, u} (G.flip.obj x))
    (h : ∀ b, Q (G.obj (I.obj b))) (y : M) : Q (G.obj y) := by
  obtain ⟨S, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit y
  have hp : IsColimit (G.mapCocone c) := evaluationJointlyReflectsColimits _ fun x =>
    have := hG x
    isColimitOfPreserves (G.flip.obj x) hc
  exact Q.prop_of_iso ((colimit.isColimit _).coconePointUniqueUpToIso hp ≪≫ G.mapIso e)
    (hQ S _ fun s => h (F.obj s))

/-- Transformations out of a functor that is cocontinuous in each of two variables are the same as
transformations of the restrictions to the completed categories. -/
theorem whiskerLeft₂_bijective [EssentiallySmall.{u} M₀] [EssentiallySmall.{u} N₀]
    (hI : IsIndCompletion I) (hJ : IsIndCompletion J) (F G : M ⥤ N ⥤ L)
    [∀ m, PreservesColimitsOfSize.{u, u} (F.obj m)]
    [∀ n, PreservesColimitsOfSize.{u, u} (F.flip.obj n)] :
    Function.Bijective (fun γ : F ⟶ G =>
      Functor.whiskerLeft I (Functor.whiskerRight γ ((Functor.whiskeringLeft N₀ N L).obj J))) := by
  have hM (n : N) := whiskerLeft_bijective hI (F.flip.obj n) (G.flip.obj n)
  have hN (m : M) := whiskerLeft_bijective hJ (F.obj m)
  refine ⟨fun γ γ' h => ?_, fun τ => ?_⟩
  · have h₁ (x : M₀) : γ.app (I.obj x) = γ'.app (I.obj x) :=
      (hN _ _).1 (congrArg (fun t => t.app x) h)
    have h₂ (n : N) : ((flipFunctor M N L).map γ).app n = ((flipFunctor M N L).map γ').app n :=
      (hM n).1 (NatTrans.ext (funext fun x => congrArg (fun t => t.app n) (h₁ x)))
    ext m n
    exact congrArg (fun t => t.app m) (h₂ n)
  · choose γ hγ using fun x => (hN (I.obj x) (G.obj (I.obj x))).2 (τ.app x)
    have nat₁ {x y : M₀} (f : x ⟶ y) : F.map (I.map f) ≫ γ y = γ x ≫ G.map (I.map f) := by
      refine (hN (I.obj x) (G.obj (I.obj y))).1 ?_
      change Functor.whiskerLeft J (_ ≫ _) = Functor.whiskerLeft J (_ ≫ _)
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
      exact (congrArg (_ ≫ ·) (hγ y)).trans
        ((τ.naturality f).trans (congrArg (· ≫ _) (hγ x).symm))
    choose δ hδ using fun n => (hM n).2
      { app := fun x => (γ x).app n
        naturality := fun x y f => congrArg (fun t => t.app n) (nat₁ f) }
    have nat₂ {n n' : N} (g : n ⟶ n') : F.flip.map g ≫ δ n' = δ n ≫ G.flip.map g := by
      refine (whiskerLeft_bijective hI (F.flip.obj n) (G.flip.obj n')).1 ?_
      change Functor.whiskerLeft I (_ ≫ _) = Functor.whiskerLeft I (_ ≫ _)
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
      refine (congrArg (_ ≫ ·) (hδ n')).trans (Eq.trans ?_ (congrArg (· ≫ _) (hδ n).symm))
      ext x
      exact (γ x).naturality g
    refine ⟨⟨fun m => ⟨fun n => (δ n).app m, fun n n' g => congrArg (fun t => t.app m) (nat₂ g)⟩,
      fun m m' f => ?_⟩, ?_⟩
    · ext n
      exact (δ n).naturality f
    · ext x y
      exact (congrArg (fun t => t.app x) (hδ (J.obj y))).trans (congrArg (fun t => t.app y) (hγ x))

variable {k : Type u} [Field k] [Preadditive L] [Linear k L] [Preadditive M₀] [Linear k M₀]

/-- A small colimit of right exact linear functors is right exact linear. -/
theorem isRightExactLinear_colimit {S : Type u} [SmallCategory S] [HasColimitsOfShape S L]
    (Φ : S ⥤ M₀ ⥤ L) (h : ∀ s, IsRightExactLinear k (Φ.obj s)) :
    IsRightExactLinear k (colimit Φ) := by
  have hext : ∀ {x : M₀} {y : L} (f g : (colimit Φ).obj x ⟶ y),
      (∀ s, (colimit.ι Φ s).app x ≫ f = (colimit.ι Φ s).app x ≫ g) → f = g := fun {x y} f g H =>
    (isColimitOfPreserves ((evaluation M₀ L).obj x) (colimit.isColimit Φ)).hom_ext H
  have hadd : (colimit Φ).Additive := ⟨fun {x y f g} => hext _ _ fun s => by
    have := (h s).1
    simp only [Preadditive.comp_add, ← NatTrans.naturality, Functor.map_add,
      Preadditive.add_comp]⟩
  refine ⟨hadd, ⟨fun {x y} f r => hext _ _ fun s => by
    have := (h s).2.1
    simp only [Linear.comp_smul, ← NatTrans.naturality, Functor.map_smul, Linear.smul_comp]⟩,
    ⟨fun K _ _ => ?_⟩⟩
  have : PreservesColimitsOfShape K Φ.flip := ⟨fun {F} => ⟨fun {c} hc =>
    ⟨evaluationJointlyReflectsColimits _ fun s => by
      have := (h s).2.2
      exact isColimitOfPreserves (Φ.obj s) hc⟩⟩⟩
  have : PreservesColimitsOfSize.{0, 0} (colim : (S ⥤ L) ⥤ L) :=
    colimConstAdj.leftAdjoint_preservesColimits
  exact preservesColimitsOfShape_of_natIso (colimitIsoFlipCompColim Φ).symm

variable [Preadditive M] [Linear k M] [Preadditive N₀] [Linear k N₀] [Preadditive N] [Linear k N]

variable (L) in
/-- Restriction of cocontinuous bilinear functors along right exact linear functors. -/
def restrictCocontinuousBilinear (hI : IsRightExactLinear k I) (hJ : IsRightExactLinear k J) :
    (cocontinuousBilinear k M N L).FullSubcategory ⥤
      (rightExactBilinear k M₀ N₀ L).FullSubcategory :=
  (rightExactBilinear k M₀ N₀ L).lift
    ((cocontinuousBilinear k M N L).ι ⋙
      (Functor.whiskeringRight M (N ⥤ L) (N₀ ⥤ L)).obj ((Functor.whiskeringLeft N₀ N L).obj J) ⋙
      (Functor.whiskeringLeft M₀ M (N₀ ⥤ L)).obj I)
    fun G => G.property.isRightExactBilinear.precomp hI hJ

variable {P₀ : Type (u + 1)} [Category.{u} P₀] [Preadditive P₀] [Linear k P₀]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] {K : P₀ ⥤ P}

variable (L) in
/-- When a functor `U` of two variables extends a functor `T`, composition with `U` becomes
composition with `T` under restriction. -/
def postcompRestrictIso {T : M₀ ⥤ N₀ ⥤ P₀} (hT : IsRightExactBilinear k T) {U : M ⥤ N ⥤ P}
    (hU : IsCocontinuousBilinear k U) (hI : IsRightExactLinear k I) (hJ : IsRightExactLinear k J)
    (hK : IsRightExactLinear k K)
    (e : I ⋙ U ⋙ (Functor.whiskeringLeft N₀ N P).obj J ≅
      T ⋙ (Functor.whiskeringRight N₀ P₀ P).obj K) :
    PrTensor.postcompBilinear k L U hU ⋙ restrictCocontinuousBilinear L hI hJ ≅
      restrictCocontinuous L hK ⋙ TensorCat.postcompBilinear k L T hT :=
  NatIso.ofComponents
    (fun G => ObjectProperty.isoMk _
      (Functor.isoWhiskerRight e ((Functor.whiskeringRight N₀ P L).obj G.obj)))
    fun {G G'} γ => by
      apply ObjectProperty.hom_ext
      ext x y
      exact (γ.hom.naturality ((e.hom.app x).app y)).symm

variable [HasColimitsOfSize.{u, u} L] [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]

/-- A family of right exact linear functors extends to a family of cocontinuous linear functors on
the ind-completion. -/
theorem exists_family [HasFiniteColimits M₀] (hI : IsIndCompletion I)
    (hI' : IsRightExactLinear k I) {X : Type u₁} [Category.{v₁} X] (F : X ⥤ M₀ ⥤ L)
    (hF : ∀ x, IsRightExactLinear k (F.obj x)) :
    ∃ G : X ⥤ M ⥤ L, (∀ x, IsCocontinuousLinear k (G.obj x)) ∧
      Nonempty (G ⋙ (Functor.whiskeringLeft M₀ M L).obj I ≅ F) := by
  have := isEquivalence_restrictCocontinuous (L := L) hI hI'
  let E := restrictCocontinuous L hI'
  let F' : X ⥤ (rightExactLinear k M₀ L).FullSubcategory := (rightExactLinear k M₀ L).lift F hF
  exact ⟨F' ⋙ E.inv ⋙ (cocontinuousLinear k M L).ι, fun x => (E.inv.obj (F'.obj x)).property,
    ⟨Functor.isoWhiskerLeft F' (Functor.isoWhiskerRight E.asEquivalence.counitIso
      (rightExactLinear k M₀ L).ι)⟩⟩

/-- A right exact bilinear functor extends to a cocontinuous bilinear functor on the
ind-completions. -/
theorem exists_isCocontinuousBilinear [HasFiniteColimits M₀] [HasFiniteColimits N₀]
    (hI : IsIndCompletion I) (hI' : IsRightExactLinear k I) (hJ : IsIndCompletion J)
    (hJ' : IsRightExactLinear k J) {F : M₀ ⥤ N₀ ⥤ L} (hF : IsRightExactBilinear k F) :
    ∃ G : M ⥤ N ⥤ L, IsCocontinuousBilinear k G ∧
      Nonempty (I ⋙ G ⋙ (Functor.whiskeringLeft N₀ N L).obj J ≅ F) := by
  have : (rightExactLinear k M₀ L).IsClosedUnderIsomorphisms :=
    ⟨fun e h => IsRightExactLinear.of_iso e h⟩
  have : (cocontinuousLinear k N L).IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e⟩
  obtain ⟨F₁, h₁, ⟨e₁⟩⟩ := exists_family hJ hJ' F hF.1
  have h₁' := prop_obj_of_isIndCompletion hJ (rightExactLinear k M₀ L)
    (fun _ _ => isRightExactLinear_colimit) F₁.flip (fun m => (h₁ m).2.2)
    fun b => IsRightExactLinear.of_iso (((flipFunctor _ _ _).mapIso e₁.symm).app b) (hF.2 b)
  obtain ⟨F₂, h₂, ⟨e₂⟩⟩ := exists_family hI hI' F₁.flip h₁'
  have h₂' := prop_obj_of_isIndCompletion hI (cocontinuousLinear k N L)
    (fun _ _ => PrTensorLemmas.isCocontinuousLinear_colimit) F₂.flip (fun n => (h₂ n).2.2)
    fun b => (h₁ b).of_iso (((flipFunctor _ _ _).mapIso e₂.symm).app b)
  have e₃ : I ⋙ F₂.flip ≅ F₁ := (flipFunctor _ _ _).mapIso e₂
  exact ⟨F₂.flip, ⟨h₂', h₂⟩,
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₃ _ ≪≫ e₁⟩⟩

/-- Restriction to two categories with finite colimits is an equivalence from the cocontinuous
bilinear functors on their ind-completions to their right exact bilinear functors. -/
theorem isEquivalence_restrictCocontinuousBilinear [HasFiniteColimits M₀] [HasFiniteColimits N₀]
    (hI : IsIndCompletion I) (hI' : IsRightExactLinear k I) (hJ : IsIndCompletion J)
    (hJ' : IsRightExactLinear k J) : (restrictCocontinuousBilinear L hI' hJ').IsEquivalence where
  faithful := ⟨fun {F G} _ _ h =>
    have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
    have := (isLocallyFinitelyPresentable_of_isIndCompletion hJ).1
    have := fun m => (F.property.1 m).2.2
    have := fun n => (F.property.2 n).2.2
    ObjectProperty.hom_ext _ ((whiskerLeft₂_bijective hI hJ F.obj G.obj).1
      (congrArg (fun t => t.hom) h))⟩
  full := ⟨fun {F G} γ => by
    have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
    have := (isLocallyFinitelyPresentable_of_isIndCompletion hJ).1
    have := fun m => (F.property.1 m).2.2
    have := fun n => (F.property.2 n).2.2
    obtain ⟨δ, hδ⟩ := (whiskerLeft₂_bijective hI hJ F.obj G.obj).2 γ.hom
    exact ⟨ObjectProperty.homMk δ, ObjectProperty.hom_ext _ hδ⟩⟩
  essSurj := ⟨fun F => by
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCocontinuousBilinear hI hI' hJ hJ' F.property
    exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end SharedLemmasB.IndCompletions
