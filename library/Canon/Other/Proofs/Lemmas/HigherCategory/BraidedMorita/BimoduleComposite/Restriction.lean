import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.Action.Transport
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Balanced pairs and balanced Deligne–Kelly products

Cocontinuous linear endofunctors of a balanced Deligne–Kelly product restrict uniquely to balanced
pairs, a linear functor on balanced pairs that is cocontinuous in each half extends to the
product, and a family of such functors is cocontinuous in its parameter as soon as it is so on
the products of objects.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u u₁ u₂ u₃ u₄

variable {k : Type w} [CommRing k]

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k C M N P} (h : B.IsBalancedDeligneKellyProduct)

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem extendMap_balanceHom (m : M) (c : C) (n : N) :
    BalancedPair.extendMap B _ _ (BalancedPair.balanceHom k m c n) = (B.balance m c n).hom := by
  exact (BalancedPair.extendMap_homMk B c _ _).trans (by simp)

include h in
/-- Cocontinuous linear endofunctors of a balanced Deligne–Kelly product restrict uniquely to
balanced pairs. -/
theorem restrictsUniquely :
    RestrictsUniquely (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) where
  id_mem := ⟨inferInstance, inferInstance, inferInstance⟩
  comp_mem hF hG := hF.comp hG
  bijective {F G} hF hG := by
    have := h.isLocallyPresentable
    refine ⟨fun η θ e ↦ h.natTrans_ext hF hG fun m n ↦
      congr_app e (⟨m, n⟩ : BalancedPair k C M N), fun t ↦ ?_⟩
    have hpair : ∀ {y z : BalancedPair k C M N} (f : y.fst ⟶ z.fst) (g : y.snd ⟶ z.snd),
        F.map ((B.toFunctor.map f).app y.snd) ≫ F.map ((B.toFunctor.obj z.fst).map g) ≫ t.app z =
          t.app y ≫ G.map ((B.toFunctor.map f).app y.snd) ≫ G.map ((B.toFunctor.obj z.fst).map g) :=
      fun {y z} f g ↦ by
      have e := t.naturality (BalancedPair.pair f g : y ⟶ z)
      simp only [Functor.comp_map, BalancedPair.extend_map, BalancedPair.extendMap_pair] at e
      exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) (F.map_comp _ _).symm).trans
        e).trans (congrArg (_ ≫ ·) (G.map_comp _ _)))
    obtain ⟨α, hα⟩ := h.exists_natTrans hF hG (fun m n ↦ t.app ⟨m, n⟩)
      (fun {m m'} f n ↦ by
        have e := hpair (y := ⟨m, n⟩) (z := ⟨m', n⟩) f (𝟙 n)
        simp only [CategoryTheory.Functor.map_id, Category.comp_id] at e
        erw [Category.id_comp] at e
        exact e)
      (fun m {n n'} g ↦ by
        have e := hpair (y := ⟨m, n⟩) (z := ⟨m, n'⟩) (𝟙 m) g
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e
        erw [CategoryTheory.Functor.map_id, Category.id_comp] at e
        exact e)
      fun m c n ↦ by
        have e := t.naturality (BalancedPair.balanceHom k m c n)
        simp only [Functor.comp_map, BalancedPair.extend_map] at e
        erw [extendMap_balanceHom] at e
        exact e
    exact ⟨α, NatTrans.ext (funext fun y ↦ hα y.fst y.snd)⟩

include h in
/-- A linear functor on balanced pairs that is cocontinuous in each half and inverts the
balancings extends to a cocontinuous linear functor on a balanced Deligne–Kelly product. -/
theorem exists_extend_comp_iso (T : BalancedPair k C M N ⥤ P) [T.Additive] [T.Linear k]
    (h₁ : ∀ m, IsCocontinuousLinear k ((BalancedPair.pairing k C M N).obj m ⋙ T))
    (h₂ : ∀ n, IsCocontinuousLinear k ((BalancedPair.pairing k C M N).flip.obj n ⋙ T))
    (hbal : ∀ m c n, IsIso (T.map (BalancedPair.balanceHom k m c n))) :
    ∃ G : P ⥤ P, IsCocontinuousLinear k G ∧ Nonempty (BalancedPair.extend B ⋙ G ≅ T) := by
  have := h.isLocallyPresentable
  let T' : BalancedFunctor k C M N P :=
    { toFunctor := BalancedPair.pairing k C M N ⋙ (Functor.whiskeringRight N _ _).obj T
      rightExactLinear_left := fun m ↦ (h₁ m).isRightExactLinear k
      rightExactLinear_right := fun n ↦ (h₂ n).isRightExactLinear k
      balance := fun m c n ↦
        @asIso _ _ _ _ (T.map (BalancedPair.balanceHom k m c n)) (hbal m c n)
      balance_naturality_left := fun f c n ↦ by
        refine (T.map_comp _ _).symm.trans (Eq.trans ?_ (T.map_comp _ _))
        exact congrArg _ (BalancedPair.balanceHom_naturality_left f c n)
      balance_naturality_middle := fun m _ _ g n ↦ by
        refine (T.map_comp _ _).symm.trans (Eq.trans ?_ (T.map_comp _ _))
        exact congrArg _ (BalancedPair.balanceHom_naturality_middle m g n)
      balance_naturality_right := fun m c _ _ g ↦ by
        refine (T.map_comp _ _).symm.trans (Eq.trans ?_ (T.map_comp _ _))
        exact congrArg _ (BalancedPair.balanceHom_naturality_right m c g)
      pentagon := fun m c c' n ↦ by
        refine (T.map_comp _ _).symm.trans ?_
        refine (congrArg _ (BalancedPair.balanceHom_pentagon m c c' n)).trans ?_
        exact (T.map_comp _ _).trans (congrArg (_ ≫ ·) (T.map_comp _ _))
      triangle := fun m n ↦ by
        refine (T.map_comp _ _).symm.trans ?_
        exact congrArg _ (BalancedPair.balanceHom_triangle m n) }
  obtain ⟨G, hG, i, hi₁, hi₂, hi₃⟩ := h.exists_extension T' ⟨h₁, h₂⟩
  obtain ⟨_, _, _⟩ := hG
  refine ⟨G, ⟨‹_›, ‹_›, ‹_›⟩, ⟨NatIso.ofComponents (fun y ↦ i y.fst y.snd) fun {y z} a ↦ ?_⟩⟩
  refine BalancedPair.natural_of_balance (BalancedPair.extend B ⋙ G) T
    (fun y ↦ (i y.fst y.snd).hom) (fun {y z} f g ↦ ?_) (fun m c n ↦ ?_) a
  · have e₁ : T.map (BalancedPair.pair f g : y ⟶ z) = (T'.toFunctor.map f).app y.snd ≫
        (T'.toFunctor.obj z.fst).map g :=
      ((congrArg T.map ((congrArg₂ BalancedPair.pair (Category.comp_id f).symm
        (Category.id_comp g).symm).trans (BalancedPair.pair_comp_pair (x := y)
          (y := ⟨z.fst, y.snd⟩) (z := z) f (𝟙 _) (𝟙 _) g).symm)).trans (T.map_comp _ _))
    rw [e₁]
    change G.map (BalancedPair.extendMap B y z (BalancedPair.pair f g)) ≫ _ = _
    rw [BalancedPair.extendMap_pair, Functor.map_comp]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hi₂ z.fst g)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hi₁ f y.snd)).trans
      (Category.assoc _ _ _))
  · change G.map (BalancedPair.extendMap B _ _ (BalancedPair.balanceHom k m c n)) ≫ _ = _
    rw [extendMap_balanceHom]
    exact hi₃ m c n

variable {A : Type u₄} [Category.{v} A] [Preadditive A] [Linear k A] (S : A ⥤ P ⥤ P)

include h in
/-- A family of cocontinuous linear endofunctors that is cocontinuous linear in its parameter on
the products of objects is so at every object. -/
theorem isCocontinuousLinear_flip_obj (hS : ∀ a, IsCocontinuousLinear k (S.obj a))
    (hpure : ∀ m n, IsCocontinuousLinear k (S.flip.obj ((B.toFunctor.obj m).obj n))) (p : P) :
    IsCocontinuousLinear k (S.flip.obj p) := by
  have hR := h.restrictsUniquely
  have := h.isLocallyPresentable
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} P
  have : HasColimitsOfSize.{v, v} P := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have : S.Additive := ⟨fun {a a' f g} ↦ hR.ext (hS a) (hS a') fun y ↦ by
    have := (hpure y.fst y.snd).additive
    exact (S.flip.obj ((B.toFunctor.obj y.fst).obj y.snd)).map_add⟩
  have : S.Linear k := ⟨fun {a a'} f r ↦ hR.ext (hS a) (hS a') fun y ↦ by
    have := (hpure y.fst y.snd).linear
    exact Functor.map_smul (S.flip.obj ((B.toFunctor.obj y.fst).obj y.snd)) r f⟩
  have : PreservesColimitsOfSize.{v, v} S := ⟨fun {J} _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ by
    let K := D ⋙ S
    have hK : IsCocontinuousLinear k (colimit K) := by
      have := fun j ↦ (hS (D.obj j)).additive
      have := fun j ↦ (hS (D.obj j)).linear
      have := fun j ↦ (hS (D.obj j)).preservesColimits
      refine .of_iso (e := (colimitIsoFlipCompColim K).symm) ⟨⟨fun {X Y f g} ↦ ?_⟩,
        ⟨fun {X Y} f r ↦ ?_⟩, ?_⟩
      · exact colimit.hom_ext fun j ↦ by
          simp [K, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]
      · exact colimit.hom_ext fun j ↦ by
          simp [K, Functor.map_smul, Linear.comp_smul, Linear.smul_comp]
      · have : PreservesColimitsOfSize.{v, v} K.flip :=
          ⟨fun {I} _ ↦ preservesColimitsOfShape_of_evaluation _ _ fun j ↦
            inferInstanceAs (PreservesColimitsOfShape I (S.obj (D.obj j)))⟩
        infer_instance
    let ψ : colimit K ⟶ S.obj c.pt := colimit.desc K (S.mapCocone c)
    have hψ : ∀ y : BalancedPair k C M N, IsIso (ψ.app ((BalancedPair.extend B).obj y)) := by
      intro y
      let x := (B.toFunctor.obj y.fst).obj y.snd
      have := (hpure y.fst y.snd).preservesColimits
      let h₁ : IsColimit (((evaluation P P).obj x).mapCocone (colimit.cocone K)) :=
        isColimitOfPreserves _ (colimit.isColimit K)
      let h₂ : IsColimit ((S.flip.obj x).mapCocone c) := isColimitOfPreserves _ hc
      have : ψ.app x = (h₁.coconePointUniqueUpToIso h₂).hom := by
        refine h₁.hom_ext fun j ↦ ?_
        rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
        exact congr_app (colimit.ι_desc (S.mapCocone c) j) x
      exact (congrArg (fun t ↦ IsIso t) this).mpr inferInstance
    have : IsIso ψ := by
      let e := hR.liftIso hK (hS c.pt) (fun y ↦ @asIso _ _ _ _ _ (hψ y))
        fun y z f ↦ ψ.naturality _
      have he : e.hom = ψ := hR.ext hK (hS c.pt) fun y ↦ hR.liftIso_hom_app _ _ _ _ y
      exact he ▸ inferInstance
    exact ⟨IsColimit.ofPointIso (t := S.mapCocone c) (colimit.isColimit K) (i := this)⟩⟩⟩⟩
  exact ⟨inferInstanceAs (S ⋙ (evaluation P P).obj p).Additive,
    (⟨fun f r ↦ by simp [Functor.map_smul]⟩ : (S ⋙ (evaluation P P).obj p).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (S ⋙ (evaluation P P).obj p))⟩

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
