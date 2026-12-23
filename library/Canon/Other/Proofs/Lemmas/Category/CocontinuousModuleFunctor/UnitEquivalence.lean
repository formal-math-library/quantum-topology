import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Separable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Universal

/-!
# When right action identifies a category with module endofunctors

Let `M` be a finite semisimple `C`-`D`-bimodule category over cocomplete multifusion categories.
The functor sending `d` to the module endofunctor acting by `d` is an equivalence as soon as it is
bijective on morphisms of compact objects and reaches, up to retracts, every compact-preserving
endofunctor.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Theorem 7.12.11.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular Cardinal.fact_isRegular_aleph0

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Abelian D] [Linear k D]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]

variable {g : M} {U : M ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)
  (hsplit : ∀ m, ∃ s : m ⟶ U.obj m ⊙ₗ g, s ≫ InternalEnd.ev adj m = 𝟙 m)
  (hg : ∀ d : D, IsFinitelyPresentable.{v} d → IsFinitelyPresentable.{v} (g ⊙ᵣ d))
  [IsIndFiniteSemisimple k D] [HasColimitsOfSize.{v, v} D] [HasColimitsOfSize.{v, v} M]
  (hhom : ∀ (d d' : D), IsFinitelyPresentable.{v} d → IsFinitelyPresentable.{v} d' →
    ∀ α : MonoidalRightAction.actionRight M d ⟶ MonoidalRightAction.actionRight M d',
      (∀ (c : C) (m : M), (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ α.app m =
        α.app (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom) →
      ∃! f : d ⟶ d', ∀ m, α.app m = m ⊴ᵣ f)

omit [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [IsIndFiniteSemisimple k D] [HasColimitsOfSize.{v, v} D] [HasColimitsOfSize.{v, v} M] in
include hhom in
/-- The bijection for module endofunctors. -/
theorem existsUnique_map_idObj {d d' : D} (hd : IsFinitelyPresentable.{v} d)
    (hd' : IsFinitelyPresentable.{v} d') (α : d ⊙ₗ idObj k C M ⟶ d' ⊙ₗ idObj k C M) :
    ∃! f : d ⟶ d', f ⊵ₗ idObj k C M = α := by
  obtain ⟨f, hf, hu⟩ := hhom d d' hd hd'
    { app := fun m ↦ app α m, naturality := fun _ _ t ↦ α.hom.natTrans.naturality t } fun c m ↦ by
      have h := app_μₗ α c m
      rw [μₗ_action_idObj, μₗ_action_idObj] at h
      change (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ app α m =
        app α (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom
      have key : ∀ {P Q R S : M} (a : P ≅ Q) (b : R ≅ S) (x : Q ⟶ S) (y : P ⟶ R),
          a.inv ≫ y = x ≫ b.inv → a.hom ≫ x = y ≫ b.hom := fun a b x y h ↦ by
        rw [← cancel_epi a.inv, ← Category.assoc, a.inv_hom_id, Category.id_comp, ← Category.assoc,
          h, Category.assoc, b.inv_hom_id, Category.comp_id]
      exact key _ _ _ _ h
  exact ⟨f, hom_ext fun m ↦ (hf m).symm, fun f' h ↦ hu f' fun m ↦
    (congrArg (fun t ↦ app t m) h).symm⟩

include adj hsplit hg hhom in
/-- Morphisms out of a compact object are seen on the module endofunctors. -/
theorem existsUnique_map_idObj_of_compact {d : D} (hd : IsFinitelyPresentable.{v} d) (d' : D)
    (α : d ⊙ₗ idObj k C M ⟶ d' ⊙ₗ idObj k C M) :
    ∃! f : d ⟶ d', f ⊵ₗ idObj k C M = α := by
  classical
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) d'
  suffices h : ∀ α : d ⊙ₗ idObj k C M ⟶ c.pt ⊙ₗ idObj k C M,
      ∃! f : d ⟶ c.pt, f ⊵ₗ idObj k C M = α by
    obtain ⟨f, hf, hu⟩ := h (α ≫ e.inv ⊵ₗ idObj k C M)
    refine ⟨f ≫ e.hom, ?_, fun f' hf' ↦ ?_⟩
    · dsimp only
      rw [MonoidalLeftAction.comp_actionHomLeft, hf, Category.assoc,
        ← MonoidalLeftAction.comp_actionHomLeft, e.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
    · dsimp only at hf'
      rw [← hu (f' ≫ e.inv) (by
        dsimp only
        rw [MonoidalLeftAction.comp_actionHomLeft, hf']), Category.assoc, e.inv_hom_id,
        Category.comp_id]
  intro α
  have hcompact := fun i ↦ IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hS i)
  have := hd
  -- morphisms into the coproduct are determined by their projections
  refine existsUnique_of_exists_of_unique ?_ fun f f' hf hf' ↦ sub_eq_zero.1
    (eq_zero_of_comp_cofanProj hc _ fun i ↦ ?_)
  · have : (MonoidalRightAction.actionLeft D g : D ⥤ M).Additive :=
      (BimoduleCategory.right_actionLeft (k := k) (C := C) g).additive
    let cg := Cofan.mk ((MonoidalRightAction.actionLeft D g).obj c.pt)
      fun i ↦ (MonoidalRightAction.actionLeft D g).map (c.inj i)
    let hcg : IsColimit cg := isColimitCofanMkObjOfIsColimit _ S c.inj
      (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))
    have := hg d hd
    obtain ⟨s, hs⟩ := exists_finset_eq_sum_cofanProj hcg (X := g ⊙ᵣ d) (app α g)
    have hproj : ∀ i, cofanProj hcg i = g ⊴ᵣ cofanProj hc i := fun i ↦
      Cofan.IsColimit.hom_ext hcg _ _ fun j ↦ by
        rcases eq_or_ne j i with rfl | h
        · rw [inj_cofanProj_self]
          change 𝟙 _ = g ⊴ᵣ c.inj j ≫ g ⊴ᵣ cofanProj hc j
          rw [← MonoidalRightAction.actionHomRight_comp, inj_cofanProj_self]
          simp
        · rw [inj_cofanProj_ne hcg h]
          change 0 = g ⊴ᵣ c.inj j ≫ g ⊴ᵣ cofanProj hc i
          rw [← MonoidalRightAction.actionHomRight_comp, inj_cofanProj_ne hc h]
          exact ((MonoidalRightAction.actionLeft D g).map_zero _ _).symm
    choose f hf _ using fun i ↦ existsUnique_map_idObj hhom hd (hcompact i)
      (α ≫ cofanProj hc i ⊵ₗ idObj k C M)
    refine ⟨∑ i ∈ s, f i ≫ c.inj i, hom_ext_of_split adj hsplit ?_⟩
    change g ⊴ᵣ (∑ i ∈ s, f i ≫ c.inj i) = app α g
    refine ((MonoidalRightAction.actionLeft D g).map_sum _ _).trans (Eq.trans ?_ hs.symm)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change g ⊴ᵣ (f i ≫ c.inj i) = app α g ≫ cofanProj hcg i ≫ g ⊴ᵣ c.inj i
    rw [hproj]
    have key : ∀ a : g ⊙ᵣ d ⟶ g ⊙ᵣ c.pt, g ⊴ᵣ f i = a ≫ g ⊴ᵣ cofanProj hc i →
        g ⊴ᵣ (f i ≫ c.inj i) = a ≫ g ⊴ᵣ cofanProj hc i ≫ g ⊴ᵣ c.inj i := fun a ha ↦ by
      rw [MonoidalRightAction.actionHomRight_comp, ha, Category.assoc]
    exact key _ (congrArg (fun t ↦ app t g) (hf i))
  · rw [Preadditive.sub_comp, sub_eq_zero]
    refine (existsUnique_map_idObj hhom hd (hcompact i) (α ≫ cofanProj hc i ⊵ₗ idObj k C M)).unique
      ?_ ?_
    · rw [MonoidalLeftAction.comp_actionHomLeft, hf]
    · rw [MonoidalLeftAction.comp_actionHomLeft, hf']

include adj hsplit hg hhom in
/-- Acting on the identity is bijective on morphisms. -/
theorem existsUnique_actionRight_idObj {d d' : D} (α : d ⊙ₗ idObj k C M ⟶ d' ⊙ₗ idObj k C M) :
    ∃! f : d ⟶ d', f ⊵ₗ idObj k C M = α := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) d
  choose f hf hu using fun i ↦ existsUnique_map_idObj_of_compact adj hsplit hg hhom
    (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hS i)) d'
    ((c.inj i ≫ e.hom) ⊵ₗ idObj k C M ≫ α)
  refine existsUnique_of_exists_of_unique
    ⟨e.inv ≫ Cofan.IsColimit.desc hc f, hom_ext fun m ↦ ?_⟩ fun a a' ha ha' ↦ ?_
  · change m ⊴ᵣ (e.inv ≫ Cofan.IsColimit.desc hc f) = app α m
    have he : IsIso (m ⊴ᵣ e.hom) := inferInstanceAs (IsIso
      ((MonoidalRightAction.actionLeft D m).map e.hom))
    refine (cancel_epi (m ⊴ᵣ e.hom)).1 ?_
    rw [← MonoidalRightAction.actionHomRight_comp, e.hom_inv_id_assoc]
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit
      (MonoidalRightAction.actionLeft D m) S c.inj
      (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))) _ _ fun i ↦ ?_
    change m ⊴ᵣ c.inj i ≫ _ = m ⊴ᵣ c.inj i ≫ m ⊴ᵣ e.hom ≫ app α m
    have key : ∀ a : m ⊙ᵣ d ⟶ m ⊙ᵣ d', m ⊴ᵣ f i = m ⊴ᵣ (c.inj i ≫ e.hom) ≫ a →
        m ⊴ᵣ c.inj i ≫ m ⊴ᵣ Cofan.IsColimit.desc hc f =
          m ⊴ᵣ c.inj i ≫ m ⊴ᵣ e.hom ≫ a := fun a ha ↦ by
      rw [← MonoidalRightAction.actionHomRight_comp, Cofan.IsColimit.fac, ha,
        MonoidalRightAction.actionHomRight_comp, Category.assoc]
    exact key _ (congrArg (fun t ↦ app t m) (hf i))
  · replace ha : a ⊵ₗ idObj k C M = α := ha
    replace ha' : a' ⊵ₗ idObj k C M = α := ha'
    rw [← cancel_epi e.hom]
    refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ (hu i _ ?_).trans (hu i _ ?_).symm
    · show ((c.inj i ≫ e.hom ≫ a) ⊵ₗ idObj k C M) = _
      rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft, ha,
        MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    · show ((c.inj i ≫ e.hom ≫ a') ⊵ₗ idObj k C M) = _
      rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft, ha',
        MonoidalLeftAction.comp_actionHomLeft, Category.assoc]

/-- A retract of an image under a fully faithful functor out of an idempotent complete category
is an image. -/
theorem exists_iso_of_retract {𝒜 : Type*} [Category 𝒜] {ℬ : Type*} [Category ℬ]
    [IsIdempotentComplete 𝒜] (G : 𝒜 ⥤ ℬ) [G.Full] [G.Faithful] {X : ℬ} {a : 𝒜}
    (h : Retract X (G.obj a)) : ∃ b, Nonempty (G.obj b ≅ X) := by
  obtain ⟨b, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split a (G.preimage (h.r ≫ h.i))
    (G.map_injective (by simp))
  refine ⟨b, ⟨{ hom := G.map i ≫ h.r, inv := h.i ≫ G.map p, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · rw [Category.assoc, ← Category.assoc h.r, ← G.map_preimage (h.r ≫ h.i), ← hpi, G.map_comp,
      Category.assoc, ← G.map_comp, hip, G.map_id, Category.comp_id, ← G.map_comp, hip, G.map_id]
  · rw [Category.assoc, ← G.map_comp_assoc, hpi, G.map_preimage, Category.assoc, h.retract_assoc,
      h.retract]

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft M c)]
  [∀ c m, IsIso (InternalEnd.tau adj c m)] (hU : IsCocontinuousLinear k U)
  (hM : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m : C ⥤ M))

include hsplit hg hhom in
/-- Right action identifies `D` with the module endofunctors of a separable module category `M` if
it is bijective on morphisms of compact objects and `M` is generated by objects whose free
endofunctors are direct summands of actions. -/
theorem isEquivalence_actionRight_idObj {s : U.obj g ⟶ U.obj g ⊗ U.obj g}
    (hl : InternalEnd.act adj g ≫ s = U.obj g ◁ s ≫ (α_ _ _ _).inv ≫
      InternalEnd.act adj g ▷ U.obj g)
    (hr : InternalEnd.act adj g ≫ s = s ▷ U.obj g ≫ (α_ _ _ _).hom ≫
      U.obj g ◁ InternalEnd.act adj g)
    (hs : s ≫ InternalEnd.act adj g = 𝟙 _)
    (hfree : ∀ x : M, ∃ (ι : Type v) (S : ι → M) (c : Cofan S), Nonempty (IsColimit c) ∧
      Nonempty (c.pt ≅ x) ∧
        ∀ i, ∃ d : D, Nonempty (Retract (free adj hU hM (S i)) (d ⊙ₗ idObj k C M))) :
    (MonoidalLeftAction.actionRight D (idObj k C M) :
      D ⥤ CocontinuousModuleFunctor k C M M).IsEquivalence := by
  let G : D ⥤ CocontinuousModuleFunctor k C M M :=
    MonoidalLeftAction.actionRight D (idObj k C M)
  have : G.Faithful := ⟨fun {d d'} f f' h ↦
    (existsUnique_actionRight_idObj adj hsplit hg hhom (G.map f)).unique rfl h.symm⟩
  have : G.Full := ⟨fun {d d'} α ↦
    ⟨_, (existsUnique_actionRight_idObj adj hsplit hg hhom α).choose_spec.1⟩⟩
  have : G.EssSurj := ⟨fun F ↦ by
    obtain ⟨R⟩ := exists_retract_free adj hU hM hM hsplit hl hr hs F
    obtain ⟨ι, S, c, ⟨hc⟩, ⟨e⟩, hS⟩ := hfree (F.obj.functor.obj g)
    choose d hd using fun i ↦ (hS i).elim fun d ⟨r⟩ ↦ exists_iso_of_retract G r
    let L := freeFunctor adj hU hM
    have : L.IsLeftAdjoint := (freeAdjunction adj hU hM).isLeftAdjoint
    let c' : Cofan d := colimit.cocone (Discrete.functor d)
    obtain ⟨hG⟩ := nonempty_isColimit_of_evaluation (G.mapCocone c') fun m ↦
      ⟨isColimitOfPreserves (MonoidalRightAction.actionLeft D m) (colimit.isColimit _)⟩
    let a : G.obj c'.pt ≅ L.obj c.pt := IsColimit.coconePointsIsoOfNatIso hG
      (isColimitOfPreserves L hc) (Discrete.natIso fun i ↦ (hd i.as).some)
    exact exists_iso_of_retract G
      (R.trans (Retract.ofIso ((L.mapIso e).symm ≪≫ a.symm)))⟩
  exact { faithful := ‹G.Faithful›, full := ‹G.Full›, essSurj := ‹G.EssSurj› }

end Canon.CocontinuousModuleFunctor

