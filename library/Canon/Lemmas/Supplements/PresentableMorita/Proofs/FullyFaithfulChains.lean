/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Proofs.FullyFaithfulCores
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ChainStarts
import Canon.Lemmas.Supplements.PresentableMorita.Spans

/-!
# Chains in the fibres under a fibrewise fully faithful map

A map of coCartesian fibrations over a map of bases acts on the lifts of families of diagrams to
chains in the fibres.  If it is fully faithful on the fibres, it is there an equivalence onto a
union of path components, that of the chains of objects of the essential image.

## Main definitions and results

* `Supplements.chainValue`: the objects of a lift to chains.
* `Supplements.chainLiftsAlong`: the action on lifts to chains.
* `Supplements.exists_map_chainLifts`: the action of a fibrewise fully faithful map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat InfinityCat.Straightening

noncomputable section

namespace Supplements

section

variable {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {s : X ⟶ X'} {s' : Y ⟶ Y'} {f' : X' ⟶ Y'}
  (hs : IsWeakEquivalence s) (hs' : IsWeakEquivalence s') (w : f ≫ s' = s ≫ f')

include hs hs' w

/-- Equivalences onto path components correspond along weak equivalences. -/
theorem IsComponentEquivalence.of_square (h : IsComponentEquivalence f') :
    IsComponentEquivalence f := by
  have hw := isComponentEquivalence_iff_toMetComponents.1 (w ▸ h.comp_left hs)
  exact isComponentEquivalence_iff_toMetComponents.2
    ((isWeakEquivalence_toMetComponents_comp_iff hs'.toMetComponents).1 hw)

/-- The path components that a map meets correspond along weak equivalences. -/
theorem mk_mem_range_iff_of_square (y : Y _⦋0⦌) : SSet.π₀.mk y ∈ Set.range (SSet.mapπ₀ f) ↔
    SSet.π₀.mk (s'.app _ y) ∈ Set.range (SSet.mapπ₀ f') := by
  have h (x : X.π₀) : SSet.mapπ₀ s' (SSet.mapπ₀ f x) = SSet.mapπ₀ f' (SSet.mapπ₀ s x) := by
    rw [← SSet.mapπ₀_comp_apply, w, SSet.mapπ₀_comp_apply]
  rw [← SSet.mapπ₀_mk]
  refine ⟨fun ⟨x, hx⟩ => ⟨SSet.mapπ₀ s x, by rw [← h, hx]⟩, fun ⟨x', hx'⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := hs.bijective_mapπ₀.2 x'
  exact ⟨x, hs'.bijective_mapπ₀.1 ((h x).trans hx')⟩

end

section

variable {B V W W' : SSet.{u}} {w₀ : W ⟶ B} {w : W' ⟶ V} {F : B ⟶ V} {θ : W ⟶ W'}
  (hθ : θ ≫ w = w₀ ≫ F)

/-- The objects of a fibre that are equivalent to values on the fibre over a given vertex. -/
theorem mem_essentialImage_fibreMapOver_iff [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)
    (k : B _⦋0⦌) (d : (fibre w (F.app _ k) : SSet.{u}) _⦋0⦌) :
    d ∈ (essentialImage (fibreMapOver F θ hθ k)).obj (op ⦋0⦌) ↔
      ∃ (y : W _⦋0⦌) (e : SSet.Edge d.1 (θ.app _ y)), w₀.app _ y = k ∧
        w.app _ e.edge = V.σ 0 (w.app _ d.1) ∧ IsCoCartesianEdge w e.edge := by
  have := hw.1
  have : SSet.Quasicategory (fibre w (F.app _ k) : SSet.{u}) := inferInstance
  have hd : w.app _ d.1 = F.app _ k := (vertex_mem_fibre_iff _ _ _).1 d.2
  refine (vertex_mem_fullSubcomplex_iff _).trans ⟨?_, ?_⟩
  · rintro ⟨c, e, he⟩
    obtain ⟨e', he'⟩ := exists_isInvertibleEdge_symm he
    have h : w.app _ e'.edge.1 = V.σ 0 (w.app _ d.1) := by
      obtain ⟨f, hf⟩ := e'.edge.2
      rw [hd, ← hf]
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => V.map r.op _) (Subsingleton.elim _ _)
    exact ⟨c.1, e'.map (fibre w (F.app _ k)).ι, (vertex_mem_fibre_iff _ _ _).1 c.2, h,
      isCoCartesianEdge_of_vertical_invertible hw (e'.map (fibre w (F.app _ k)).ι) (he'.map _) h⟩
  · rintro ⟨y, e, hy, he, hc⟩
    let e' : SSet.Edge d ((fibreMapOver F θ hθ k).app _ ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩) :=
      SSet.Edge.mk ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0)
        (he.trans (congrArg (V.σ 0) hd))⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e' hc
    exact ⟨_, I.inv, e', e', ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩

variable (hc : ∀ e, IsCoCartesianEdge w₀ e → IsCoCartesianEdge w (θ.app _ e)) (l : SimplexCategory)

include hθ hc in
/-- A map over `F` that keeps coCartesian edges takes chains in the fibres to such chains. -/
theorem range_tensorHom_le_fibreChains : SSet.Subcomplex.range
    ((fibreChains w₀ l).ι ≫ ((ihom (SSet.stdSimplex.{u}.obj l)).map θ ⊗ₘ F)) ≤
      fibreChains w l := by
  rintro n _ ⟨x, rfl⟩
  have h : (ihom (SSet.stdSimplex.{u}.obj l)).map θ ≫ (ihom _).map w =
      (ihom _).map w₀ ≫ (ihom _).map F := by
    rw [← Functor.map_comp, hθ, Functor.map_comp]
  have hx : ((ihom _).map w₀).app n x.1.1 =
      (MonoidalClosed.curry (snd (SSet.stdSimplex.{u}.obj l) B)).app n x.1.2 := x.2.1
  have hF : MonoidalClosed.curry (snd (SSet.stdSimplex.{u}.obj l) B) ≫ (ihom _).map F =
      F ≫ MonoidalClosed.curry (snd _ V) := by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd]
  have h₁ := (ConcreteCategory.congr_hom (NatTrans.congr_app h n) x.1.1).trans
    ((congrArg (((ihom _).map F).app n) hx).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF n) x.1.2))
  refine ⟨h₁, ?_⟩
  rw [Subfunctor.iInf_obj]
  refine Set.mem_iInter.2 fun i e => ?_
  have hφ := SSet.NerveCube.ihom_map_evalAt θ i
  refine (congrArg (IsCoCartesianEdge w) ?_).mp
    (hc _ (mem_leftDiagrams.1 ((fibreChains.toDiagrams w₀ l).app n x).2 i e))
  refine (NatTrans.naturality_apply θ e.op _).trans (congrArg (W'.map e.op) ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hφ.symm n) x.1.1

/-- A map over `F` that keeps coCartesian edges, on the chains in the fibres. -/
def chainsAlong : (fibreChains w₀ l : SSet.{u}) ⟶ fibreChains w l :=
  SSet.Subcomplex.lift _ (range_tensorHom_le_fibreChains hθ hc l)

/-- On the chains in the fibres it lies over `F`. -/
theorem chainsAlong_proj :
    chainsAlong hθ hc l ≫ (fibreChains w l).ι ≫ snd _ _ = ((fibreChains w₀ l).ι ≫ snd _ _) ≫ F :=
  rfl

end

/-- The object at the vertex `i` of a lift to chains, at the start of the shape. -/
def chainValue {V W X : SSet.{u}} (F : X ⊗ NDelta.{u} 2 ⟶ V) (w : W ⟶ V) (x : X.Elements)
    (K : Fin 3 → SimplexCategory) (i : (SSet.stdSimplex.{u}.obj (K 2)) _⦋0⦌)
    (z : (((chainLifts F w).obj x).obj (op K)) _⦋0⦌) : W _⦋0⦌ :=
  (SSet.evalAt W i).app _
    ((z.1.app (op ⦋0⦌) ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
      nerveEquiv.symm (op (Over.mk (𝟙 _)))), SSet.stdSimplex.obj₀Equiv.symm 0)).1.1)

/-- A map over `F` that keeps coCartesian edges, on the lifts of families of diagrams to chains. -/
def chainLiftsAlong {X V W W' : SSet.{u}} {F : X ⊗ NDelta.{u} 2 ⟶ V} {w₀ : W ⟶ X ⊗ NDelta.{u} 2}
    {w : W' ⟶ V} {θ : W ⟶ W'} (hθ : θ ≫ w = w₀ ≫ F)
    (hc : ∀ e, IsCoCartesianEdge w₀ e → IsCoCartesianEdge w (θ.app _ e)) :
    chainLifts (𝟙 _) w₀ ⟶ chainLifts F w where
  app _ :=
    { app := fun K =>
        { app := fun _ => ↾fun h => ⟨h.1 ≫ chainsAlong hθ hc (K.unop 2),
            (Category.assoc _ _ _).trans ((congrArg (h.1 ≫ ·) (chainsAlong_proj hθ hc _)).trans
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) h.2).trans
                ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
                  (congrArg (· ≫ F) (Category.comp_id _)))))))⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => NatTrans.ext (funext fun _ =>
        ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl) }
  naturality _ _ _ := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl))

variable {A : Type (u + 1)} [Category.{u} A] {V W W' : SSet.{u + 1}} [SSet.Quasicategory V]
  {F : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V} {w₀ : W ⟶ nerve A ⊗ NDelta.{u + 1} 2} {w : W' ⟶ V}
  (h₀ : IsCoCartesianFibration w₀) (hw : IsCoCartesianFibration w) {θ : W ⟶ W'}
  (hθ : θ ≫ w = w₀ ≫ F) (hc : ∀ e, IsCoCartesianEdge w₀ e → IsCoCartesianEdge w (θ.app _ e))

/-- The action on lifts to chains is the action on the fibre at the start of the shape. -/
theorem chainLiftsAlong_chainAtStart
    [SSet.Quasicategory (nerve A ⊗ NDelta.{u + 1} 2 : SSet.{u + 1})]
    (x : (nerve A).Elements) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    ((chainLiftsAlong hθ hc).app x).app K ≫ chainAtStart F x K hw = chainAtStart (𝟙 _) x K h₀ ≫
      coreMap ((ihom _).map (fibreMapOver F θ hθ (startValue (𝟙 _) x K))) := by
  have h : coreMap ((ihom (SSet.stdSimplex.{u + 1}.obj (K.unop 2))).map
      (fibreMapOver F θ hθ (startValue (𝟙 _) x K))) ≫
        coreToChains (K.unop 2) hw (startValue F x K) =
          coreToChains (K.unop 2) h₀ (startValue (𝟙 _) x K) ≫ chainsAlong hθ hc (K.unop 2) :=
    (cancel_mono (fibreChains w (K.unop 2)).ι).1 (CartesianMonoidalCategory.hom_ext _ _ rfl
      (SSet.const_comp (X := (core _ : SSet.{u + 1})) (startValue (𝟙 _) x K) F).symm)
  refine (cancel_mono (coreToChains (K.unop 2) hw (startValue F x K))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainAtStart_comp F x K hw)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ chainsAlong hθ hc (K.unop 2))
      (chainAtStart_comp (𝟙 _) x K h₀))))).symm
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun h => ?_
  rfl

include h₀ hw hθ hc in
/-- **Chains under a fibrewise fully faithful map.**  A map of coCartesian fibrations that keeps
coCartesian edges and is fully faithful on the fibres acts on lifts to chains by equivalences onto
unions of path components.  A chain is equivalent to a value when its objects are. -/
theorem exists_map_chainLifts
    (hf : ∀ k (f : (fibre w₀ k : SSet.{u + 1}) ⟶ (fibre w (F.app _ k) : SSet.{u + 1})),
      f ≫ (fibre w _).ι = (fibre w₀ k).ι ≫ θ → IsFullyFaithful f) :
    ∃ β : chainLifts (𝟙 _) w₀ ⟶ chainLifts F w,
      (∀ x K, IsComponentEquivalence ((β.app x).app K)) ∧
      (∀ x K i z, chainValue F w x K i (((β.app x).app (op K)).app _ z) =
        θ.app _ (chainValue (𝟙 _) w₀ x K i z)) ∧
      ∀ x K (z : (((chainLifts F w).obj x).obj (op K)) _⦋0⦌),
        SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((β.app x).app (op K))) ↔
          ∀ i, ∃ (y : W _⦋0⦌) (e : SSet.Edge (chainValue F w x K i z) (θ.app _ y)),
            w₀.app _ y = startValue (𝟙 _) x (op K) ∧
              w.app _ e.edge = V.σ 0 (w.app _ (chainValue F w x K i z)) ∧
                IsCoCartesianEdge w e.edge := by
  have : SSet.Quasicategory (NDelta.{u + 1} 2) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory (nerve A ⊗ NDelta.{u + 1} 2 : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have := h₀.1
  have := hw.1
  have sq := chainLiftsAlong_chainAtStart h₀ hw hθ hc
  have hk x (K : (Fin 3 → SimplexCategory)ᵒᵖ) := isComponentEquivalence_coreMap_ihom
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      (hf (startValue (𝟙 _) x K) (fibreMapOver F θ hθ _) rfl)) (SSet.stdSimplex.obj (K.unop 2))
  refine ⟨chainLiftsAlong hθ hc, fun x K => (hk x K).1.of_square
    (isWeakEquivalence_chainAtStart _ x K h₀) (isWeakEquivalence_chainAtStart F x K hw) (sq x K),
      fun x K i z => rfl, fun x K z => ?_⟩
  refine (mk_mem_range_iff_of_square (isWeakEquivalence_chainAtStart _ x (op K) h₀)
    (isWeakEquivalence_chainAtStart F x (op K) hw) (sq x (op K)) z).trans
      (((hk x (op K)).2 _).trans (forall_congr' fun i => ?_))
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (chainAtStart_comp F x (op K) hw) (op ⦋0⦌)) z
  have e : ((SSet.evalAt (fibre w (startValue F x (op K)) : SSet.{u + 1}) i).app _
      ((chainAtStart F x (op K) hw).app _ z).1).1 = chainValue F w x K i z := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.NerveCube.ihom_map_evalAt (fibre w _).ι i) _) _).symm.trans
        ((congrArg (fun c => (SSet.evalAt W' i).app _ c.1.1) h).trans ?_)
    exact congrArg (fun t => (SSet.evalAt W' i).app _
      (z.1.app (op ⦋0⦌) (shapeStart (x, (initFunctor 2).op.obj (op K)), t)).1.1)
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [← e]
  exact mem_essentialImage_fibreMapOver_iff hθ hw _ _

end Supplements

end
