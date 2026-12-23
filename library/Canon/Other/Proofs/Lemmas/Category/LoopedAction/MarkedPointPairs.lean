import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointLoop

/-!
# The relations of a free module at a marked point

On a free module over `G O` the pairs act through the moment map and by the loop. An acting object
links with a pair on both sides in the same way, so all these relations follow from those at the
generators: a pair multiplied into `G O` is the pair looping round the object and contracted.

## Main results

* `Canon.loopContraction_act`: the contracted loop on an object which has been acted on.
* `Canon.freeModule_pairsTop`, `Canon.freeModule_pairsBottom`: the relations from those at the
  generators.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ExactPairing

noncomputable section

namespace Canon

universe v u u' vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal RightActionEnd
open BraidedModuleCategory (loop)

/-- The contracted loop on an object acted on by `c` is the one on the object, once `c` has linked
with the pair. -/
theorem loopContraction_act (N : M) (c V : A) [HasRightDual V] :
    (LoopedAction.linkPair c V) ⊵ₗ N ≫ (αₗ ((Vᘁ : A) ⊗ V) c N).hom ≫
        loopContraction (c ⊙ₗ N) V =
      (αₗ c ((Vᘁ : A) ⊗ V) N).hom ≫ c ⊴ₗ loopContraction N V := by
  have hb : (β_ c (Vᘁ : A)).hom ▷ V ≫ (α_ (Vᘁ : A) c V).hom ≫ (Vᘁ : A) ◁ (β_ c V).hom ≫
      (α_ (Vᘁ : A) V c).inv ≫ ε_ V (Vᘁ : A) ▷ c ≫ (λ_ c).hom =
      (α_ c (Vᘁ : A) V).hom ≫ c ◁ ε_ V (Vᘁ : A) ≫ (ρ_ c).hom := by
    have h := BraidedCategory.braiding_naturality_right c (ε_ V (Vᘁ : A))
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    simp only [Category.assoc] at h
    rw [← cancel_mono (ρ_ c).inv, ← cancel_epi (α_ c (Vᘁ : A) V).inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_mono ((ρ_ c).hom ≫ (λ_ c).inv)]
    simpa using h.symm
  have hw := whiskeredLoop_tensor N c (Vᘁ : A) V
  have hn := whiskeredLoop_natural N (β_ c (Vᘁ : A)).hom V
  have hl : (αₗ c ((Vᘁ : A) ⊗ V) N).hom ≫ c ⊴ₗ whiskeredLoop N (Vᘁ : A) V =
      (α_ c (Vᘁ : A) V).inv ⊵ₗ N ≫ whiskeredLoop N (c ⊗ (Vᘁ : A)) V ≫
        (α_ c (Vᘁ : A) V).hom ⊵ₗ N ≫ (αₗ c ((Vᘁ : A) ⊗ V) N).hom := by
    rw [hw]; simp
  have hr : whiskeredLoop N ((Vᘁ : A) ⊗ c) V = (α_ (Vᘁ : A) c V).hom ⊵ₗ N ≫
      (αₗ (Vᘁ : A) (c ⊗ V) N).hom ≫ (Vᘁ : A) ⊴ₗ whiskeredLoop N c V ≫
      (αₗ (Vᘁ : A) (c ⊗ V) N).inv ≫ (α_ (Vᘁ : A) c V).inv ⊵ₗ N := whiskeredLoop_tensor N _ c V
  have he : c ⊴ₗ (ε_ V (Vᘁ : A) ⊵ₗ N ≫ (λₗ[A] N).hom) =
      (αₗ c ((Vᘁ : A) ⊗ V) N).inv ≫ (c ◁ ε_ V (Vᘁ : A) ≫ (ρ_ c).hom) ⊵ₗ N := by
    simp
  have hb' := congrArg (fun t => t ⊵ₗ N) hb
  simp only [loopContraction, actionHomRight_comp] at he ⊢
  rw [← Category.assoc, ← actionHomRight_comp, ← Category.assoc (αₗ c _ N).hom,
    actionHomRight_comp, hl]
  simp only [Category.assoc]
  rw [he, Iso.hom_inv_id_assoc, ← comp_actionHomLeft, ← hb']
  simp only [comp_actionHomLeft]
  rw [← reassoc_of% hn, hr, LoopedAction.linkPair]
  simp only [whiskeredLoop, BraidedModuleCategory.loop_action, comp_actionHomLeft, Category.assoc]
  simp [whiskerLeft_actionHomLeft, -tensor_actionHomRight]
  have ha (p q r : A) : (αₗ (p ⊗ q) r N).hom ≫ (αₗ p q (r ⊙ₗ N)).hom =
      (α_ p q r).hom ⊵ₗ N ≫ (αₗ p (q ⊗ r) N).hom ≫ p ⊴ₗ (αₗ q r N).hom :=
    (associator_actionHom p q r N).symm
  have ha' (p q r : A) : (αₗ p q (r ⊙ₗ N)).inv ≫ (αₗ (p ⊗ q) r N).inv =
      p ⊴ₗ (αₗ q r N).inv ≫ (αₗ p (q ⊗ r) N).inv ≫ (α_ p q r).inv ⊵ₗ N := by
    rw [← cancel_epi ((αₗ p q (r ⊙ₗ N)).hom), Iso.hom_inv_id_assoc,
      ← cancel_epi (αₗ (p ⊗ q) r N).hom, Iso.hom_inv_id, reassoc_of% (ha p q r)]
    simp
  simp only [reassoc_of% (ha _ _ _), reassoc_of% (ha' _ _ _)]
  simp
  rw [← actionHomRight_comp_assoc _ ((β_ V c).inv ⊵ₗ N), inv_hom_actionHomLeft, actionHomRight_id,
    Category.id_comp, reassoc_of% (ha _ _ _)]

/-- A pair looping round `N` and contracted, with `B` standing to the left. -/
def pairLoop (B V : A) [HasRightDual V] (N : M) :
    (B ⊗ ((Vᘁ : A) ⊗ V)) ⊙ₗ N ⟶ B ⊙ₗ N :=
  (αₗ B ((Vᘁ : A) ⊗ V) N).hom ≫ B ⊴ₗ loopContraction N V

variable {E : Type uE} [Category.{vE} E] {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A}
  (adj : act.flip.obj O ⊣ G) (L : LoopedAction act) (c : CoendCowedge A)
  (μB : c.pt ⟶ G.obj O)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))

include hμ in
omit [BraidedModuleCategory A M] in
/-- The moment equation in `G O`: a pair multiplies from the right as from the left, once `G O` has
linked with it. -/
theorem moment_actOn (V : A) [HasRightDual V] :
    G.obj O ◁ (c.ι V ≫ μB) ≫ actOn adj O =
      LoopedAction.linkPair (G.obj O) V ≫ (c.ι V ≫ μB) ▷ G.obj O ≫ actOn adj O := by
  refine RightActionEnd.hom_ext adj ?_
  simp only [hμ, Functor.map_comp, NatTrans.comp_app, Category.assoc, actOn_ev]
  rw [← δ_naturalityᵣ_assoc, ← δ_naturalityₗ_assoc, ← Functor.map_comp_assoc, transpose_ev,
    ← NatTrans.naturality_assoc, transpose_ev, L.contraction_natural,
    reassoc_of% (L.contraction_act O (G.obj O) V)]

/-- A pair multiplied into the free module on `N` from the right. -/
def pairMul (V : A) [HasRightDual V] (N : M) :
    (G.obj O ⊗ ((Vᘁ : A) ⊗ V)) ⊙ₗ N ⟶ G.obj O ⊙ₗ N :=
  (G.obj O ◁ (c.ι V ≫ μB) ≫ actOn adj O) ⊵ₗ N

omit [BraidedModuleCategory A M] [BraidedCategory A] in
/-- Multiplying `G O` before a map to the free module of the form `pairMul`. -/
theorem pairMul_act (V : A) [HasRightDual V] (N : M) :
    G.obj O ⊴ₗ pairMul adj c μB V N ≫ endAct adj (pureModule adj M O N) =
      ((αₗ (G.obj O) (G.obj O ⊗ ((Vᘁ : A) ⊗ V)) N).inv ≫
        ((α_ _ _ _).inv ≫ actOn adj O ▷ ((Vᘁ : A) ⊗ V)) ⊵ₗ N) ≫ pairMul adj c μB V N := by
  rw [endAct_pureModule, pairMul, Category.assoc, ← comp_actionHomLeft, Category.assoc,
    ← whisker_exchange_assoc, actOn_assoc, ← associator_inv_naturality_right_assoc,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp [whiskerLeft_actionHomLeft, comp_actionHomLeft]
  repeat erw [Category.assoc]
  rfl

theorem pairLoop_act (V : A) [HasRightDual V] (N : M) :
    G.obj O ⊴ₗ pairLoop (G.obj O) V N ≫ endAct adj (pureModule adj M O N) =
      ((αₗ (G.obj O) (G.obj O ⊗ ((Vᘁ : A) ⊗ V)) N).inv ≫
        ((α_ _ _ _).inv ≫ actOn adj O ▷ ((Vᘁ : A) ⊗ V)) ⊵ₗ N) ≫ pairLoop (G.obj O) V N := by
  have ha : (α_ (G.obj O) (G.obj O) ((Vᘁ : A) ⊗ V)).inv ⊵ₗ N ≫
      (αₗ (G.obj O ⊗ G.obj O) ((Vᘁ : A) ⊗ V) N).hom =
      (αₗ (G.obj O) (G.obj O ⊗ ((Vᘁ : A) ⊗ V)) N).hom ≫
        G.obj O ⊴ₗ (αₗ (G.obj O) ((Vᘁ : A) ⊗ V) N).hom ≫
        (αₗ (G.obj O) (G.obj O) (((Vᘁ : A) ⊗ V) ⊙ₗ N)).inv := by
    rw [← cancel_epi ((α_ (G.obj O) (G.obj O) ((Vᘁ : A) ⊗ V)).hom ⊵ₗ N),
      hom_inv_actionHomLeft_assoc, associator_actionHom_assoc]
    simp
  simp only [endAct_pureModule, pairLoop, comp_actionHomLeft, whiskerRight_actionHomLeft,
    actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% ha, ← action_exchange]
  simp
  repeat erw [Category.assoc]
  rfl

variable (hA : RightDualFamily.{v} A) [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]

include hμ in
omit [BraidedModuleCategory A M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- The relations of the free module follow from those at its generators: multiplying. -/
theorem freeModule_pairsTop (N : M) (i : hA.J) :
    G.obj O ⊴ₗ ((LoopedAction.linkPair (G.obj O) (hA.obj i)) ⊵ₗ N ≫
        (αₗ (((hA.obj i)ᘁ : A) ⊗ hA.obj i) (G.obj O) N).hom) ≫
      G.obj O ⊴ₗ Sigma.ι (fun j ↦ ((hA.obj j)ᘁ ⊗ hA.obj j : A) ⊙ₗ (pureModule adj M O N).A) i ≫
        (pairsTop c μB hA.obj (pureModule adj M O N)).f =
      G.obj O ⊴ₗ pairMul adj c μB (hA.obj i) N ≫ endAct adj (pureModule adj M O N) := by
  simp only [pairsTop, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  let X := pureModule adj M O N
  let P := pairsAct hA.obj X
  change _ ≫ _ ≫ (G.obj O ⊴ₗ
    (Sigma.desc (fun j ↦ (c.ι (hA.obj j) ≫ μB) ⊵ₗ X.A ≫ endAct adj X) : P ⟶ X.A) ≫ endAct adj X) = _
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ endAct adj X)
    ((actionHomRight_comp _ _ _).symm.trans
      (congrArg (G.obj O ⊴ₗ ·)
        (Sigma.ι_desc (fun j ↦ (c.ι (hA.obj j) ≫ μB) ⊵ₗ X.A ≫ endAct adj X) i)))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ endAct adj X)
    ((actionHomRight_comp _ _ _).symm.trans (congrArg (G.obj O ⊴ₗ ·) ?_)))
  change _ ≫ (c.ι (hA.obj i) ≫ μB) ⊵ₗ (G.obj O ⊙ₗ N) ≫ endAct adj (pureModule adj M O N) = _
  rw [endAct_pureModule, pairMul, moment_actOn adj L c μB hμ]
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) (Category.assoc _ _ _)

omit [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- The relations of the free module follow from those at its generators: looping. -/
theorem freeModule_pairsBottom (N : M) (i : hA.J) :
    G.obj O ⊴ₗ ((LoopedAction.linkPair (G.obj O) (hA.obj i)) ⊵ₗ N ≫
        (αₗ (((hA.obj i)ᘁ : A) ⊗ hA.obj i) (G.obj O) N).hom) ≫
      G.obj O ⊴ₗ Sigma.ι (fun j ↦ ((hA.obj j)ᘁ ⊗ hA.obj j : A) ⊙ₗ (pureModule adj M O N).A) i ≫
        (pairsBottom (B := algebra adj) hA.obj (pureModule adj M O N)).f =
      G.obj O ⊴ₗ pairLoop (G.obj O) (hA.obj i) N ≫ endAct adj (pureModule adj M O N) := by
  simp only [pairsBottom, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  let X := pureModule adj M O N
  let P := pairsAct hA.obj X
  change _ ≫ _ ≫ (G.obj O ⊴ₗ
    (Sigma.desc (fun j ↦ loopContraction X.A (hA.obj j)) : P ⟶ X.A) ≫ endAct adj X) = _
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ endAct adj X)
    ((actionHomRight_comp _ _ _).symm.trans
      (congrArg (G.obj O ⊴ₗ ·)
        (Sigma.ι_desc (fun j ↦ loopContraction X.A (hA.obj j)) i)))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ endAct adj X)
    ((actionHomRight_comp _ _ _).symm.trans (congrArg (G.obj O ⊴ₗ ·) ?_)))
  exact (Category.assoc _ _ _).trans (loopContraction_act N (G.obj O) (hA.obj i))

end Canon

end
