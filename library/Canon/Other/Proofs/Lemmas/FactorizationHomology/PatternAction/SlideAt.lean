import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.Comparison
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.SlideAlgebra
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.SlideValue

/-!
# The slide beside round discs left of the interval

At round discs left of all places two objects acting one after the other, compared with the two
marked discs, slid and fused, are their product acting: the motion does nothing to the value, so
only appending and merging are left.

## Main results

* `Canon.GluingPattern.exists_map_joinShadowIso_inv_motion`: the motion does nothing to values.
* `Canon.GluingPattern.IsLeftRound.joinValueAt_slide`: the slide.
* `Canon.GluingPattern.IsLeftRound.joinValueAt_assoc`: the associativity.
-/

open CategoryTheory MonoidalCategory Function Topology

noncomputable section

namespace Canon

universe v u

/-- Transport of values along a map is the value of the image of the path. -/
theorem DiscValue.transport_hom_heq {A : Type u} [Category.{v} A] {M : Type*}
    [TopologicalSpace M] {o : SurfaceOrientation M} {E : Type*} [Category E] {Y : Type*}
    {_ : TopologicalSpace Y} (V : DiscValue A E o) {r : ℕ} (f : C(DiscEmbeddings o r, Y))
    (W : FundamentalGroupoid Y ⥤ (Fin r → A) ⥤ E) (h : V r = FundamentalGroupoid.map f ⋙ W)
    {e e' : DiscEmbeddings o r} (p : Path e e') (X : Fin r → A) :
    HEq (V.transport p X).hom
      ((W.map (GluingPattern.pathHom (p.map f.continuous))).app X) := by
  rw [DiscValue.transport_hom]
  unfold DiscValue.obj
  generalize V r = F at h ⊢
  subst h
  rfl

/-- A recasting is an identification of equal objects. -/
theorem DiscValue.cast_hom {A : Type u} [Category.{v} A] {M : Type*}
    [TopologicalSpace M] {o : SurfaceOrientation M} {E : Type*} [Category E]
    (V : DiscValue A E o) {r : ℕ} {e e' : DiscEmbeddings o r} {X X' : Fin r → A} (he : e = e')
    (hX : X = X') : (V.cast he hX).hom = eqToHom (congrArg₂ (fun y Y => V.obj y Y) he hX) :=
  rfl

/-- Values along an image path agree with those along the path under an isomorphism of equal
objects. -/
theorem GluingPattern.map_app_eq_of_iso {X Y : Type*} {_ : TopologicalSpace X}
    {_ : TopologicalSpace Y} {B : Type*} [Category B] {E : Type*} [Category E] {g : C(X, Y)}
    {F : FundamentalGroupoid Y ⥤ B ⥤ E} {T : B ⥤ B} {G : FundamentalGroupoid X ⥤ B ⥤ E}
    (α : FundamentalGroupoid.map g ⋙ F ⋙ (Functor.whiskeringLeft _ _ E).obj T ≅ G) {x y : X}
    (p : Path x y) (b : B) (h : ∃ q, (α.hom.app ⟨x⟩).app b = eqToHom q)
    (h' : ∃ q, (α.hom.app ⟨y⟩).app b = eqToHom q) :
    ∃ q q', (F.map (GluingPattern.pathHom (p.map g.continuous))).app (T.obj b) =
      eqToHom q ≫ (G.map (GluingPattern.pathHom p)).app b ≫ eqToHom q' := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  have hn : (F.map (GluingPattern.pathHom (p.map g.continuous))).app (T.obj b) ≫
        (α.hom.app ⟨y⟩).app b =
      (α.hom.app ⟨x⟩).app b ≫ (G.map (GluingPattern.pathHom p)).app b :=
    congrArg (fun t => t.app b) (α.hom.naturality (GluingPattern.pathHom p))
  rw [hq, hq'] at hn
  exact ⟨q, q'.symm, ((comp_eqToHom_iff q' _ _).1 hn).trans (Category.assoc _ _ _)⟩

namespace GluingPattern

open ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  {hJ : P.JumpsExchange J}

/-- Transport of values is the value of the shadow of the path. -/
theorem patternDiscValue_transport_hom {e e' : DiscEmbeddings P.orientation r} (p : Path e e')
    (X : Fin r → A) :
    ((P.patternDiscValue hJ).transport p X).hom =
      ((patternValue J hJ r).map (pathHom (p.map (P.shadow r).continuous))).app X :=
  eq_of_heq (DiscValue.transport_hom_heq (P.patternDiscValue hJ) (P.shadow r) (patternValue J hJ r)
    rfl p X)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] in
/-- An identification which, followed by a renumbered path whose composite with it does nothing to
the value, is undone by the value of that path. -/
theorem exists_inv_eq_of_map_trans {E : Type*} [Category E]
    {F : FundamentalGroupoid (P.PointFamily r) ⥤ (Fin r → A) ⥤ E} {τ : Equiv.Perm (Fin r)}
    (α : FundamentalGroupoid.map (P.subfamily τ τ.injective) ⋙ F ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ F) (Z : Fin r → A)
    (hα : ∀ d, ∃ q, (α.hom.app d).app Z = eqToHom q) {x y c c' : P.PointFamily r}
    {p : Path x y} {h : P.subfamily τ τ.injective c = y} {j : Path c c'}
    {h₀ : F.obj ⟨x⟩ = F.obj ⟨P.subfamily τ τ.injective c'⟩}
    (hpq : F.map (pathHom ((p.cast rfl h).trans (j.map (P.subfamily τ τ.injective).continuous))) =
      eqToHom h₀) {W : Fin r → A} (hW : W = Z ∘ τ)
    (t : (F.obj ⟨x⟩).obj W ≅ (F.obj ⟨y⟩).obj W) (ht : t.hom = (F.map (pathHom p)).app W) :
    ∃ a b, t.inv = eqToHom a ≫ (F.map (pathHom j)).app Z ≫ eqToHom b := by
  subst hW h
  have hg : ∃ a b, (F.map (pathHom (j.map (P.subfamily τ τ.injective).continuous))).app (Z ∘ τ) =
      eqToHom a ≫ (F.map (pathHom j)).app Z ≫ eqToHom b :=
    map_app_eq_of_iso α j Z (hα _) (hα _)
  obtain ⟨a, b, hg⟩ := hg
  have h₁ := congrArg (fun f => NatTrans.app f (Z ∘ τ)) hpq
  simp only [pathHom_trans, Functor.map_comp, NatTrans.comp_app, eqToHom_app, Path.cast_rfl_rfl,
    hg, ← ht] at h₁
  refine ⟨a, b.trans (congrArg (fun G => G.obj (Z ∘ τ)) h₀).symm, ?_⟩
  have h₂ := congrArg (fun f => t.inv ≫ f ≫ eqToHom (congrArg (fun G => G.obj (Z ∘ τ)) h₀).symm) h₁
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id] at h₂
  exact h₂.symm

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] in
/-- The deformation backwards followed by the motion backwards does nothing to values, once the
motion followed by the renumbered deformation does nothing. The values are variable here, as the
composites are compared only up to the definitions of their ends. -/
theorem exists_map_joinShadowIso_inv_motion {E : Type*} [Category E]
    (V : ∀ m, FundamentalGroupoid (P.PointFamily m) ⥤ (Fin m → A) ⥤ E)
    (α : FundamentalGroupoid.map (P.subfamily (swapFirst r) (swapFirst r).injective) ⋙ V (r + 2) ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A (swapFirst r)) ≅ V (r + 2))
    (Z : Fin (r + 1 + 1) → A) (hα : ∀ d, ∃ q, (α.hom.app d).app Z = eqToHom q)
    {e : DiscEmbeddings P.orientation r}
    (he : ∃ h, (V (r + 2)).map (pathHom
      ((((P.markedInterval.motionAt e).map (P.shadow (r + 2)).continuous).cast rfl
        (P.shadow_relabel_precomp _ _).symm).trans
      (((P.joinShadow (r + 1)).evalAt (P.markedPush.join r e)).map
        (P.subfamily (swapFirst r) (swapFirst r).injective).continuous))) = eqToHom h)
    {W : Fin (r + 2) → A} (hW : W = Z ∘ swapFirst r) {S S' : E} (t : S ≅ S')
    (hS : S = ((V (r + 2)).obj _).obj W) (hS' : S' = ((V (r + 2)).obj _).obj W)
    (ht : t.hom = eqToHom hS ≫
      ((V (r + 2)).map (pathHom ((P.markedInterval.motionAt e).map
        (P.shadow (r + 2)).continuous))).app W ≫ eqToHom hS'.symm) :
    ∃ a b, ((V (r + 1 + 1)).map
        ((P.joinShadowIso (r + 1)).inv.app ⟨P.markedPush.join r e⟩)).app Z ≫ eqToHom a ≫ t.inv =
      eqToHom b := by
  subst hS hS'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht
  obtain ⟨h₀, hpq⟩ := he
  obtain ⟨a, b, h₁⟩ := exists_inv_eq_of_map_trans α Z hα hpq hW t ht
  have hk : ((V (r + 2)).map ((P.joinShadowIso (r + 1)).inv.app ⟨P.markedPush.join r e⟩)).app Z ≫
      ((V (r + 2)).map (pathHom ((P.joinShadow (r + 1)).evalAt (P.markedPush.join r e)))).app Z =
        𝟙 _ :=
    (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun t => NatTrans.app t Z)
      (((V (r + 2)).map_comp _ _).symm.trans ((congrArg (V (r + 2)).map
        ((congrArg (_ ≫ ·) (P.joinShadowIso_app (r + 1) (P.markedPush.join r e)).symm).trans
          (Iso.inv_hom_id_app _ _))).trans ((V (r + 2)).map_id _))))
  have key : ∀ {X₀ X₁ X₂ X₃ : E} {i : X₀ ⟶ X₁} {g : X₁ ⟶ X₀} {u : X₂ ⟶ X₃} (a : X₂ = X₁)
      (b : X₀ = X₃), u = eqToHom a ≫ g ≫ eqToHom b → i ≫ g = 𝟙 X₀ →
      i ≫ eqToHom a.symm ≫ u = eqToHom b := by
    rintro _ _ _ _ i g _ rfl rfl rfl h
    simpa using h
  exact ⟨a.symm, b, key a b h₁ hk⟩

/-- The comparison is appending, then the deformation of the shadow. -/
theorem joinValueAt_app (e : DiscEmbeddings P.orientation r) (c : A) (X : Fin r → A) :
    (joinValueAt J hJ e c X).hom =
      (appendObjIso a (P.keyList_key_appendLast (P.shadow r e)) c X).hom ≫
        ((patternValue J hJ (r + 1)).map ((P.joinShadowIso r).inv.app ⟨e⟩)).app (Fin.cons c X) :=
  joinValueIso_app r J hJ e c X

variable
  {R : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)),
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ P.patternDiscValue hJ r ⋙
      (Functor.whiskeringLeft _ _ (actionMonad a A).Algebra).obj (DiscTuple.relabel A τ) ≅
        P.patternDiscValue hJ r}
  (hR : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r) (X : Fin r → A),
    ∃ h, (DiscValue.relabelAt (R τ) e X).hom = eqToHom h)
  {S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙
      P.patternDiscValue hJ (r + 2) ≅ P.patternDiscValue hJ (r + 1) ⋙
        (Functor.whiskeringLeft _ _ (actionMonad a A).Algebra).obj (DiscTuple.merge A r)}
  (hS : ∀ {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)} {w : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e w) (X : Fin (r + 2) → A),
    (DiscValue.fuseAt S e X).hom =
      (blockValueIso a (DiscTuple.mergeBlockIso A) (keyList_pair h)).hom.app X)
  {e : DiscEmbeddings P.orientation r} {w : Fin r → ℝ}

include hR in
/-- After the comparison with the second marked disc, renumbering and the motion backwards are the
identity of values. -/
theorem IsLeftRound.joinValueAt_motion (he : P.IsLeftRound e w) (c d : A) (X : Fin r → A) :
    ∃ h, (joinValueAt J hJ (P.markedPush.join r e) d (Fin.cons c X)).hom ≫
        (DiscValue.relabelAt (R (swapFirst r))
          (P.markedPush.join (r + 1) (P.markedPush.join r e))
            (Fin.cons d (Fin.cons c X))).inv ≫
        ((P.patternDiscValue hJ).cast rfl (DiscTuple.cons_swapFirst c d X).symm).hom ≫
        ((P.patternDiscValue hJ).transport (P.markedInterval.motionAt e)
          (Fin.cons c (Fin.cons d X))).inv =
      (appendObjIso a (P.keyList_key_appendLast (P.shadow (r + 1) (P.markedPush.join r e))) d
        (Fin.cons c X)).hom ≫ eqToHom h := by
  obtain ⟨q₀, e₀⟩ := he.isLeftUpright.exists_patternValue_map_motion hJ
  obtain ⟨q₁, e₂⟩ := hR (swapFirst r) (P.markedPush.join (r + 1) (P.markedPush.join r e))
    (Fin.cons d (Fin.cons c X) : Fin (r + 2) → A)
  have hjoin := joinValueAt_app (J := J) (hJ := hJ) (P.markedPush.join r e) d (Fin.cons c X)
  obtain ⟨q₅, q₆, e₅⟩ := exists_map_joinShadowIso_inv_motion (patternValue J hJ)
    (pointRelabelIso hJ (swapFirst r)) (Fin.cons d (Fin.cons c X))
    (fun f => pointRelabelIso_app hJ _ f _) ⟨q₀, e₀⟩ (DiscTuple.cons_swapFirst c d X)
    ((P.patternDiscValue hJ).transport (P.markedInterval.motionAt e)
      (Fin.cons c (Fin.cons d X))) rfl rfl
    ((patternDiscValue_transport_hom _ _).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  have finish : ∀ {S₀ S₁ S₂ S₃ S₄ W₀ : (actionMonad a A).Algebra} {p : S₀ ⟶ S₁}
      {i : S₁ ⟶ W₀} {rl : S₂ ≅ W₀} {cs : S₂ ⟶ S₃} {tr : S₃ ⟶ S₄} (b₁ : S₂ = W₀)
      (b₂ : S₂ = S₃) (b₅ : W₀ = S₃) (b₆ : S₁ = S₄),
      rl.hom = eqToHom b₁ → cs = eqToHom b₂ → i ≫ eqToHom b₅ ≫ tr = eqToHom b₆ →
      (p ≫ i) ≫ rl.inv ≫ cs ≫ tr = p ≫ eqToHom b₆ := by
    rintro _ _ _ _ _ _ p i rl _ tr rfl rfl _ rfl hr rfl h
    have : rl.inv = 𝟙 _ := by
      rw [← cancel_epi rl.hom, Iso.hom_inv_id, hr]
      exact (Category.comp_id _).symm
    simp only [this, eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    rw [Category.assoc, h, Category.comp_id]
  exact ⟨_, (congrArg (· ≫ _) hjoin).trans (finish q₁ _ q₅ q₆ e₂
    ((P.patternDiscValue hJ).cast_hom rfl _) e₅)⟩

include hR hS in
/-- Two objects acting one after the other, slid and fused, are their product acting. -/
theorem IsLeftRound.joinValueAt_slide (he : P.IsLeftRound e w) (c d : A) (X : Fin r → A) :
    ((moduleRightAction a).obj d).map (joinValueAt J hJ e c X).hom ≫
        (joinValueAt J hJ (P.markedPush.join r e) d (Fin.cons c X)).hom ≫
        (DiscValue.relabelAt (R (swapFirst r))
          (P.markedPush.join (r + 1) (P.markedPush.join r e))
            (Fin.cons d (Fin.cons c X))).inv ≫
        ((P.patternDiscValue hJ).cast rfl (DiscTuple.cons_swapFirst c d X).symm).hom ≫
        ((P.patternDiscValue hJ).transport (P.markedInterval.motionAt e)
          (Fin.cons c (Fin.cons d X))).inv ≫
        (DiscValue.fuseAt S (P.markedPush.join r e) (Fin.cons c (Fin.cons d X))).hom =
      (moduleRightActionTensorIso a c d).hom.app ((P.patternDiscValue hJ).obj e X) ≫
        (joinValueAt J hJ e (c ⊗ d) X).hom := by
  obtain ⟨h, hh⟩ := he.joinValueAt_motion (hJ := hJ) hR c d X
  have hW : (Fin.cons c (Fin.cons d X) : Fin (r + 2) → A) =
      (Fin.cons d (Fin.cons c X) : Fin (r + 2) → A) ∘ swapFirst r :=
    DiscTuple.cons_swapFirst c d X
  have hL := he.isLeftUpright.keyList_shadow_join
  have hr : keyList (P.key (P.appendLast (r + 1) (P.shadow (r + 1) (P.markedPush.join r e)))) =
      ((keyList (P.key (P.shadow (r + 1) (P.markedPush.join r e)))).flatMap
        (DiscTuple.mergeBlocks r)).flatMap (DiscTuple.relabelBlocks (swapFirst r)) := by
    rw [P.keyList_key_appendLast, hL]
    exact appendZero_appendZero_eq _
  have hs := appendObjIso_slide a hL (P.keyList_key_appendLast _) hr c d X
  have hblk : ∀ {L : List (Fin (r + 1))} {L' : List (Fin (r + 2))}
      (hl : L' = L.flatMap (DiscTuple.mergeBlocks r)) {Y Y' : Fin (r + 2) → A} (hY : Y = Y'),
      (blockValueIso a (DiscTuple.mergeBlockIso A) hl).hom.app Y =
        eqToHom (by rw [hY, hl]) ≫ (blockValueIso a (DiscTuple.mergeBlockIso A)
          (rfl : L.flatMap _ = _)).hom.app Y' ≫ eqToHom (by rw [hY]) := by
    rintro L _ rfl Y _ rfl
    simp
  have assoc₄ : ∀ {T₀ T₁ T₂ T₃ T₄ T₅ : (actionMonad a A).Algebra} {x : T₀ ⟶ T₁} {y : T₁ ⟶ T₂}
      {z : T₂ ⟶ T₃} {t : T₃ ⟶ T₄} {f : T₄ ⟶ T₅} {p : T₀ ⟶ T₄}, x ≫ y ≫ z ≫ t = p →
      x ≫ y ≫ z ≫ t ≫ f = p ≫ f := by
    rintro _ _ _ _ _ _ x y z t f p rfl
    simp only [Category.assoc]
  refine ((congrArg (_ ≫ ·) (assoc₄ hh)).trans ?_).trans
    (congrArg (_ ≫ ·) (he.joinValueAt_hom (c ⊗ d) X).symm)
  have hrb : ∃ q, (blockValueIso a (DiscTuple.relabelBlockIso A (swapFirst r)) hr).hom.app
      (Fin.cons d (Fin.cons c X)) = eqToHom q := by
    refine ⟨congrArg (freeModule a).obj ((congrArg (tensorList _) hr).trans
      (DiscTuple.relabelListIso_obj (swapFirst r) _ _)), ?_⟩
    rw [blockValueIso_app, show (DiscTuple.blocksListIso (DiscTuple.relabelBlockIso A (swapFirst r))
      _).hom.app _ = _ from DiscTuple.relabelListIso_app (swapFirst r) _ _]
    exact (congrArg (freeModule a).map (eqToHom_trans _ _)).trans (eqToHom_map _ _)
  obtain ⟨q, hq⟩ := hrb
  have key : ∀ {T₀ T₁ T₂ T₂' T₃ T₄ T₄' : (actionMonad a A).Algebra} {x : T₀ ⟶ T₁} {p : T₁ ⟶ T₂}
      {f : T₃ ⟶ T₄} {b : T₂ ⟶ T₂'} {m : T₂' ⟶ T₄'} (h : T₂ = T₃) (q : T₂ = T₂') (h₂ : T₃ = T₂')
      (h₃ : T₄' = T₄), b = eqToHom q → f = eqToHom h₂ ≫ m ≫ eqToHom h₃ →
      x ≫ (p ≫ eqToHom h) ≫ f = (x ≫ p ≫ b ≫ m) ≫ eqToHom h₃ := by
    rintro _ _ _ _ _ _ _ x p _ _ m rfl q h₂ rfl rfl rfl
    simp
  refine ((congrArg (fun t => ((moduleRightAction a).obj d).map t ≫ _)
    (he.joinValueAt_hom c X)).trans (key h q _ rfl hq
      ((hS he.join _).trans (hblk (keyList_pair he.join) hW)))).trans ?_
  exact (Category.comp_id _).trans hs

include hR hS in
/-- At round discs left of the interval the associativity is that of the action from the right. -/
theorem IsLeftRound.joinValueAt_assoc (he : P.IsLeftRound e w) (c d : A) (X : Fin r → A) :
    (moduleRightActionTensorIso a c d).hom.app ((P.patternDiscValue hJ).obj e X) =
      (((moduleRightAction a).obj d).mapIso (joinValueAt J hJ e c X) ≪≫
        joinValueAt J hJ (P.markedPush.join r e) d (Fin.cons c X) ≪≫
        (DiscValue.relabelAt (R (swapFirst r))
          (P.markedPush.join (r + 1) (P.markedPush.join r e))
            (Fin.cons d (Fin.cons c X))).symm ≪≫
        (P.patternDiscValue hJ).cast rfl (DiscTuple.cons_swapFirst c d X).symm ≪≫
        ((P.patternDiscValue hJ).transport (P.markedInterval.motionAt e)
          (Fin.cons c (Fin.cons d X))).symm ≪≫
        DiscValue.fuseAt S (P.markedPush.join r e) (Fin.cons c (Fin.cons d X)) ≪≫
        (joinValueAt J hJ e (c ⊗ d) X).symm).hom := by
  have key : ∀ {T₀ T₁ T₂ T₃ T₄ T₅ T₆ T₇ : (actionMonad a A).Algebra} {x : T₀ ⟶ T₁} {y : T₁ ⟶ T₂}
      {z : T₂ ⟶ T₃} {t : T₃ ⟶ T₄} {u : T₄ ⟶ T₅} {f : T₅ ⟶ T₆} {g : T₇ ≅ T₆} {m : T₀ ⟶ T₇},
      x ≫ y ≫ z ≫ t ≫ u ≫ f = m ≫ g.hom → m = x ≫ y ≫ z ≫ t ≫ u ≫ f ≫ g.inv := by
    intro _ _ _ _ _ _ _ _ x y z t u f g m h
    rw [← cancel_mono g.hom, ← h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact key (he.joinValueAt_slide hR hS c d X)

end GluingPattern

end Canon

end
