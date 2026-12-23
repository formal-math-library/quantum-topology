import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.BlockLaws
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.JoinRound
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.MovedNatural
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneFuse
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Unit

/-!
# The comparison of the action from the right with the operations on discs

The values of discs on the surface of a gluing pattern, acted on from the right, are those with the
marked disc in front. This commutes with renumbering, splitting and forgetting whenever these are
the identifications of blocks at round discs in the half plane: both composites are natural, and at
round discs left of the interval both are appending.

## Main definitions

* `Canon.GluingPattern.joinComparisonIso`, `Canon.GluingPattern.joinValueAt`: the comparison.

## Main results

* `Canon.GluingPattern.joinValueAt_relabel`, `Canon.GluingPattern.joinValueAt_fuse`,
  `Canon.GluingPattern.joinValueAt_unit`: the three laws.
-/

open CategoryTheory MonoidalCategory Function

noncomputable section

namespace Canon

universe v u

namespace GluingPattern

open ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} (J : Fin n → (freeModule a ≅ freeModule a))
  (hJ : P.JumpsExchange J)

/-- An object acting on the values of families of discs as the values with the marked disc. -/
def joinComparisonIso (r : ℕ) :
    moduleRightAction a ⋙ Functor.whiskeringRight (Fin r → A) _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (P.patternDiscValue hJ r) ≅
      DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (FundamentalGroupoid.map (P.markedPush.join r) ⋙ P.patternDiscValue hJ (r + 1)) :=
  joinValueIso r J hJ

/-- An object acting on the value of a family of discs as the value with the marked disc. -/
abbrev joinValueAt (e : DiscEmbeddings P.orientation r) (c : A) (X : Fin r → A) :
    ((moduleRightAction a).obj c).obj ((P.patternDiscValue hJ).obj e X) ≅
      (P.patternDiscValue hJ).obj (P.markedPush.join r e) (Fin.cons c X) :=
  (((joinComparisonIso J hJ r).app c).app ⟨e⟩).app X

/-- It is natural in isotopies. -/
theorem isMovedNatural_joinValueAt (c : A) (X : Fin r → A) :
    DiscValue.IsMovedNatural (V := P.patternDiscValue hJ) ((moduleRightAction a).obj c)
      (ContinuousMap.id _) (P.markedPush.join r) fun e => joinValueAt J hJ e c X :=
  DiscValue.isMovedNatural_of_iso (W := (DiscTuple.prepend A r).obj c)
    ((joinComparisonIso J hJ r).app c) X

variable {J hJ}

/-- At round discs left of all places the marked disc is listed last. -/
theorem IsLeftRound.joinValueAt_hom {e : DiscEmbeddings P.orientation r} {b : Fin r → ℝ}
    (he : P.IsLeftRound e b) (c : A) (X : Fin r → A) :
    (joinValueAt J hJ e c X).hom =
      (appendObjIso a he.isLeftUpright.keyList_shadow_join c X).hom :=
  joinValueIso_app_of_isLeftUpright J hJ he.isLeftUpright c X

/-- Appending commutes with equal values of renumbered discs. -/
theorem IsLeftRound.joinValueAt_eqToHom {e : DiscEmbeddings P.orientation r} {b : Fin r → ℝ}
    (he : P.IsLeftRound e b) (τ : Equiv.Perm (Fin r)) (c : A) (X : Fin r → A)
    (h₁ : (P.patternDiscValue hJ).obj ((DiscConfiguration.relabel τ).precomp e) (X ∘ τ) =
      (P.patternDiscValue hJ).obj e X)
    (h₂ : (P.patternDiscValue hJ).obj (P.markedPush.join r
        ((DiscConfiguration.relabel τ).precomp e))
        (Fin.cons c (X ∘ τ)) =
      (P.patternDiscValue hJ).obj (P.markedPush.join r e) (Fin.cons c X)) :
    ((moduleRightAction a).obj c).map (eqToHom h₁) ≫ (joinValueAt J hJ e c X).hom =
      (joinValueAt J hJ ((DiscConfiguration.relabel τ).precomp e) c (X ∘ τ)).hom ≫ eqToHom h₂ :=
  (congrArg (_ ≫ ·) (he.joinValueAt_hom c X)).trans
    ((appendObjIso_relabel a (keyList_key_shadow_relabel τ e) _ _ h₁ h₂).trans
      (congrArg (· ≫ _) ((he.relabel τ).joinValueAt_hom c (X ∘ τ)).symm))

variable
  {R : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)),
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ P.patternDiscValue hJ r ⋙
      (Functor.whiskeringLeft _ _ (actionMonad a A).Algebra).obj (DiscTuple.relabel A τ) ≅
        P.patternDiscValue hJ r}
  (hR : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r) (X : Fin r → A),
    ∃ h, (DiscValue.relabelAt (R τ) e X).hom = eqToHom h)

include hR in
/-- The comparison commutes with renumbering. -/
theorem joinValueAt_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r) (c : A)
    (X : Fin r → A) :
    ((moduleRightAction a).obj c).mapIso (DiscValue.relabelAt (R τ) e X) ≪≫
        joinValueAt J hJ e c X =
      joinValueAt J hJ ((DiscConfiguration.relabel τ).precomp e) c (X ∘ τ) ≪≫
        (P.patternDiscValue hJ).cast (P.markedInterval.join_relabel τ e)
          (DiscTuple.cons_fixFirst A c τ X) ≪≫
        DiscValue.relabelAt (R (fixFirst τ)) (P.markedPush.join r e) (Fin.cons c X) := by
  have := pathConnectedSpace_discEmbeddings (Set.eq_univ_of_forall P.mem_manifoldInterior)
    P.orientation r
  obtain ⟨e₀, b, he⟩ := P.exists_isLeftRound r
  refine DiscValue.IsMovedNatural.eq_of_app
    (DiscValue.IsMovedNatural.mapIso_trans (DiscValue.isIsotopyNatural_relabelAt (R τ) X)
      (isMovedNatural_joinValueAt J hJ c X))
    (((isMovedNatural_joinValueAt J hJ c (X ∘ τ)).comp
      (DiscConfiguration.relabel τ).precomp).trans
        ((DiscValue.isIsotopyNatural_cast
          (f := (P.markedPush.join r).comp (DiscConfiguration.relabel τ).precomp)
          (g := (DiscConfiguration.relabel (fixFirst τ)).precomp.comp (P.markedPush.join r))
          (fun y => P.markedInterval.join_relabel τ y) (DiscTuple.cons_fixFirst A c τ X)).trans
        ((DiscValue.isIsotopyNatural_relabelAt (R (fixFirst τ)) (Fin.cons c X)).comp
          (P.markedPush.join r))))
    e₀ (Iso.ext ?_) e
  obtain ⟨h₁, e₁⟩ := hR τ e₀ X
  obtain ⟨h₂, e₂⟩ := hR (fixFirst τ) (P.markedPush.join r e₀) (Fin.cons c X)
  have key : ∀ {X₀ X₁ X₂ : (actionMonad a A).Algebra} {u : X₀ ⟶ X₁} {v : X₁ ⟶ X₂} {p : X₀ = X₁}
      {q : X₁ = X₂}, u = eqToHom p → v = eqToHom q → u ≫ v = eqToHom (p.trans q) := by
    rintro _ _ _ _ _ p q rfl rfl
    exact eqToHom_trans p q
  have hp : (P.patternDiscValue hJ).obj
        (P.markedPush.join r ((DiscConfiguration.relabel τ).precomp e₀)) (Fin.cons c (X ∘ τ)) =
      (P.patternDiscValue hJ).obj ((DiscConfiguration.relabel (fixFirst τ)).precomp
        (P.markedPush.join r e₀)) (Fin.cons c X ∘ fixFirst τ) :=
    congrArg₂ (fun y Y => (P.patternDiscValue hJ).obj y Y) (P.markedInterval.join_relabel τ e₀)
      (DiscTuple.cons_fixFirst A c τ X)
  exact (congrArg (fun t => ((moduleRightAction a).obj c).map t ≫ _) e₁).trans
    ((he.joinValueAt_eqToHom τ c X h₁ (hp.trans h₂)).trans (congrArg (_ ≫ ·)
      (key (p := hp) (q := h₂) rfl e₂).symm))

/-- Appending commutes with the identification of a split first disc. -/
theorem IsLeftRound.joinValueAt_merge {e : DiscEmbeddings P.orientation (r + 1)}
    {w : Fin (r + 1) → ℝ} (he : P.IsLeftRound e w) (c b d : A) (T : Fin r → A)
    (hs : (P.patternDiscValue hJ).obj
        (P.markedPush.join (r + 2) ((DiscConfiguration.pair r).precomp e))
        (Fin.cons c (Fin.cons b (Fin.cons d T))) =
      (P.patternDiscValue hJ).obj ((DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (P.markedPush.join (r + 1) e)))
        (Fin.cons b (Fin.cons d (Fin.cons c T))))
    (ht : (P.patternDiscValue hJ).obj
        ((DiscConfiguration.relabel (swapFirst r)).precomp (P.markedPush.join (r + 1) e))
        ((DiscTuple.merge A (r + 1)).obj (Fin.cons b (Fin.cons d (Fin.cons c T)))) =
      (P.patternDiscValue hJ).obj (P.markedPush.join (r + 1) e)
        (Fin.cons c ((DiscTuple.merge A r).obj (Fin.cons b (Fin.cons d T))))) :
    ((moduleRightAction a).obj c).map ((blockValueIso a (DiscTuple.mergeBlockIso A)
        (keyList_pair he.isHalfPlaneRound)).hom.app (Fin.cons b (Fin.cons d T))) ≫
        (joinValueAt J hJ e c ((DiscTuple.merge A r).obj (Fin.cons b (Fin.cons d T)))).hom =
      (joinValueAt J hJ ((DiscConfiguration.pair r).precomp e) c
          (Fin.cons b (Fin.cons d T))).hom ≫ eqToHom hs ≫
        (blockValueIso a (DiscTuple.mergeBlockIso A)
          (keyList_pair (he.join.relabel (swapFirst r)))).hom.app
            (Fin.cons b (Fin.cons d (Fin.cons c T))) ≫ eqToHom ht :=
  (congrArg (_ ≫ ·) (he.joinValueAt_hom c _)).trans
    ((appendObjIso_merge a (keyList_pair he.isHalfPlaneRound) he.isLeftUpright.keyList_shadow_join
      he.pair.isLeftUpright.keyList_shadow_join (keyList_shadow_swapFirst _)
      (keyList_pair (he.join.relabel (swapFirst r))) hs ht).trans
      (congrArg (· ≫ _) (he.pair.joinValueAt_hom c _).symm))

variable
  {S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙
      P.patternDiscValue hJ (r + 2) ≅ P.patternDiscValue hJ (r + 1) ⋙
        (Functor.whiskeringLeft _ _ (actionMonad a A).Algebra).obj (DiscTuple.merge A r)}
  (hS : ∀ {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)} {w : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e w) (X : Fin (r + 2) → A),
    (DiscValue.fuseAt S e X).hom =
      (blockValueIso a (DiscTuple.mergeBlockIso A) (keyList_pair h)).hom.app X)

include hR hS in
/-- The comparison commutes with splitting. -/
theorem joinValueAt_fuse (e : DiscEmbeddings P.orientation (r + 1)) (c b d : A) (T : Fin r → A) :
    ((moduleRightAction a).obj c).mapIso (DiscValue.fuseAt S e (Fin.cons b (Fin.cons d T))) ≪≫
        joinValueAt J hJ e c (Fin.cons (b ⊗ d) T) =
      joinValueAt J hJ ((DiscConfiguration.pair r).precomp e) c (Fin.cons b (Fin.cons d T)) ≪≫
        (P.patternDiscValue hJ).cast (P.markedInterval.join_pair e)
          (X' := Fin.cons b (Fin.cons d (Fin.cons c T)) ∘ rotateThree r)
          (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        DiscValue.relabelAt (R (rotateThree r)) _ _ ≪≫
        DiscValue.fuseAt S _ _ ≪≫
        (P.patternDiscValue hJ).cast rfl (X' := Fin.cons c (Fin.cons (b ⊗ d) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (R (swapFirst r)) (P.markedPush.join (r + 1) e)
          (Fin.cons c (Fin.cons (b ⊗ d) T)) := by
  have := pathConnectedSpace_discEmbeddings (Set.eq_univ_of_forall P.mem_manifoldInterior)
    P.orientation (r + 1)
  obtain ⟨e₀, w, he⟩ := P.exists_isLeftRound (r + 1)
  let φ := (DiscConfiguration.relabel (swapFirst r)).precomp.comp (P.markedPush.join (r + 1))
  refine DiscValue.IsMovedNatural.eq_of_app
    (DiscValue.IsMovedNatural.mapIso_trans
      (DiscValue.isIsotopyNatural_fuseAt S (Fin.cons b (Fin.cons d T)))
      (isMovedNatural_joinValueAt J hJ c (Fin.cons (b ⊗ d) T)))
    (((isMovedNatural_joinValueAt J hJ c (Fin.cons b (Fin.cons d T))).comp
      (DiscConfiguration.pair r).precomp).trans
        ((DiscValue.isIsotopyNatural_cast
          (f := (P.markedPush.join (r + 2)).comp (DiscConfiguration.pair r).precomp)
          (g := (DiscConfiguration.relabel (rotateThree r)).precomp.comp
            ((DiscConfiguration.pair (r + 1)).precomp.comp φ))
          (fun y => P.markedInterval.join_pair y) (DiscTuple.cons_rotateThree c b d T)).trans
        (((DiscValue.isIsotopyNatural_relabelAt (R (rotateThree r))
            (Fin.cons b (Fin.cons d (Fin.cons c T)))).comp
          ((DiscConfiguration.pair (r + 1)).precomp.comp φ)).trans
        (((DiscValue.isIsotopyNatural_fuseAt S _).comp φ).trans
        ((DiscValue.isIsotopyNatural_cast (f := φ) (g := φ) (fun _ => rfl)
          (DiscTuple.cons_swapFirst (b ⊗ d) c T)).trans
        ((DiscValue.isIsotopyNatural_relabelAt (R (swapFirst r))
            (Fin.cons c (Fin.cons (b ⊗ d) T))).comp (P.markedPush.join (r + 1))))))))
    e₀ (Iso.ext ?_) e
  obtain ⟨h₁, e₁⟩ := hR (rotateThree r)
    ((DiscConfiguration.pair (r + 1)).precomp (φ e₀)) (Fin.cons b (Fin.cons d (Fin.cons c T)))
  obtain ⟨h₂, e₂⟩ := hR (swapFirst r) (P.markedPush.join (r + 1) e₀)
    (Fin.cons c (Fin.cons (b ⊗ d) T))
  have key : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ : (actionMonad a A).Algebra} {u : X₀ ⟶ X₁} {u' : X₁ ⟶ X₂}
      {v m : X₂ ⟶ X₃} {v' : X₃ ⟶ X₄} {w : X₄ ⟶ X₅} {p : X₀ = X₁} {p' : X₁ = X₂} {q : X₃ = X₄}
      {q' : X₄ = X₅}, u = eqToHom p → u' = eqToHom p' → v = m → v' = eqToHom q → w = eqToHom q' →
      u ≫ u' ≫ v ≫ v' ≫ w = eqToHom (p.trans p') ≫ m ≫ eqToHom (q.trans q') := by
    rintro _ _ _ _ _ _ _ _ v _ _ _ p p' q q' rfl rfl rfl rfl rfl
    subst p p' q q'
    simp
  have hp : (P.patternDiscValue hJ).obj
        (P.markedPush.join (r + 2) ((DiscConfiguration.pair r).precomp e₀))
        (Fin.cons c (Fin.cons b (Fin.cons d T))) =
      (P.patternDiscValue hJ).obj ((DiscConfiguration.relabel (rotateThree r)).precomp
        ((DiscConfiguration.pair (r + 1)).precomp (φ e₀)))
        (Fin.cons b (Fin.cons d (Fin.cons c T)) ∘ rotateThree r) :=
    congrArg₂ (fun y Y => (P.patternDiscValue hJ).obj y Y) (P.markedInterval.join_pair e₀)
      (DiscTuple.cons_rotateThree c b d T)
  have hq : (P.patternDiscValue hJ).obj (φ e₀) (Fin.cons (b ⊗ d) (Fin.cons c T)) =
      (P.patternDiscValue hJ).obj (φ e₀) (Fin.cons c (Fin.cons (b ⊗ d) T) ∘ swapFirst r) :=
    congrArg ((P.patternDiscValue hJ).obj (φ e₀)) (DiscTuple.cons_swapFirst (b ⊗ d) c T)
  exact (congrArg (fun t => ((moduleRightAction a).obj c).map t ≫ _)
    (hS he.isHalfPlaneRound _)).trans ((he.joinValueAt_merge c b d T (hp.trans h₁)
      (hq.trans h₂)).trans (congrArg (_ ≫ ·) (key (p := hp) (p' := h₁) (q := hq) (q' := h₂) rfl e₁
        (hS (he.join.relabel (swapFirst r)) _) rfl e₂).symm))

/-- Appending commutes with the identification of a first disc left out. -/
theorem IsLeftRound.joinValueAt_addUnit {e : DiscEmbeddings P.orientation (r + 1)}
    {w : Fin (r + 1) → ℝ} (he : P.IsLeftRound e w) (c : A) (T : Fin r → A)
    (hd : keyList (P.key (P.shadow r ((DiscConfiguration.drop r).precomp e))) =
      (keyList (P.key (P.shadow (r + 1) e))).flatMap (DiscTuple.addUnitBlocks r))
    (hd' : keyList (P.key (P.shadow (r + 1) ((DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (P.markedPush.join (r + 1) e))))) =
      (keyList (P.key (P.shadow (r + 2) ((DiscConfiguration.relabel (swapFirst r)).precomp
        (P.markedPush.join (r + 1) e))))).flatMap (DiscTuple.addUnitBlocks (r + 1)))
    (hs : (P.patternDiscValue hJ).obj
        (P.markedPush.join r ((DiscConfiguration.drop r).precomp e)) (Fin.cons c T) =
      (P.patternDiscValue hJ).obj ((DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (P.markedPush.join (r + 1) e)))
        (Fin.cons c T))
    (ht : (P.patternDiscValue hJ).obj
        ((DiscConfiguration.relabel (swapFirst r)).precomp (P.markedPush.join (r + 1) e))
        ((DiscTuple.addUnit A (r + 1)).obj (Fin.cons c T)) =
      (P.patternDiscValue hJ).obj (P.markedPush.join (r + 1) e)
        (Fin.cons c ((DiscTuple.addUnit A r).obj T))) :
    ((moduleRightAction a).obj c).map
        ((blockValueIso a (DiscTuple.addUnitBlockIso A) hd).hom.app T) ≫
        (joinValueAt J hJ e c ((DiscTuple.addUnit A r).obj T)).hom =
      (joinValueAt J hJ ((DiscConfiguration.drop r).precomp e) c T).hom ≫ eqToHom hs ≫
        (blockValueIso a (DiscTuple.addUnitBlockIso A) hd').hom.app (Fin.cons c T) ≫ eqToHom ht :=
  (congrArg (_ ≫ ·) (he.joinValueAt_hom c _)).trans
    ((appendObjIso_addUnit a hd he.isLeftUpright.keyList_shadow_join
      he.drop.isLeftUpright.keyList_shadow_join (keyList_shadow_swapFirst _) hd' hs ht).trans
      (congrArg (· ≫ _) (he.drop.joinValueAt_hom c _).symm))

variable
  {U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ P.patternDiscValue hJ r ≅
      P.patternDiscValue hJ (r + 1) ⋙
        (Functor.whiskeringLeft _ _ (actionMonad a A).Algebra).obj (DiscTuple.addUnit A r)}
  (hU : ∀ {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)} {w : Fin (r + 1) → ℝ},
    P.IsHalfPlaneRound e w → ∀ X : Fin r → A,
    ∃ hd, (DiscValue.unitAt U e X).hom =
      (blockValueIso a (DiscTuple.addUnitBlockIso A)
        (L := keyList (P.key (P.shadow (r + 1) e))) hd).hom.app X)

include hR hU in
/-- The comparison commutes with forgetting. -/
theorem joinValueAt_unit (e : DiscEmbeddings P.orientation (r + 1)) (c : A) (T : Fin r → A) :
    ((moduleRightAction a).obj c).mapIso (DiscValue.unitAt U e T) ≪≫
        joinValueAt J hJ e c (Fin.cons (𝟙_ A) T) =
      joinValueAt J hJ ((DiscConfiguration.drop r).precomp e) c T ≪≫
        (P.patternDiscValue hJ).cast (P.markedInterval.join_drop e) rfl ≪≫
        DiscValue.unitAt U _ (Fin.cons c T) ≪≫
        (P.patternDiscValue hJ).cast rfl (X' := Fin.cons c (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (R (swapFirst r)) (P.markedPush.join (r + 1) e)
          (Fin.cons c (Fin.cons (𝟙_ A) T)) := by
  have := pathConnectedSpace_discEmbeddings (Set.eq_univ_of_forall P.mem_manifoldInterior)
    P.orientation (r + 1)
  obtain ⟨e₀, w, he⟩ := P.exists_isLeftRound (r + 1)
  let φ := (DiscConfiguration.relabel (swapFirst r)).precomp.comp (P.markedPush.join (r + 1))
  refine DiscValue.IsMovedNatural.eq_of_app
    (DiscValue.IsMovedNatural.mapIso_trans (DiscValue.isIsotopyNatural_unitAt U T)
      (isMovedNatural_joinValueAt J hJ c (Fin.cons (𝟙_ A) T)))
    (((isMovedNatural_joinValueAt J hJ c T).comp (DiscConfiguration.drop r).precomp).trans
        ((DiscValue.isIsotopyNatural_cast
          (f := (P.markedPush.join r).comp (DiscConfiguration.drop r).precomp)
          (g := (DiscConfiguration.drop (r + 1)).precomp.comp φ)
          (fun y => P.markedInterval.join_drop y) rfl).trans
        (((DiscValue.isIsotopyNatural_unitAt U (Fin.cons c T)).comp φ).trans
        ((DiscValue.isIsotopyNatural_cast (f := φ) (g := φ) (fun _ => rfl)
          (DiscTuple.cons_swapFirst (𝟙_ A) c T)).trans
        ((DiscValue.isIsotopyNatural_relabelAt (R (swapFirst r))
            (Fin.cons c (Fin.cons (𝟙_ A) T))).comp (P.markedPush.join (r + 1)))))))
    e₀ (Iso.ext ?_) e
  obtain ⟨h₂, e₂⟩ := hR (swapFirst r) (P.markedPush.join (r + 1) e₀)
    (Fin.cons c (Fin.cons (𝟙_ A) T))
  obtain ⟨hd, e₀'⟩ := hU he.isHalfPlaneRound T
  obtain ⟨hd', e₁'⟩ := hU (he.join.relabel (swapFirst r)) (Fin.cons c T)
  have key : ∀ {X₀ X₁ X₂ X₃ X₄ : (actionMonad a A).Algebra} {u : X₀ ⟶ X₁}
      {v m : X₁ ⟶ X₂} {v' : X₂ ⟶ X₃} {w : X₃ ⟶ X₄} {p : X₀ = X₁} {q : X₂ = X₃}
      {q' : X₃ = X₄}, u = eqToHom p → v = m → v' = eqToHom q → w = eqToHom q' →
      u ≫ v ≫ v' ≫ w = eqToHom p ≫ m ≫ eqToHom (q.trans q') := by
    rintro _ _ _ _ _ _ v _ _ _ p q q' rfl rfl rfl rfl
    subst p q q'
    simp
  have hp : (P.patternDiscValue hJ).obj
        (P.markedPush.join r ((DiscConfiguration.drop r).precomp e₀)) (Fin.cons c T) =
      (P.patternDiscValue hJ).obj ((DiscConfiguration.drop (r + 1)).precomp (φ e₀))
        (Fin.cons c T) :=
    congrArg (fun y => (P.patternDiscValue hJ).obj y (Fin.cons c T))
      (P.markedInterval.join_drop e₀)
  have hq : (P.patternDiscValue hJ).obj (φ e₀) (Fin.cons (𝟙_ A) (Fin.cons c T)) =
      (P.patternDiscValue hJ).obj (φ e₀) (Fin.cons c (Fin.cons (𝟙_ A) T) ∘ swapFirst r) :=
    congrArg ((P.patternDiscValue hJ).obj (φ e₀)) (DiscTuple.cons_swapFirst (𝟙_ A) c T)
  exact (congrArg (fun t => ((moduleRightAction a).obj c).map t ≫ _) e₀').trans
    ((he.joinValueAt_addUnit c T hd hd' hp (hq.trans h₂)).trans
      (congrArg (_ ≫ ·) (key (p := hp) (q := hq) (q' := h₂) rfl e₁' rfl e₂).symm))

end GluingPattern

end Canon

end
