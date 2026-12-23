import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.FuseLaws
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Relabel

/-!
# Forgetting the first disc in the values of a gluing pattern

When the unit does not jump, the value of a family without its first point is the value of the
family with the unit at the first point, naturally in paths. Along the shadow this forgets the
first of embedded discs. It commutes with renumbering the others, and the order in which two
discs are forgotten does not matter.

## Main definitions

* `Canon.DiscValue.forgetAlong`: forgetting carried from points to discs.
* `Canon.GluingPattern.pointUnitIso`, `Canon.GluingPattern.patternUnit`: forgetting.

## Main results

* `Canon.GluingPattern.isShortDiscMap_patternRelabel`,
  `Canon.GluingPattern.isShortDiscMap_patternUnit`: renumbering and forgetting are maps of short
  blocks at all families.
* `Canon.GluingPattern.patternUnit_relabel`, `Canon.GluingPattern.patternUnit_unit`
-/

open CategoryTheory MonoidalCategory Function Set Topology

noncomputable section

namespace Canon

namespace DiscValue

universe v u v₂ u₂ v₃ u₃ uM

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {r : ℕ} {M : Type uM}
  [TopologicalSpace M] {o : SurfaceOrientation M} {E' : Type u₃} [Category.{v₃} E']
  {D : ℕ → Type u₂} [∀ r, Category.{v₂} (D r)]
  (S : ∀ r, FundamentalGroupoid (DiscEmbeddings o r) ⥤ D r)
  (W : ∀ r, D r ⥤ (Fin r → A) ⥤ E') {T : D (r + 1) ⥤ D r}

/-- Forgetting the first point gives forgetting the first disc along maps which commute with it. -/
def forgetAlong
    (h : FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ S r = S (r + 1) ⋙ T)
    (α : T ⋙ W r ≅ W (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r)) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙
      (fun r => S r ⋙ W r : DiscValue A E' o) r ≅
      (fun r => S r ⋙ W r : DiscValue A E' o) (r + 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r) :=
  NatIso.ofComponents
    (fun d => eqToIso (congrArg (fun F : FundamentalGroupoid (DiscEmbeddings o (r + 1)) ⥤ D r =>
      (W r).obj (F.obj d)) h) ≪≫ α.app ((S (r + 1)).obj d))
    fun {d d'} f => by
      have h₁ := Functor.congr_hom h f
      have h₂ := α.hom.naturality ((S (r + 1)).map f)
      simp only [Functor.comp_map] at h₁ h₂
      simp only [Functor.comp_map, Iso.trans_hom, eqToIso.hom, Iso.app_hom, Category.assoc, h₁,
        Functor.map_comp, eqToHom_map]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, h₂]

/-- The component of forgetting along maps. -/
theorem unitAt_forgetAlong {T' : ∀ r, D (r + 1) ⥤ D r}
    (h : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ S r =
      S (r + 1) ⋙ T' r)
    (α : ∀ r, T' r ⋙ W r ≅ W (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r))
    (e : DiscEmbeddings o (r + 1)) (X : Fin r → A) :
    ∃ q, (unitAt (V := fun r => S r ⋙ W r) (fun r => forgetAlong S W (h r) (α r)) e X).hom =
      eqToHom q ≫ ((α r).hom.app ((S (r + 1)).obj ⟨e⟩)).app X := by
  refine ⟨congrArg (fun F : FundamentalGroupoid (DiscEmbeddings o (r + 1)) ⥤ D r =>
    ((W r).obj (F.obj ⟨e⟩)).obj X) (h r), ?_⟩
  simp [unitAt, forgetAlong, eqToHom_app]
  rfl

end DiscValue

namespace GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J) (hone : ∀ p, (J p).hom.app (𝟙_ A) = 𝟙 _)

omit [BraidedCategory A] [BalancedBraided A] [MonoidalCategory A] in
/-- The points other than the first list the points of the family without the first. -/
theorem keyList_key_drop (c : P.PointFamily (r + 1)) :
    keyList (P.key (P.subfamily Fin.succ (Fin.succ_injective r) c)) =
      (keyList (P.key c)).flatMap (DiscTuple.addUnitBlocks r) := by
  rw [P.key_subfamily]
  exact keyList_comp_succ (P.injective_key c)

include hone in
/-- Forgetting the first point. -/
def pointUnitIso (r : ℕ) :
    FundamentalGroupoid.map (P.subfamily Fin.succ (Fin.succ_injective r)) ⋙ patternValue J hJ r ≅
      patternValue J hJ (r + 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r) :=
  natIsoOfShortPaths
    (fun c => interior (P.moveNhd c) ∩ P.subfamily Fin.succ (Fin.succ_injective r) ⁻¹'
      interior (P.moveNhd (P.subfamily Fin.succ (Fin.succ_injective r) c)))
    (P.subfamily_moveNhd_mem_nhds (Fin.succ_injective r))
    (fun c => blockValueIso a (DiscTuple.addUnitBlockIso A) (keyList_key_drop c))
    fun c y p hp => by
      have hy := hp ⟨1, p.target⟩
      have e := congrArg Iso.hom (moveValue_subfamily hJ (selectsBlocks_addUnit J (ℝ ×ₗ ℝ) hone)
        rfl rfl (interior_subset hy.1) (interior_subset hy.2) (keyList_key_drop c)
        (keyList_key_drop y))
      simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom] at e
      show (patternValue J hJ r).map (X := ⟨_⟩) (Y := ⟨_⟩)
          (Path.Homotopic.Quotient.mk
            (p.map (P.subfamily Fin.succ (Fin.succ_injective r)).continuous)) ≫
          (blockValueIso a (DiscTuple.addUnitBlockIso A) (keyList_key_drop y)).hom =
        (blockValueIso a (DiscTuple.addUnitBlockIso A) (keyList_key_drop c)).hom ≫
          Functor.whiskerLeft _ ((patternValue J hJ (r + 1)).map (X := ⟨_⟩) (Y := ⟨_⟩)
            (Path.Homotopic.Quotient.mk p))
      rw [patternValue_map_short J hJ p fun x hx => (hp hx).1, patternValue_map_short J hJ _ (by
        rintro _ ⟨t, rfl⟩
        exact (hp ⟨t, rfl⟩).2)]
      exact e

/-- The discs without the first have the shadow without the first. -/
theorem map_drop_comp_shadow (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙
        FundamentalGroupoid.map (P.shadow r) =
      FundamentalGroupoid.map (P.shadow (r + 1)) ⋙
        FundamentalGroupoid.map (P.subfamily Fin.succ (Fin.succ_injective r)) := by
  rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
  exact congrArg _ (ContinuousMap.ext P.shadow_drop_precomp)

variable (P) in
include hone in
/-- Forgetting the first disc. -/
def patternUnit (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ P.patternDiscValue hJ r ≅
      P.patternDiscValue hJ (r + 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r) :=
  DiscValue.forgetAlong (fun r => FundamentalGroupoid.map (P.shadow r))
    (fun r => patternValue J hJ r) (map_drop_comp_shadow r) (pointUnitIso hJ hone r)

/-- The discs without the first list the others. -/
theorem keyList_key_shadow_drop (e : DiscEmbeddings P.orientation (r + 1)) :
    keyList (P.key (P.shadow r ((DiscConfiguration.drop r).precomp e))) =
      (keyList (P.key (P.shadow (r + 1) e))).flatMap (DiscTuple.addUnitBlocks r) := by
  rw [P.shadow_drop_precomp e]
  exact keyList_key_drop _

omit [BraidedCategory A] [BalancedBraided A] in
/-- After equal values the value at a list of blocks is the value at an equal list of blocks. -/
theorem eqToHom_blockValueIso {L : List (Fin (r + 1))} {L₁ L₂ : List (Fin r)} (eL : L₁ = L₂)
    (h₁ : L₁ = L.flatMap (DiscTuple.addUnitBlocks r))
    (h₂ : L₂ = L.flatMap (DiscTuple.addUnitBlocks r)) (X : Fin r → A)
    (q : (value a L₁).obj X = (value a L₂).obj X) :
    eqToHom q ≫ (blockValueIso a (DiscTuple.addUnitBlockIso A) h₂).hom.app X =
      (blockValueIso a (DiscTuple.addUnitBlockIso A) h₁).hom.app X := by
  subst eL
  exact Category.id_comp _

/-- Renumbering identifies each disc with one disc. -/
theorem isShortDiscMap_patternRelabel (τ : Equiv.Perm (Fin r))
    (e : DiscEmbeddings P.orientation r) (X : Fin r → A) :
    IsShortDiscMap hJ (fun b => [τ.symm b])
      (DiscValue.relabelAt (P.patternRelabel hJ τ) e X).hom := by
  obtain ⟨q, hq⟩ := relabelAt_patternRelabel hJ τ e X
  rw [hq, eqToIso.hom]
  exact isShortDiscMap_relabel hJ τ e X q

/-- Forgetting identifies the first disc with no disc, the others with one each. -/
theorem isShortDiscMap_patternUnit (e : DiscEmbeddings P.orientation (r + 1)) (X : Fin r → A) :
    IsShortDiscMap hJ (DiscTuple.addUnitBlocks r)
      (DiscValue.unitAt (P.patternUnit hJ hone) e X).hom := by
  obtain ⟨q, hq⟩ := DiscValue.unitAt_forgetAlong (fun r => FundamentalGroupoid.map (P.shadow r))
    (fun r => patternValue J hJ r) map_drop_comp_shadow (pointUnitIso hJ hone) e X
  have hu : (DiscValue.unitAt (P.patternUnit hJ hone) e X).hom =
      (blockValueIso a (DiscTuple.addUnitBlockIso A) (keyList_key_shadow_drop e)).hom.app X :=
    hq.trans (eqToHom_blockValueIso
      (congrArg (fun c => keyList (P.key c)) (P.shadow_drop_precomp e))
      (keyList_key_shadow_drop e) (keyList_key_drop (P.shadow (r + 1) e)) X q)
  rw [hu]
  exact isShortBlockMap_blockValueIso (DiscTuple.addUnitBlockIso A)
    DiscTuple.isShortProduct_addUnitBlockIso (keyList_key_shadow_drop e) X

/-- Forgetting commutes with renumbering the other discs. -/
theorem patternUnit_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation (r + 1))
    (X : Fin r → A) :
    DiscValue.relabelAt (P.patternRelabel hJ τ) _ X ≪≫
        DiscValue.unitAt (P.patternUnit hJ hone) e X =
      (P.patternDiscValue hJ).cast (DiscConfiguration.drop_relabel τ e) rfl ≪≫
        DiscValue.unitAt (P.patternUnit hJ hone) _ _ ≪≫
        (P.patternDiscValue hJ).cast rfl (DiscTuple.addUnit_fixFirst τ X) ≪≫
        DiscValue.relabelAt (P.patternRelabel hJ (fixFirst τ)) e _ := by
  have h₁ := (isShortDiscMap_patternRelabel hJ τ ((DiscConfiguration.drop r).precomp e) X).comp
    (isShortDiscMap_patternUnit hJ hone e X) fun b => .inr fun c _ => rfl
  have h₂ := (isShortDiscMap_cast hJ (DiscConfiguration.drop_relabel τ e) rfl).comp
    ((isShortDiscMap_patternUnit hJ hone _ (X ∘ τ)).comp
      ((isShortDiscMap_cast hJ rfl (DiscTuple.addUnit_fixFirst τ X)).comp
        (isShortDiscMap_patternRelabel hJ (fixFirst τ) e _) fun b => .inl le_rfl)
      fun b => .inl le_rfl)
    fun b => .inr fun c _ => rfl
  exact IsShortDiscMap.iso_unique h₁ h₂ (Fin.cases rfl fun i => rfl)

/-- The order in which two discs are forgotten does not matter. -/
theorem patternUnit_unit (e : DiscEmbeddings P.orientation (r + 2)) (T : Fin r → A) :
    DiscValue.unitAt (P.patternUnit hJ hone) _ T ≪≫ DiscValue.unitAt (P.patternUnit hJ hone) e _ =
      (P.patternDiscValue hJ).cast (DiscConfiguration.drop_drop e) rfl ≪≫
        DiscValue.unitAt (P.patternUnit hJ hone) _ T ≪≫
        DiscValue.unitAt (P.patternUnit hJ hone) _ _ ≪≫
        (P.patternDiscValue hJ).cast rfl
          (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (P.patternRelabel hJ (swapFirst r)) e _ := by
  have h₁ :=
    (isShortDiscMap_patternUnit hJ hone ((DiscConfiguration.drop (r + 1)).precomp e) T).comp
    (isShortDiscMap_patternUnit hJ hone e (Fin.cons (𝟙_ A) T))
    (Fin.cases (.inl (Nat.zero_le _)) fun i => .inl le_rfl)
  have h₂ := (isShortDiscMap_cast hJ (DiscConfiguration.drop_drop e) rfl).comp
    ((isShortDiscMap_patternUnit hJ hone _ T).comp
      ((isShortDiscMap_patternUnit hJ hone _ (Fin.cons (𝟙_ A) T)).comp
        ((isShortDiscMap_cast hJ rfl (DiscTuple.cons_swapFirst (𝟙_ A) (𝟙_ A) T)).comp
          (isShortDiscMap_patternRelabel hJ (swapFirst r) e
            (Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T))) fun b => .inl le_rfl)
        fun b => .inl le_rfl)
      (Fin.cases (.inl le_rfl) (Fin.cases (.inl (Nat.zero_le _)) fun i => .inl le_rfl)))
    fun b => .inr fun c _ => rfl
  exact IsShortDiscMap.iso_unique h₁ h₂ (Fin.cases rfl (Fin.cases rfl fun i => rfl))

end GluingPattern

end Canon

end
