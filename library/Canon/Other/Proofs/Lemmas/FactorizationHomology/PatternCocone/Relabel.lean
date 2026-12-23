import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.BlockLaws
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.SelectedMove

/-!
# Renumbering of the discs in the values of a gluing pattern

Renumbering a family of points renumbers the list of their order, so the values agree, naturally in
paths. Along the shadow this gives the renumbering of embedded discs, and it is an identification
of equal objects, so renumberings compose.

## Main definitions

* `Canon.DiscValue.renumberAlong`: a renumbering carried from points to discs.
* `Canon.GluingPattern.pointRelabelIso`, `Canon.GluingPattern.patternRelabel`: renumbering.

## Main results

* `Canon.GluingPattern.relabelAt_patternRelabel`: renumbering identifies equal objects.
* `Canon.GluingPattern.patternRelabel_one`, `Canon.GluingPattern.patternRelabel_mul`
-/

open CategoryTheory MonoidalCategory Function Set Topology

noncomputable section

namespace Canon

namespace DiscValue

universe v u v₂ u₂ v₃ u₃ uM

variable {A : Type u} [Category.{v} A] {r : ℕ} {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} {E' : Type u₃}
  [Category.{v₃} E'] {D : ℕ → Type u₂} [∀ r, Category.{v₂} (D r)]
  (S : ∀ r, FundamentalGroupoid (DiscEmbeddings o r) ⥤ D r)
  (W : ∀ r, D r ⥤ (Fin r → A) ⥤ E') {τ : Equiv.Perm (Fin r)} {T : D r ⥤ D r}

/-- A renumbering on points gives one of the discs along maps which commute with it. -/
def renumberAlong
    (h : FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ S r = S r ⋙ T)
    (α : T ⋙ W r ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅ W r) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙
      (fun r => S r ⋙ W r : DiscValue A E' o) r ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅
      (fun r => S r ⋙ W r : DiscValue A E' o) r :=
  NatIso.ofComponents
    (fun d => eqToIso (congrArg (fun F : FundamentalGroupoid (DiscEmbeddings o r) ⥤ D r =>
      ((Functor.whiskeringLeft _ _ E').obj (DiscTuple.relabel A τ)).obj ((W r).obj (F.obj d))) h) ≪≫
        α.app ((S r).obj d))
    fun {d d'} f => by
      have h₁ := Functor.congr_hom h f
      have h₂ := α.hom.naturality ((S r).map f)
      simp only [Functor.comp_map] at h₁ h₂
      simp only [Functor.comp_map, Iso.trans_hom, eqToIso.hom, Iso.app_hom, Category.assoc, h₁,
        Functor.map_comp, eqToHom_map]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, h₂]

/-- If the renumbering on points identifies equal objects, so does that of the discs. -/
theorem relabelAt_renumberAlong
    (h : FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ S r = S r ⋙ T)
    (α : T ⋙ W r ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅ W r)
    (e : DiscEmbeddings o r) (X : Fin r → A)
    (hα : ∃ q, (α.hom.app ((S r).obj ⟨e⟩)).app X = eqToHom q) :
    ∃ q, relabelAt (V := fun r => S r ⋙ W r) (renumberAlong S W h α) e X = eqToIso q := by
  obtain ⟨q, hα⟩ := hα
  refine ⟨(congrArg (fun F : FundamentalGroupoid (DiscEmbeddings o r) ⥤ D r =>
    (((Functor.whiskeringLeft _ _ E').obj (DiscTuple.relabel A τ)).obj
      ((W r).obj (F.obj ⟨e⟩))).obj X) h).trans q, ?_⟩
  ext
  simp [relabelAt, renumberAlong, hα, eqToHom_app]
  rfl

end DiscValue

namespace GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

omit [BraidedCategory A] [BalancedBraided A] [MonoidalCategory A] in
/-- The points of a family list those of the renumbered family renumbered. -/
theorem keyList_key_relabel (τ : Equiv.Perm (Fin r)) (c : P.PointFamily r) :
    keyList (P.key c) =
      (keyList (P.key (P.subfamily τ τ.injective c))).flatMap (DiscTuple.relabelBlocks τ) :=
  keyList_relabel (P.injective_key c) τ

/-- Renumbering the points. -/
def pointRelabelIso (τ : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (P.subfamily τ τ.injective) ⋙ patternValue J hJ r ⋙
      (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅ patternValue J hJ r :=
  natIsoOfShortPaths
    (fun c => interior (P.moveNhd c) ∩
      P.subfamily τ τ.injective ⁻¹' interior (P.moveNhd (P.subfamily τ τ.injective c)))
    (P.subfamily_moveNhd_mem_nhds τ.injective)
    (fun c => (blockValueIso a (DiscTuple.relabelBlockIso A τ) (keyList_key_relabel τ c)).symm)
    fun c y p hp => by
      have hy := hp ⟨1, p.target⟩
      have hc : ∀ c : P.PointFamily r,
          P.subfamily τ.symm τ.symm.injective (P.subfamily τ τ.injective c) = c := fun c =>
        Subtype.ext (funext fun i => congrArg c.1 (τ.apply_symm_apply i))
      have e := congrArg Iso.hom (moveValue_subfamily hJ (selectsBlocks_relabel J (ℝ ×ₗ ℝ) τ)
        (hc c) (hc y) (interior_subset hy.2) (interior_subset hy.1) (keyList_key_relabel τ c)
        (keyList_key_relabel τ y))
      simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom] at e
      rw [patternValue_map_short J hJ p fun x hx => (hp hx).1]
      show Functor.whiskerLeft _ ((patternValue J hJ r).map (X := ⟨_⟩) (Y := ⟨_⟩)
        (Path.Homotopic.Quotient.mk (p.map (P.subfamily τ τ.injective).continuous))) ≫
          (blockValueIso a (DiscTuple.relabelBlockIso A τ) (keyList_key_relabel τ y)).inv =
        (blockValueIso a (DiscTuple.relabelBlockIso A τ) (keyList_key_relabel τ c)).inv ≫ _
      rw [patternValue_map_short J hJ _ (by
        rintro _ ⟨t, rfl⟩
        exact (hp ⟨t, rfl⟩).2)]
      have key : ∀ {V₁ V₂ W₁ W₂ : (Fin r → A) ⥤ (actionMonad a A).Algebra} {u : V₁ ⟶ V₂}
          {w : W₁ ⟶ W₂} (b : V₁ ≅ W₁) (b' : V₂ ≅ W₂),
          u ≫ b'.hom = b.hom ≫ w → w ≫ b'.inv = b.inv ≫ u := fun b b' h => by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]
      exact key _ _ e

/-- The renumbered discs have the renumbered shadow. -/
theorem map_relabel_comp_shadow (τ : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙
        FundamentalGroupoid.map (P.shadow r) =
      FundamentalGroupoid.map (P.shadow r) ⋙
        FundamentalGroupoid.map (P.subfamily τ τ.injective) := by
  rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
  exact congrArg _ (ContinuousMap.ext (P.shadow_relabel_precomp τ))

variable (P) in
/-- Renumbering the discs. -/
def patternRelabel (τ : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ P.patternDiscValue hJ r ⋙
      (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅ P.patternDiscValue hJ r :=
  DiscValue.renumberAlong (fun r => FundamentalGroupoid.map (P.shadow r))
    (fun r => patternValue J hJ r) (map_relabel_comp_shadow τ) (pointRelabelIso hJ τ)

omit [BraidedCategory A] [BalancedBraided A] [MonoidalCategory A] in
/-- The discs list those of the renumbered family renumbered. -/
theorem keyList_key_shadow_relabel (τ : Equiv.Perm (Fin r))
    (e : DiscEmbeddings P.orientation r) :
    keyList (P.key (P.shadow r e)) =
      (keyList (P.key (P.shadow r ((DiscConfiguration.relabel τ).precomp e)))).map τ := by
  rw [P.shadow_relabel_precomp τ e, keyList_key_relabel τ (P.shadow r e)]
  exact List.map_eq_flatMap.symm

omit [BraidedCategory A] [BalancedBraided A] [MonoidalCategory A] in
/-- With the first two renumbered, the list is moved alike. -/
theorem keyList_shadow_swapFirst (e : DiscEmbeddings P.orientation (r + 2)) :
    keyList (P.key (P.shadow (r + 2) ((DiscConfiguration.relabel (swapFirst r)).precomp e))) =
      (keyList (P.key (P.shadow (r + 2) e))).map (swapFirst r) := by
  rw [keyList_key_shadow_relabel (swapFirst r) e, List.map_map,
    show (swapFirst r : Fin (r + 2) → Fin (r + 2)) ∘ swapFirst r = id from
      funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)), List.map_id]

omit [BraidedCategory A] [BalancedBraided A] in
/-- The inverse of the value of a renumbered list of blocks is the same object. -/
theorem blockValueIso_relabel_inv_app (τ : Equiv.Perm (Fin r)) {L L' : List (Fin r)}
    (h : L' = L.flatMap (DiscTuple.relabelBlocks τ)) (X : Fin r → A) :
    ∃ q, (blockValueIso a (DiscTuple.relabelBlockIso A τ) h).inv.app X = eqToHom q := by
  refine ⟨congrArg (freeModule a).obj
    ((congrArg (tensorList X) h).trans (DiscTuple.relabelListIso_obj τ X L)).symm, ?_⟩
  rw [← cancel_epi ((blockValueIso a (DiscTuple.relabelBlockIso A τ) h).hom.app X),
    Iso.hom_inv_id_app, blockValueIso_app]
  have key : ∀ {x y z : A} {f : y ⟶ z} (g : y = z) (g' : x = y)
      (q : (freeModule a).obj z = (freeModule a).obj x), f = eqToHom g →
      𝟙 ((freeModule a).obj x) = (freeModule a).map (eqToHom g' ≫ f) ≫ eqToHom q := by
    rintro x _ _ _ rfl rfl q rfl
    simp
  exact key (DiscTuple.relabelListIso_obj τ X L) _ _ (DiscTuple.relabelListIso_app τ X L)

/-- The renumbering of points identifies equal objects. -/
theorem pointRelabelIso_app (τ : Equiv.Perm (Fin r))
    (c : FundamentalGroupoid (P.PointFamily r)) (X : Fin r → A) :
    ∃ q, ((pointRelabelIso hJ τ).hom.app c).app X = eqToHom q :=
  blockValueIso_relabel_inv_app τ (keyList_key_relabel τ c.as) X

/-- Renumbering identifies equal objects. -/
theorem relabelAt_patternRelabel (τ : Equiv.Perm (Fin r))
    (e : DiscEmbeddings P.orientation r) (X : Fin r → A) :
    ∃ q, DiscValue.relabelAt (P.patternRelabel hJ τ) e X = eqToIso q :=
  DiscValue.relabelAt_renumberAlong (fun r => FundamentalGroupoid.map (P.shadow r))
    (fun r => patternValue J hJ r) (map_relabel_comp_shadow τ) (pointRelabelIso hJ τ) e X
    (pointRelabelIso_app hJ τ _ X)

/-- Renumbering by the identity does nothing. -/
theorem patternRelabel_one (e : DiscEmbeddings P.orientation r) (X : Fin r → A) :
    DiscValue.relabelAt (P.patternRelabel hJ 1) e X =
      (P.patternDiscValue hJ).cast (DiscConfiguration.relabel_one_precomp e) rfl :=
  (relabelAt_patternRelabel hJ 1 e X).choose_spec

/-- Renumberings compose. -/
theorem patternRelabel_mul (τ τ' : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r)
    (X : Fin r → A) :
    DiscValue.relabelAt (P.patternRelabel hJ (τ * τ')) e X =
      (P.patternDiscValue hJ).cast (DiscConfiguration.relabel_mul_precomp τ τ' e) rfl ≪≫
        DiscValue.relabelAt (P.patternRelabel hJ τ') _ (X ∘ τ) ≪≫
        DiscValue.relabelAt (P.patternRelabel hJ τ) e X := by
  obtain ⟨p, hp⟩ := relabelAt_patternRelabel hJ (τ * τ') e X
  obtain ⟨p₁, hp₁⟩ := relabelAt_patternRelabel hJ τ' ((DiscConfiguration.relabel τ).precomp e)
    (X ∘ τ)
  obtain ⟨p₂, hp₂⟩ := relabelAt_patternRelabel hJ τ e X
  rw [hp, hp₁, hp₂]
  have key : ∀ {Z₁ Z₂ Z₃ Z₄ : (actionMonad a A).Algebra} (p : Z₁ = Z₂) (q : Z₂ = Z₃) (w : Z₃ = Z₄)
      (h : Z₁ = Z₄), eqToIso h = eqToIso p ≪≫ eqToIso q ≪≫ eqToIso w := by
    rintro _ _ _ _ rfl rfl rfl _
    exact Iso.ext (by simp)
  exact key _ _ _ _

end GluingPattern

end Canon

end
