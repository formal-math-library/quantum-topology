import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeNaturality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemSections

/-!
# Sheaves on the charts are projective systems with a Frobenius isomorphism

The category of the sheaves on the charts of a quotient stack is equivalent to the category of the
projective systems of sheaves on the lisse-étale site with a Frobenius isomorphism.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

open QuotientStack QuotientStack.LisseEtale

instance : (toSystem S F R).Faithful where
  map_injective {M N φ ψ} h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
    let e := p.unop.toScheme 0 le_rfl
    have h' : φ.hom.app (op ((p.unop.scheme 0).toChart p.unop.level)) =
        ψ.hom.app (op ((p.unop.scheme 0).toChart p.unop.level)) :=
      congr(((($h).hom.f.app (op p.unop.level)).hom.app (op (p.unop.scheme 0))))
    rw [← cancel_epi (M.obj.map e.op)]
    exact (φ.hom.naturality e.op).trans ((congrArg (· ≫ N.obj.map e.op) h').trans
      (ψ.hom.naturality e.op).symm)

instance : (toSystem S F R).Full where
  map_surjective {M N} φ := by
    let a (i : ℕ) (p : LisseEtale S F) :
        M.obj.obj (op (p.toChart i)) ⟶ N.obj.obj (op (p.toChart i)) :=
      (φ.hom.f.app (op i)).hom.app (op p)
    have h₀ {p q : LisseEtale S F} (f : p ⟶ q) {i j : ℕ} (h : i ≤ j) :
        M.obj.map (chartMap f h).op ≫ a i p = a j q ≫ N.obj.map (chartMap f h).op := by
      have e : chartMap (𝟙 p) h ≫ chartMap f le_rfl = chartMap f h := by
        rw [chartMap_comp, Category.id_comp]
      have e₁ : M.obj.map (chartMap f le_rfl).op ≫ a j p =
          a j q ≫ N.obj.map (chartMap f le_rfl).op :=
        (φ.hom.f.app (op j)).hom.naturality f.op
      have e₂ : M.obj.map (chartMap (𝟙 p) h).op ≫ a i p = a j p ≫ N.obj.map (chartMap (𝟙 p) h).op :=
        congr(($(φ.hom.f.naturality (homOfLE h).op)).hom.app (op p))
      rw [← e, op_comp, M.obj.map_comp, N.obj.map_comp, Category.assoc, e₂, reassoc_of% e₁]
    have h₁ (p : LisseEtale S F) (i : ℕ) :
        M.obj.map (p.chartConj i).op ≫ a i p = a i _ ≫ N.obj.map (p.chartConj i).op :=
      congr((($(φ.hom.h)).app (op i)).hom.app (op p)).symm
    let b (p : Chart S F) : M.obj.obj (op p) ⟶ N.obj.obj (op p) :=
      M.obj.map (inv (p.toScheme 0 le_rfl)).op ≫ a p.level (p.scheme 0) ≫
        N.obj.map (p.toScheme 0 le_rfl).op
    have hb {p q : Chart S F} (f : p ⟶ q) : M.obj.map f.op ≫ b p = b q ≫ N.obj.map f.op := by
      let g := inv (p.toScheme 0 le_rfl) ≫ f ≫ q.toScheme 0 le_rfl
      have e := naturality_charts a h₀ h₁ g
      have e₁ : g ≫ inv (q.toScheme 0 le_rfl) = inv (p.toScheme 0 le_rfl) ≫ f := by
        simp only [g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      have e₂ : p.toScheme 0 le_rfl ≫ g = f ≫ q.toScheme 0 le_rfl := IsIso.hom_inv_id_assoc _ _
      have e₁' : M.obj.map (inv (q.toScheme 0 le_rfl)).op ≫ M.obj.map g.op =
          M.obj.map f.op ≫ M.obj.map (inv (p.toScheme 0 le_rfl)).op := by
        rw [← M.obj.map_comp, ← M.obj.map_comp, ← op_comp, ← op_comp, e₁]
      have e₂' : N.obj.map g.op ≫ N.obj.map (p.toScheme 0 le_rfl).op =
          N.obj.map (q.toScheme 0 le_rfl).op ≫ N.obj.map f.op := by
        rw [← N.obj.map_comp, ← N.obj.map_comp, ← op_comp, ← op_comp, e₂]
      simp only [b, Category.assoc]
      rw [← e₂', ← reassoc_of% e, reassoc_of% e₁']
    refine ⟨ObjectProperty.homMk ⟨fun p ↦ b p.unop, fun _ _ f ↦ hb f.unop⟩, ?_⟩
    refine ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (NatTrans.ext (funext fun i ↦
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_)))))
    change M.obj.map (inv ((p.unop.toChart i.unop).toScheme 0 le_rfl)).op ≫ a _ _ ≫
      N.obj.map ((p.unop.toChart i.unop).toScheme 0 le_rfl).op = a i.unop p.unop
    have e : M.obj.map ((p.unop.toChart i.unop).toScheme 0 le_rfl).op ≫ a i.unop p.unop =
        a i.unop _ ≫ N.obj.map ((p.unop.toChart i.unop).toScheme 0 le_rfl).op :=
      h₀ (p.unop.toScheme i.unop) le_rfl
    have e' : M.obj.map (inv ((p.unop.toChart i.unop).toScheme 0 le_rfl)).op ≫
        M.obj.map ((p.unop.toChart i.unop).toScheme 0 le_rfl).op = 𝟙 _ := by
      rw [← M.obj.map_comp, ← op_comp, IsIso.hom_inv_id, op_id, M.obj.map_id]
    exact (congrArg (M.obj.map (inv ((p.unop.toChart i.unop).toScheme 0 le_rfl)).op ≫ ·)
      e.symm).trans ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ a i.unop p.unop) e').trans (Category.id_comp _)))

section Presheaf

variable (V : WeilSystem S F R)

instance : IsIso V.obj.str := V.property

theorem eval_charts_map {p q : LisseEtale S F} (f : p ⟶ q) (i : ℕ)
    (s : WeilSystem.families V.obj (q.toChart i)) :
    WeilSystem.families.eval V.obj p i (WeilSystem.families.map (chartMap f le_rfl) s) =
      (V.obj.a.obj (op i)).obj.map f.op (WeilSystem.families.eval V.obj q i s) :=
  (WeilSystem.families.eval_chartMap V.obj f le_rfl s).trans
    (congrArg ((V.obj.a.obj (op i)).obj.map f.op) congr((($(V.obj.a.map_id (op i))).hom.app (op q))
      (WeilSystem.families.eval V.obj q i s)))

/-- The sections of the presheaf of a system on the schemes over the quotient stack. -/
def chartsCompIso (i : ℕ) :
    (charts S F i).op ⋙ WeilSystem.toPresheaf V.obj ≅ (V.obj.a.obj (op i)).obj :=
  NatIso.ofComponents (fun p ↦ (LinearEquiv.ofBijective (WeilSystem.families.eval V.obj p.unop i)
    (WeilSystem.families.bijective_eval V.obj p.unop i)).toModuleIso) fun f ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ eval_charts_map V f.unop i s)

theorem isSheaf_toPresheaf :
    Presheaf.IsSheaf (etaleTopology S F) (WeilSystem.toPresheaf V.obj) := fun E ↦
  isSheaf_of_charts fun i ↦
    (Presheaf.isSheaf_of_iso_iff (chartsCompIso V i)).2 (V.obj.a.obj (op i)).property E

end Presheaf

instance : (toSystem S F R).EssSurj where
  mem_essImage V := by
    let M : WeilSheaf S F R := ⟨WeilSystem.toPresheaf V.obj, isSheaf_toPresheaf V⟩
    let e (i : ℕᵒᵖ) : levelSheaf M i.unop ≅ V.obj.a.obj i :=
      (fullyFaithfulSheafToPresheaf _ _).preimageIso (chartsCompIso V i.unop)
    refine ⟨M, ⟨ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (NatIso.ofComponents e ?_) ?_)⟩⟩
    · intro i j h
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
      refine (WeilSystem.families.eval_chartMap V.obj (𝟙 p.unop) h.unop.le s).trans ?_
      exact congr(($((V.obj.a.obj j).obj.map_id p))
        ((V.obj.a.map h).hom.app p (WeilSystem.families.eval V.obj p.unop i.unop s)))
    · refine NatTrans.ext (funext fun i ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))))
      exact (WeilSystem.families.eval_chartConj V.obj p.unop i.unop s).symm

instance : (toSystem S F R).IsEquivalence where

end WebsterWilliamson
