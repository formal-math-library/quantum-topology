import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LevelSystem
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.ConjugateSections
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.InverseImage

/-!
# The Frobenius map of an inverse image fixes the sections over the finite field

Let `F` be an algebraic extension of a finite field `k`. The inverse image over `F` of a system of
sheaves over `k` is a Weil sheaf. Its Frobenius map fixes the sections that come from `k`. On a
scheme `X` over `k`, this is a statement about étale sheaves on the base change of `X`.

## Main results

* `WebsterWilliamson.QuotientStack.levelFrobenius_pullSection`
* `WebsterWilliamson.SmallSite.toPush_comp_frobenius`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The Frobenius map of an inverse image fixes the sections that come from `k`. -/
theorem QuotientStack.levelFrobenius_pullSection {S : QuotientStack k} [S.IsAlgebraic]
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)} {m : ℕ} {p : LisseEtale S F}
    {q : LisseEtale S k} {f : (conj (Chart.frobenius k F).symm).obj p ⟶ (extendFunctor F).obj q}
    {g : p ⟶ (extendFunctor F).obj q}
    (h : (Chart.toAffine S F).map (p.chartConj m) ≫ transpose m f = transpose m g)
    (s : (K.obj (op m)).obj.obj (op q)) :
    ((levelFrobenius ((toWeilSheaf S F R).obj K)).app (op m)).hom.app (op p)
      (pullSection K m f s) = pullSection K m g s := by
  let f' : _ ⟶ q.extend F m := LisseEtale.chartMap f (le_refl m)
  let g' : _ ⟶ q.extend F m := LisseEtale.chartMap g (le_refl m)
  have e : (Chart.toAffine S F).map (p.chartConj m ≫ f') ≫ extendProj m q =
      (Chart.toAffine S F).map g' ≫ extendProj m q := by
    rw [Functor.map_comp, Category.assoc]
    exact h
  refine Eq.trans ?_ (invariants.map_eq_map (unitSection F K m q s).2 e)
  exact congr($(((toWeilSheaf S F R).obj K).obj.map_comp f'.op (p.chartConj m).op)
    (unitSection F K m q s).1).symm

namespace SmallSite

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]

section

variable {c c' : (baseChange X F).AffineEtale} {d : X.left.AffineEtale}
  (b : (Scheme.AffineEtale.Spec _).obj c ⟶
    (baseChangeFst X F).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d))

/-- A morphism from an affine étale scheme `c` over the base change of `X` to the base change of an
affine étale scheme `d` over `X` gives a morphism from every conjugate of `c` to the extension of
scalars of `d`. -/
def conjToExtend (σ : F ≃ₐ[k] F) : (conj σ).obj ((etaleToLisse X F).obj c) ⟶
    (extendFunctor F).obj ((schemeToLisse X).obj d) :=
  toExtend (chartProj b) (chartProj_comp_toScheme b)

/-- These morphisms agree as maps to `d`. -/
theorem transpose_conjToExtend (m : ℕ) :
    (Chart.toAffine _ F).map (((etaleToLisse X F).obj c).chartConj m) ≫
      transpose m (conjToExtend b (Chart.frobenius k F).symm) = transpose m (chartToExtend b) := by
  refine AffineScheme.hom_ext (AlgHom.ext fun a ↦ ?_) rfl
  have h₁ := congr(($(extendHom_comp_proj (affineHom (p := (conj (Chart.frobenius k F).symm).obj
    ((etaleToLisse X F).obj c)) (chartProj b) (chartProj_comp_toScheme b)) 0
    (le_refl 0))).algHom a)
  have h₂ := congr(($(extendHom_comp_proj (affineHom (p := (etaleToLisse X F).obj c)
    (chartProj b) (chartProj_comp_toScheme b)) 0 (le_refl 0))).algHom a)
  exact h₁.trans h₂.symm

variable {b} {σ : F ≃ₐ[k] F} (j : (Scheme.AffineEtale.Spec _).obj c' ⟶
  (baseChangeAut X F σ).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj c))

/-- A morphism to the base change of an affine étale scheme along the automorphism of an element `σ`
is a morphism to a conjugate. -/
theorem exists_specHom_eq_conj : ∃ g : (etaleToLisse X F).obj c' ⟶
    (conj σ.symm).obj ((etaleToLisse X F).obj c), specHom g = j.left ≫ pullback.fst _ _ := by
  refine exists_specHom_eq ?_
  rw [toBase_conj_obj, toBase_obj]
  have h : (j.left ≫ pullback.fst _ _) ≫ c.hom = c'.hom ≫ baseChangeAut X F σ :=
    (Category.assoc _ _ _).trans ((congrArg (j.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (MorphismProperty.Over.w j))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (c'.hom ≫ ·)
    (baseChangeIso σ).hom_inv_id).trans (Category.comp_id _))

theorem chartToExtend_eq_comp_conjToExtend {g : (etaleToLisse X F).obj c' ⟶
      (conj σ.symm).obj ((etaleToLisse X F).obj c)} (hg : specHom g = j.left ≫ pullback.fst _ _) :
    chartToExtend (j ≫ (baseChangeAut X F σ).etaleBaseChange.map b ≫
      (ComplementaryLemmas.etaleBaseChangeComp _ _ _ (baseChangeAut_fst σ)).hom.app _) =
        g ≫ conjToExtend b σ.symm := by
  refine ext_specProj ((specHom_toExtend _ _).trans ?_)
  rw [specHom_comp, Category.assoc, conjToExtend, specHom_toExtend, hg]
  let f := baseChangeAut X F σ
  let α := (ComplementaryLemmas.etaleBaseChangeComp f _ _ (baseChangeAut_fst σ)).hom.app
    ((Scheme.AffineEtale.Spec _).obj d)
  have h₁ : α.left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ :=
    etaleBaseChangeComp_hom_app_left _ _
  have h₂ : (f.etaleBaseChange.map b).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ b.left :=
    pullback.lift_fst _ _ _
  have h₃ : (f.etaleBaseChange.map b).left ≫ α.left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ b.left ≫ pullback.fst _ _ := by
    rw [h₁]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (j.left ≫ ·)
    ((Category.assoc _ _ _).trans h₃)).trans (Category.assoc _ _ _).symm)

end

variable [IsSeparated X.hom] [QuasiCompact X.hom]
  (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R)) (m : ℕ)

/-- On the étale site of the base change of `X`, the Frobenius map of an inverse image fixes the
sections that come from `X`. -/
theorem toPush_comp_frobenius : toPush F K m ≫
    (EtaleSheaf.pushComp (baseChangeAut_fst (Chart.frobenius k F))).inv.app _ ≫
      (EtaleSheaf.push R (baseChangeFst X F)).map
        ((conjIso X F (Chart.frobenius k F).symm R).inv.app (levelImage F K m) ≫
          (etaleModules X F R).map
            ((levelFrobenius ((toWeilSheaf (schemeStack X) F R).obj K)).app (op m))) =
      toPush F K m := by
  let σ := Chart.frobenius k F
  let f := baseChangeAut X F σ
  let V := levelImage F K m
  let N := (etaleModules X F R).obj V
  let φ := (levelFrobenius ((toWeilSheaf (schemeStack X) F R).obj K)).app (op m)
  let C := (conjIso X F σ.symm R).app V
  let θ := C.inv ≫ (etaleModules X F R).map φ
  have : IsAffineHom (baseChangeFst X F) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsIso f := inferInstanceAs (IsIso (baseChangeIso σ).hom)
  refine EtaleSheaf.hom_push_ext fun {c d} b s ↦ ?_
  obtain ⟨c', ⟨j⟩⟩ := EtaleSheaf.exists_iso_etaleBaseChange f c
  let α := (ComplementaryLemmas.etaleBaseChangeComp f _ _ (baseChangeAut_fst σ)).hom.app
    ((Scheme.AffineEtale.Spec _).obj d)
  let x := (toPush F K m).hom.app _ ((varietySection _ d).hom s)
  let t := QuotientStack.pullSection K m (conjToExtend b σ.symm) s
  let y := (affineSection ((toEtaleSite X F R).obj (((conj σ.symm).sheafPushforwardContinuous
    _ _ _).obj V)) c).hom t
  have h₁ : N.obj.map (f.etaleBaseChange.map b ≫ α).op x = C.hom.hom.app _ y := by
    refine (ConcreteCategory.bijective_of_isIso (N.obj.map j.hom.op)).1 ?_
    obtain ⟨g, hg⟩ := exists_specHom_eq_conj j.hom
    refine Eq.trans ?_ (map_conjIso_affineSection σ.symm V j.hom g hg t).symm
    refine (congr($(N.obj.map_comp (f.etaleBaseChange.map b ≫ α).op j.hom.op) x).symm.trans
      (map_toPush K m (j.hom ≫ f.etaleBaseChange.map b ≫ α) s)).trans ?_
    refine congrArg (etaleSection V c').hom (Eq.trans ?_ (map_pullSection g _ s).symm)
    exact congrArg (fun u ↦ QuotientStack.pullSection K m u s)
      (chartToExtend_eq_comp_conjToExtend j.hom hg)
  have h₂ : θ.hom.app _ (C.hom.hom.app _ y) = etalePull K m b s := by
    refine (congrArg (((etaleModules X F R).map φ).hom.app _)
      congr(($(C.hom_inv_id)).hom.app _ y)).trans ?_
    refine (functor_map_affineSection ((toEtaleSite X F R).map φ) c t).trans ?_
    exact congrArg (etaleSection V c).hom
      (levelFrobenius_pullSection (transpose_conjToExtend b m) s)
  rw [← h₁] at h₂
  refine Eq.trans ?_ (h₂.trans (map_toPush K m b s).symm)
  refine congr($(θ.hom.naturality b.op) (N.obj.map α.op x)).symm.trans ?_
  exact congrArg (θ.hom.app _) congr($(N.obj.map_comp α.op (f.etaleBaseChange.map b).op) x).symm

end SmallSite

end WebsterWilliamson
