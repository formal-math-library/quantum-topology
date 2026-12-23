import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.ConjugateSections
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.InverseImage

/-!
# Naturality of the inverse image on the étale site

Let `X` be a separated scheme of finite type over a finite field `k`, and let `F` be an algebraic
extension of `k`. The restriction to the étale site of the inverse image over `F` of a system of
sheaves over `k` is the inverse image of the restriction, and this isomorphism is natural.

## Main definitions

* `WebsterWilliamson.SmallSite.pullVarietyIso X F R`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {X : Over (Spec (.of k))} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The inverse images of sections are compatible with maps of systems. -/
theorem toWeilSheaf_map_pullSection {S : QuotientStack k} [S.IsAlgebraic]
    {K K' : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)} (φ : K ⟶ K') {m : ℕ}
    {p : LisseEtale S F} {q : LisseEtale S k} (f : p ⟶ (extendFunctor F).obj q)
    (s : (K.obj (op m)).obj.obj (op q)) :
    ((toWeilSheaf S F R).map φ).hom.app (op (p.toChart m)) (QuotientStack.pullSection K m f s) =
      QuotientStack.pullSection K' m f ((φ.app (op m)).hom.app (op q) s) := by
  refine (congr($(((toWeilSheaf S F R).map φ).hom.naturality (LisseEtale.chartMap f le_rfl).op)
    (unitSection F K m q s).1)).trans ?_
  exact congrArg (fun t ↦ (levelImage F K' m).obj.map f.op t.1) (mapHom_unitSection φ m q s)

variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

section

variable {K K' : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R)} {m m' : ℕ}
  (α : K.obj (op m) ⟶ K'.obj (op m')) (β : levelImage F K m ⟶ levelImage F K' m')
  (h : ∀ {p : LisseEtale (schemeStack X) F} {q : LisseEtale (schemeStack X) k}
    (f : p ⟶ (extendFunctor F).obj q) (s : (K.obj (op m)).obj.obj (op q)),
      β.hom.app (op p) (QuotientStack.pullSection K m f s) =
        QuotientStack.pullSection K' m' f (α.hom.app (op q) s))

include h

/-- A map `α` of sheaves over `k` and a map `β` of their inverse images that agree on the inverse
images of sections give maps on the étale sites that agree. -/
theorem map_comp_toPush : (toVariety X R).map α ≫ toPush F K' m' =
    toPush F K m ≫ (EtaleSheaf.push R _).map ((etaleModules X F R).map β) := by
  have : IsAffineHom (baseChangeFst X F) := MorphismProperty.pullback_fst _ _ inferInstance
  refine EtaleSheaf.hom_push_ext fun {c d} b s ↦ ?_
  let M := ((etaleModules X F R).obj (levelImage F K' m')).obj
  have h₁ : ((toVariety X R).map α).hom.app _ ((varietySection _ d).hom s) =
      (varietySection _ d).hom (α.hom.app _ s) :=
    functor_map_affineSection _ d s
  have h₂ : ((etaleModules X F R).map β).hom.app _ (etalePull K m b s) =
      etalePull K' m' b (α.hom.app _ s) :=
    (functor_map_affineSection _ c _).trans (congrArg (etaleSection _ c).hom (h _ s))
  refine (congrArg (fun t ↦ M.map b.op ((toPush F K' m').hom.app _ t)) h₁).trans ?_
  refine (map_toPush K' m' b _).trans (h₂.symm.trans ?_)
  refine (congrArg _ (map_toPush K m b s)).symm.trans ?_
  exact congr($(((etaleModules X F R).map β).hom.naturality b.op) _)

theorem pull_map_comp_toPush : (EtaleSheaf.pull R _).map ((toVariety X R).map α) ≫
      ((EtaleSheaf.pullPushAdj R _).homEquiv _ _).symm (toPush F K' m') =
    ((EtaleSheaf.pullPushAdj R _).homEquiv _ _).symm (toPush F K m) ≫
      (etaleModules X F R).map β :=
  ((EtaleSheaf.pullPushAdj R _).homEquiv_naturality_left_symm _ _).symm.trans
    ((congrArg _ (map_comp_toPush α β h)).trans
      ((EtaleSheaf.pullPushAdj R _).homEquiv_naturality_right_symm _ _))

end

variable (X F R) in
/-- On the étale sites, the inverse image over `F` of systems of sheaves over `k` is the inverse
image under the projection of the base change. -/
def pullVarietyIso :
    (Functor.whiskeringRight ℕᵒᵖ _ _).obj (toVariety X R) ⋙ systemPull R (baseChangeFst X F) ≅
      toWeilSheaf (schemeStack X) F R ⋙ toSystem (schemeStack X) F R ⋙
        forgetSystem (schemeStack X) F R ⋙
          (Functor.whiskeringRight ℕᵒᵖ _ _).obj (etaleModules X F R) :=
  NatIso.ofComponents (fun K ↦ NatIso.ofComponents (fun m ↦ @asIso _ _ _ _ _
    (isIso_toPush K m.unop)) fun h ↦ pull_map_comp_toPush (K.map h)
      ((levelSystem ((toWeilSheaf (schemeStack X) F R).obj K)).map h) fun f s ↦
        (pullSection_app f h.unop.le s).symm) fun φ ↦ NatTrans.ext (funext fun m ↦
          pull_map_comp_toPush (φ.app m) (((toWeilSheaf (schemeStack X) F R ⋙ toSystem _ F R ⋙
            forgetSystem _ F R).map φ).app m) (toWeilSheaf_map_pullSection φ))

theorem pullVarietyIso_hom_app_app
    (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R)) (m : ℕ) :
    ((pullVarietyIso X F R).hom.app K).app (op m) =
      ((EtaleSheaf.pullPushAdj R (baseChangeFst X F)).homEquiv _ _).symm (toPush F K m) :=
  rfl

end WebsterWilliamson.SmallSite
