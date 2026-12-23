import Canon.Lemmas.WebsterWilliamson.GaloisDescent.SchemeSections
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.WithFrobenius

/-!
# Morphisms to extensions of scalars of étale schemes

Let `X` be a scheme over a finite field `k`, and let `F` be an algebraic extension of `k`. The
morphisms from a scheme over `F` to the extension of scalars of a scheme over `k` are the morphisms
of schemes over `X`. So the morphisms from an étale scheme over the base change of `X` to the base
change of an étale scheme over `X` are morphisms in the lisse-étale site.

## Main definitions

* `WebsterWilliamson.SmallSite.toExtend`: the morphism to the extension of scalars.
* `WebsterWilliamson.SmallSite.chartToExtend`: the morphism of étale schemes.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {X : Over (Spec (.of k))} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {p p' : LisseEtale (schemeStack X) F}
  {q r : LisseEtale (schemeStack X) k}

variable (F q) in
/-- The projection from the extension of scalars of a scheme over `k` to the scheme. -/
def specProj : ((extendFunctor F).obj q).spectrum ⟶ q.spectrum :=
  Spec.map (CommRingCat.ofHom (extendProj (F := F) 0 q).algHom.toRingHom)

/-- The extension of scalars of a morphism is compatible with the projections. -/
theorem specHom_extendFunctor_map (e : q ⟶ r) :
    specHom ((extendFunctor F).map e) ≫ specProj F r = specProj F q ≫ specHom e := by
  have h : ((extendFunctor F).map e).algHom.toRingHom.comp
      (extendProj (F := F) 0 r).algHom.toRingHom =
        (extendProj (F := F) 0 q).algHom.toRingHom.comp e.algHom.toRingHom :=
    RingHom.ext fun b ↦ congr(($(extendMap_comp_proj F 0 e)).algHom b)
  have h' := congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) h
  exact (Spec.map_comp (CommRingCat.ofHom (extendProj (F := F) 0 r).algHom.toRingHom)
    (CommRingCat.ofHom ((extendFunctor F).map e).algHom.toRingHom)).symm.trans (h'.trans
      (Spec.map_comp (CommRingCat.ofHom e.algHom.toRingHom)
        (CommRingCat.ofHom (extendProj (F := F) 0 q).algHom.toRingHom)))

/-- Two morphisms to the extension of scalars of a scheme are equal, if they agree as morphisms to
the scheme. -/
theorem ext_specProj {f g : p ⟶ (extendFunctor F).obj q}
    (h : specHom f ≫ specProj F q = specHom g ≫ specProj F q) : f = g := by
  refine transpose_injective (m := 0) (AffineScheme.hom_ext (AlgHom.ext fun b ↦ ?_) rfl)
  have h₁ := (Spec.map_comp _ _).trans (h.trans (Spec.map_comp _ _).symm)
  exact congr(($(Spec.map_injective h₁)).hom b)

variable (F q) in
theorem specProj_comp_toScheme :
    specProj F q ≫ (toScheme q).left = (toScheme ((extendFunctor F).obj q)).left := rfl

variable (F q) in
/-- The extension of scalars of a scheme over `X` is its base change. -/
theorem isPullback_toBase : IsPullback (specProj F q) (toBase ((extendFunctor F).obj q))
    (toScheme q).left (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k F)))) := by
  let x : q.spectrum ⟶ X.left := (toScheme q).left
  have hx : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k q.ring)) := Over.w (toScheme q)
  refine .of_bot (v₁₂ := x) ?_ (toBase_fst _).symm (IsPullback.of_hasPullback X.hom _)
  rw [toBase_snd, hx]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k F q.ring).flip

section

variable (v : p.spectrum ⟶ q.spectrum) (h : v ≫ (toScheme q).left = (toScheme p).left)

include h

theorem preimage_apply_algebraMap (c : k) :
    (Spec.preimage v).hom (algebraMap k q.ring c) = algebraMap k p.ring c := by
  have h₁ : Spec.map (CommRingCat.ofHom (algebraMap k q.ring) ≫ Spec.preimage v) =
      Spec.map (CommRingCat.ofHom (algebraMap k p.ring)) := by
    rw [Spec.map_comp, Spec.map_preimage]
    refine (congrArg (v ≫ ·) (Over.w (toScheme q)).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ X.hom) h).trans (Over.w (toScheme p))))
  exact congr(($(Spec.map_injective h₁)).hom c)

/-- A morphism over `X` from a scheme over `F` to a scheme over `k`, as a morphism of affine schemes
over the stack. -/
def affineHom : (Chart.toAffine _ F).obj (p.toChart 0) ⟶ (toAffine _ k).obj q where
  algHom := ⟨(Spec.preimage v).hom, preimage_apply_algebraMap v h⟩
  translation := 1
  translation_smul := Over.OverMorphism.ext <|
    h.symm.trans (congrArg (· ≫ (toScheme q).left) (Spec.map_preimage v).symm)

/-- A morphism over `X` from a scheme over `F` to a scheme over `k` gives a morphism to the
extension of scalars. -/
def toExtend : p ⟶ (extendFunctor F).obj q :=
  ofChartMap (extendHom (affineHom v h) 0 (le_refl 0)) rfl

theorem specHom_toExtend : specHom (toExtend v h) ≫ specProj F q = v := by
  have h₁ : (toExtend v h).algHom.toRingHom.comp (extendProj (F := F) 0 q).algHom.toRingHom =
      (Spec.preimage v).hom :=
    RingHom.ext fun b ↦ congr(($(extendHom_comp_proj (affineHom v h) 0 (le_refl 0))).algHom b)
  have h' := congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) h₁
  exact (Spec.map_comp (CommRingCat.ofHom (extendProj (F := F) 0 q).algHom.toRingHom)
    (CommRingCat.ofHom (toExtend v h).algHom.toRingHom)).symm.trans (h'.trans (Spec.map_preimage v))

end

section

variable [LocallyOfFiniteType X.hom] {c c' : (baseChange X F).AffineEtale}
  {d d' : X.left.AffineEtale}

omit [Fintype k] in
variable (d) in
theorem toScheme_schemeToLisse : (toScheme ((schemeToLisse X).obj d)).left = d.hom := by
  have h : (baseChangeSelf X).hom ≫ pullback.fst _ _ = 𝟙 X.left := (baseChangeSelf X).hom_inv_id
  rw [← toBase_fst]
  refine (congrArg (· ≫ pullback.fst _ _) (toBase_obj _)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (d.hom ≫ ·) h).trans (Category.comp_id _))

variable (b : (Scheme.AffineEtale.Spec _).obj c ⟶
  (baseChangeFst X F).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d))

/-- The morphism of schemes from an affine étale scheme over the base change of `X` to an affine
étale scheme over `X`. -/
def chartProj : ((etaleToLisse X F).obj c).spectrum ⟶ ((schemeToLisse X).obj d).spectrum :=
  b.left ≫ pullback.fst _ _

theorem chartProj_comp_toScheme : chartProj b ≫ (toScheme ((schemeToLisse X).obj d)).left =
    (toScheme ((etaleToLisse X F).obj c)).left := by
  have h : b.left ≫ pullback.snd _ _ = c.hom := MorphismProperty.Over.w b
  rw [toScheme_schemeToLisse, ← toBase_fst, toBase_obj, ← h]
  exact (Category.assoc _ _ _).trans ((congrArg (b.left ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)

/-- A morphism from an affine étale scheme over the base change of `X` to the base change of an
affine étale scheme `d` over `X` gives a morphism to the extension of scalars of `d`. -/
def chartToExtend : (etaleToLisse X F).obj c ⟶ (extendFunctor F).obj ((schemeToLisse X).obj d) :=
  toExtend (chartProj b) (chartProj_comp_toScheme b)

/-- The morphisms to the extension of scalars of an étale scheme over `X` are the morphisms to its
base change. -/
theorem exists_chartToExtend_eq
    (f : (etaleToLisse X F).obj c ⟶ (extendFunctor F).obj ((schemeToLisse X).obj d)) :
    ∃ b, chartToExtend b = f := by
  let v := specHom f ≫ specProj F _
  have hv : v ≫ d.hom = c.hom ≫ baseChangeFst X F := by
    refine (Category.assoc _ _ _).trans ((congrArg (specHom f ≫ specProj F _ ≫ ·)
      (toScheme_schemeToLisse d).symm).trans ((congrArg (specHom f ≫ ·) (toBase_fst _).symm).trans
        ((Category.assoc _ _ _).symm.trans ?_)))
    exact congrArg (· ≫ baseChangeFst X F) ((specHom_comp_toBase f).trans (toBase_obj c))
  exact ⟨MorphismProperty.Over.homMk (pullback.lift v c.hom hv) (pullback.lift_snd _ _ _),
    ext_specProj ((specHom_toExtend _ _).trans (pullback.lift_fst _ _ _))⟩

theorem isEtale_chartToExtend : LisseEtale.IsEtale (chartToExtend b) := by
  have h₁ : Etale (toBase ((extendFunctor F).obj ((schemeToLisse X).obj d))) :=
    MorphismProperty.of_isPullback (isPullback_toBase F _) (toScheme_schemeToLisse d ▸ d.prop)
  have h₂ : Etale (specHom (chartToExtend b) ≫ toBase _) := by
    rw [specHom_comp_toBase, toBase_obj]
    exact c.prop
  exact (isEtale_iff _).2 (.of_comp _ (toBase _))

theorem map_comp_chartToExtend (a : c' ⟶ c) : (etaleToLisse X F).map a ≫ chartToExtend b =
    chartToExtend ((Scheme.AffineEtale.Spec _).map a ≫ b) := by
  refine ext_specProj ?_
  rw [specHom_comp, Category.assoc, chartToExtend, specHom_toExtend, chartToExtend,
    specHom_toExtend, specHom_map]
  exact (Category.assoc _ _ _).symm

theorem chartToExtend_comp_map (e : d ⟶ d') :
    chartToExtend b ≫ (extendFunctor F).map ((schemeToLisse X).map e) = chartToExtend
      (b ≫ (baseChangeFst X F).etaleBaseChange.map ((Scheme.AffineEtale.Spec _).map e)) := by
  refine ext_specProj ?_
  rw [specHom_comp, Category.assoc, specHom_extendFunctor_map, ← Category.assoc, chartToExtend,
    specHom_toExtend, chartToExtend, specHom_toExtend]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).trans (congrArg (b.left ≫ ·) (pullback.lift_fst _ _ _).symm)

end

end WebsterWilliamson.SmallSite
