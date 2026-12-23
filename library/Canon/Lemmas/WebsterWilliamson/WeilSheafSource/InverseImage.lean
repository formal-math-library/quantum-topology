import Canon.Lemmas.EtaleDuality.SectionCriterion
import Canon.Lemmas.WebsterWilliamson.Variety.Complexes
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.AffineMorphism
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.EtaleRestriction
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.ExtensionOfScalars

/-!
# Inverse images of sheaves over a finite field on the étale site

Let `X` be a separated scheme of finite type over a finite field `k`, and let `F` be an algebraic
extension of `k`. A system of sheaves on the lisse-étale site of `X` over `k` has an inverse image
over `F`, a Weil sheaf. On the étale sites of `X` and of its base change to `F`, this is the inverse
image of étale sheaves under the projection.

## Main definitions

* `WebsterWilliamson.SmallSite.toPush F K m`: the map from the restriction to `X` of a sheaf over
  `k` to the direct image of the restriction of its inverse image.

## Main results

* `WebsterWilliamson.SmallSite.map_toPush`: its values are the inverse images of sections.
* `WebsterWilliamson.SmallSite.isIso_toPush`: the restriction of the inverse image is the inverse
  image of the restriction.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type}
  [CommRing R]

section

variable {V : Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R)}
  {N : Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R)}

variable (V) in
/-- The sections over an affine étale scheme of the restriction to the étale site of `X`. -/
def varietySection (d : X.left.AffineEtale) : V.obj.obj (op ((schemeToLisse X).obj d)) ≅
    ((toVariety X R).obj V).obj.obj (op ((Scheme.AffineEtale.Spec _).obj d)) :=
  affineSection (((affineEtaleCongr (baseChangeSelf X)).sheafCongr _ _ _).inverse.obj
    ((toEtaleSite X k R).obj V)) d

variable (N) in
/-- The sections over an affine étale scheme of the restriction to the étale site of the base change
of `X`. -/
def etaleSection (c : (baseChange X F).AffineEtale) : N.obj.obj (op ((etaleToLisse X F).obj c)) ≅
    ((etaleModules X F R).obj N).obj.obj (op ((Scheme.AffineEtale.Spec _).obj c)) :=
  affineSection ((toEtaleSite X F R).obj N) c

theorem map_varietySection {d d' : X.left.AffineEtale} (e : d' ⟶ d)
    (s : V.obj.obj (op ((schemeToLisse X).obj d))) :
    ((toVariety X R).obj V).obj.map ((Scheme.AffineEtale.Spec _).map e).op
        ((varietySection V d).hom s) =
      (varietySection V d').hom (V.obj.map ((schemeToLisse X).map e).op s) :=
  map_affineSection (G := ((affineEtaleCongr (baseChangeSelf X)).sheafCongr _ _ _).inverse.obj
    ((toEtaleSite X k R).obj V)) e s

theorem map_etaleSection {c c' : (baseChange X F).AffineEtale} (a : c' ⟶ c)
    (s : N.obj.obj (op ((etaleToLisse X F).obj c))) :
    ((etaleModules X F R).obj N).obj.map ((Scheme.AffineEtale.Spec _).map a).op
        ((etaleSection N c).hom s) =
      (etaleSection N c').hom (N.obj.map ((etaleToLisse X F).map a).op s) :=
  map_affineSection (G := (toEtaleSite X F R).obj N) a s

end

variable [QuasiCompact X.hom]
  (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R)) (m : ℕ)

section

variable {c c' : (baseChange X F).AffineEtale} {d d' : X.left.AffineEtale}
  (b : (Scheme.AffineEtale.Spec _).obj c ⟶
    (baseChangeFst X F).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d))

/-- The inverse image of a section over an affine étale scheme `d` over `X`, as a section over an
affine étale scheme over the base change of `d`. -/
def etalePull : (K.obj (op m)).obj.obj (op ((schemeToLisse X).obj d)) ⟶
    ((etaleModules X F R).obj (levelImage F K m)).obj.obj
      (op ((Scheme.AffineEtale.Spec _).obj c)) :=
  ModuleCat.ofHom (QuotientStack.pullSection K m (chartToExtend b)) ≫
    (etaleSection (levelImage F K m) c).hom

theorem etalePull_apply (s : (K.obj (op m)).obj.obj (op ((schemeToLisse X).obj d))) :
    etalePull K m b s =
      (etaleSection _ c).hom (QuotientStack.pullSection K m (chartToExtend b) s) :=
  rfl

theorem map_etalePull (a : c' ⟶ c) (s : (K.obj (op m)).obj.obj (op ((schemeToLisse X).obj d))) :
    ((etaleModules X F R).obj (levelImage F K m)).obj.map ((Scheme.AffineEtale.Spec _).map a).op
      (etalePull K m b s) = etalePull K m ((Scheme.AffineEtale.Spec _).map a ≫ b) s := by
  rw [etalePull_apply, map_etaleSection, map_pullSection, map_comp_chartToExtend, etalePull_apply]

theorem etalePull_map (e : d ⟶ d') (s : (K.obj (op m)).obj.obj (op ((schemeToLisse X).obj d'))) :
    etalePull K m b ((K.obj (op m)).obj.map ((schemeToLisse X).map e).op s) = etalePull K m
      (b ≫ (baseChangeFst X F).etaleBaseChange.map ((Scheme.AffineEtale.Spec _).map e)) s := by
  rw [etalePull_apply, QuotientStack.pullSection_map, chartToExtend_comp_map, etalePull_apply]

end

variable (F) in
/-- Inverse images of sections give a map from the restriction to `X` of a sheaf over `k` to the
direct image of the restriction of its inverse image over `F`. -/
theorem exists_toPush : ∃ u : (toVariety X R).obj (K.obj (op m)) ⟶
    (EtaleSheaf.push R (baseChangeFst X F)).obj ((etaleModules X F R).obj (levelImage F K m)),
      ∀ {c : (baseChange X F).AffineEtale} {d : X.left.AffineEtale}
        (b : (Scheme.AffineEtale.Spec _).obj c ⟶
          (baseChangeFst X F).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d))
        (s : (K.obj (op m)).obj.obj (op ((schemeToLisse X).obj d))),
          ((etaleModules X F R).obj (levelImage F K m)).obj.map b.op
            (u.hom.app _ ((varietySection _ d).hom s)) = etalePull K m b s := by
  have : IsAffineHom (baseChangeFst X F) := MorphismProperty.pullback_fst _ _ inferInstance
  obtain ⟨u, hu⟩ := EtaleSheaf.exists_hom_push (g := baseChangeFst X F)
    (G := ((affineEtaleCongr (baseChangeSelf X)).sheafCongr _ _ _).inverse.obj
      ((toEtaleSite X k R).obj (K.obj (op m))))
    (H := (etaleModules X F R).obj (levelImage F K m))
    { app b := etalePull K m b.unop.hom
      naturality b b' f := ModuleCat.hom_ext (LinearMap.ext fun s ↦
        (etalePull_map K m b'.unop.hom f.unop.right s).trans
          ((congrArg (fun b ↦ etalePull K m b s) f.unop.w.symm).trans
            (map_etalePull K m b.unop.hom f.unop.left s).symm)) }
  exact ⟨u, fun {c d} b s ↦ hu ⟨c, d, b⟩ s⟩

variable (F) in
/-- The map from the restriction to `X` of a sheaf over `k` to the direct image of the restriction
of its inverse image over `F`. -/
def toPush : (toVariety X R).obj (K.obj (op m)) ⟶
    (EtaleSheaf.push R (baseChangeFst X F)).obj ((etaleModules X F R).obj (levelImage F K m)) :=
  (exists_toPush F K m).choose

/-- The values of this map are the inverse images of the sections. -/
theorem map_toPush {c : (baseChange X F).AffineEtale} {d : X.left.AffineEtale}
    (b : (Scheme.AffineEtale.Spec _).obj c ⟶
      (baseChangeFst X F).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d))
    (s : (K.obj (op m)).obj.obj (op ((schemeToLisse X).obj d))) :
    ((etaleModules X F R).obj (levelImage F K m)).obj.map b.op
      ((toPush F K m).hom.app _ ((varietySection _ d).hom s)) = etalePull K m b s :=
  (exists_toPush F K m).choose_spec b s

/-- Locally, every section of the restriction of the inverse image over `F` is the inverse image of
a section over an étale scheme over `X`. -/
theorem exists_etalePull_eq {T : (baseChange X F).AffineEtale}
    (t : ((etaleModules X F R).obj (levelImage F K m)).obj.obj
      (op ((Scheme.AffineEtale.Spec _).obj T))) (x : ((Scheme.AffineEtale.Spec _).obj T).left) :
    ∃ (S : (baseChange X F).AffineEtale) (a : S ⟶ T) (W : X.left.AffineEtale)
      (s : (K.obj (op m)).obj.obj (op ((schemeToLisse X).obj W)))
      (b : (Scheme.AffineEtale.Spec _).obj S ⟶
        (baseChangeFst X F).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj W)),
          x ∈ Set.range ((Scheme.AffineEtale.Spec _).map a).left ∧ etalePull K m b s =
            ((etaleModules X F R).obj (levelImage F K m)).obj.map
              ((Scheme.AffineEtale.Spec _).map a).op t := by
  let N := levelImage F K m
  let M := (etaleModules X F R).obj N
  let b₀ : (Scheme.AffineEtale.Spec _).obj T ⟶
      (baseChangeFst X F).etaleBaseChange.obj (Scheme.Etale.mk (𝟙 X.left)) :=
    MorphismProperty.Over.homMk (pullback.lift (T.hom ≫ baseChangeFst X F) T.hom
      (Category.comp_id _)) (pullback.lift_snd _ _ _)
  obtain ⟨c, a₀, d, -, e, ⟨y, rfl⟩, -⟩ := exists_affineEtale_etaleBaseChange b₀ x
  obtain ⟨a, rfl⟩ := (Scheme.AffineEtale.Spec _).map_surjective a₀
  let t' : N.obj.obj (op ((etaleToLisse X F).obj c)) :=
    (etaleSection N c).inv (M.obj.map ((Scheme.AffineEtale.Spec _).map a).op t)
  have ht' : (etaleSection N c).hom t' = M.obj.map ((Scheme.AffineEtale.Spec _).map a).op t :=
    congr($((etaleSection N c).inv_hom_id) _)
  obtain ⟨p, f, M₁, s, hf, hy, hs⟩ := exists_pullSection_eq (K := K) t' y
  obtain ⟨M₂, e₁, e₂, h₁, h₂⟩ :=
    Chart.Model.exists_toExtend_comp_eq m M₁.toExtend (f ≫ chartToExtend e)
  have he₂ : LisseEtale.IsEtale e₂ :=
    Chart.Model.isEtale_of_comp (h₂ ▸ hf.comp (isEtale_chartToExtend e))
  obtain ⟨S, g, i, -, hi⟩ := (isEtaleFibration_etaleToLisse X F).exists_lift f hf
  obtain ⟨W, -, j, -, -⟩ := (isEtaleFibration_schemeToLisse X).exists_lift e₂ he₂
  obtain ⟨b, hb⟩ := exists_chartToExtend_eq (i.hom ≫ M₂.toExtend ≫ (extendFunctor F).map j.inv)
  refine ⟨S, g ≫ a, W, (K.obj (op m)).obj.map (j.hom ≫ e₁).op s, b, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hy
    have h : specHom i.inv ≫ Spec.map (EtaleDuality.AffineEtale.ringMap g) = specHom f :=
      (congrArg (specHom i.inv ≫ ·) (specHom_map g)).symm.trans
        ((specHom_comp _ _).symm.trans (congrArg specHom ((Iso.inv_comp_eq i).2 hi)))
    exact ⟨specHom i.inv z, (congr(($((Scheme.AffineEtale.Spec _).map_comp g a)).left
      (specHom i.inv z))).trans congr(((Scheme.AffineEtale.Spec _).map a).left ($h z))⟩
  · have h : (i.hom ≫ M₂.toExtend ≫ (extendFunctor F).map j.inv) ≫
        (extendFunctor F).map (j.hom ≫ e₁) = i.hom ≫ M₁.toExtend := by
      rw [← h₁, Category.assoc, Category.assoc, ← Functor.map_comp, j.inv_hom_id_assoc]
    have h' : N.obj.map i.hom.op (N.obj.map f.op t') =
        N.obj.map ((etaleToLisse X F).map g).op t' := by
      rw [hi, sheaf_map_comp]
    rw [etalePull_apply, hb, QuotientStack.pullSection_map, h, ← map_pullSection, hs, h',
      ← map_etaleSection, ht', Functor.map_comp, op_comp, Functor.map_comp_apply]

/-- The restriction of the inverse image of a sheaf over `k` is the inverse image of the
restriction. -/
theorem isIso_toPush : IsIso (((EtaleSheaf.pullPushAdj R (baseChangeFst X F)).homEquiv _ _).symm
    (toPush F K m)) := by
  rw [EtaleSheaf.isIso_homEquiv_symm_iff]
  refine ⟨fun T t x ↦ ?_, fun W s w hw ↦ ?_⟩
  · obtain ⟨S, a, W, s, b, hx, h⟩ := exists_etalePull_eq K m t x
    exact ⟨S, a, W, (varietySection _ W).hom s, b, hx, (map_toPush K m b s).trans h⟩
  · obtain ⟨T, f, hf, x, rfl⟩ := hw
    obtain ⟨c, a, y, rfl⟩ := exists_affineEtale T x
    obtain ⟨s, rfl⟩ : ∃ s₀, (varietySection _ W).hom s₀ = s :=
      ⟨(varietySection _ W).inv s, congr($((varietySection _ W).inv_hom_id) s)⟩
    have h₀ : (etaleSection (levelImage F K m) c).hom
        (QuotientStack.pullSection K m (chartToExtend (a ≫ f)) s) = 0 := by
      rw [← etalePull_apply, ← map_toPush, op_comp, Functor.map_comp_apply]
      exact (congrArg _ hf).trans (map_zero _)
    have h₁ : QuotientStack.pullSection K m (chartToExtend (a ≫ f)) s = 0 :=
      (ConcreteCategory.bijective_of_isIso (etaleSection (levelImage F K m) c).hom).1
        (h₀.trans (map_zero _).symm)
    obtain ⟨r, e, he, ⟨z, hz⟩, h⟩ :=
      (vanishesAt_pullSection_iff (isEtale_chartToExtend (a ≫ f)) (T := y)).1
        ⟨_, 𝟙 _, .id, ⟨y, rfl⟩, by rw [h₁, map_zero]⟩
    obtain ⟨W', g, i, -, hg⟩ := (isEtaleFibration_schemeToLisse X).exists_lift e he
    refine ⟨_, (Scheme.AffineEtale.Spec _).map g, ?_, specHom i.inv z, ?_⟩
    · rw [map_varietySection, hg, sheaf_map_comp, h, map_zero, map_zero]
    · have h₂ : specHom i.inv ≫ ((Scheme.AffineEtale.Spec _).map g).left = specHom e :=
        (specHom_comp _ _).symm.trans (congrArg specHom ((Iso.inv_comp_eq i).2 hg))
      exact congr($h₂ z).trans (hz.trans congr($(specHom_toExtend (chartProj (a ≫ f)) _) y))

end WebsterWilliamson.SmallSite
