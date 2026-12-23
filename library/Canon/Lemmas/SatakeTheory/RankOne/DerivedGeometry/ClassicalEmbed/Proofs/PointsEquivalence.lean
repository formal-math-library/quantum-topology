import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsEquivalenceSegal
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsTransport
import Canon.Lemmas.InfinityCat.Proofs.SectionsCoverEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.OpenImmersion
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.Segal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.Proofs.OneComplexFamily

/-!
# Derived categories of schemes are the sections over their affine points

In every family of derived categories of quasi-coherent sheaves, transport from a quasi-compact
separated scheme to its affine points identifies the simplices over the scheme with the
coCartesian sections over the points. It is enough to see this over one point, where a finite
affine cover gives reflective parts of the affine points with initial centres, along whose tracks
pullback has fully faithful right adjoints with base change, and detects zero objects.

## Main results

* `DerivedGeometry.isEquivalence_toPointsSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- The morphism of schemes of an edge. -/
def edgeHom {a b : (nerve P.FullSubcategoryᵒᵖ) _⦋0⦌} (e : SSet.Edge a b) :
    (nerveEquiv b).unop.obj.left ⟶ (nerveEquiv a).unop.obj.left :=
  (nerve.homEquiv e).unop.hom.left

/-- The morphism of schemes of the edge of a morphism is that morphism. -/
theorem edgeHom_edgeMk {a b : P.FullSubcategoryᵒᵖ} (g : a ⟶ b) :
    edgeHom (nerve.edgeMk g) = g.unop.hom.left :=
  congrArg (fun f => f.unop.hom.left) (nerve.homEquiv_edgeMk g)

variable {M : SSet.{u + 1}} {E : SSet.{u + 1}} [S.IsSeparated] [CompactSpace S]
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)} [InnerFibration q]
  {θ : M ⟶ E} {p : M ⟶ nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ} [InnerFibration p]

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily (quasicompactSeparated S) L q) (hq : IsCoCartesianFibration q)
  (sq : IsPullback θ p q (operatorBase.atOne (quasicompactSeparated S)))

include h hq sq in
/-- Pullback along an affine open immersion has a fully faithful right adjoint, which commutes
with base change. -/
theorem exists_adjunction_openImmersion
    {s t : (nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ) _⦋0⦌} (e : SSet.Edge s t)
    (he : IsOpenImmersion (edgeHom e)) (he' : IsAffineHom (edgeHom e)) :
    ∃ (T : fibreCategory p s ⟶ fibreCategory p t) (R : fibreCategory p t ⟶ fibreCategory p s)
      (adj : InfinityCat.Adjunction T R), IsAssociatedFunctor p e T.hom ∧
      IsIso adj.homotopyCategoryAdjunction.counit ∧
      ∀ {y z : (nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ) _⦋0⦌} (f : SSet.Edge s y)
        (a : SSet.Edge y z) (b : SSet.Edge t z), IsOpenImmersion (edgeHom a) →
        IsAffineHom (edgeHom a) → IsPullback (edgeHom a) (edgeHom b) (edgeHom f) (edgeHom e) →
        ∃ (T' : fibreCategory p y ⟶ fibreCategory p z) (R' : fibreCategory p z ⟶ fibreCategory p y)
          (adj' : InfinityCat.Adjunction T' R'), IsAssociatedFunctor p a T'.hom ∧
          IsIso adj'.homotopyCategoryAdjunction.counit ∧
          ∀ (Tf : (fibre p s : SSet.{u + 1}) ⟶ fibre p y), IsAssociatedFunctor p f Tf →
            ∀ M, ∃ N, Nonempty (hoObj (Tf.app _ (R.hom.app _ M)) ≅ hoObj (R'.hom.app _ N)) := by
  have hp := hq.of_isPullback sq
  obtain ⟨X, rfl⟩ : ∃ X, nerveEquiv.symm X = s := ⟨_, nerveEquiv.symm_apply_apply s⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, nerveEquiv.symm Y = t := ⟨_, nerveEquiv.symm_apply_apply t⟩
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  rw [edgeHom_edgeMk] at he he'
  have : IsOpenImmersion g.unop.hom.left := he
  have : IsAffineHom g.unop.hom.left := he'
  have hedge : ∀ {A B : (quasicompactSeparated S).FullSubcategoryᵒᵖ} (g : A ⟶ B),
      (nerve.edgeMk g).map (operatorBase.atOne (quasicompactSeparated S)) =
        operatorBase.edge g.unop (𝟙 (FinPtd.of 1)) := fun g =>
    SSet.Edge.ext (operatorBase.atOne_app_edge g.unop)
  obtain ⟨F, R₀, hF, ⟨adj⟩⟩ := h.exists_derivedPullback_adjunction hq g.unop
  obtain ⟨T, R, adjT, hT, hR, hc⟩ := exists_adjunction_of_isPullback sq (nerve.edgeMk g)
    (T := F) (R := R₀) adj (hedge g ▸ hF)
  refine ⟨T, R, adjT, hT, hc (IsFamilyPullback.isIso_counit h hF adj),
    fun {y z} f a b ha ha' hsq => ?_⟩
  obtain ⟨X', rfl⟩ : ∃ X, nerveEquiv.symm X = y := ⟨_, nerveEquiv.symm_apply_apply y⟩
  obtain ⟨Y', rfl⟩ : ∃ X, nerveEquiv.symm X = z := ⟨_, nerveEquiv.symm_apply_apply z⟩
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨g', rfl⟩ := nerve.edgeMk_surjective a
  obtain ⟨f', rfl⟩ := nerve.edgeMk_surjective b
  rw [edgeHom_edgeMk] at ha ha'
  have : IsOpenImmersion g'.unop.hom.left := ha
  have : IsAffineHom g'.unop.hom.left := ha'
  rw [edgeHom_edgeMk, edgeHom_edgeMk, edgeHom_edgeMk, edgeHom_edgeMk] at hsq
  obtain ⟨F', R₀', hF', ⟨adj'⟩⟩ := h.exists_derivedPullback_adjunction hq g'.unop
  obtain ⟨T', R', adjT', hT', hR', hc'⟩ := exists_adjunction_of_isPullback sq (nerve.edgeMk g')
    (T := F') (R := R₀') adj' (hedge g' ▸ hF')
  refine ⟨T', R', adjT', hT', hc' (IsFamilyPullback.isIso_counit h hF' adj'), fun Tf hTf M => ?_⟩
  obtain ⟨Ff, -, hFf, -⟩ := h.exists_derivedPullback_adjunction hq f.unop
  have hn := hTf.areNaturallyEquivalent hp rfl
    (IsAssociatedFunctor.of_isPullback sq (nerve.edgeMk f) (F := Ff.hom) (hedge f ▸ hFf))
  let eX := fibreIsoOfIsPullback sq (nerveEquiv.symm X)
  let eY := fibreIsoOfIsPullback sq (nerveEquiv.symm Y)
  let eX' := fibreIsoOfIsPullback sq (nerveEquiv.symm X')
  let eY' := fibreIsoOfIsPullback sq (nerveEquiv.symm Y')
  obtain ⟨N, ⟨i⟩⟩ := IsFamilyPullback.exists_hoObj_iso_baseChange h (f := g.unop) (g := f.unop)
    (f' := g'.unop) (g' := f'.unop) hsq hF hFf hF' adj adj' (eY.hom.app _ M)
  obtain ⟨N', rfl⟩ : ∃ N', eY'.hom.app _ N' = N :=
    ⟨eY'.inv.app _ N, ConcreteCategory.congr_hom (NatTrans.congr_app eY'.inv_hom_id _) N⟩
  refine ⟨N', ?_⟩
  have : Quasicategory (fibre p (nerveEquiv.symm X) : SSet.{u + 1}) := quasicategory_fibre p _
  have : Quasicategory (fibre p (nerveEquiv.symm X') : SSet.{u + 1}) := quasicategory_fibre p _
  have : Quasicategory (fibre p (nerveEquiv.symm Y) : SSet.{u + 1}) := quasicategory_fibre p _
  have : Quasicategory (fibre p (nerveEquiv.symm Y') : SSet.{u + 1}) := quasicategory_fibre p _
  have := (fibreCategory p (nerveEquiv.symm Y)).property
  have := (fibreCategory p (nerveEquiv.symm Y')).property
  have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso eX'.hom)
  have i₁ : hoObj ((R.hom ≫ eX.hom).app _ M) ≅ hoObj (R₀.hom.app _ (eY.hom.app _ M)) :=
    hR.nonempty_iso_hoFunctor.some.app (hoObj M)
  have i₂ : hoObj ((R'.hom ≫ eX'.hom).app _ N') ≅ hoObj (R₀'.hom.app _ (eY'.hom.app _ N')) :=
    hR'.nonempty_iso_hoFunctor.some.app (hoObj N')
  have i₀ := hn.nonempty_iso_hoFunctor.some.app (hoObj (R.hom.app _ M))
  have i₃ : hoObj (eX'.hom.app _ (Tf.app _ (R.hom.app _ M))) ≅
      hoObj (Ff.hom.app _ (eX.hom.app _ (R.hom.app _ M))) :=
    (hoFunctor.map eX'.hom).toFunctor.mapIso i₀ ≪≫ eqToIso (congrArg hoObj
      (ConcreteCategory.congr_hom (NatTrans.congr_app eX'.inv_hom_id _) _))
  exact ⟨(hoFunctor.map eX'.hom).toFunctor.preimageIso
    (i₃ ≪≫ (hoFunctor.map Ff.hom).toFunctor.mapIso i₁ ≪≫ i ≪≫ i₂.symm)⟩

include h hq sq in
/-- A finite family of affine open immersions that covers detects zero objects. -/
theorem isZero_of_openImmersions {ι : Type*}
    {s : (nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ) _⦋0⦌}
    {t : ι → (nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ) _⦋0⦌}
    (e : ∀ i, SSet.Edge s (t i)) (ho : ∀ i, IsOpenImmersion (edgeHom (e i)))
    (hcov : ∀ a, ∃ i, a ∈ Set.range (edgeHom (e i)))
    (x : (fibre p s : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ i, ∃ T, IsAssociatedFunctor p (e i) T ∧ IsZero (hoObj (T.app _ x))) :
    IsZero (hoObj x) := by
  have hp := hq.of_isPullback sq
  obtain ⟨X, rfl⟩ : ∃ X, nerveEquiv.symm X = s := ⟨_, nerveEquiv.symm_apply_apply s⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : ι → (quasicompactSeparated S).FullSubcategoryᵒᵖ,
      (fun i => nerveEquiv.symm (Y i)) = t :=
    ⟨fun i => nerveEquiv (t i), funext fun i => nerveEquiv.symm_apply_apply (t i)⟩
  choose g hg using fun i => nerve.edgeMk_surjective (e i)
  obtain rfl : (fun i => nerve.edgeMk (g i)) = e := funext hg
  simp only [edgeHom_edgeMk] at ho hcov
  have : Quasicategory (fibre p (nerveEquiv.symm X) : SSet.{u + 1}) := quasicategory_fibre p _
  let eX := fibreIsoOfIsPullback sq (nerveEquiv.symm X)
  have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso eX.hom)
  suffices hX : IsZero (hoObj (eX.hom.app _ x)) from
    have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso eX.inv)
    IsZero.of_iso (isZero_obj_of_isEquivalence (hoFunctor.map eX.inv).toFunctor hX)
      (eqToIso (congrArg hoObj
        (ConcreteCategory.congr_hom (NatTrans.congr_app eX.hom_inv_id (op ⦋0⦌)) x).symm :))
  choose F R hF _ using fun i => h.exists_derivedPullback_adjunction hq (g i).unop
  have : ∀ i, IsOpenImmersion (g i).unop.hom.left := fun i => ho i
  refine IsFamilyPullback.isZero_of_cover h (U := fun i => (Y i).unop) (fun i => (g i).unop)
    hcov (T := fun i => (F i).hom) hF _ fun i => ?_
  obtain ⟨T, hT, hTx⟩ := hx i
  have : Quasicategory (fibre p (nerveEquiv.symm (Y i)) : SSet.{u + 1}) :=
    quasicategory_fibre p _
  let eY := fibreIsoOfIsPullback sq (nerveEquiv.symm (Y i))
  have hedge : (nerve.edgeMk (g i)).map (operatorBase.atOne (quasicompactSeparated S)) =
      operatorBase.edge (g i).unop (𝟙 (FinPtd.of 1)) :=
    SSet.Edge.ext (operatorBase.atOne_app_edge (g i).unop)
  have hn := hT.areNaturallyEquivalent hp rfl
    (IsAssociatedFunctor.of_isPullback sq (nerve.edgeMk (g i)) (F := (F i).hom) (hedge ▸ hF i))
  have := (fibreCategory q ((operatorBase.atOne (quasicompactSeparated S)).app (op ⦋0⦌)
    (nerveEquiv.symm (Y i)))).property
  have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso eY.hom)
  have hz : IsZero (hoObj (eY.hom.app _ (eY.inv.app _ ((F i).hom.app _ (eX.hom.app _ x))))) :=
    isZero_obj_of_isEquivalence (hoFunctor.map eY.hom).toFunctor
      (IsZero.of_iso hTx (hn.nonempty_iso_hoFunctor.some.app (hoObj x)).symm)
  exact IsZero.of_iso hz (eqToIso (congrArg hoObj
    (ConcreteCategory.congr_hom (NatTrans.congr_app eY.inv_hom_id _) _)).symm)

end IsDerivedQCohFamily

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of schemes of the edge to an affine point is the point. -/
theorem edgeHom_affinePointEdge {X : (qcsSchemes k).FullSubcategory} (y : AffinePoints X) :
    Scheme.edgeHom (affinePointEdge X (nerveEquiv.symm y)) = affinePointHom y := by
  simp only [Scheme.edgeHom, affinePointEdge, nerve.homEquiv]
  rfl

/-- The map of schemes of a morphism of affine points is its map of spectra. -/
theorem edgeHom_map_pointsToAffines {X : (qcsSchemes k).FullSubcategory} {y z : AffinePoints X}
    (η : y ⟶ z) :
    Scheme.edgeHom ((nerve.edgeMk η).map (nerveMap (pointsToAffines X))) = affinePointMap η :=
  congrArg (fun f => f.unop.hom.left) (nerve.homEquiv_edgeMk_map_nerveMap η (pointsToAffines X))

variable {E : SSet.{u + 1}} {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}
  {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}

/-- **The derived category of a scheme is that of coCartesian families over its affine
points.** -/
theorem isEquivalence_toPointsSections
    (hL : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q) (hq : IsCoCartesianFibration q)
    {X : (qcsSchemes k).FullSubcategory}
    {G : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (coCartesianSections q (pointsBase X) : SSet.{u + 1})}
    {h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      (Scheme.schemeFibre q X : SSet.{u + 1})) ⊗ Δ[1] ⟶ E}
    (hG : familyOf G = ι₁ ≫ h)
    (hh₀ : ι₀ ≫ h = snd _ _ ≫ (Scheme.schemeFibre q X).ι)
    (hh : h ≫ q = (_ ◁ Scheme.schemeFibreProj q X) ▷ Δ[1] ≫ pointsHomotopy X)
    (hhe : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) :
    InfinityCat.IsEquivalence G := by
  have := hq.1
  refine isEquivalence_toPointsSections_of_underlying hq
    (fun X => hL.isSymmetricMonoidal_schemeFibreProj X) hG hh₀ hhe
    (toPointsSections_comp_proj hG hh) ?_
  let P := qcsSchemes k
  let j := Scheme.operatorBase.atOne P
  let p := pullback.snd q j
  have sq : IsPullback (pullback.fst q j) p q j := IsPullback.of_hasPullback q j
  have hp := hq.of_isPullback sq
  have := hp.1
  have : Quasicategory (nerve P.FullSubcategoryᵒᵖ) :=
    inferInstanceAs (Quasicategory (nerve (qcsSchemes k).FullSubcategoryᵒᵖ))
  let v := nerveMap (pointsToAffines X)
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_pointsTransport hq sq hG hh₀ hh hhe
    (toPointsSections_comp_proj hG hh)
  refine hΦG ?_
  have := X.property.1
  have := X.property.2
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨n, U, hU, hUc⟩ := Scheme.exists_finite_affine_cover X.obj.left
  choose u _ hopen hrange _ hu hinit using fun i => exists_initial_pointsIn (hU i)
  have := hopen
  choose r H h₀ h₁ hA hinv z η g _ htrack hsq hηo hηa using fun i =>
    exists_deformation_pointsIn (hU i) (u i) (hrange i)
  have hpu : ∀ i, IsAffineHom (affinePointHom (u i)) := fun i =>
    have : IsAffineHom (affinePointHom (u i) ≫ X.obj.hom) := isAffineHom_of_isAffine _
    IsAffineHom.of_comp _ X.obj.hom
  have heu : ∀ i, IsOpenImmersion (Scheme.edgeHom (affinePointEdge X (nerveEquiv.symm (u i)))) ∧
      IsAffineHom (Scheme.edgeHom (affinePointEdge X (nerveEquiv.symm (u i)))) := fun i => by
    rw [edgeHom_affinePointEdge]
    exact ⟨hopen i, hpu i⟩
  -- the edge of a track
  have htrack' : ∀ i {y b : (nerve (AffinePoints X)) _⦋0⦌} (τ : SSet.Edge y b),
      τ.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫ H i) →
      ∃ (w : SSet.Edge (v.app _ (nerveEquiv.symm (u i))) (v.app _ b)),
        IsOpenImmersion (Scheme.edgeHom (τ.map v)) ∧ IsAffineHom (Scheme.edgeHom (τ.map v)) ∧
        IsPullback (Scheme.edgeHom (τ.map v)) (Scheme.edgeHom w)
          (Scheme.edgeHom (affinePointEdge X y))
          (Scheme.edgeHom (affinePointEdge X (nerveEquiv.symm (u i)))) := by
    intro i y b τ hτ
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨η', rfl⟩ := nerve.edgeMk_surjective τ
    have he : ComposableArrows.mk₁ η' = ComposableArrows.mk₁ (η i y) := hτ.trans (htrack i y)
    have ha : Arrow.mk η' = Arrow.mk (η i y) := ComposableArrows.arrowEquiv.symm.injective he
    obtain rfl : b = z i y := congrArg (fun a => Comma.right a) ha
    obtain rfl : η' = η i y := Arrow.mk_injective _ _ ha
    refine ⟨(nerve.edgeMk (g i y)).map v, ?_⟩
    rw [edgeHom_map_pointsToAffines, edgeHom_map_pointsToAffines, edgeHom_affinePointEdge,
      edgeHom_affinePointEdge]
    exact ⟨hηo i y, hηa i y, hsq i y⟩
  have hτ : ∀ i y, ∃ τ : SSet.Edge y ((pointsInNerve X (U i)).ι.app _ ((r i).app _ y)),
      τ.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫ H i) :=
    fun i y => by
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫ H i))
      ?_ ?_, rfl⟩
    · refine (δ_yonedaEquiv_eq_app _ 1).trans ((congrArg ((H i).app _) ?_).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ i) (op ⦋0⦌)) y))
      exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl)
        (InfinityCat.const_app_vertex (X := Δ[1]) y _)
    · refine (δ_yonedaEquiv_eq_app _ 0).trans ((congrArg ((H i).app _) ?_).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ i) (op ⦋0⦌)) y))
      exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl)
        (InfinityCat.const_app_vertex (X := Δ[1]) y _)
  refine MarkedPair.isEquivalence_of_reflective_cover.{u} hp
    (hL.isStableCategory_fibre_atOne sq) (fun s K hK => hL.hasColimitsOfShape_fibre_atOne sq s hK)
    (fun f => hL.exists_adjunction_fibre_atOne sq hq f) Φ (affinePointEdge X) hΦ
    (fun i => pointsInNerve X (U i)) r H h₀ h₁ hA hinv
    (fun i => ⟨nerveEquiv.symm (u i), hu i⟩) hinit (fun i => ?_) (fun x hx => ?_)
    (fun y x hx => ?_)
  · obtain ⟨T, R, adj, hT, hc, hbc'⟩ := hL.exists_adjunction_openImmersion hq sq
      (affinePointEdge X (nerveEquiv.symm (u i))) (heu i).1 (heu i).2
    refine ⟨T, R, adj, hT, hc, fun y τ' hτ' => ?_⟩
    obtain ⟨w, ho, ha, hsq'⟩ := htrack' i τ' hτ'
    obtain ⟨T', R', adj', hT', hc', hN⟩ := hbc' (affinePointEdge X y) (τ'.map v) w ho ha hsq'
    exact ⟨T', R', adj', hT', hc', fun M => hN _ (hΦ y) M⟩
  · refine hL.isZero_of_openImmersions hq sq
      (fun i => affinePointEdge X (nerveEquiv.symm (u i))) (fun i => (heu i).1)
      (fun a => ?_) x fun i => ⟨_, hΦ _, hx i⟩
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      (hUc ▸ TopologicalSpace.Opens.mem_top a : a ∈ ⨆ i, U i)
    refine ⟨i, ?_⟩
    rw [edgeHom_affinePointEdge]
    exact (hrange i).symm ▸ hi
  · choose τ hτe using fun i => hτ i y
    have htr := fun i => htrack' i (τ i) (hτe i)
    choose w ho ha hsq' using htr
    refine hL.isZero_of_openImmersions hq sq (fun i => (τ i).map v) ho
      (fun a => ?_) x fun i => ?_
    · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
        (hUc ▸ TopologicalSpace.Opens.mem_top (Scheme.edgeHom (affinePointEdge X y) a) :
          Scheme.edgeHom (affinePointEdge X y) a ∈ ⨆ i, U i)
      have hi' : Scheme.edgeHom (affinePointEdge X y) a ∈
          Set.range (Scheme.edgeHom (affinePointEdge X (nerveEquiv.symm (u i)))) := by
        rw [edgeHom_affinePointEdge]
        exact (Set.ext_iff.1 (hrange i) _).2 hi
      obtain ⟨b, hb⟩ := hi'
      obtain ⟨c, hc, -⟩ := Scheme.exists_preimage_of_isPullback (hsq' i) a b hb.symm
      exact ⟨i, c, hc⟩
    · obtain ⟨T', R', hT', -⟩ := hL.exists_adjunction_fibre_atOne sq hq ((τ i).map v)
      exact ⟨T'.hom, hT', hx i (τ i) (hτe i) T'.hom hT'⟩

end SatakeTheory.RankOne.DerivedGeometry
