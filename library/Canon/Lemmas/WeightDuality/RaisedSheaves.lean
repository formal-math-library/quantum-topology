import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.InducedSheaves
import Canon.Lemmas.WeightDuality.LevelSites
import Canon.Lemmas.WeightDuality.Levels
import Canon.Lemmas.WeightDuality.SmallMaps

/-!
# Sheaves with raised levels on small étale sites

If the level `j` of a sheaf on the charts of a quotient stack is compatible with inverse images,
then the sheaf whose levels below `j` are replaced by `j` comes from the small étale sites of the
schemes of level `i ≤ j`. So the maps from such a complex to another one vanish near a point, if
they do so on the small étale sites of the étale neighbourhoods of the point.

## Main results

* `WeightDuality.isInducedOver_homology_raisedLevels`
* `WeightDuality.locallyOrthogonal_raisedLevels`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory WebsterWilliamson
open QuotientStack LisseEtale EtaleDuality

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace WeightDuality

section

variable {B C D : Type 1} [Category.{0} B] [Category.{0} C] [Category.{0} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {v : C ⥤ D} [v.IsContinuous J K]
  {R : Type} [CommRing R] {N N' : Sheaf K (ModuleCat.{0} R)}

/-- A sheaf comes from a smaller site, if it comes from a site in between and its restriction to
this site comes from the smaller one. -/
theorem IsInducedOver.comp {w : B ⥤ C} {b : B} (h : IsInducedOver v (w.obj b) N)
    (h' : IsInducedOver w b ((siteRestriction J K v R).obj N)) : IsInducedOver (w ⋙ v) b N :=
  fun I ↦ (h' ((siteRestriction J K v R).obj I)).comp (h I)

omit [v.IsContinuous J K] in
theorem IsInducedOver.of_iso {c : C} (e : N ≅ N') (h : IsInducedOver v c N) :
    IsInducedOver v c N' := fun I ↦ by
  let i := (sheafToPresheaf _ _).mapIso e
  let E := (Functor.isoWhiskerLeft (Over.forget (v.obj c)).op i).homFromEquiv
    (Z := (Over.forget (v.obj c)).op ⋙ I.obj)
  let E' := (Functor.isoWhiskerLeft ((Over.forget c).op ⋙ v.op) i).homFromEquiv
    (Z := (Over.forget c).op ⋙ v.op ⋙ I.obj)
  refine (congrArg Function.Bijective (funext fun β ↦ ?_)).mp
    (E'.bijective.comp ((h I).comp E.symm.bijective))
  exact Iso.inv_hom_id_assoc (Functor.isoWhiskerLeft ((Over.forget c).op ⋙ v.op) i)
    (restrictOver β)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {i j : ℕ} (h : i ≤ j) {R : Type} [CommRing R]

/-- A change of levels, followed by another one. -/
theorem chartLevelMap_levelMap {p q : Chart S F} (f : p ⟶ q) {i j m n : ℕ} (h : i ≤ j)
    (h' : m ≤ n) : Chart.levelMap (Chart.levelMap f h) h' = Chart.levelMap f h' := by
  let g := Chart.levelMap f h
  refine Chart.Hom.ext (AlgHom.ext fun a ↦ ?_) ?_ ?_
  · exact (DFunLike.congr_fun (Chart.algHom_levelMap g h') a).trans
      ((DFunLike.congr_fun (Chart.algHom_levelMap f h) a).trans
        (DFunLike.congr_fun (Chart.algHom_levelMap f h') a).symm)
  · exact (Chart.power_levelMap g h').trans
      ((Chart.power_levelMap f h).trans (Chart.power_levelMap f h').symm)
  · exact (Chart.translation_levelMap g h').trans
      ((Chart.translation_levelMap f h).trans (Chart.translation_levelMap f h').symm)

include h in
theorem isIso_raisedLevels_map_raise (K : Charts.WeilSheaf S F R) (q : Chart S F)
    (hq : q.level ≤ i) : IsIso (((raisedLevels j R).obj K).obj.map (q.raise hq).op) := by
  have h₁ : max q.level j = max i j := (max_eq_right (hq.trans h)).trans (max_eq_right h).symm
  have : IsIso (K.obj.map (Chart.levelMap (𝟙 q) h₁.le).op) :=
    have := isIso_levelMap_id (p := q) h₁
    K.obj.map_isIso _
  exact (congrArg (fun f ↦ IsIso (K.obj.map f.op)) (chartLevelMap_levelMap (𝟙 q) hq h₁.le)).mpr this

variable (S F) in
/-- The schemes of level `i`, with the levels raised to `j`. -/
def chartsRaiseIso : charts S F i ⋙ changeLevel S F (raiseLevel j) ≅ charts S F j :=
  NatIso.ofComponents (fun p ↦ @asIso _ _ _ _
    (Chart.levelMap (𝟙 (p.toChart i)) (max_eq_right h).le) (isIso_levelMap_id (max_eq_right h)))
    fun {p q} f ↦ by
      let f' := chartMap f (le_refl i)
      have h₀ : Chart.levelMap f' (le_refl j) = chartMap f (le_refl j) := levelMap_chartMap ..
      have h₁ := Chart.levelMap_comp f' (𝟙 _) (le_refl (max i j)) (max_eq_right h).le
      have h₂ := Chart.levelMap_comp (𝟙 _) f' (max_eq_right h).le (le_refl j)
      rw [Category.comp_id] at h₁
      rw [Category.id_comp, h₀] at h₂
      exact h₁.trans h₂.symm

variable (R) in
/-- The restriction of the sheaves with raised levels to small étale sites. -/
def raisedToSmallIso (p : LisseEtale S F) : raisedLevels j R ⋙ toSmall p i R ≅ toSmall p j R :=
  let J := Scheme.AffineEtale.topology p.spectrum
  let J' := etaleTopology S F
  let e : siteRestriction J' J' (changeLevel S F (raiseLevel j)) R ⋙
      siteRestriction J J' (smallCharts p i) R ≅ siteRestriction J J' (smallCharts p j) R :=
    Functor.sheafPushforwardContinuousComp' (F := smallCharts p i) (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (smallToLisse p) (chartsRaiseIso S F h)) _ _ _ _
  Functor.isoWhiskerRight e (Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).functor

include h in
/-- If the level `j` of a sheaf is compatible with inverse images, then the sheaf with raised levels
comes from the small étale sites. -/
theorem isInducedOver_raisedLevels {K : Charts.WeilSheaf S F R}
    (hK : IsCartesian S F R (levelSheaf K j)) {p : LisseEtale S F} (c : p.spectrum.AffineEtale) :
    IsInducedOver (smallCharts p i) c ((raisedLevels j R).obj K) :=
  .comp (isInducedOver_charts (isIso_raisedLevels_map_raise h K)) (.of_iso
    ((Functor.sheafPushforwardContinuousComp' (chartsRaiseIso S F h) (ModuleCat.{0} R)
      (lisseEtaleTopology S F) (etaleTopology S F) (etaleTopology S F)).symm.app K)
        (hK.isInducedOver c))

include h in
/-- The same for the cohomology of a complex. -/
theorem isInducedOver_homology_raisedLevels {N : Plus (Charts.WeilSheaf S F R)}
    (hN : ∀ n, IsCartesian S F R (levelSheaf ((Plus.homologyFunctor _ n).obj N) j))
    {p : LisseEtale S F} (n : ℤ) (c : p.spectrum.AffineEtale) :
    IsInducedOver (smallCharts p i) c
      ((Plus.homologyFunctor _ n).obj ((raisedLevels j R).mapDerivedPlus.obj N)) :=
  .of_iso (((raisedLevels j R).mapDerivedPlusHomologyIso n).symm.app N)
    (isInducedOver_raisedLevels h (hN n) c)

include h in
/-- The maps from a complex with raised levels vanish near a point, if they do so on the small étale
sites. -/
theorem locallyOrthogonal_raisedLevels [IsAlgClosure k F] {N M : Plus (Charts.WeilSheaf S F R)}
    (hN : ∀ n, IsCartesian S F R (levelSheaf ((Plus.homologyFunctor _ n).obj N) j))
    {P : GeometricPoint S F} (hM : ∀ Q : GeometricPoint S F, (Q ⟶ P) →
      EtaleComplex.leftOrthogonal (X := Q.scheme.spectrum) Q.prime
        ((toSmall Q.scheme i R).mapDerivedPlus.obj M)
          ((toSmall Q.scheme j R).mapDerivedPlus.obj N)) :
    locallyOrthogonal (levelRestriction i R (Over.forget P ⋙ GeometricPoint.forget)) M
      ((raisedLevels j R).mapDerivedPlus.obj N) := fun n Q f ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let T := toSmall Q.left.scheme i R
  let e : T.mapDerivedPlus.obj ((raisedLevels j R).mapDerivedPlus.obj N) ≅
      (toSmall Q.left.scheme j R).mapDerivedPlus.obj N :=
    ((raisedLevels j R).mapDerivedPlusComp T).symm.app N ≪≫
      (NatIso.mapDerivedPlus (raisedToSmallIso h R Q.left.scheme)).app N
  obtain ⟨q, a, ha, ⟨T, hT⟩, h⟩ := exists_isEtale_comp_eq_zero
    (isInducedOver_homology_raisedLevels h hN)
    (((hM Q.left Q.hom n).of_iso_left e.symm).of_iso_right
      ((T.mapDerivedPlus.commShiftIso n).symm.app M)) f
  obtain ⟨Q', b, c, e, -⟩ := Q.left.exists_lift (𝟙 _) ha T hT.symm
  refine ⟨Over.mk (b ≫ Q.hom), Over.homMk b, ?_⟩
  have h₁ : (charts S F i).map b.1 = (charts S F i).map c ≫ chartMap a (le_refl i) :=
    (congrArg (charts S F i).map ((Category.comp_id _).symm.trans e)).trans
      ((charts S F i).map_comp c a)
  have h₂ := congr_app ((congrArg (derivedRestriction (etaleTopology S F) R).map h₁).trans
    ((derivedRestriction _ R).map_comp _ _)) ((raisedLevels j R).mapDerivedPlus.obj N)
  exact (congrArg (· ≫ f) h₂).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans comp_zero))

end WeightDuality
