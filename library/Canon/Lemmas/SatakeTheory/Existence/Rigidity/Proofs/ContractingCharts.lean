import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalPointMap
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.SmoothCharts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.ChartArrows
import Mathlib.RingTheory.Smooth.Flat

/-!
# Spaces of maps of crystals over affine schemes that contract to smooth ones

On an affine scheme that contracts to a smooth one over a smooth base, crystals that come from the
base have the spaces of maps that they have on the smooth one.  So those from the structure sheaf to
a crystal in positive degrees, or in non-negative degrees and supported on a smooth divisor of the
base, are contractible.

## Main definitions and results

* `SatakeTheory.chartsVanish_underlyingPullback`: flat pullback keeps the degrees of a crystal;
* `SatakeTheory.HasContractibleMaps`: spaces of maps that are contractible on all smooth schemes over
  the base;
* `SatakeTheory.hasContractibleMaps_of_isZero`, `SatakeTheory.hasContractibleMaps_of_pos`: examples;
* `SatakeTheory.HasContractibleMaps.trivialFibrations`: they are so on schemes that contract to smooth
  ones.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement (schemeDeRham)
open LanglandsTheory (CrystalPoint)
open LanglandsTheory.CrystalPoint
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Flat pullback keeps the degrees where a crystal vanishes at the smooth charts.** -/
theorem chartsVanish_underlyingPullback {A B : CommAlgCat.{u} k} [Algebra.Smooth k A] (f : A ⟶ B)
    (hf : f.hom.toRingHom.Flat) {F : (QCoh (schemeDeRham (specOver A)) : SSet.{u + 1}) _⦋0⦌}
    {n : ℤ} (h : ChartsVanish (X := specOver A) F n) :
    ChartsVanish (X := specOver B) ((underlyingPullback (specDeRhamMap f)).app _ F) n := by
  have : IsReduced A := Algebra.Smooth.isReduced_of_field k
  let S := Scheme.schemePoints (CommRingCat.of k)
  let π := (CommAlgCat.toReduction k).app A
  have hπ : Function.Bijective π.hom :=
    ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical A))).2
      (Ideal.mk_ker.trans (nilradical_eq_zero A)), Ideal.Quotient.mk_surjective⟩
  have : IsIso π := (ConcreteCategory.isIso_iff_bijective π).2 hπ
  let a := HeckeUnit.reductionPoint (G := S.obj (specOver A)) (O := A) (𝟙 (specOver A))
  have ha : a = (ofReductionPoint (specOver A)).obj
      ⟨⟨A, inferInstanceAs (Algebra.FiniteType k A)⟩, (S.obj (specOver A)).map π (𝟙 _)⟩ :=
    congrArg (fun x => (⟨A, Functor.elementsMk (S.obj (specOver A)) ((resolvedReduction k).obj A) x,
      rfl⟩ : CrystalPoint (schemePrestack (specOver A)))) (Functor.map_comp_apply _ _ _ _)
  have hv : ∀ i, ((valueTuple (schemePrestack (specOver A)).deRham F (dgPoint a)).obj
      i).toDGModule.HomologyVanishes n := by
    rw [ha]
    refine h _ (inferInstanceAs (Algebra.Smooth k A)) ?_
    change IsOpenImmersion (((algSpec (CommRingCat.of k)).map π.op).left ≫ 𝟙 _)
    have : IsIso ((algSpec (CommRingCat.of k)).map π.op).left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map π.op)))
    infer_instance
  intro d hs hd
  refine HeckeUnit.homologyVanishes_chart (𝟙 (specOver B)) ?_ hs hd
  refine homologyVanishes_pullback_deRhamMap _ ?_
  obtain ⟨φ, hφ⟩ := HeckeUnit.exists_arrow_reductionPoint (G := S.obj (specOver A))
    (η₀ := 𝟙 (specOver A)) f (x := (S.obj (specOver A)).map (f ≫ (CommAlgCat.toReduction k).app B)
      (𝟙 (specOver A))) rfl
  have H := homologyVanishes_of_flatEdge F ((nerve.edgeMk φ).map (toDgPoints _))
    (R := resolvedObj k A) (S := resolvedObj k B)
    (φ := resolutionMap ((degreeZeroAlgebras k).map φ.alg)) (isFlatMap_resolvedObj φ.alg
      ((congrArg (fun g : A ⟶ B => g.hom.toRingHom.Flat) hφ).mpr hf))
    (algebra_edgeMk φ) hv
  have hb : (mapPoints (ClassicalPrestack.ofFunctorMap
      (S.map ((algSpec (CommRingCat.of k)).map f.op)))).obj
        (HeckeUnit.reductionPoint (G := S.obj (specOver B)) (O := B) (𝟙 (specOver B))) =
      ⟨B, Functor.elementsMk (S.obj (specOver A)) ((resolvedReduction k).obj B)
        ((S.obj (specOver A)).map ((resolvedReductionIso k).inv.app B)
          ((S.obj (specOver A)).map (f ≫ (CommAlgCat.toReduction k).app B) (𝟙 _))), rfl⟩ := by
    refine congrArg (fun x => (⟨B, Functor.elementsMk (S.obj (specOver A))
      ((resolvedReduction k).obj B) x, rfl⟩ : CrystalPoint (schemePrestack (specOver A)))) ?_
    let E := algSpec (CommRingCat.of k)
    change (E.map ((CommAlgCat.toReduction k).app B ≫ (resolvedReductionIso k).inv.app B).op ≫
      𝟙 _) ≫ E.map f.op = E.map ((resolvedReductionIso k).inv.app B).op ≫
        E.map (f ≫ (CommAlgCat.toReduction k).app B).op ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, ← E.map_comp, ← E.map_comp]
    exact congrArg (fun g => E.map (Quiver.Hom.op g)) (Category.assoc _ _ _).symm
  rw [hb]
  exact H

/-- Pullback keeps zero objects. -/
theorem isZero_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y)
    {b : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : IsZero (hoObj b)) :
    IsZero (hoObj ((underlyingPullback f).app _ b)) := by
  have hX := isStableCategory_qcoh X
  have hY := isStableCategory_qcoh Y
  have := hX.quasicategory
  have := hY.quasicategory
  obtain ⟨o, ho⟩ := hY.exists_zero
  exact isZero_hoObj (isZeroVertex_app_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field f) hX.exists_zero
      (isZeroVertex_of_iso ((isZero_hoObj ho).iso h) ho))

omit [CharZero k] in
/-- The maps of de Rham prestacks compose. -/
theorem specDeRhamMap_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) :
    specDeRhamMap (f ≫ g) = specDeRhamMap g ≫ specDeRhamMap f :=
  (congrArg schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map_comp g.op f.op)).trans
    (ReductionPoint.schemeDeRhamPrestackMap_comp _ _)

omit [CharZero k] in
/-- The map of de Rham prestacks of an identity. -/
theorem specDeRhamMap_id (A : CommAlgCat.{u} k) : specDeRhamMap (𝟙 A) = 𝟙 _ :=
  (congrArg schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map_id _)).trans
    (ReductionPoint.schemeDeRhamPrestackMap_id _)

/-- The inclusion of the part where a function is invertible. -/
abbrev awayDeRham {A : Type u} [CommRing A] [Algebra k A] (τ : A) :
    schemeDeRham (specOver (CommAlgCat.of k (Localization.Away τ))) ⟶
      schemeDeRham (specOver (CommAlgCat.of k A)) :=
  specDeRhamMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away τ)))

/-- Sheaves that vanish where a function is invertible do so after pullback. -/
theorem isZero_away {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (τ : A)
    {b : (QCoh (schemeDeRham (specOver (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌}
    (h : IsZero (hoObj ((underlyingPullback (awayDeRham τ)).app _ b))) :
    IsZero (hoObj ((underlyingPullback (awayDeRham (f τ))).app _
      ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom f))).app _ b))) := by
  have e : (IsScalarTower.toAlgHom k B (Localization.Away (f τ))).comp f =
      (Localization.awayMapₐ f τ).comp (IsScalarTower.toAlgHom k A (Localization.Away τ)) :=
    AlgHom.ext fun x => by simp [Localization.awayMapₐ, IsLocalization.Away.map]
  have hg : awayDeRham (f τ) ≫ specDeRhamMap (CommAlgCat.ofHom f) =
      specDeRhamMap (CommAlgCat.ofHom (Localization.awayMapₐ f τ)) ≫ awayDeRham τ :=
    (specDeRhamMap_comp _ _).symm.trans ((congrArg specDeRhamMap
      (CommAlgCat.hom_ext e)).trans (specDeRhamMap_comp _ _))
  have h' := isZero_underlyingPullback
    (specDeRhamMap (CommAlgCat.ofHom (Localization.awayMapₐ f τ))) h
  rw [← NatTrans.comp_app_apply, ← underlyingPullback_comp] at h' ⊢
  rwa [hg]

/-- Two crystals on an affine scheme have contractible spaces of maps over every smooth affine
scheme over it. -/
def HasContractibleMaps {A : Type u} [CommRing A] [Algebra k A]
    (a b : (QCoh (schemeDeRham (specOver (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Smooth A B], SSet.trivialFibrations (toUnit
      ((QCoh (schemeDeRham (specOver (CommAlgCat.of k B))) : SSet.{u + 1}).mapSpace
        ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
          (IsScalarTower.toAlgHom k A B)))).app _ a)
        ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
          (IsScalarTower.toAlgHom k A B)))).app _ b)))

section Smooth

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  {a b : (QCoh (schemeDeRham (specOver (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌}

/-- Pullback keeps objects isomorphic to the structure sheaf. -/
def pullbackStructureIso {X Y : Prestack k} (f : X ⟶ Y) {a : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (ha : hoObj a ≅ hoObj (structureSheaf Y)) :
    hoObj ((underlyingPullback f).app _ a) ≅ hoObj (structureSheaf X) :=
  ((hoFunctor.map (underlyingPullback f)).toFunctor.mapIso ha).trans
    (eqToIso (congrArg hoObj (underlyingPullback_structureSheaf f)))

/-- **Crystals supported on a smooth divisor.**  Let `a` and `b` be crystals on a smooth affine
scheme with a function `τ` whose derivative along a vector field is `1`, such that `a` is the
structure sheaf and `b` lives in non-negative cohomological degrees and vanishes where `τ` is
invertible.  Then they have contractible spaces of maps. -/
theorem hasContractibleMaps_of_isZero {D : Derivation k A A} {τ : A} (hD : D τ = 1)
    (ha : hoObj a ≅ hoObj (structureSheaf _))
    (hb : ∀ n : ℤ, 0 < n → ChartsVanish (X := specOver (CommAlgCat.of k A)) b n)
    (hτ : IsZero (hoObj ((underlyingPullback (awayDeRham τ)).app _ b))) :
    HasContractibleMaps a b := by
  intro B _ _ _ _ _
  have : Algebra.Smooth k B := Algebra.Smooth.comp k A B
  obtain ⟨D', hD'⟩ := exists_derivation_algebraMap (B := B) D
  exact trivialFibrations_toUnit_mapSpace_of_smooth (B := CommAlgCat.of k B) (D := D')
    (τ := algebraMap A B τ) ((hD' τ).trans (by rw [hD, map_one])) (pullbackStructureIso _ ha)
    (fun n hn => chartsVanish_underlyingPullback _ (RingHom.flat_algebraMap_iff.2
      (inferInstance : Module.Flat A B)) (hb n hn))
    (isZero_away (IsScalarTower.toAlgHom k A B) τ hτ)

/-- **Crystals in positive degrees** have contractible spaces of maps from the structure sheaf. -/
theorem hasContractibleMaps_of_pos (ha : hoObj a ≅ hoObj (structureSheaf _))
    (hb : ∀ n : ℤ, 0 ≤ n → ChartsVanish (X := specOver (CommAlgCat.of k A)) b n) :
    HasContractibleMaps a b := by
  intro B _ _ _ _ _
  have : Algebra.Smooth k B := Algebra.Smooth.comp k A B
  exact trivialFibrations_toUnit_mapSpace_of_pos (B := CommAlgCat.of k B)
    (pullbackStructureIso _ ha) fun n hn => chartsVanish_underlyingPullback _
      (RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat A B)) (hb n hn)

end Smooth

/-- **Spaces of maps over a scheme that contracts to a smooth one** are contractible if they are so
over all smooth ones. -/
theorem HasContractibleMaps.trivialFibrations {A B : Type u} [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {a b : (QCoh (schemeDeRham (specOver (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌}
    (h : HasContractibleMaps a b) (hB : ContractsToSmooth A B) :
    SSet.trivialFibrations (toUnit ((QCoh (schemeDeRham (specOver (CommAlgCat.of k B))) :
      SSet.{u + 1}).mapSpace
        ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
          (IsScalarTower.toAlgHom k A B)))).app _ a)
        ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
          (IsScalarTower.toAlgHom k A B)))).app _ b))) := by
  obtain ⟨B', _, _, j, r, c, _, hjr, h₁, h₀⟩ := hB
  let _ : Algebra k B' := Algebra.compHom B' (algebraMap k A)
  have : IsScalarTower k A B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm {P Q R : CommAlgCat.{u} k} {f : P ⟶ Q} {g : Q ⟶ R} {i : P ⟶ R} (H : f ≫ g = i) :
      specDeRhamMap g ≫ specDeRhamMap f = specDeRhamMap i :=
    (specDeRhamMap_comp f g).symm.trans (congrArg specDeRhamMap H)
  let ev (x : B) : CommAlgCat.of k (Polynomial B) ⟶ CommAlgCat.of k B :=
    CommAlgCat.ofHom ((Polynomial.aeval x).restrictScalars k)
  let ι : CommAlgCat.of k B ⟶ CommAlgCat.of k (Polynomial B) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Polynomial B))
  have e (x : B) : specDeRhamMap (ev x) ≫ specDeRhamMap ι = 𝟙 _ :=
    (hm (i := 𝟙 _) (CommAlgCat.hom_ext (AlgHom.ext fun y => by simp [ev, ι]))).trans
      (specDeRhamMap_id (CommAlgCat.of k B))
  have d₁ : specDeRhamMap (ev 1) ≫ specDeRhamMap (CommAlgCat.ofHom (c.restrictScalars k)) = 𝟙 _ :=
    (hm (i := 𝟙 _) (CommAlgCat.hom_ext (AlgHom.ext fun x => AlgHom.congr_fun h₁ x))).trans
      (specDeRhamMap_id (CommAlgCat.of k B))
  have d₀ : specDeRhamMap (ev 0) ≫ specDeRhamMap (CommAlgCat.ofHom (c.restrictScalars k)) =
      specDeRhamMap (CommAlgCat.ofHom (j.restrictScalars k)) ≫
        specDeRhamMap (CommAlgCat.ofHom (r.restrictScalars k)) :=
    (hm (i := CommAlgCat.ofHom (r.restrictScalars k) ≫ CommAlgCat.ofHom (j.restrictScalars k))
      (CommAlgCat.hom_ext (AlgHom.ext fun x => AlgHom.congr_fun h₀ x))).trans (hm rfl).symm
  have hp : specDeRhamMap (CommAlgCat.ofHom (c.restrictScalars k)) ≫
        specDeRhamMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)) =
      specDeRhamMap ι ≫ specDeRhamMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)) :=
    (hm (f := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)) (i := CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k A B) ≫ ι) (g := CommAlgCat.ofHom (c.restrictScalars k))
        (CommAlgCat.hom_ext (AlgHom.ext fun x => c.commutes x))).trans (hm rfl).symm
  have := fun C : CommAlgCat.{u} k =>
    quasicategory_qcoh (LanglandsStatement.schemeDeRham (specOver C))
  refine trivialFibrations_toUnit_mapSpace_of_contraction _ (e 0) (e 1) d₁ d₀ hp a b
    (isFullyFaithful_iff.1
      (isFullyFaithful_underlyingPullback_polynomial (CommAlgCat.of k B)) _ _) ?_
  have hq : specDeRhamMap (CommAlgCat.ofHom (r.restrictScalars k)) ≫
      specDeRhamMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)) =
        specDeRhamMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B')) :=
    hm (f := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)) (g := CommAlgCat.ofHom
      (r.restrictScalars k)) (CommAlgCat.hom_ext (AlgHom.ext fun x => r.commutes x))
  rw [hq]
  exact h B'

end SatakeTheory

end
