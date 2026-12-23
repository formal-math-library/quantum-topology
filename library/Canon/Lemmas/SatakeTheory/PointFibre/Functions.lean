import Canon.Lemmas.LanglandsTheory.Disc.RationalPointDisc
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.Lemmas.LanglandsStatement.Hecke.NodeDisc
import Canon.Lemmas.SatakeTheory.PointFibre.ConstantDisc
import Mathlib.RingTheory.LaurentSeries

/-!
# Functions on punctured discs around a constant rational point

For punctured disc data whose points all equal the constant point over the parameters `R`, a
uniformiser identifies the functions with `R⟦T⟧` when nothing is punctured and with `R((T))` when
the point is punctured; restriction is the inclusion and change of parameters changes the
coefficients.

## Main definitions

* `SatakeTheory.PointFibre.restrictFunctions`: restriction from the functions on the disc.
* `SatakeTheory.PointFibre.allPunctured`: the same points, all punctured.

## Main results

* `SatakeTheory.PointFibre.exists_functionsEquiv`, `SatakeTheory.PointFibre.functionsHom_ext`
* `SatakeTheory.PointFibre.exists_puncturedFunctionsEquiv`
* `SatakeTheory.PointFibre.functionsEquiv_naturality`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.PointFibre

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The points of punctured disc data, as maps of spectra. -/
abbrev pointTuple (D : PuncturedDiscData X) :
    {p // p ∈ D.points} → ((Spec (.of D.algebra)).asOver (Spec (.of k)) ⟶ X) :=
  D.tuple

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] in
/-- For one point the functions that vanish on its graph are those that vanish on the graphs. -/
theorem pointDiscIdeal_eq_discKer_of_unique {I : Type u} [Fintype I] [Unique I] {R : Type u}
    [CommRing R] [Algebra k R] (p : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)) (i : I) :
    pointDiscIdeal p i = discKer p 0 := by
  refine le_antisymm ?_ fun r hr => ?_
  · have := prod_pointDiscIdeal_le p
    rwa [Fintype.prod_unique, ← Unique.eq_default i] at this
  · rw [mem_discKer] at hr
    rw [pointDiscIdeal, Ideal.mem_comap, hr]
    exact zero_mem _

variable (D : PuncturedDiscData X)

/-- Restriction from the disc, as a map of schemes over the field. -/
def restrictSpec : (Spec (.of (functionsFunctor.obj D))).asOver (Spec (.of k)) ⟶
    (Spec (.of (discRing (pointTuple D)))).asOver (Spec (.of k)) :=
  Over.homMk (Spec.map (toPuncturedAt D.tuple D.puncturedLabels)) (by
    have hi := isDiscInclusion_discInclusion (pointTuple D)
    have hw := (congrArg (· ≫ _) (LanglandsSpectral.toDisc_left_eq hi)).symm.trans
      (Over.w (toDisc hi))
    refine Eq.trans ?_ hw
    exact congrArg (_ ≫ ·) (Over.w (discι (pointTuple D))).symm)

/-- Restriction from the functions on the disc to those on the punctured disc. -/
def restrictFunctions : discRing (pointTuple D) →ₐ[k] functionsFunctor.obj D :=
  algHomEquivSpec.symm (restrictSpec D)

/-- Restriction from the disc is that of the ring maps. -/
theorem restrictFunctions_apply (r : discRing (pointTuple D)) :
    restrictFunctions D r = (toPuncturedAt D.tuple D.puncturedLabels).hom r :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Spec.preimage_map (toPuncturedAt D.tuple D.puncturedLabels))) r

/-- Restriction from the disc lies over the product. -/
theorem algHomEquivSpec_restrictFunctions_comp :
    algHomEquivSpec (restrictFunctions D) ≫ discι (pointTuple D) =
      toDisc (isDiscInclusion_discInclusion (pointTuple D)) ≫
        discTupleOverι (discInclusion (pointTuple D)) := by
  rw [restrictFunctions, Equiv.apply_symm_apply]
  exact Over.OverMorphism.ext (congrArg (· ≫ discInclusion (pointTuple D))
    (LanglandsSpectral.toDisc_left_eq (isDiscInclusion_discInclusion (pointTuple D))).symm)

/-- With nothing punctured restriction is bijective. -/
theorem bijective_restrictFunctions (hD : D.punctured = ∅) :
    Function.Bijective (restrictFunctions D) := by
  have h : IsIso (Spec.map (toPuncturedAt D.tuple D.puncturedLabels)) :=
    LanglandsSpectral.toDisc_left_eq (isDiscInclusion_discInclusion (pointTuple D)) ▸
      LanglandsSpectral.isIso_toDisc (isDiscInclusion_discInclusion (pointTuple D)) hD
  rw [show ⇑(restrictFunctions D) = (toPuncturedAt D.tuple D.puncturedLabels).hom from
    funext (restrictFunctions_apply D)]
  exact isIso_SpecMap_iff.1 h

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  [Unique {p // p ∈ D.points}] (hx : pointTuple D default = constantPoint x D.algebra)

include ht hx

/-- **The functions on the disc around a constant rational point**, with nothing punctured, are
the power series, over the product by the expansion in the uniformiser. -/
theorem exists_functionsEquiv (hD : D.punctured = ∅) :
    ∃ φ : functionsFunctor.obj D ≃ₐ[k] (D.algebra : Type u)⟦X⟧,
      algHomEquivSpec φ.toAlgHom ≫
        toDisc (isDiscInclusion_discInclusion (pointTuple D)) ≫
          discTupleOverι (discInclusion (pointTuple D)) = discMapOver ht D.algebra ∧
      (∀ r, φ (restrictFunctions D (algebraMap D.algebra _ r)) = PowerSeries.C r) ∧
      ∀ i, (pointDiscIdeal (pointTuple D) i).map (φ.toAlgHom.comp (restrictFunctions D)) =
        Ideal.span {PowerSeries.X} := by
  obtain ⟨e, heR, hspec, hker⟩ := exists_discEquiv ht hx
  let ρ := AlgEquiv.ofBijective (restrictFunctions D) (bijective_restrictFunctions D hD)
  let φ := ρ.symm.trans e
  have hφ : φ.toAlgHom.comp (restrictFunctions D) = e.toAlgHom :=
    AlgHom.ext fun r => congrArg e (ρ.symm_apply_apply r)
  refine ⟨φ, ?_, fun r => ?_, fun i => ?_⟩
  · refine (congrArg (algHomEquivSpec φ.toAlgHom ≫ ·)
      (algHomEquivSpec_restrictFunctions_comp D).symm).trans ?_
    rw [← Category.assoc, ← algHomEquivSpec_comp, hφ]
    exact hspec
  · exact (DFunLike.congr_fun hφ _).trans ((heR r).trans (by simp))
  · rw [hφ, pointDiscIdeal_eq_discKer_of_unique]
    exact hker

/-- Maps out of the functions on the disc into power series agree once they agree over the
product, if one of them carries the ideal of the point into the variable. -/
theorem functionsHom_ext {S : Type u} [CommRing S] [Algebra k S] (hD : D.punctured = ∅)
    {φ ψ : functionsFunctor.obj D →ₐ[k] S⟦X⟧}
    (hφ : (discKer (pointTuple D) 0).map (φ.comp (restrictFunctions D)) ≤
      Ideal.span {PowerSeries.X})
    (h : algHomEquivSpec φ ≫ toDisc (isDiscInclusion_discInclusion (pointTuple D)) ≫
          discTupleOverι (discInclusion (pointTuple D)) =
        algHomEquivSpec ψ ≫ toDisc (isDiscInclusion_discInclusion (pointTuple D)) ≫
          discTupleOverι (discInclusion (pointTuple D))) : φ = ψ := by
  have : IsHausdorff ((discKer (pointTuple D) 0).map (φ.comp (restrictFunctions D))) S⟦X⟧ :=
    ⟨fun r hr => IsHausdorff.haus (I := Ideal.span {(PowerSeries.X : S⟦X⟧)}) inferInstance r
      fun n => (hr n).mono (Submodule.smul_mono_left (Ideal.pow_right_mono hφ n))⟩
  have key : φ.comp (restrictFunctions D) = ψ.comp (restrictFunctions D) := by
    refine discHom_ext ht hx ?_
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
      algHomEquivSpec_restrictFunctions_comp]
    exact h
  exact AlgHom.ext fun r => by
    obtain ⟨s, rfl⟩ := (bijective_restrictFunctions D hD).2 r
    exact DFunLike.congr_fun key s

omit [IsAlgClosed k] ht hx in
/-- The punctured disc of the constant point is where a generator of its ideal does not vanish. -/
theorem puncturedAt_eq_basicOpen_of_unique (hD : D.punctured = D.points) {ϖ : discRing D.tuple}
    (hϖ : discKer (pointTuple D) 0 = Ideal.span {ϖ}) :
    puncturedAt D.tuple D.puncturedLabels =
      (PrimeSpectrum.basicOpen ϖ : (Spec (discRing D.tuple)).Opens) := by
  refine TopologicalSpace.Opens.ext ?_
  refine Eq.trans ?_ (PrimeSpectrum.basicOpen_eq_zeroLocus_compl ϖ).symm
  change (⋃ j ∈ D.puncturedLabels,
    PrimeSpectrum.zeroLocus
      ((pointDiscIdeal (pointTuple D) j : Ideal _) : Set (discRing (pointTuple D))))ᶜ = _
  simp only [pointDiscIdeal_eq_discKer_of_unique, hϖ]
  refine congrArg (fun s : Set (PrimeSpectrum (discRing D.tuple)) => sᶜ) (Set.ext fun q => ?_)
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, _, h⟩ => (PrimeSpectrum.zeroLocus_span _).le h,
    fun h => ⟨default, ?_, (PrimeSpectrum.zeroLocus_span _).ge h⟩⟩
  show (default : {p // p ∈ D.points}).1 ∈ D.punctured
  rw [hD]
  exact (default : {p // p ∈ D.points}).2

omit ht hx [Unique {p // p ∈ D.points}] in
/-- The same points, all punctured. -/
abbrev allPunctured : PuncturedDiscData X :=
  ⟨D.algebra, D.points, D.points, Finset.Subset.refl _⟩

omit ht hx [Unique {p // p ∈ D.points}] in
/-- Puncturing all the points. -/
def puncture : D ⟶ allPunctured D where
  map := 𝟙 D.algebra
  exists_eq q hq := ⟨q, hq,
    (congrArg (· ≫ q) (testHom_id D.algebra)).trans (Category.id_comp _)⟩
  mem_punctured q hq := Or.inl (((congrArg (· ≫ q) (testHom_id D.algebra)).trans
    (Category.id_comp _)).symm ▸ D.punctured_subset hq)

omit ht hx [Unique {p // p ∈ D.points}] in
/-- Puncturing restricts functions of the disc. -/
theorem map_puncture_restrictFunctions (r : discRing (pointTuple D)) :
    (functionsFunctor.map (puncture D)).hom (restrictFunctions D r) =
      restrictFunctions (allPunctured D) r := by
  have hd := (isSubtuple (puncture D)).discMap_id (testHom_id D.algebra)
  have h := LanglandsTheory.toPuncturedAt_functionsMap (puncture D)
  rw [hd] at h
  rw [restrictFunctions_apply]
  refine Eq.trans ?_ (restrictFunctions_apply (allPunctured D) r).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

variable {D}

omit ht hx in
/-- **The functions on the punctured disc around a constant rational point are the Laurent
series**, restriction being the inclusion of the power series. -/
theorem exists_puncturedFunctionsEquiv (hD : D.punctured = ∅)
    (φ : functionsFunctor.obj D ≃ₐ[k] (D.algebra : Type u)⟦X⟧)
    (hφ : (discKer (pointTuple D) 0).map (φ.toAlgHom.comp (restrictFunctions D)) =
      Ideal.span {PowerSeries.X}) :
    ∃ ψ : functionsFunctor.obj (allPunctured D) ≃ₐ[k] (D.algebra : Type u)⸨X⸩,
      ∀ s, ψ ((functionsFunctor.map (puncture D)).hom s) =
        LaurentSeries.ofPowerSeriesAlgHom k D.algebra (φ s) := by
  let e := (AlgEquiv.ofBijective (restrictFunctions D)
    (bijective_restrictFunctions D hD)).trans φ
  set ϖ : discRing (pointTuple D) := e.symm PowerSeries.X
  have hker : discKer (pointTuple D) 0 = Ideal.span {ϖ} := by
    refine Eq.trans ?_ ((Ideal.map_span e.symm {PowerSeries.X}).trans
      (congrArg Ideal.span Set.image_singleton))
    rw [← hφ]
    refine (Ideal.map_id _).symm.trans ((congrArg (Ideal.map · _) ?_).trans
      (Ideal.map_map (φ.toAlgHom.comp (restrictFunctions D)).toRingHom
        e.symm.toAlgHom.toRingHom).symm)
    exact RingHom.ext fun r => (e.symm_apply_apply r).symm
  let U : (Spec (discRing (pointTuple D))).Opens :=
    puncturedAt (allPunctured D).tuple (allPunctured D).puncturedLabels
  have hU : U = PrimeSpectrum.basicOpen ϖ :=
    puncturedAt_eq_basicOpen_of_unique (allPunctured D) rfl hker
  have : IsLocalization.Away ϖ Γ(Spec (discRing (pointTuple D)), U) := by
    have key : ∀ V : (Spec (discRing (pointTuple D))).Opens, V = PrimeSpectrum.basicOpen ϖ →
        IsLocalization.Away ϖ Γ(Spec (discRing (pointTuple D)), V) := by
      rintro V rfl
      infer_instance
    exact key U hU
  have hsub : (Submonoid.powers ϖ).map e.toRingEquiv.toMonoidHom =
      Submonoid.powers (PowerSeries.X : (D.algebra : Type u)⟦X⟧) :=
    (Submonoid.map_powers _ _).trans (congrArg _ (e.apply_symm_apply _))
  let ψ₁ := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers ϖ)
      Γ(Spec (discRing (pointTuple D)), U) (D.algebra : Type u)⸨X⸩ e.toRingEquiv hsub
  have hψ₁ : ∀ r, ψ₁ (algebraMap _ _ r) =
      LaurentSeries.ofPowerSeriesAlgHom k D.algebra (e r) := fun r =>
    (IsLocalization.ringEquivOfRingEquiv_eq hsub r).trans rfl
  clear_value ψ₁
  let ψ₀ : functionsFunctor.obj (allPunctured D) ≃+* (D.algebra : Type u)⸨X⸩ := ψ₁
  have hψ₀ : ∀ r, ψ₀ (restrictFunctions (allPunctured D) r) =
      LaurentSeries.ofPowerSeriesAlgHom k D.algebra (e r) := fun r =>
    (congrArg ψ₀ ((restrictFunctions_apply (allPunctured D) r).trans
      (DFunLike.congr_fun (IsAffineOpen.algebraMap_Spec_obj (U := U)) r).symm)).trans (hψ₁ r)
  refine ⟨AlgEquiv.ofRingEquiv (f := ψ₀) fun c => ?_, fun s => ?_⟩
  · rw [← (restrictFunctions (allPunctured D)).commutes c]
    refine (hψ₀ _).trans ?_
    rw [e.commutes, AlgHom.commutes]
  · obtain ⟨r, rfl⟩ := (bijective_restrictFunctions D hD).2 s
    exact (congrArg ψ₀ (map_puncture_restrictFunctions D r)).trans (hψ₀ r)

/-- Change of parameters changes the coefficients of the functions on the disc. -/
theorem functionsEquiv_naturality {E : PuncturedDiscData X} (hD : D.punctured = ∅) (f : D ⟶ E)
    (φ : functionsFunctor.obj D ≃ₐ[k] (D.algebra : Type u)⟦X⟧)
    (ψ : functionsFunctor.obj E ≃ₐ[k] (E.algebra : Type u)⟦X⟧)
    (hφ : algHomEquivSpec φ.toAlgHom ≫
      toDisc (isDiscInclusion_discInclusion (pointTuple D)) ≫
        discTupleOverι (discInclusion (pointTuple D)) = discMapOver ht D.algebra)
    (hφ' : (discKer (pointTuple D) 0).map (φ.toAlgHom.comp (restrictFunctions D)) =
      Ideal.span {PowerSeries.X})
    (hψ : algHomEquivSpec ψ.toAlgHom ≫
      toDisc (isDiscInclusion_discInclusion (pointTuple E)) ≫
        discTupleOverι (discInclusion (pointTuple E)) = discMapOver ht E.algebra) :
    ψ.toAlgHom.comp (functionsFunctor.map f).hom =
      (PowerSeries.mapAlgHom f.map.hom).comp φ.toAlgHom := by
  refine (functionsHom_ext D ht hx hD ?_ ?_).symm
  · rw [AlgHom.comp_assoc, ← Ideal.map_mapₐ, hφ', Ideal.map_span, Set.image_singleton]
    simp [PowerSeries.mapAlgHom_apply]
  · rw [algHomEquivSpec_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) hφ).trans ((discOverMap_discMapOver ht f.map).trans ?_)
    have hc := toDisc_comp (isDiscInclusion_discInclusion (pointTuple D))
      (isDiscInclusion_discInclusion (pointTuple E)) f
    rw [← hψ]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      hc.symm)).trans ?_)
    rw [algHomEquivSpec_comp, Category.assoc]
    rfl

end SatakeTheory.PointFibre

end
