import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartPoles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PoleSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalFractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerExtensions

/-!
# Sections over charts of a curve are fractions

Let a function on a smooth projective curve have a pole at a point and no other pole.  The locus
where it does not vanish, with the point, is a chart.  The sections of crystals over the chart are
the sections with poles at the point, divided by powers of the function.

## Main results

* `SatakeTheory.CoarseFunctor.hasFractions_poleCrystals`: the sections over the chart.
* `SatakeTheory.CoarseFunctor.exists_unit_hasFractions`: the same power series gives the sections of
  bundles over the chart.
-/

universe w u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands.CurveBridge CurveField
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsSpectral.RankOne LaurentSeries
  MonoidalCategory SSet TensorProduct
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.SmoothCrystals (operatorSections)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory openDeRham schemePrestack
  smooth_of_fullSubcategory)

attribute [local instance 2000] HahnSeries.instAlgebra

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours linearColours

variable {k : Type u} [Field k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)

include hR in
/-- Maps of D-modules that are invertible over an affine open are so on the crystals there. -/
theorem isIso_openColour {W : X.obj.left.Opens} (hW : IsAffineOpen W) {M N : DModule X.obj}
    (g : M ⟶ N) (hg : IsIso ((operatorSections W).map g)) :
    IsIso ((pullbackColourMap hm (openDeRham W)).map ((colourOf hm E X).map g)) := by
  have : IsOpenImmersion (openι W).left := inferInstanceAs (IsOpenImmersion W.ι)
  let Y : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨openOver W, smoothSeparatedFiniteType_of_isOpenImmersion X.property (openι W)⟩
  let j : Y ⟶ X := ObjectProperty.homMk (openι W)
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  have h : IsIso ((hoPull (openDeRham W)).map ((crystalOf E X).map g)) :=
    isIso_pullback_crystalOf j (hR.nonempty_pullback_iso j) hW W.opensRange_ι.le g hg
  exact (NatIso.isIso_map_iff (toColoursPull hm (openDeRham W)) ((crystalOf E X).map g)).1
    (inferInstanceAs (IsIso ((toColours hm _).map ((hoPull (openDeRham W)).map _))))

section Functor

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Y.left.IsSeparated]
  {W₀ W₁ : Y.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) {s : Γ(Y.left, W₁)}
  (hs : Y.left.basicOpen s = W₀ ⊓ W₁) {P : DModule Y ⥤ ColoursQCoh hm (schemePrestack Y).deRham}
  {z : point k ⟶ (schemePrestack Y).deRham} {σ : Γ(Y.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (P ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ (P ⋙ pullbackColourMap hm z) σ s δ) (hσ : σ s = PowerSeries.X)
  [∀ n : ℤ, IsIso ((P ⋙ pullbackColourMap hm z).map (gluedSnd h₀ h₁ (polePower hs.ge n)))]

/-- The values of a functor on D-modules have fractions as sections over a chart if they shrink off
the chart and do not change there. -/
theorem hasFractions_poleVectors
    (hmul : ∀ {n m e : ℤ} (_ : n + m = e), ∃ ν : P.obj (glued h₀ h₁ (polePower hs.ge (-e))) ⟶
      P.obj (glued h₀ h₁ (polePower hs.ge (-n))) ⊗ P.obj (glued h₀ h₁ (polePower hs.ge (-m))),
      ∀ l, poleCoef h₀ h₁ hs.ge δ e l ≫ (pullbackColourMap hm z).map ν =
        ∑ i ∈ Finset.Icc (-n) (l + m), vectorMul (pullbackColourMap hm z)
          (poleCoef h₀ h₁ hs.ge δ n i) (poleCoef h₀ h₁ hs.ge δ m (l - i)))
    {W : Y.left.Opens} {f : Γ(Y.left, W₀)} {v : Γ(Y.left, W₁)ˣ} {m : ℕ}
    (hv : restrictSections Y inf_le_left f *
      restrictSections Y (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) =
        restrictSections Y inf_le_right v.1)
    (hQ : ShrinksOff (openDeRham W) (chartPoles h₀ h₁ hs.ge hv ⋙ P))
    (hQ' : ∀ {a b : ℤ} (g : a ⟶ b), IsIso ((pullbackColourMap hm (openDeRham W)).map
      (P.map ((chartPoles h₀ h₁ hs.ge hv).map g)))) :
    HasFractions (hδ.poleVectors h₀ h₁ hs.ge hσ hmul) W m (Units.map σ.toMonoidHom v)⁻¹ := by
  have h (j : ℕ) : (-(m * j : ℕ) : ℤ) = m * -j := by
    push_cast
    ring
  have h' : (m * 0 : ℤ) = -(0 : ℕ) := by simp
  refine ⟨chartPoles h₀ h₁ hs.ge hv ⋙ P, fun j => (P.mapIso (polesIso h₀ h₁ hs.ge (h j))).symm,
    P.mapIso (polesIso h₀ h₁ hs.ge h'), hQ, hQ', fun j i => ?_⟩
  have hj : -(j : ℤ) ≤ 0 := neg_nonpos.2 (Int.natCast_nonneg j)
  have e := polesIso_comp_gluedMap h₀ h₁ hs.ge (h j) h' (pow_mul_polePower hs.ge hv hj)
  have e' := hδ.poleCoef_comp_gluedMap_function h₀ h₁ hs.ge hσ (l := m * j)
    (P₀ := functionOperator W₀ (f ^ (0 - -(j : ℤ)).toNat)) (v := v.1 ^ (0 - -(j : ℤ)).toNat)
    (by rw [h j, ← h', pow_mul_polePower hs.ge hv hj]) i
  have hσv : σ (v.1 ^ (0 - -(j : ℤ)).toNat) =
      ((((Units.map σ.toMonoidHom v)⁻¹ ^ j)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) := by
    rw [inv_pow, inv_inv, sub_neg_eq_add, zero_add, Int.toNat_natCast, map_pow]
    rfl
  rw [hσv] at e'
  refine Eq.trans (congrArg (fun g => _ ≫ (pullbackColourMap hm z).map g) ?_) e'
  exact (congrArg (_ ≫ ·) (P.map_comp _ _).symm).trans ((P.map_comp _ _).symm.trans
    (congrArg P.map e))

end Functor

variable [X.obj.left.IsSeparated] (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom)
  {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤)
  (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)} (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁)
  {σ : Γ(X.obj.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ σ s δ) (hσ : σ s = PowerSeries.X)

/-- **The sections of crystals over a chart are fractions.** -/
theorem hasFractions_poleCrystals [IsProper X.obj.hom] (hE : IsCrystalComparison X (E X))
    {W : X.obj.left.Opens} (hW' : IsAffineOpen W) (hcov : W ⊔ W₀ = ⊤) {f : Γ(X.obj.left, W₀)}
    (hf : X.obj.left.basicOpen f = W ⊓ W₀) {v : Γ(X.obj.left, W₁)ˣ} {m : ℕ}
    (hv : restrictSections X.obj inf_le_left f *
      restrictSections X.obj (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) =
        restrictSections X.obj inf_le_right v.1) (hVW : W₁ ≤ W) :
    HasFractions (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ) W m
      (Units.map σ.toMonoidHom v)⁻¹ := by
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  obtain ⟨i⟩ := nonempty_chartPoles_iso hW' h₀ h₁ hs.ge hf.ge hv hVW hW
  exact hasFractions_poleVectors h₀ h₁ hs hδ hσ
    ((hasPoleProducts_colourOf hm hR h₀ h₁ hW hs).exists_mul h₀ h₁ hs.ge hδ hσ
      (nonempty_colourOf_structureSheaf_iso hm hR).some
      (isIso_fibreColour hm hR hz h₁ hx _ (isIso_operatorSections_extendUnit h₁ _ le_rfl))) hv
    ((shrinksOff_poleModules X hE hW' h₀ hcov hf).of_iso
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerRight i (colourOf hm E X)))
    fun g => isIso_openColour hR hW' _ (isIso_operatorSections_chartPoles hW' h₀ h₁ hf.ge hv i g)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.obj.hom]
  [AlgebraicGeometry.IsIntegral X.obj.left]
  [IsDiscreteValuationRing (X.obj.left.presheaf.stalk (ratPointImage x.hom))]
  [Nonempty (W₀ ⊓ W₁ : X.obj.left.Opens)] (hW₀ : (W₀ : Set X.obj.left) = {ratPointImage x.hom}ᶜ)
  (hs' : IsUniformizerAt x.hom (X.obj.left.presheaf.germ W₁ _ hx s))
  (hδ' : IsPowerBasis h₁ _ (seriesAt hs') s δ)

include hW₀ in
/-- **Sections over a chart that contains the point are fractions**, with one power series for
crystals and for bundles. -/
theorem exists_unit_hasFractions (hE : IsCrystalComparison X (E X)) {U : X.obj.left.Opens}
    (hU : IsAffineOpen U) (hU₁ : W₁ ≤ U) {g : X.obj.left.functionField} (hg₀ : g ≠ 0) {m : ℕ}
    (hg : letI := functionFieldAlgebra X.obj.hom
      ord (toPlace X.obj.hom ⟨ratPointImage x.hom, isClosed_singleton_ratPointImage x.hom⟩) g = -m ∧
        ∀ p : closedPoints X.obj.left, p.1 ≠ ratPointImage x.hom →
          0 ≤ ord (toPlace X.obj.hom p) g ∧ (p.1 ∈ U ↔ ord (toPlace X.obj.hom p) g = 0)) :
    ∃ u : (PowerSeries k)ˣ,
      HasFractions (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ' hs'.expansion_self) U m u ∧
      ∀ {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {d : ℕ}
        (c : Fin d → Fin d → H)
        (T : Subalgebra (functionsOver R (regularExpansions hs' {ratPointImage x.hom}ᶜ))
          (R⸨X⸩ ⊗[k] H)) (N : ℕ),
        Monotone (fun j => (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
          (PowerSeries.map (algebraMap k R) (u ^ (N + j) : (PowerSeries k)ˣ))))) ∧
        ⨆ j, (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
          (PowerSeries.map (algebraMap k R) (u ^ (N + j) : (PowerSeries k)ˣ)))) =
            (regularSections (regularExpansions hs' (U \ {ratPointImage x.hom})) c T).map
              (taylorCoeff R d) := by
  obtain ⟨f, v, hf, hv, hv'⟩ := exists_poleSections (hx := hx) hs' hW₀ hs hU₁ hg₀ hg
  obtain ⟨u, hu, h⟩ := exists_unit_iSup_stageCoeffs hs' hg₀ hg
  have e : u = (Units.map (seriesAt hs').toMonoidHom v)⁻¹ := inv_eq_iff_eq_inv.1 (Eq.symm
    (Units.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (hv'.symm.trans hu))))
  have hcov : U ⊔ W₀ = ⊤ := top_unique fun y _ => by
    by_cases hy : y = ratPointImage x.hom
    · exact Or.inl (hU₁ (hy ▸ hx))
    · exact Or.inr (hW₀.ge hy)
  refine ⟨u, ?_, h⟩
  rw [e]
  exact hasFractions_poleCrystals hR hz h₀ h₁ hW hx hs hδ' hs'.expansion_self hE hU hcov hf hv hU₁

end SatakeTheory.CoarseFunctor

end
