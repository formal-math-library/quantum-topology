import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PoleCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalSteps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleGaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.PoleClasses

/-!
# Crystals of operators with poles at a point of a curve

The differential operators on a smooth projective curve with poles at a point, of bounded order,
give crystals with coefficients at the point.  Functions and vector fields on the complement of the
point act on them.  The curve has two charts that contain the point such that the sections of these
crystals over each chart are fractions.

## Main result

* `SatakeTheory.CoarseFunctor.exists_poleVectors`: the charts and the crystals.
-/

universe w u

open AlgebraicGeometry AlgebraicSet CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated ClassicalLanglands.CurveBridge CurveField DerivedGeometry
open DerivedGeometry.Prestack HopfAlgebra InfinityCat LanglandsSpectral LanglandsSpectral.RankOne
open LanglandsStatement LaurentSeries MonoidalCategory PowerSeries SatakeTheory.Tori SSet
open TensorProduct
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

attribute [local instance 2000] HahnSeries.instAlgebra

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours monoidalPreadditiveColours linearColours monoidalLinearColours
  hasShiftColours hasZeroObjectColours additiveShiftColours pretriangulatedColours
  commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  (hR : ExtendsReductionPoints E) (hE : ∀ X, IsCrystalComparison X (E X))
  (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [Smooth X.hom]
  [X.left.IsSeparated] [AlgebraicGeometry.IsIntegral X.left] (hX : smoothSeparatedFiniteType k X)
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [hv : IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {z : point k ⟶ (schemePrestack X).deRham} (hz : toPoint _ ≫ z = (schemeDeRham k).map x)

include hR hE hL hz in
/-- **Crystals of operators with poles at a point of a curve**, for two charts that contain the
point. -/
theorem exists_poleVectors :
    ∃ (C : TwoChartCover X.hom) (y₀ : Γ(X.left, C.U₀)) (y₁ : Γ(X.left, C.U₁)) (W₀ W₁ : X.left.Opens)
      (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hx : ratPointImage x ∈ W₁)
      (s : Γ(X.left, W₁)) (hb : X.left.basicOpen s = W₀ ⊓ W₁)
      (hs : IsUniformizerAt x (X.left.presheaf.germ W₁ _ hx s))
      (D : PoleVectors (pullbackColourMap hm z)) (m : ℕ) (v : Fin 2 → k⟦X⟧ˣ),
      -- the charts
      ratPointImage x ∈ C.U₀ ∧ ratPointImage x ∈ C.U₁ ∧
      (Polynomial.eval₂RingHom (constants X.hom C.U₀) y₀).Etale ∧
      (Polynomial.eval₂RingHom (constants X.hom C.U₁) y₁).Etale ∧
      0 < m ∧ (∀ i, HasFractions D (![C.U₀, C.U₁] i) m (v i)) ∧
      (∀ {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {d : ℕ}
        (c : Fin d → Fin d → H)
        (T : Subalgebra (functionsOver R (regularExpansions hs {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H))
        (i : Fin 2) (N : ℕ),
        Monotone (fun j => (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
          (PowerSeries.map (algebraMap k R) (v i ^ (N + j) : k⟦X⟧ˣ))))) ∧
        ⨆ j, (stageCoeffs c T (m * (N + j))).map (rowMap R (seriesRow
          (PowerSeries.map (algebraMap k R) (v i ^ (N + j) : k⟦X⟧ˣ)))) = chartRows hs C c T i) ∧
      -- the neighbourhood of the point
      W₀ ⊔ W₁ = ⊤ ∧ W₀ ⊓ W₁ ≠ ⊥ ∧
      (∃ (f : Γ(X.left, W₀)) (w : Γ(X.left, W₁)), IsUnit w ∧ restrictSections X inf_le_left f *
        restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) =
          restrictSections X inf_le_right w) ∧
      -- the coefficients
      (IsSpanning fun j : ℕ => D.coef (0 : ℕ) (j - (0 : ℕ))) ∧
      (∃ e : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj (operatorModule X)) ≅ D.obj 0,
        IsPowerBasis h₁ (crystalOf E ⟨X, hX⟩ ⋙ hoPull z) (seriesAt hs) s fun j =>
          pointVector hm e (D.coef 0 j) ≫
            (hoPull z).map ((crystalOf E ⟨X, hX⟩).map (extendUnit h₁ (operatorModule X)))) ∧
      (∀ {t} {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj t},
        (pullbackColourMap hm z).IsUniversalArrowTo u → D.HasSteps u) ∧
      -- functions and vector fields
      (∀ f ∈ regularExpansions hs {ratPointImage x}ᶜ, ∃ e : ℕ,
        (∀ i < (-e : ℤ), f.coeff i = 0) ∧ D.HasOperator (fun i j => f.coeff (i - j)) e) ∧
      (∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions hs {ratPointImage x}ᶜ,
        θ * derivative k b ∈ regularExpansions hs {ratPointImage x}ᶜ) → ∃ e : ℕ,
          (∀ i < (1 - e : ℤ), θ.coeff i = 0) ∧
            D.HasOperator (fun i j => j * θ.coeff (i - j + 1)) e) ∧
      -- the crystals
      (∀ n, toSkeleton (D.obj n) ∈ connectiveClasses _) ∧
      (∀ n, toSkeleton (D.obj n) ∈ boundedClasses _) ∧
      (∀ n, factorsFiniteSums.{u} _ ((crystalOf E ⟨X, hX⟩).obj ((poleModules hb.ge h₀ h₁).obj n))) ∧
      (∀ (n : ℤ) (h : -n ≤ n), ∃ (a : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj
            ((poleModules hb.ge h₀ h₁).obj (-n))) ≅ D.obj n)
          (a' : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj
            ((poleModules hb.ge h₀ h₁).obj n)) ≅ D.obj (-n)),
        (toColours hm _).map ((crystalOf E ⟨X, hX⟩).map ((poleModules hb.ge h₀ h₁).map
          (homOfLE h))) ≫ a'.hom = a.hom ≫ D.incl h) ∧
      -- the gaps
      ∃ (n : ℕ) (J : Finset (Set.Ico (-n : ℤ) n)) (I : Finset (Fin 1 × Set.Ico (-n : ℤ) n)),
        (∀ i, i ∈ I ↔ i.2 ∈ J) ∧
        (∀ w : k⸨X⸩, ∃ f ∈ regularExpansions hs {ratPointImage x}ᶜ,
          ∀ m ∉ chartDegrees I 0, f.coeff m = w.coeff m) ∧
        (∀ l : k⸨X⸩, (∀ m ∉ chartDegrees I 0, l.coeff m = 0) →
          (∀ b ∈ regularExpansions hs {ratPointImage x}ᶜ,
            ∀ f ∈ regularExpansions hs {ratPointImage x}ᶜ,
              (l * (b * derivative k f)).coeff (-1) = 0) → l = 0) ∧
        ∀ {t} {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj t},
          (pullbackColourMap hm z).IsUniversalArrowTo u →
          ∃ (v : {j // j ∉ J} → (t ⟶ D.obj n))
            (K : StableHomotopy (isStableCategory_qcoh (schemePrestack X).deRham))
            (q : D.obj n ⟶ (toColours hm _).obj K) (ε : _),
            (∀ j, u ≫ (pullbackColourMap hm z).map (v j) = D.coef n j.1) ∧
            Triangle.mk (biproduct.desc v) q ε ∈ distTriang _ ∧
            factorsFiniteSums.{u} _ K ∧ ∀ V, Subsingleton (K ⟶ (hoPull (toPoint _)).obj V) := by
  let _ := functionFieldAlgebra X.hom
  let p : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  obtain ⟨C, y₀, y₁, m, g₀, g₁, hy₀, hy₁, hx₀, hx₁, hm₀, hg₀, hg₁, h⟩ :=
    exists_twoChartCover_pole X.hom p
  obtain ⟨W₀, W, s, hx, hW₀, hW, hW₀', hcov, hne, hs, hs', hle⟩ := exists_poleCharts_le p
    (C.isAffineOpen₀.inf C.isAffineOpen₁) ⟨hx₀, hx₁⟩
  have hu : IsUniformizerAt x (X.left.presheaf.germ W _ hx s) :=
    ⟨hs', mem_nonZeroDivisors_of_ne_zero fun h => IsDiscreteValuationRing.not_a_field _
      (hs'.symm.trans (Ideal.span_singleton_eq_bot.2 h))⟩
  have hg {g : X.left.functionField} (hg : ord (toPlace X.hom p) g = -m) : g ≠ 0 := by
    rintro rfl
    simp [hm₀.ne'] at hg
  replace h {q : closedPoints X.left} (hq : q.1 ≠ ratPointImage x) :=
    h q fun h' => hq (congrArg Subtype.val h')
  obtain ⟨f, w, -, hf, -⟩ := exists_poleSections (hx := hx) hu hW₀' hs (hle.trans inf_le_left)
    (hg hg₀) ⟨hg₀, fun q hq => ⟨(h hq).1, (h hq).2.2.1⟩⟩
  have : IsDiscreteValuationRing ((⟨X, hX⟩ : (smoothSeparatedFiniteType k).FullSubcategory).obj
      |>.left.presheaf.stalk (ratPointImage
        (ObjectProperty.homMk x : smoothPoint k ⟶ ⟨X, hX⟩).hom)) := hv
  obtain ⟨δ, hδ⟩ := exists_isPowerBasis (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
    hm hR hz hE hL hW hu
  obtain ⟨v₀, hv₀, h₀⟩ := exists_unit_hasFractions (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
    hR hz hW₀ hW hcov hx hs hW₀' hu hδ (hE ⟨X, hX⟩) C.isAffineOpen₀ (hle.trans inf_le_left)
      (hg hg₀) ⟨hg₀, fun q hq => ⟨(h hq).1, (h hq).2.2.1⟩⟩
  obtain ⟨v₁, hv₁, h₁⟩ := exists_unit_hasFractions (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
    hR hz hW₀ hW hcov hx hs hW₀' hu hδ (hE ⟨X, hX⟩) C.isAffineOpen₁ (hle.trans inf_le_right)
      (hg hg₁) ⟨hg₁, fun q hq => ⟨(h hq).2.1, (h hq).2.2.2⟩⟩
  have hD (n : ℤ) := toSkeleton_poleCrystals_mem (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
    hm hR hz hW₀ hW hcov hx hs hδ hu.expansion_self hE n
  have ht (n : ℤ) := exists_iso_poleCrystals_neg (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
    hm hR hz hW₀ hW hcov hx hs hδ hu.expansion_self n
  have : (E ⟨X, hX⟩).IsEquivalence := (hE ⟨X, hX⟩).isEquivalence
  have : IsNoetherian X.left := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType hX
  exact ⟨C, y₀, y₁, W₀, W, hW₀, hW, hx, s, hs, hu,
    poleCrystals (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x) hm hR hz hW₀ hW hcov hx hs hδ
      hu.expansion_self,
    m, ![v₀, v₁], hx₀, hx₁, hy₀, hy₁, hm₀, Fin.forall_fin_two.2 ⟨hv₀, hv₁⟩,
    fun c T => Fin.forall_fin_two.2 ⟨h₀ c T, h₁ c T⟩, hcov,
    fun h => hne.elim fun y => (h ▸ y.2 : y.1 ∈ (⊥ : X.left.Opens)), ⟨f, w, w.isUnit, hf⟩,
    isSpanning_coef_poleCrystals (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
      hR hz hW₀ hW hcov hx hs hδ hu.expansion_self (0 : ℕ),
    exists_iso_poleCrystals_zero (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
      hm hR hz hW₀ hW hcov hx hs hδ hu.expansion_self,
    hasSteps_poleCrystals (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
      hR hz hW₀ hW hcov hx hs hδ hu.expansion_self hW₀',
    fun _ => exists_hasOperator_poleCrystals_function (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
      hR hz hW₀ hW hcov hx hs hu hδ hW₀',
    fun _ => exists_hasOperator_poleCrystals_field (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
      hR hz hW₀ hW hcov hx hs hu hδ hW₀', fun n => (hD n).1, fun n => (hD n).2,
    fun n => factorsFiniteSums_single (E ⟨X, hX⟩) (M := (poleModules hs.ge hW₀ hW).obj n)
      (isCoherentDModule_glued hW₀ hW hcov (σ := polePower hs.ge n) (Units.isUnit _)),
    fun n h => (ht n).elim fun t ht => ⟨Iso.refl _, t.symm,
      ((Iso.eq_comp_inv t).2 (ht h)).symm.trans (Category.id_comp _).symm⟩,
    exists_gaps_poleCrystals (X := ⟨X, hX⟩) (x := ObjectProperty.homMk x)
      hm hR hz hW₀ hW hcov hx hs hu hδ hW₀' (hE ⟨X, hX⟩)⟩

end SatakeTheory.CoarseFunctor

end
