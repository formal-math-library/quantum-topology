/-
Micro-support of inverse images along the projection from a product with the line and of their
cuts to the closure of an interval of the last coordinate.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.CutPlus
import Canon.Lemmas.MicrolocalSheaf.Estimates.CutPullback
import Canon.Lemmas.MicrolocalSheaf.Estimates.PullbackModel
import Canon.Lemmas.MicrolocalSheaf.Estimates.StalkExact
import Canon.Lemmas.MicrolocalSheaf.IntervalFibres
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inverse images on a product with the line

For `F` on a normed space `E` a covector `(x, u; ξ, υ)` in the micro-support of the inverse image
of `F` on `E × ℝ` has `(x, ξ)` in the micro-support of `F` and `υ = 0`. If the inverse image is cut
to the closure of an interval `J` of the last coordinate, `u` is in the closure of `J` and `υ` is
zero or `u` is an end point of `J` and `υ` points outwards.

## Main results

* `MicrolocalSheaf.microSupport_cutClosed_inverseImage_line`.
* `MicrolocalSheaf.microSupport_inverseImage_line`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set Filter Topology
open TopCat.SheafComplex TopCat.CohomologicalSystem TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (E) in
/-- The projection from the product with the line, as a map of spaces. -/
abbrev lineProj : TopCat.of (E × ℝ) ⟶ TopCat.of E := TopCat.ofHom ContinuousMap.fst

section Complex

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E))]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (E × ℝ)))]
  {A : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E)) ℤ} [A.IsKInjective]
  [∀ i, Injective (A.X i)] {n₀ : ℤ} (hA : ∀ i < n₀, IsZero (A.X i))
  {K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (E × ℝ))) ℤ} {m₀ : ℤ}
  (hK : ∀ i < m₀, IsZero (K.X i))
  (c : ((TopCat.Sheaf.pullback (ModuleCat.{u} k) (lineProj E)).mapHomologicalComplex _).obj A ⟶ K)
  {J : Opens ℝ}

include hA hK in
/-- The micro-support of a complex with the stalks of an inverse image over the closure of `J` and
zero elsewhere. -/
theorem microSupport_of_stalks_over_interval (hJc : (J : Set ℝ).OrdConnected)
    (hc : ∀ (j : ℤ) (y : E × ℝ), y.2 ∈ closure (J : Set ℝ) →
      IsIso ((moduleStalk k (X := TopCat.of (E × ℝ)) y).map (c.f j)))
    (hz : ∀ (j : ℤ) (y : E × ℝ), y.2 ∉ closure (J : Set ℝ) →
      IsZero ((moduleStalk k (X := TopCat.of (E × ℝ)) y).obj (K.X j)))
    {q : Manifold.CotangentBundle 𝓘(ℝ, E × ℝ) (E × ℝ)}
    (hq : q ∈ microSupport 𝓘(ℝ, E × ℝ) (DerivedCategory.Q.obj K)) :
    (modelCovectorHomeomorph E).symm
        (q.proj.1, (q.2 : E × ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ E ℝ)) ∈
        microSupport 𝓘(ℝ, E) (DerivedCategory.Q.obj A) ∧
      q.proj.2 ∈ closure (J : Set ℝ) ∧
      (0 < (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) → ∀ j ∈ J, q.proj.2 ≤ j) ∧
      ((q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) < 0 → ∀ j ∈ J, j ≤ q.proj.2) := by
  obtain ⟨B, m, ψ, v, hB, hBi, hBK, hψ, hv⟩ := exists_pullbackModel (lineProj E) hK c
  have hgerm := fun (i : ℤ) (y : E × ℝ) (hy : y.2 ∈ closure (J : Set ℝ)) =>
    germBijective_of_isIso_stalk (fun i => isFlasque_of_injective (A.X i)) hA
      (fun i => isFlasque_of_injective (B.X i)) hB hv (fun j => hc j y hy) i
  have hzero : ∀ y : E × ℝ, y.2 ∉ closure (J : Set ℝ) →
      RelAcyclicAt B ⊥ ⊤ (y : TopCat.of (E × ℝ)) := by
    intro y hy
    refine relAcyclicAt_bot_of_isZero_stalk fun n => ?_
    let S := (moduleStalk k (X := TopCat.of (E × ℝ)) y).mapHomologicalComplex (ComplexShape.up ℤ)
    have h : IsZero ((S.obj K).homology n) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (hz n y hy)
    exact h.of_iso ((moduleStalk k (X := TopCat.of (E × ℝ)) y).mapIso
      ((DerivedCategory.homologyFunctor _ n).mapIso (asIso (DerivedCategory.Q.map ψ)).symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ n).app K) ≪≫
      ((K.sc n).mapHomologyIso (moduleStalk k (X := TopCat.of (E × ℝ)) y)).symm)
  let As := sectionsSystem A (fun i => isFlasque_of_injective (A.X i)) hA
  let Bs := sectionsSystem B (fun i => isFlasque_of_injective (B.X i)) hB
  have hφ : (sectionsComparison v (fun i => isFlasque_of_injective (A.X i)) hA
      (fun i => isFlasque_of_injective (B.X i)) hB).IsFibrewiseBijective ⊤ J :=
    isFibrewiseBijective_sectionsComparison v _ hA _ hB ⊤ J
      fun j y _ hy => hgerm j y (subset_closure hy)
  have hcut : ∀ Z : Opens (E × ℝ),
      Bs.ResBijective (inf_le_left : Z ⊓ Opens.comap ContinuousMap.snd J ≤ Z) := by
    refine resBijective_of_forall_restrictionAcyclicAt _ hB fun y => ?_
    by_cases hy : y.2 ∈ closure (J : Set ℝ)
    · exact restrictionAcyclicAt_of_germSurjective hφ hJc True.intro hy fun i => (hgerm i y hy).2
    · refine restrictionAcyclicAt_of_notMem_closure
        (fun h => hy (continuous_snd.closure_preimage_subset _ h)) fun i V hV a => ?_
      obtain ⟨z, rfl⟩ := cohomologyClass_surjective B a
      obtain ⟨W, hW, hxW, hWc⟩ := hzero y hy i V hV
        (res B (inf_le_left : V ⊓ ⊤ ≤ V) z.1) ⟨fun j => (cocyclesRes B _ z).2 j, isRel_bot _⟩
      obtain ⟨b, -, hb⟩ := hWc
      refine ⟨W, hW, hxW, (cohomologyClass_eq_zero_iff B (cocyclesRes B hW z)).2
        ⟨res B (le_inf le_rfl le_top : W ≤ W ⊓ ⊤) b, isRel_bot _, ?_⟩⟩
      rw [← res_diff, hb]
      simp only [TopCat.SheafComplex.res_res]
      rfl
  have hnc := isNonCharacteristic_cutPullback (isDeformationInvariant_sectionsSystem _ hA)
    (isNonCharacteristic_sectionsSystem hA)
    (isOpen_microSupportCompl (DerivedCategory.Q.obj A)) le_rfl
    (isContinuous_sectionsSystem _ hB) hφ hJc hcut
  rw [microSupport_congr (asIso (DerivedCategory.Q.map ψ))] at hq
  -- an open set of good covectors
  let η : (E × ℝ) × (E × ℝ →L[ℝ] ℝ) → ℝ := fun p => p.2 (0, 1)
  have hη : Continuous η := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : E × ℝ)).continuous.comp
    continuous_snd
  let C : Set ((E × ℝ) × (E × ℝ →L[ℝ] ℝ)) :=
    (fun p => (p.1.1, p.2.comp (ContinuousLinearMap.inl ℝ E ℝ))) ⁻¹'
        microSupportCompl (DerivedCategory.Q.obj A) ∪
      ((fun p => p.1.2) ⁻¹' (closure (J : Set ℝ))ᶜ ∪
        (η ⁻¹' Ioi 0 ∩ (fun p => p.1.2) ⁻¹' (⋃ j ∈ J, Ioi j) ∪
          η ⁻¹' Iio 0 ∩ (fun p => p.1.2) ⁻¹' (⋃ j ∈ J, Iio j)))
  have hC : IsOpen C := by
    refine .union ((isOpen_microSupportCompl _).preimage ?_) (.union ?_ (.union ?_ ?_))
    · exact (continuous_fst.fst).prodMk
        ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ E ℝ) |>.continuous.comp continuous_snd)
    · exact isClosed_closure.isOpen_compl.preimage continuous_fst.snd
    · exact (isOpen_Ioi.preimage hη).inter
        ((isOpen_biUnion fun _ _ => isOpen_Ioi).preimage continuous_fst.snd)
    · exact (isOpen_Iio.preimage hη).inter
        ((isOpen_biUnion fun _ _ => isOpen_Iio).preimage continuous_fst.snd)
  have hside : ∀ {u j : ℝ}, u ∈ closure (J : Set ℝ) → j ∈ J → ∀ e > 0,
      (j < u → ((J : Set ℝ) ∩ Ioo (u - e) u).Nonempty) ∧
        (u < j → ((J : Set ℝ) ∩ Ioo u (u + e)).Nonempty) := by
    intro u j hu hj e he
    constructor
    · intro h
      obtain ⟨t, ht, ht'⟩ := exists_between (max_lt h (by linarith : u - e < u))
      obtain ⟨j', hj't, hj'J⟩ := mem_closure_iff.1 hu (Ioi t) isOpen_Ioi ht'
      exact ⟨t, hJc.out hj hj'J ⟨(le_max_left _ _).trans ht.le, le_of_lt hj't⟩,
        (le_max_right _ _).trans_lt ht, ht'⟩
    · intro h
      obtain ⟨t, ht, ht'⟩ := exists_between (lt_min h (by linarith : u < u + e))
      obtain ⟨j', hj't, hj'J⟩ := mem_closure_iff.1 hu (Iio t) isOpen_Iio ht
      exact ⟨t, hJc.out hj'J hj ⟨le_of_lt hj't, ht'.le.trans (min_le_left _ _)⟩,
        ht, ht'.trans_le (min_le_right _ _)⟩
  have hnot : modelCovectorHomeomorph (E × ℝ) q ∉ C := fun h =>
    notMem_microSupport_of_isNonCharacteristic (C := C) hB
      (hnc.mono fun p hp => by
        rcases hp with hp | hp | hp
        · exact Or.inl hp
        · exact Or.inr (Or.inl hp)
        · by_cases hu : p.1.2 ∈ closure (J : Set ℝ)
          · rcases hp with ⟨hυ, hj⟩ | ⟨hυ, hj⟩
            · obtain ⟨j, hj, hju⟩ := mem_iUnion₂.1 hj
              exact Or.inr (Or.inr (Or.inl ⟨hυ, fun e he => (hside hu hj e he).1 hju⟩))
            · obtain ⟨j, hj, hju⟩ := mem_iUnion₂.1 hj
              exact Or.inr (Or.inr (Or.inr ⟨hυ, fun e he => (hside hu hj e he).2 hju⟩))
          · exact Or.inr (Or.inl hu))
      (hC.mem_nhds h) hq
  refine ⟨not_not.1 fun h => hnot (Or.inl h), not_not.1 fun h => hnot (Or.inr (Or.inl h)),
    fun hυ j hj => not_lt.1 fun h => hnot (Or.inr (Or.inr (Or.inl ⟨hυ, ?_⟩))),
    fun hυ j hj => not_lt.1 fun h => hnot (Or.inr (Or.inr (Or.inr ⟨hυ, ?_⟩)))⟩
  · exact mem_iUnion₂.2 ⟨j, hj, h⟩
  · exact mem_iUnion₂.2 ⟨j, hj, h⟩

end Complex

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The micro-support of the inverse image on the product with the line, cut to the closure of an
interval `J` of the last coordinate. -/
theorem microSupport_cutClosed_inverseImage_line (F : DPlus k (TopCat.of E)) {J : Opens ℝ}
    (hJc : (J : Set ℝ).OrdConnected) {C : Closeds (TopCat.of (E × ℝ))}
    (hC : ∀ z : E × ℝ, z ∈ C ↔ z.2 ∈ closure (J : Set ℝ))
    {q : Manifold.CotangentBundle 𝓘(ℝ, E × ℝ) (E × ℝ)}
    (hq : q ∈ microSupport 𝓘(ℝ, E × ℝ)
      (DerivedCategory.Plus.ι.obj
        ((cutClosedPlus k C).obj ((inverseImagePlus k (lineProj E)).obj F)))) :
    (modelCovectorHomeomorph E).symm
        (q.proj.1, (q.2 : E × ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ E ℝ)) ∈
        microSupport 𝓘(ℝ, E) (DerivedCategory.Plus.ι.obj F) ∧
      q.proj.2 ∈ closure (J : Set ℝ) ∧
      (0 < (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) → ∀ j ∈ J, q.proj.2 ≤ j) ∧
      ((q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) < 0 → ∀ j ∈ J, j ≤ q.proj.2) := by
  obtain ⟨A, n₀, hA, hAi, hAK, ⟨e⟩⟩ := exists_injective_complex F
  let T := cutClosed k C
  let P := TopCat.Sheaf.pullback (ModuleCat.{u} k) (lineProj E)
  let K := (T.mapHomologicalComplex _).obj ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
  have hK : ∀ i < n₀, IsZero (K.X i) := fun i hi => T.map_isZero (P.map_isZero (hA i hi))
  let eK : DerivedCategory.Q.obj K ≅
      DerivedCategory.Plus.ι.obj
        ((cutClosedPlus k C).obj ((inverseImagePlus k (lineProj E)).obj F)) :=
    (T.mapDerivedCategoryFactors.app _).symm ≪≫ T.mapDerivedCategory.mapIso
      ((P.mapDerivedCategoryFactors.app A).symm ≪≫ P.mapDerivedCategory.mapIso e)
  rw [← microSupport_congr e]
  exact microSupport_of_stalks_over_interval hA hK
    { f := fun j => (cutClosedMap k C).app _
      comm' := fun i j _ => ((cutClosedMap k C).naturality
        (P.map (A.d i j))).symm } hJc
    (fun j y hy => isIso_stalk_cutClosedMap C ((hC y).2 hy) _)
    (fun j y hy => isSupportedIn_cutClosed C _ y (fun h => hy ((hC y).1 h)))
    (by rwa [microSupport_congr (I := 𝓘(ℝ, E × ℝ)) eK])

/-- A covector in the micro-support of an inverse image on the product with the line is one of the
sheaf and vanishes on the line. -/
theorem microSupport_inverseImage_line (F : DPlus k (TopCat.of E))
    {q : Manifold.CotangentBundle 𝓘(ℝ, E × ℝ) (E × ℝ)}
    (hq : q ∈ microSupport 𝓘(ℝ, E × ℝ)
      (DerivedCategory.Plus.ι.obj ((inverseImagePlus k (lineProj E)).obj F))) :
    (modelCovectorHomeomorph E).symm
        (q.proj.1, (q.2 : E × ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ E ℝ)) ∈
        microSupport 𝓘(ℝ, E) (DerivedCategory.Plus.ι.obj F) ∧
      (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 := by
  obtain ⟨A, n₀, hA, hAi, hAK, ⟨e⟩⟩ := exists_injective_complex F
  let P := TopCat.Sheaf.pullback (ModuleCat.{u} k) (lineProj E)
  let eK : DerivedCategory.Q.obj ((P.mapHomologicalComplex _).obj A) ≅
      DerivedCategory.Plus.ι.obj ((inverseImagePlus k (lineProj E)).obj F) :=
    (P.mapDerivedCategoryFactors.app A).symm ≪≫ P.mapDerivedCategory.mapIso e
  rw [← microSupport_congr e]
  obtain ⟨h, -, hpos, hneg⟩ := microSupport_of_stalks_over_interval hA
    (fun i hi => P.map_isZero (hA i hi)) (𝟙 _) (J := ⊤) (by simpa using ordConnected_univ)
    (fun j y _ => @Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.id _))
    (fun j y hy => absurd (by simp) hy) (by rwa [microSupport_congr (I := 𝓘(ℝ, E × ℝ)) eK])
  refine ⟨h, le_antisymm (not_lt.1 fun hυ => ?_) (not_lt.1 fun hυ => ?_)⟩
  · linarith [hpos hυ (q.proj.2 - 1) True.intro]
  · linarith [hneg hυ (q.proj.2 + 1) True.intro]

end MicrolocalSheaf
