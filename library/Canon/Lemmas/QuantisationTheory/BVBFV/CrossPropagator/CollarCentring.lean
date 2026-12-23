/-
Coordinates at a seam which are straight for a collar.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamData
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel

/-!
# Collar centrings

Let a retraction `p` onto the seam be given, with no common kernel with the height.  Coordinates
of configurations at the seam are straight for the collar if at every place on the seam their
horizontal part is a chart of the seam after `p` and they contain the seam point under each of
their points.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.IsCollarCentring`: the property.
* `QuantisationTheory.BVBFV.CrossPropagator.placePoint`: the point with given coordinates at a place.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_collarCentring`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function BVBFV AngularForm
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S]

/-- **Coordinates straight for the collar** of the retraction `p`: at a place on the seam the
horizontal part is the chart of the seam at that place after `p`. -/
structure IsCollarCentring (K : SeamCentring P seam W t c e s) (p : P.M → S) : Prop where
  horizontal_mem : ∀ q, K.base q ∈ seam → ∀ y ∈ (K.patch q).target,
    seamInclusion (horizontal y) ∈ (K.patch q).target
  horizontal_patch : ∀ q, K.base q ∈ seam → ∀ y ∈ (K.patch q).source,
    p ((extChartAt (𝓡∂ (n + 2)) (K.centre q)).symm y) ∈
        (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (p (K.base q))).source ∧
      horizontal (K.patch q y) = chartAt (EuclideanSpace ℝ (Fin (n + 1))) (p (K.base q))
        (p ((extChartAt (𝓡∂ (n + 2)) (K.centre q)).symm y))

/-- The point with given coordinates at a place. -/
def placePoint (K : SeamCentring P seam W t c e s) (q : Fin k ⊕ Fin m) (y : Coord (n + 2)) : P.M :=
  (extChartAt (𝓡∂ (n + 2)) (K.centre q)).symm ((K.patch q).symm y)

variable [IsManifold (𝓡 (n + 1)) ∞ S] {p : P.M → S}

/-- A straightening at a seam point which is straight for the collar. -/
theorem exists_collarStraightening (hW : IsSeamHeight P seam W t)
    (hp : ContMDiffOn (𝓡∂ (n + 2)) (𝓡 (n + 1)) ∞ p W)
    {z x : P.M} (hx : x ∈ seam) (hz : x ∈ (extChartAt (𝓡∂ (n + 2)) z).source)
    (hker : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      mfderiv (𝓡∂ (n + 2)) (𝓡 (n + 1)) p x v = 0 →
        mfderiv (𝓡∂ (n + 2)) 𝓘(ℝ) t x v = 0 → v = 0) :
    ∃ τ, IsStraightening P W t z x τ ∧ (∀ y ∈ τ.target, seamInclusion (horizontal y) ∈ τ.target) ∧
      ∀ y ∈ τ.source, p ((extChartAt (𝓡∂ (n + 2)) z).symm y) ∈
          (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (p x)).source ∧
        horizontal (τ y) = chartAt (EuclideanSpace ℝ (Fin (n + 1))) (p x)
          (p ((extChartAt (𝓡∂ (n + 2)) z).symm y)) := by
  set I := 𝓡∂ (n + 2)
  set θ := extChartAt I z
  set ch := chartAt (EuclideanSpace ℝ (Fin (n + 1))) (p x)
  obtain ⟨hxT, hT₀⟩ := hW.mem_straighteningDomain hx hz
  set T₀ := interior θ.target ∩ θ.symm ⁻¹' W
  have hpθ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) (𝓡 (n + 1)) ∞ (p ∘ θ.symm) T₀ :=
    hp.comp ((contMDiffOn_extChartAt_symm z).mono (inter_subset_left.trans interior_subset))
      fun y hy => hy.2
  set T := T₀ ∩ (p ∘ θ.symm) ⁻¹' ch.source
  have hT : IsOpen T := hpθ.continuousOn.isOpen_inter_preimage hT₀ ch.open_source
  have hxT' : θ x ∈ T := ⟨hxT, by
    show p (θ.symm (θ x)) ∈ ch.source
    rw [θ.left_inv hz]
    exact mem_chart_source _ _⟩
  set F : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)) := fun y =>
    t (θ.symm y) • normalVector + seamInclusion (ch (p (θ.symm y)))
  have hFh : ∀ y, F y 0 = t (θ.symm y) ∧ horizontal (F y) = ch (p (θ.symm y)) := fun y =>
    ⟨by simp [F, normalVector], by simp [F, horizontal_normalVector]⟩
  have hf : ContDiffOn ℝ ∞ (t ∘ θ.symm) T := ((hW.contMDiff.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm z)).contDiffOn).mono
      (inter_subset_left.trans (inter_subset_left.trans interior_subset))
  have hch : ContDiffOn ℝ ∞ (fun y => ch (p (θ.symm y))) T :=
    (contMDiffOn_chart.comp (hpθ.mono inter_subset_left) fun y hy => hy.2).contDiffOn
  obtain ⟨τ, hτ, hxτ, hτT, hτF⟩ := exists_isPatch hT (F := F)
    ((hf.smul contDiffOn_const).add ((seamInclusion (n := n + 1)).contDiff.comp_contDiffOn hch))
    hxT' (by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hd : HasFDerivAt F ((fderiv ℝ (t ∘ θ.symm) (θ x)).smulRight normalVector +
          seamInclusion.comp (fderiv ℝ (fun y => ch (p (θ.symm y))) (θ x))) (θ x) :=
        (((hf.contDiffAt (hT.mem_nhds hxT')).differentiableAt (n := ∞) (by simp)).hasFDerivAt
          |>.smul_const _).add ((seamInclusion (n := n + 1)).hasFDerivAt.comp (θ x)
            ((hch.contDiffAt (hT.mem_nhds hxT')).differentiableAt (n := ∞) (by simp)).hasFDerivAt)
      rw [hd.fderiv] at hv
      have hv1 : fderiv ℝ (t ∘ θ.symm) (θ x) v = 0 := by
        simpa [normalVector] using congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) => w 0) hv
      have hv2 : fderiv ℝ (fun y => ch (p (θ.symm y))) (θ x) v = 0 := by
        simpa [horizontal_normalVector] using congrArg horizontal hv
      -- back to the manifold
      have hsymm := θ.left_inv hz
      have hdθ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) I θ.symm (θ x) :=
        ((contMDiffOn_extChartAt_symm z).contMDiffAt (mem_interior_iff_mem_nhds.1 hxT.1)
          ).mdifferentiableAt (n := ∞) (by simp)
      set u : TangentSpace I (θ.symm (θ x)) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) I θ.symm (θ x) v
      have hu : u = 0 := by
        have hpd : MDifferentiableAt I (𝓡 (n + 1)) p (θ.symm (θ x)) :=
          (hp.contMDiffAt (hW.isOpen.mem_nhds hxT.2)).mdifferentiableAt (n := ∞) (by simp)
        have hchd : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) ch (p (θ.symm (θ x))) :=
          (contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds hxT'.2)).mdifferentiableAt
            (n := ∞) (by simp)
        have h1 : mfderiv I 𝓘(ℝ) t (θ.symm (θ x)) u = 0 := by
          rw [← mfderiv_eq_fderiv, mfderiv_comp (θ x) (hW.contMDiff.mdifferentiableAt (by simp))
            hdθ] at hv1
          exact hv1
        have h2 : mfderiv I (𝓡 (n + 1)) p (θ.symm (θ x)) u = 0 := by
          rw [← mfderiv_eq_fderiv, show (fun y => ch (p (θ.symm y))) = (ch ∘ p) ∘ θ.symm from rfl,
            mfderiv_comp (θ x) (hchd.comp _ hpd) hdθ, mfderiv_comp (θ.symm (θ x)) hchd hpd] at hv2
          exact ((isInvertible_mfderiv_extChartAt (I := 𝓡 (n + 1))
            (show p (θ.symm (θ x)) ∈ (extChartAt (𝓡 (n + 1)) (p x)).source by
              rw [extChartAt_source]; exact hxT'.2)).injective).eq_iff' (map_zero _) |>.1 hv2
        rw [hsymm] at h1 h2
        exact hker _ h2 h1
      have hinv : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) I θ.symm (range I) (θ x) =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) I θ.symm (θ x) :=
        mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.1 hxT.1)
          (extChartAt_target_subset_range z))
      have hi := (isInvertible_mfderivWithin_extChartAt_symm (I := I)
        (θ.map_source hz)).injective
      rw [hinv] at hi
      exact hi.eq_iff' (map_zero _) |>.1 hu)
  set O := τ.source ∩ τ ⁻¹' ((fun y : EuclideanSpace ℝ (Fin (n + 2)) =>
    seamInclusion (horizontal y)) ⁻¹' τ.target)
  have hO : IsOpen O := τ.isOpen_inter_preimage (τ.open_target.preimage (by fun_prop))
  have hxh : seamInclusion (horizontal (τ (θ x))) = τ (θ x) := by
    have h := eq_height_add_horizontal (τ (θ x))
    rw [hτF, (hFh _).1, θ.left_inv hz, (hW.eq_zero_iff x (hW.subset hx)).2 hx, zero_smul,
      zero_add] at h
    rw [hτF]
    exact h.symm
  refine ⟨τ.restrOpen O hO, ⟨⟨hτ.contDiffOn.mono inter_subset_left,
      hτ.contDiffOn_symm.mono inter_subset_left⟩, ⟨hxτ, hxτ, ?_⟩, fun y hy => ?_⟩, fun y hy => ?_,
    fun y hy => ?_⟩
  · show seamInclusion (horizontal (τ (θ x))) ∈ τ.target
    rw [hxh]
    exact τ.map_source hxτ
  · obtain ⟨⟨h1, h2⟩, -⟩ := hτT hy.1
    exact ⟨h1, h2, show τ y 0 = _ by rw [hτF, (hFh y).1]⟩
  · simp only [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target, O,
      mem_inter_iff, mem_preimage] at hy ⊢
    obtain ⟨hy1, -, hy2⟩ := hy
    have e1 : τ (τ.symm y) = y := τ.right_inv hy1
    change seamInclusion (horizontal (τ (τ.symm y))) ∈ τ.target at hy2
    rw [e1] at hy2
    refine ⟨hy2, τ.map_target hy2, ?_⟩
    show seamInclusion (horizontal (τ (τ.symm (seamInclusion (horizontal y))))) ∈ τ.target
    rw [show τ (τ.symm (seamInclusion (horizontal y))) = seamInclusion (horizontal y) from
      τ.right_inv hy2, horizontal_seamInclusion]
    exact hy2
  · exact ⟨(hτT hy.1).2, show horizontal (τ y) = _ by rw [hτF, (hFh y).2]⟩

/-- **Collar centrings exist** near every configuration. -/
theorem exists_collarCentring (hW : IsSeamHeight P seam W t)
    (hp : ContMDiffOn (𝓡∂ (n + 2)) (𝓡 (n + 1)) ∞ p W)
    (hker : ∀ x ∈ seam, ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      mfderiv (𝓡∂ (n + 2)) (𝓡 (n + 1)) p x v = 0 →
        mfderiv (𝓡∂ (n + 2)) 𝓘(ℝ) t x v = 0 → v = 0)
    {u₀ : ConfigurationVector (n + 1) k m}
    (hb : ∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target)
    (he : ∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) :
    ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧
      ∃ K : SeamCentring P seam W t c e s,
        (∀ q, K.base q = chartPoint P c e u₀ q) ∧ IsCollarCentring K p := by
  have hex : ∀ z x : P.M, ∃ τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 2)))
      (EuclideanSpace ℝ (Fin (n + 2))), x ∈ seam → x ∈ (extChartAt (𝓡∂ (n + 2)) z).source →
        IsStraightening P W t z x τ ∧
          (∀ y ∈ τ.target, seamInclusion (horizontal y) ∈ τ.target) ∧
          ∀ y ∈ τ.source, p ((extChartAt (𝓡∂ (n + 2)) z).symm y) ∈
              (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (p x)).source ∧
            horizontal (τ y) = chartAt (EuclideanSpace ℝ (Fin (n + 1))) (p x)
              (p ((extChartAt (𝓡∂ (n + 2)) z).symm y)) := fun z x => by
    by_cases h : x ∈ seam ∧ x ∈ (extChartAt (𝓡∂ (n + 2)) z).source
    · obtain ⟨τ, hτ⟩ := exists_collarStraightening hW hp h.1 h.2 (hker x h.1)
      exact ⟨τ, fun _ _ => hτ⟩
    · exact ⟨OpenPartialHomeomorph.refl _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose τ hτ using hex
  obtain ⟨s, hs, hu, hsn, K, hK, hKτ⟩ :=
    exists_seamCentring_of_straightening hW τ (fun z x h1 h2 => (hτ z x h1 h2).1) hb he
  refine ⟨s, hs, hu, hsn, K, hK, ⟨fun q hq => ?_, fun q hq => ?_⟩⟩
  · obtain ⟨hsrc, hpatch⟩ := hKτ q hq
    rw [hpatch]
    exact (hτ _ _ hq hsrc).2.1
  · obtain ⟨hsrc, hpatch⟩ := hKτ q hq
    rw [hpatch]
    exact (hτ _ _ hq hsrc).2.2

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
/-- A retraction through which a frame factors has no common kernel with the height at the
seam. -/
theorem mfderiv_retraction_height_injective {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
    {es : P.M → Coord N} {ν : Coord N} (hfr : SeamRegularisation.IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) {σ : S → P.M}
    (hσ : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ σ)
    (hp : ContMDiffOn (𝓡∂ (n + 2)) (𝓡 (n + 1)) ∞ p W)
    (hes : ∀ x ∈ W, es x = es (σ (p x))) {x : P.M} (hx : x ∈ W) {v : EuclideanSpace ℝ (Fin (n + 2))}
    (h1 : mfderiv (𝓡∂ (n + 2)) (𝓡 (n + 1)) p x v = 0)
    (h2 : mfderiv (𝓡∂ (n + 2)) 𝓘(ℝ) t x v = 0) : v = 0 := by
  have hn := hfr.isOpen.mem_nhds hx
  have hpd := (hp.contMDiffAt hn).mdifferentiableAt (n := ∞) (by simp)
  have hesd : ∀ y, MDifferentiableAt (𝓡∂ (n + 2)) 𝓘(ℝ, Coord N) es y :=
    fun y => hfr.contMDiff_horizontal.mdifferentiableAt (by simp)
  have htd : MDifferentiableAt (𝓡∂ (n + 2)) 𝓘(ℝ) t x :=
    hfr.contMDiff_height.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, Coord N) (es ∘ σ) (p x) :=
    (hesd _).comp _ (hσ.mdifferentiableAt (by simp))
  have he : mvfderiv (𝓡∂ (n + 2)) es x v = 0 := by
    have hev : es =ᶠ[𝓝 x] (es ∘ σ) ∘ p := eventually_of_mem hn hes
    simp only [mvfderiv]
    rw [hev.mfderiv_eq, mfderiv_comp x hg hpd]
    show mfderiv (𝓡 (n + 1)) 𝓘(ℝ, Coord N) (es ∘ σ) (p x) (mfderiv _ _ p x v) = 0
    rw [h1, map_zero]
  have hev : A.e =ᶠ[𝓝 x] fun y => es y + t y • ν := eventually_of_mem hn heW
  refine A.injective_mfderiv x (Eq.trans ?_ (map_zero _).symm)
  set L : ℝ →L[ℝ] Coord N := (ContinuousLinearMap.id ℝ ℝ).smulRight ν
  have hd := (((hesd x).hasMFDerivAt.add
    (L.hasMFDerivAt.comp x htd.hasMFDerivAt)).congr_of_eventuallyEq hev).mfderiv
  rw [hd]
  show mvfderiv (𝓡∂ (n + 2)) es x v + L (mfderiv (𝓡∂ (n + 2)) 𝓘(ℝ) t x v) = 0
  rw [he, h2]
  exact (zero_add _).trans (map_zero L)

end QuantisationTheory.BVBFV.CrossPropagator

end
