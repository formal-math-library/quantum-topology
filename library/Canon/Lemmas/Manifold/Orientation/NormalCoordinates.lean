/-
The orientation of a manifold cut out by several functions on an oriented manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Orientations of manifolds with normal coordinates

Let `ι : E → V` be an injective linear map onto the kernel of a surjective linear map `φ : V → F`,
and let `F` be oriented.  An orientation of `V` gives one of `E`: followed by a lift of `F` to `V`
it is the orientation of `V`.  In the same way a manifold mapped by an immersion into a regular
level set of a map to `F` on an oriented manifold is oriented.  The case `F = ℝ` is
`Manifold.Orientation.exists_coorientation`.

## Main results

* `Manifold.existsUnique_orientation_coprod`: the orientation of `E`.
* `Manifold.Orientation.exists_normalCoordinates`: the orientation of the manifold.
* `Manifold.IsRegularZeroSet.nonempty_orientation`: regular zero sets are orientable.
-/

open scoped Manifold ContDiff Topology
open Module Function Set

noncomputable section

namespace Manifold

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : E →L[ℝ] V} {φ : V →L[ℝ] F}

/-- If `ι` is injective into the kernel of `φ` and `φ ∘ S` is injective, then `ι` and `S` together
are coordinates. -/
theorem bijective_coprod (hι : Injective ι) (hφ : ∀ v, φ (ι v) = 0)
    (hdim : finrank ℝ E + finrank ℝ F = finrank ℝ V) {S : F →L[ℝ] V}
    (hS : Injective (φ.comp S)) : Bijective (ι.coprod S) := by
  have hinj : Injective (ι.coprod S) := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [ContinuousLinearMap.coprod_apply] at hv
    have h2 : v.2 = 0 := hS (by simpa [hφ] using congrArg φ hv)
    rw [h2, map_zero, add_zero] at hv
    exact Prod.ext (hι (hv.trans ι.map_zero.symm)) h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (ι.coprod S : E × F →ₗ[ℝ] V)) (by simpa using hdim)).1 hinj⟩

/-- Exactly one orientation of `E`, followed by the oriented space `F` lifted to `V`, gives the
orientation of `V`. -/
theorem existsUnique_orientation_coprod (hι : Injective ι) (hφ : ∀ v, φ (ι v) = 0)
    (hφs : Surjective φ) (hdim : finrank ℝ E + finrank ℝ F = finrank ℝ V)
    (u : _root_.Orientation ℝ F (Fin (finrank ℝ F)))
    (w : _root_.Orientation ℝ V (Fin (finrank ℝ V))) :
    ∃! R : _root_.Orientation ℝ E (Fin (finrank ℝ E)), ∀ S : F →L[ℝ] V,
      CarriesOrientation u u (φ.comp S) →
        CarriesOrientation (E := E × F) (_root_.Orientation.prod R u) w (ι.coprod S) := by
  obtain ⟨S₀, hS₀'⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hφs
  have hS₀ : φ.comp S₀ = ContinuousLinearMap.id ℝ F := ContinuousLinearMap.ext hS₀'
  let L : (F →L[ℝ] V) → E × F →L[ℝ] V := fun S => ι.coprod S
  have hL : Continuous L := (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (S := ℝ)).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hs : IsPreconnected {S : F →L[ℝ] V | φ.comp S = ContinuousLinearMap.id ℝ F} := by
    refine Convex.isPreconnected fun S hS T hT a b _ _ hab => ?_
    show φ.comp (a • S + b • T) = _
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul, show φ.comp S = _ from hS, show φ.comp T = _ from hT,
      ← add_smul, hab, one_smul]
  have hb : ∀ S ∈ {S : F →L[ℝ] V | φ.comp S = ContinuousLinearMap.id ℝ F}, Bijective (L S) :=
    fun S hS => bijective_coprod hι hφ hdim (by
      rw [show φ.comp S = _ from hS]
      exact injective_id)
  let R₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  obtain ⟨R, hR⟩ : ∃ R, CarriesOrientation (E := E × F) (_root_.Orientation.prod R u) w
      (ι.coprod S₀) := by
    rcases carriesOrientation_or_neg (_root_.Orientation.prod R₀ u) w (hb S₀ hS₀) with h | h
    · exact ⟨R₀, h⟩
    · refine ⟨-R₀, ?_⟩
      have h' := h.neg
      rw [_root_.Orientation.neg_neg_eq, ← _root_.Orientation.prod_neg_left] at h'
      exact h'
  refine ⟨R, fun S ⟨B, hB, hBo⟩ => ?_, fun R' hR' =>
    eq_of_orientation_prod_eq ((hR' S₀ (hS₀ ▸ .id u)).eq_left hR)⟩
  -- `S` is a lift followed by an automorphism of `F`
  let S' : F →L[ℝ] V := S.comp (LinearMap.toContinuousLinearMap (B.symm : F →ₗ[ℝ] F))
  have hS' : φ.comp S' = ContinuousLinearMap.id ℝ F := ContinuousLinearMap.ext fun x =>
    (hB (B.symm x)).symm.trans (B.apply_symm_apply x)
  refine CarriesOrientation.of_conj (E := E × F) ((LinearEquiv.refl ℝ E).prodCongr B)
    (LinearEquiv.refl ℝ V) ?_ (by rw [_root_.Orientation.map_refl]; rfl)
    (CarriesOrientation.of_isPreconnected hs hL.continuousOn hb hS₀ hR hS') fun v => ?_
  · rw [_root_.Orientation.map_prodCongr_prod, _root_.Orientation.map_refl]
    exact congrArg (_root_.Orientation.prod R)
      ((Orientation.reindex_finCongr_self _ _).symm.trans hBo)
  · show ι v.1 + S (B.symm (B v.2)) = ι v.1 + S v.2
    rw [B.symm_apply_apply]

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The orientation of a manifold with normal coordinates.**  A manifold immersed into the zero
set of a map `Φ` to `F` on an oriented manifold, whose differential is onto at its points, has an
orientation which, followed by a lift of that of `F`, is the orientation of the ambient manifold. -/
theorem Orientation.exists_normalCoordinates (o : Orientation J P) {ι : Y → P} {Φ : P → F}
    (u : _root_.Orientation ℝ F (Fin (finrank ℝ F))) (hι : ContMDiff I J 1 ι)
    (hΦ : ∀ y, ContMDiffAt J 𝓘(ℝ, F) 1 Φ (ι y)) (hΦι : ∀ y, Φ (ι y) = 0)
    (hinj : ∀ y, Injective (mfderiv I J ι y)) (hreg : ∀ y, Surjective (mvfderiv J Φ (ι y)))
    (hdim : finrank ℝ E + finrank ℝ F = finrank ℝ V) :
    ∃ R : Orientation I Y, ∀ (y : Y) (S : F →L[ℝ] V),
      CarriesOrientation u u ((mvfderiv J Φ (ι y) : V →L[ℝ] F).comp S) →
      CarriesOrientation (E := E × F) (E' := V) (_root_.Orientation.prod (R := ℝ)
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from R.toFun y) u)
        (o.toFun (ι y)) ((mfderiv I J ι y : E →L[ℝ] V).coprod S) := by
  have hex : ∀ y, ∃! R : _root_.Orientation ℝ E (Fin (finrank ℝ E)), ∀ S : F →L[ℝ] V,
      CarriesOrientation u u ((mvfderiv J Φ (ι y) : V →L[ℝ] F).comp S) →
        CarriesOrientation (E := E × F) (E' := V) (_root_.Orientation.prod R u) (o.toFun (ι y))
          ((mfderiv I J ι y : E →L[ℝ] V).coprod S) := fun y => by
    refine existsUnique_orientation_coprod (E := E) (V := V) (ι := (mfderiv I J ι y : E →L[ℝ] V))
      (φ := (mvfderiv J Φ (ι y) : V →L[ℝ] F)) (hinj y) (fun v => ?_) (hreg y) hdim u (o.toFun (ι y))
    have h := mfderiv_comp y ((hΦ y).mdifferentiableAt one_ne_zero)
      ((hι y).mdifferentiableAt one_ne_zero)
    rw [show Φ ∘ ι = fun _ => (0 : F) from funext hΦι, mfderiv_const] at h
    exact (congrArg (fun L : E →L[ℝ] F => L v) h).symm
  choose R hR hRu using hex
  refine ⟨{ toFun := R, locally_const := fun y₀ => ?_ }, hR⟩
  obtain ⟨S₀, hS₀'⟩ : ∃ S : F →L[ℝ] V, RightInverse S (mvfderiv J Φ (ι y₀)) :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional (E := V) (hreg y₀)
  have hS₀ : (mvfderiv J Φ (ι y₀) : V →L[ℝ] F).comp S₀ = ContinuousLinearMap.id ℝ F :=
    ContinuousLinearMap.ext hS₀'
  let D : Y → E →L[ℝ] V := inTangentCoordinates I J id ι (fun y => mfderiv I J ι y) y₀
  have hD : ContinuousAt D y₀ := ((hι y₀).mfderiv_const (m := 0) le_rfl).continuousAt
  have hy₀ : y₀ ∈ (chartAt H y₀).source := mem_chart_source H y₀
  have hx₀ : ι y₀ ∈ (chartAt G (ι y₀)).source := mem_chart_source G (ι y₀)
  have hD₀ : D y₀ = (mfderiv I J ι y₀ : E →L[ℝ] V) := by
    refine (inTangentCoordinates_eq (I := I) (I' := J) id ι (fun y => mfderiv I J ι y)
      hy₀ hx₀).trans ?_
    ext v
    exact (tangentCoordChange_self (I := J) (mem_extChartAt_source _)).trans
      (congrArg (mfderiv I J ι y₀)
        (tangentCoordChange_self (I := I) (mem_extChartAt_source y₀)))
  have hcont := hι.continuous.continuousAt (x := y₀)
  have h3 : ∀ᶠ y in 𝓝 y₀, CarriesOrientation (E := E × F) (E' := V)
      (_root_.Orientation.prod (R y₀) u) (o.toFun (ι y₀)) ((D y).coprod S₀) := by
    have hc : Continuous fun L : E →L[ℝ] V => L.coprod S₀ :=
      (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (S := ℝ)).continuous.comp
        (continuous_id.prodMk continuous_const)
    refine (hc.continuousAt.comp hD).eventually (CarriesOrientation.eventually ?_)
    show CarriesOrientation (E := E × F) (E' := V) _ _ ((D y₀).coprod S₀)
    exact hD₀.symm ▸ hR y₀ S₀ (hS₀ ▸ .id u)
  have h4 : ∀ᶠ y in 𝓝 y₀, CarriesOrientation u u ((mvfderiv J Φ (ι y) : V →L[ℝ] F).comp
      ((tangentCoordChange J (ι y₀) (ι y) (ι y) : V →L[ℝ] V).comp S₀)) := by
    have hc : ContinuousAt (fun x => (mvfderiv J Φ x : V →L[ℝ] F).comp
        (tangentCoordChange J (ι y₀) x x : V →L[ℝ] V)) (ι y₀) :=
      continuousAt_mvfderiv_comp_tangentCoordChange (hΦ y₀)
    refine ((hc.comp hcont).clm_comp (continuousAt_const (y := S₀))).eventually
      (CarriesOrientation.eventually ?_)
    have h5 : ((mvfderiv J Φ (ι y₀) : V →L[ℝ] F).comp
        (tangentCoordChange J (ι y₀) (ι y₀) (ι y₀) : V →L[ℝ] V)).comp S₀ =
        ContinuousLinearMap.id ℝ F := ContinuousLinearMap.ext fun x =>
      (congrArg (mvfderiv J Φ (ι y₀) : V →L[ℝ] F)
        (tangentCoordChange_self (I := J) (mem_extChartAt_source _))).trans (hS₀' x)
    have h6 := CarriesOrientation.id u
    rwa [← h5] at h6
  filter_upwards [h3, h4, (chartAt H y₀).open_source.mem_nhds hy₀,
    hcont.eventually ((chartAt G (ι y₀)).open_source.mem_nhds hx₀),
    hcont.eventually (o.locally_const (ι y₀))] with y hy3 hy4 hys hxs ⟨B', hB', hB'o⟩
  let B : E ≃ₗ[ℝ] E := tangentCoordChangeEquiv (I := I) hys
  refine ⟨B, fun v => rfl, ?_⟩
  let R' := _root_.Orientation.map (Fin (finrank ℝ E)) B.symm (R y₀)
  have hR' : _root_.Orientation.map (Fin (finrank ℝ E)) B R' = R y₀ := by
    simp only [R', ← _root_.Orientation.map_symm, Equiv.apply_symm_apply]
  have hyy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hys' : y ∈ (extChartAt I y₀).source := by rwa [extChartAt_source]
  have hxs' : ι y ∈ (extChartAt J (ι y₀)).source := by rwa [extChartAt_source]
  have hDy : ∀ v : E, D y (B v) = tangentCoordChange J (ι y) (ι y₀) (ι y)
      (mfderiv I J ι y v) := fun v => by
    have key := inTangentCoordinates_eq (I := I) (I' := J) id ι (fun y => mfderiv I J ι y)
      (x₀ := y₀) (x := y) hys hxs
    refine (congrArg (fun L : E →L[ℝ] V => L (B v)) key).trans ?_
    refine congrArg (fun u => tangentCoordChange J (ι y) (ι y₀) (ι y) (mfderiv I J ι y u)) ?_
    exact (tangentCoordChange_comp (I := I) ⟨⟨hyy, hys'⟩, hyy⟩).trans (tangentCoordChange_self hyy)
  have hL : CarriesOrientation (E := E × F) (E' := V) (_root_.Orientation.prod R' u)
      (o.toFun (ι y)) ((mfderiv I J ι y : E →L[ℝ] V).coprod
        ((tangentCoordChange J (ι y₀) (ι y) (ι y) : V →L[ℝ] V).comp S₀)) := by
    refine CarriesOrientation.of_conj (E := E × F) (E' := V) (B.prodCongr (LinearEquiv.refl ℝ F))
      B' ?_ hB'o hy3 fun v => ?_
    · rw [_root_.Orientation.map_prodCongr_prod, hR', _root_.Orientation.map_refl]
      rfl
    · refine Eq.trans ?_ (hB' _).symm
      show D y (B v.1) + S₀ v.2 = tangentCoordChange J (ι y) (ι y₀) (ι y)
        ((show V from mfderiv I J ι y v.1) +
          (show V from tangentCoordChange J (ι y₀) (ι y) (ι y) (S₀ v.2)))
      rw [hDy]
      refine Eq.symm ((map_add (tangentCoordChange J (ι y) (ι y₀) (ι y)) _ _).trans
        (congrArg _ ?_))
      exact (tangentCoordChange_comp (I := J) ⟨⟨hxs', mem_extChartAt_source _⟩, hxs'⟩).trans
        (tangentCoordChange_self hxs')
  have hRy : R y = R' := eq_of_orientation_prod_eq ((hR y _ hy4).eq_left hL)
  rw [hRy]
  exact hR'

section ZeroSet

variable {j k : ℕ} {f : Fin j → P → ℝ} [IsManifold J ∞ P]

omit [IsManifold J 1 P] in
/-- The differential of the inclusion of a regular zero set is injective. -/
theorem IsRegularZeroSet.injective_mfderiv_val (h : IsRegularZeroSet J k f) (y : zeroSet f) :
    letI := h.chartedSpace
    Injective (mfderiv (𝓡 k) J (Subtype.val : zeroSet f → P) y) := by
  let _ := h.chartedSpace
  have := h.isManifold
  let d := Classical.choice (h.nonempty_zeroSetChart y)
  let g : P → EuclideanSpace ℝ (Fin k) := fun x => (d.toFlat x).2
  have hy : (y : P) ∈ d.toFlat.source := d.mem_source
  have hg : MDifferentiableAt J (𝓡 k) g y :=
    (contDiff_snd.contMDiff.contMDiffAt.comp _ ((d.toFlat.contMDiffOn _ hy).contMDiffAt
      (d.toFlat.open_source.mem_nhds hy))).mdifferentiableAt (by simp)
  have he : mfderiv (𝓡 k) (𝓡 k) (g ∘ Subtype.val) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) :=
    mfderiv_extChartAt_self (I := 𝓡 k) (x := y)
  rw [mfderiv_comp y hg (h.contMDiff_val.mdifferentiableAt (by simp))] at he
  exact fun v w hvw => (DFunLike.congr_fun he v).symm.trans
    ((congrArg (mfderiv J (𝓡 k) g y) hvw).trans (DFunLike.congr_fun he w))

/-- **A regular zero set in an oriented manifold is orientable.** -/
theorem IsRegularZeroSet.nonempty_orientation (h : IsRegularZeroSet J k f) (o : Orientation J P) :
    letI := h.chartedSpace
    ∀ [IsManifold (𝓡 k) 1 (zeroSet f)], Nonempty (Orientation (𝓡 k) (zeroSet f)) := by
  let _ := h.chartedSpace
  intro _
  have hd : ∀ x : P, HasMFDerivAt J 𝓘(ℝ, Fin j → ℝ) (fun y l => f l y) x
      (ContinuousLinearMap.pi fun l => mfderiv J 𝓘(ℝ, ℝ) (f l) x) := fun x =>
    ⟨continuousAt_pi.2 fun l => (h.contMDiff l x).continuousAt, hasFDerivWithinAt_pi.2 fun l =>
      ((h.contMDiff l x).mdifferentiableAt (by simp)).hasMFDerivAt.2⟩
  have hs : ∀ y : zeroSet f, Surjective (mvfderiv J (fun y l => f l y) (y : P)) := fun y w => by
    obtain ⟨v, hv⟩ := h.surjective y y.2 w
    exact ⟨v, (DFunLike.congr_fun (hd y).mfderiv v).trans (funext hv)⟩
  obtain ⟨R, -⟩ := o.exists_normalCoordinates (I := 𝓡 k) (ι := (Subtype.val : zeroSet f → P))
    (Φ := fun y l => f l y) (finBasis ℝ (Fin j → ℝ)).orientation (h.contMDiff_val.of_le (by simp))
    (fun y => contMDiffAt_pi_space.2 fun l => (h.contMDiff l y).of_le (by simp))
    (fun y => funext y.2) h.injective_mfderiv_val hs (by simp [h.finrank_eq])
  exact ⟨R⟩

end ZeroSet

end Manifold
