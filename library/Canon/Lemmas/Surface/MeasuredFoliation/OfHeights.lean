/-
Transverse measures defined by heights.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.Development
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Transverse measures defined by heights

If the imaginary parts of the charts of a singular foliation are heights, then every transverse arc
has a height, unique up to isometries of the line, and the length of its values is a transverse
measure.

## Main definitions

* `Surface.SingularFoliation.IsHeightAlong`: heights along arcs.
* `Surface.MeasuredFoliation.ofHeights`: the measured foliation.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval

noncomputable section

namespace Surface

attribute [local instance] lineAction

variable {S : Type*} [TopologicalSpace S]

namespace SingularFoliation

variable {F : SingularFoliation S} {γ : C(I, S)} {θ θ' : I → ℝ}

variable (F) in
/-- The function `θ` is a height along the arc `γ`: it is injective, and near each parameter it
agrees with the imaginary part of a chart up to an isometry of the line. -/
structure IsHeightAlong (γ : C(I, S)) (θ : I → ℝ) : Prop where
  continuous : Continuous θ
  injective : Function.Injective θ
  exists_eq : ∀ e ∈ F.charts, ∀ t, γ t ∈ e.source →
    ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ s in 𝓝 t, θ s = g (e (γ s)).im

/-- Transverse arcs have heights. -/
theorem HasHeights.exists_isHeightAlong (hF : F.HasHeights) (hγ : F.IsTransverseArc γ) :
    ∃ θ, F.IsHeightAlong γ θ := by
  have hend : ∀ s, F.IsInLeaf fun _ : I => γ s := fun s => by
    by_cases hs : γ s ∈ F.singular
    · exact .inl ⟨_, hs, fun _ => rfl⟩
    · obtain ⟨e, he, hse⟩ := F.exists_chart _ hs
      exact .inr fun _ => ⟨e, he, hse, .of_forall fun _ => rfl⟩
  obtain ⟨Θ, hi, -, -, hΘ⟩ := hF.exists_continuousMap (γ.comp .snd) (fun _ => hγ) (hend 0) (hend 1)
  refine ⟨fun s => Θ (0, s), by fun_prop, hi 0, fun e he t ht => ?_⟩
  obtain ⟨g, hg⟩ := hΘ e he (0, t) ht
  exact ⟨g, (Continuous.prodMk_right 0).continuousAt.eventually hg⟩

/-- Two heights along a transverse arc differ by an isometry of the line. -/
theorem IsHeightAlong.exists_isometryEquiv (hγ : F.IsTransverseArc γ) (hθ : F.IsHeightAlong γ θ)
    (hθ' : F.IsHeightAlong γ θ') : ∃ g : ℝ ≃ᵢ ℝ, ∀ s, θ' s = g (θ s) := by
  have hloc : ∀ t ∈ Ioo (0 : I) 1, ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ s in 𝓝 t, θ' s = g • θ s := fun t ht => by
    obtain ⟨e, he, hte, -⟩ := (hγ.2 t).resolve_left fun h => h.2.elim ht.1.ne' ht.2.ne
    obtain ⟨g, hg⟩ := hθ.exists_eq e he t hte
    obtain ⟨g', hg'⟩ := hθ'.exists_eq e he t hte
    refine ⟨g' * g⁻¹, ?_⟩
    filter_upwards [hg, hg'] with s hs hs'
    rw [hs, hs', mul_smul]
    exact congrArg g' (g.symm_apply_apply _).symm
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo (a := (0 : I)) (b := 1))
  obtain ⟨g, hg⟩ := exists_forall_eq_smul_of_eventually_eq_smul (B := Ioo (0 : I) 1)
    (G := ℝ ≃ᵢ ℝ) (U := fun _ : Unit => univ) (f := fun _ t => θ t) (dev := fun t => θ t)
    (dev' := fun t => θ' t) (fun _ => ⟨(), trivial⟩) (fun _ t _ g hg => by
      have h : ∀ᶠ s in 𝓝 t.1, g (θ s) = θ s := by
        rw [← isOpen_Ioo.isOpenEmbedding_subtypeVal.map_nhds_eq t]
        exact hg
      obtain ⟨s, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {t.1}ᶜ ∈ 𝓝[≠] t.1)).exists
      exact isometryEquiv_eq_one (fun h => h2 (hθ.injective h)) h1 h.self_of_nhds)
    (fun _ _ _ => ⟨1, .of_forall fun _ => rfl⟩) fun _ t _ => by
      obtain ⟨g, hg⟩ := hloc t t.2
      exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩
  have hcl : closure (Ioo (0 : I) 1) ⊆ {s | θ' s = g (θ s)} :=
    (isClosed_eq hθ'.continuous (g.continuous.comp hθ.continuous)).closure_subset_iff.2
      fun s hs => hg ⟨s, hs⟩
  rw [closure_Ioo zero_ne_one] at hcl
  exact ⟨g, fun s => hcl ⟨unitInterval.nonneg', unitInterval.le_one'⟩⟩

/-- The height along a part of an arc. -/
theorem IsHeightAlong.comp (hθ : F.IsHeightAlong γ θ) {τ : C(I, I)} (hτ : Function.Injective τ) :
    F.IsHeightAlong (γ.comp τ) (θ ∘ τ) where
  continuous := hθ.continuous.comp τ.continuous
  injective := hθ.injective.comp hτ
  exists_eq e he t ht := (hθ.exists_eq e he (τ t) ht).imp fun _ hg =>
    τ.continuous.continuousAt.eventually hg

variable (F) in
/-- The measure on an arc: the length of the values of a height. -/
def heightMeasure (γ : C(I, S)) : Measure I :=
  open Classical in if h : ∃ θ, F.IsHeightAlong γ θ then volume.comap h.choose else 0

/-- The measure on an arc does not depend on the height. -/
theorem IsHeightAlong.heightMeasure_apply (hγ : F.IsTransverseArc γ) (hθ : F.IsHeightAlong γ θ)
    (B : Set I) : F.heightMeasure γ B = volume (θ '' B) := by
  have h : ∃ θ, F.IsHeightAlong γ θ := ⟨θ, hθ⟩
  obtain ⟨g, hg⟩ := hθ.exists_isometryEquiv hγ h.choose_spec
  rw [heightMeasure, dif_pos h, (h.choose_spec.continuous.isClosedEmbedding
    h.choose_spec.injective).measurableEmbedding.comap_apply, ← hausdorffMeasure_real,
    ← g.hausdorffMeasure_image 1 (θ '' B), image_image]
  simp only [hg]

/-- The mass of an arc is the difference of its height at the ends. -/
theorem IsHeightAlong.heightMeasure_univ (hγ : F.IsTransverseArc γ) (hθ : F.IsHeightAlong γ θ) :
    F.heightMeasure γ univ = ENNReal.ofReal |θ 1 - θ 0| := by
  rw [hθ.heightMeasure_apply hγ, image_univ,
    unitInterval.range_eq_uIcc hθ.continuous hθ.injective, Real.volume_interval]

end SingularFoliation

/-- **The measured foliation** of a singular foliation whose charts have heights as imaginary
parts. -/
def MeasuredFoliation.ofHeights {P : Set S} (F : SingularFoliation S) (hF : F.HasHeights)
    (hP : ∀ q ∈ F.singular, ∃ k, (3 ≤ k ∨ k = 1 ∧ q ∈ P) ∧ F.HasProngs q k) :
    MeasuredFoliation P where
  toSingularFoliation := F
  prongs := hP
  measure := F.heightMeasure
  measure_lt_top γ hγ := by
    obtain ⟨θ, hθ⟩ := hF.exists_isHeightAlong hγ
    rw [hθ.heightMeasure_univ hγ]
    exact ENNReal.ofReal_lt_top
  measure_singleton γ hγ t := by
    obtain ⟨θ, hθ⟩ := hF.exists_isHeightAlong hγ
    rw [hθ.heightMeasure_apply hγ, image_singleton, MeasureTheory.measure_singleton]
  measure_pos γ hγ := by
    obtain ⟨θ, hθ⟩ := hF.exists_isHeightAlong hγ
    rw [hθ.heightMeasure_univ hγ, ENNReal.ofReal_pos, abs_pos, sub_ne_zero]
    exact hθ.injective.ne one_ne_zero
  measure_comp γ hγ τ hτ B _ := by
    obtain ⟨θ, hθ⟩ := hF.exists_isHeightAlong hγ
    rw [(hθ.comp hτ).heightMeasure_apply (hγ.comp hτ), image_comp, hθ.heightMeasure_apply hγ]
  measure_isotopy H hH h0 h1 := by
    obtain ⟨Θ, hi, hΘ0, hΘ1, hΘ⟩ := hF.exists_continuousMap H hH h0 h1
    have h : ∀ t, F.IsHeightAlong (H.curry t) fun s => Θ (t, s) := fun t =>
      ⟨by fun_prop, hi t, fun e he s hs => (hΘ e he (t, s) hs).imp fun _ hg =>
        (Continuous.prodMk_right t).continuousAt.eventually hg⟩
    rw [(h 0).heightMeasure_univ (hH 0), (h 1).heightMeasure_univ (hH 1), hΘ0 1, hΘ1 1]

/-- The imaginary parts of the charts are heights. -/
theorem MeasuredFoliation.isHeight_ofHeights {P : Set S} {F : SingularFoliation S}
    {hF : F.HasHeights} {hP : ∀ q ∈ F.singular, ∃ k, (3 ≤ k ∨ k = 1 ∧ q ∈ P) ∧ F.HasProngs q k}
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ F.charts) {x : S} (hx : x ∈ e.source) :
    (ofHeights F hF hP).IsHeight (fun w => (e w).im) x where
  hasLevels := SingularFoliation.hasLevels_im he hx
  continuousAt := by
    filter_upwards [e.open_source.mem_nhds hx] with w hw
    exact Complex.continuous_im.continuousAt.comp (e.continuousAt hw)
  measure_eq := by
    refine ⟨e.source, e.open_source.mem_nhds hx, fun γ (hγ : F.IsTransverseArc γ) hγe => ?_⟩
    have hs : ∀ t, γ t ∈ e.source := fun t => hγe (mem_range_self t)
    have hc : Continuous fun t => (e (γ t)).im :=
      Complex.continuous_im.comp (e.continuousOn.comp_continuous γ.continuous hs)
    have hi := SingularFoliation.IsTransverseArc.injective_comp (Y := fun w => (e w).im) hγ
      (fun t => SingularFoliation.hasLevels_im he (hs t)) hc
    refine SingularFoliation.IsHeightAlong.heightMeasure_univ hγ ⟨hc, hi, fun e' he' t ht => ?_⟩
    obtain ⟨g, hg⟩ := hF.compatible e' he' e he (γ t) ⟨ht, hs t⟩
    exact ⟨g, γ.continuous.continuousAt.eventually hg⟩

end Surface
