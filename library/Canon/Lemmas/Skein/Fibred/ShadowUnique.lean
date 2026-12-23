/-
Shadow diagrams over a surface: independence of the parametrisation of the curves, uniqueness,
locality of the marks, and uniqueness of the value of a regular band germ.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwistFraming
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.Fibred.ShadowDiagram
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.SurfaceDiagram.LocalModels
import Canon.Lemmas.Reidemeister.PlaneLines
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Uniqueness of the shadow diagram and of the value of a band germ

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface.  A shadow
diagram of a system of curves of `M` (`Skein.Fibred.IsShadowDiagram`) has the shadows of the
curves as its curves, and at every double point it marks the pair of opposite corners swept
counterclockwise from the upper branch to the lower branch, described through the parameters of
the two branches.  This file shows that this description does not depend on the parametrisation
of the curves and that it determines the diagram, so that a regular band germ has at most one
value, and band germs framing the same curves with the same tangent planes have the same value.
The mark at a point is determined by the curves over a neighbourhood of the point.

A change of the parameter of a branch with nonzero derivative moves the parameter in the
direction of the derivative and multiplies the velocity by the derivative; so the sign condition
which cuts out the marked pair of corners is the same before and after, and small corners of one
parametrisation lie between small corners of the other.

## Main results

* `Skein.Fibred.exists_cornerSet_subset_comp`,
  `Skein.Fibred.exists_forall_germ_cornerSet_comp`: the corners at a crossing of two plane curves
  under changes of parameter.
* `Skein.Fibred.IsShadowDiagram.of_reparam`: a shadow diagram of curves is a shadow diagram of
  the same curves with other parameters and another numbering.
* `Skein.Fibred.IsShadowDiagram.unique`: a core system with regular shadows has at most one
  shadow diagram.
* `Skein.Fibred.IsShadowDiagram.crossings_eq_empty`: the shadow diagram of regular shadows
  without double points has no crossing.
* `Skein.Fibred.IsShadowDiagram.mark_eq_of_eventually_eq`: the mark of a shadow diagram at a
  point depends only on the curves over a neighbourhood of the point, up to their parameters.
* `Skein.Fibred.IsRegularGerm.exists_isValue`, `Skein.Fibred.IsValue.unique`: a regular band
  germ has exactly one value.
* `Skein.Fibred.SameFraming.isValue_eq`: regular band germs with the same framing have the same
  value.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

/-! ### Changes of parameter near a point -/

/-- Near a point where it has a nonzero derivative, a function of one real variable moves in
the direction of its derivative: the increment of the function and the derivative times the
increment of the variable have the same sign. -/
theorem exists_pos_forall_mul_pos_of_hasDerivAt {ρ : ℝ → ℝ} {s d : ℝ} (h : HasDerivAt ρ d s)
    (hd : d ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ a, |a| < δ → a ≠ 0 → 0 < (ρ (s + a) - ρ s) * (d * a) := by
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos (abs_pos.2 hd))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨δ, hδ, fun a ha ha0 => ?_⟩
  have h1 := hball (y := a) (by simpa using ha)
  simp only [smul_eq_mul, Real.norm_eq_abs] at h1
  have h2 : 0 < |d| * |a| := mul_pos (abs_pos.2 hd) (abs_pos.2 ha0)
  have h3 : |ρ (s + a) - ρ s - a * d| < |d| * |a| := by nlinarith
  have h4 : (d * a) ^ 2 = (|d| * |a|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]
  have h5 := abs_lt.1 h3
  rcases lt_or_gt_of_ne (mul_ne_zero hd ha0) with hneg | hpos
  · have h6 : |d| * |a| = -(d * a) := by rw [← abs_mul, abs_of_neg hneg]
    nlinarith
  · have h6 : |d| * |a| = d * a := by rw [← abs_mul, abs_of_pos hpos]
    nlinarith

/-- A function of one real variable is small near a point of continuity. -/
theorem exists_pos_forall_abs_sub_lt_of_continuousAt {ρ : ℝ → ℝ} {s : ℝ} (h : ContinuousAt ρ s)
    {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ a, |a| < δ → |ρ (s + a) - ρ s| < η := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 h η hη
  refine ⟨δ, hδ, fun a ha => ?_⟩
  have := hball (x := s + a) (by simpa [Real.dist_eq] using ha)
  simpa [Real.dist_eq] using this

/-- A function of one real variable with a nonzero strict derivative at a point takes every
value near its value there at a nearby point. -/
theorem exists_pos_forall_exists_of_hasStrictDerivAt {ρ : ℝ → ℝ} {s d : ℝ}
    (h : HasStrictDerivAt ρ d s) (hd : d ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a', |a'| < δ → ∃ a, |a| < η ∧ ρ (s + a) = ρ s + a' := by
  have hmem : ρ '' Metric.ball s η ∈ 𝓝 (ρ s) := by
    rw [← HasStrictDerivAt.map_nhds_eq h hd]
    exact image_mem_map (Metric.ball_mem_nhds s hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨δ, hδ, fun a' ha' => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hball (show ρ s + a' ∈ Metric.ball (ρ s) δ by
    simpa [Real.dist_eq] using ha')
  refine ⟨u - s, by simpa [Real.dist_eq] using hu, ?_⟩
  rw [add_sub_cancel, hu']

/-! ### Corners under a change of parameter -/

variable {F : Type*} [TopologicalSpace F]

/-- The corners at a crossing grow with their size. -/
theorem cornerSet_mono (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : ℝ) {η η' : ℝ} (h : η ≤ η') :
    cornerSet e γ₁ γ₂ s₁ s₂ η ⊆ cornerSet e γ₁ γ₂ s₁ s₂ η' := by
  rintro q ⟨hq, a, b, ha, hb, hpos, heq⟩
  exact ⟨hq, a, b, ha.trans_le h, hb.trans_le h, hpos, heq⟩

/-- **Transfer of corners.**  Let two pairs of plane curves meet at the same point, and let
every point near the meeting point on each curve of the first pair be a nearby point of the
corresponding curve of the second pair, the two parameters moving in directions related by the
signs of `κ₁` and `κ₂`, the factors by which the determinants of the velocities differ.  Then
the corners of the first pair lie in the corners of the second pair. -/
theorem cornerSet_subset_of_forall {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₂ γ₁' γ₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ t₁ t₂ η η' κ₁ κ₂ : ℝ}
    (h0 : γ₁ s₁ = γ₁' t₁)
    (hdet : planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) =
      κ₁ * κ₂ * planeDet (deriv γ₁' t₁) (deriv γ₂' t₂))
    (H₁ : ∀ a, |a| < η → a ≠ 0 →
      ∃ a', |a'| < η' ∧ γ₁ (s₁ + a) = γ₁' (t₁ + a') ∧ 0 < a' * (κ₁ * a))
    (H₂ : ∀ b, |b| < η → b ≠ 0 →
      ∃ b', |b'| < η' ∧ γ₂ (s₂ + b) = γ₂' (t₂ + b') ∧ 0 < b' * (κ₂ * b)) :
    cornerSet e γ₁ γ₂ s₁ s₂ η ⊆ cornerSet e γ₁' γ₂' t₁ t₂ η' := by
  rintro q ⟨hq, a, b, ha, hb, hpos, heq⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hpos
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hpos
  obtain ⟨a', ha', e1, p1⟩ := H₁ a ha ha0
  obtain ⟨b', hb', e2, p2⟩ := H₂ b hb hb0
  refine ⟨hq, a', b', ha', hb', ?_, by rw [heq, e1, e2, h0]⟩
  set d' := planeDet (deriv γ₁' t₁) (deriv γ₂' t₂) with hd'
  rw [hdet] at hpos
  have hd0 : d' ≠ 0 := by
    rintro h
    rw [h] at hpos
    simp at hpos
  have hprod : 0 < a' * (d' * b') * (a * (κ₁ * κ₂ * d' * b)) := by
    have : a' * (d' * b') * (a * (κ₁ * κ₂ * d' * b)) =
        a' * (κ₁ * a) * (b' * (κ₂ * b)) * d' ^ 2 := by ring
    rw [this]
    exact mul_pos (mul_pos p1 p2) (by positivity)
  exact pos_of_mul_pos_left hprod hpos.le

/-- **Corners under a change of parameter.**  If the two curves of a crossing are composed with
changes of parameter having nonzero strict derivatives at the parameters of the crossing, then
the corners of the composed curves and of the original ones are cofinal in each other: every
corner of one kind contains a smaller corner of the other kind. -/
theorem exists_cornerSet_subset_comp {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₂ γ₁' γ₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ → ℝ} {s₁ s₂ d₁ d₂ : ℝ}
    (h₁ : ∀ u, γ₁ u = γ₁' (ρ₁ u)) (h₂ : ∀ u, γ₂ u = γ₂' (ρ₂ u))
    (hρ₁ : HasStrictDerivAt ρ₁ d₁ s₁) (hρ₂ : HasStrictDerivAt ρ₂ d₂ s₂) (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) (hγ₁ : DifferentiableAt ℝ γ₁' (ρ₁ s₁))
    (hγ₂ : DifferentiableAt ℝ γ₂' (ρ₂ s₂)) :
    (∀ η', 0 < η' → ∃ η, 0 < η ∧
      cornerSet e γ₁ γ₂ s₁ s₂ η ⊆ cornerSet e γ₁' γ₂' (ρ₁ s₁) (ρ₂ s₂) η') ∧
    ∀ η, 0 < η → ∃ η', 0 < η' ∧
      cornerSet e γ₁' γ₂' (ρ₁ s₁) (ρ₂ s₂) η' ⊆ cornerSet e γ₁ γ₂ s₁ s₂ η := by
  have hdγ₁ : deriv γ₁ s₁ = d₁ • deriv γ₁' (ρ₁ s₁) := by
    have : γ₁ = γ₁' ∘ ρ₁ := funext h₁
    rw [this]
    exact (hγ₁.hasDerivAt.scomp s₁ hρ₁.hasDerivAt).deriv
  have hdγ₂ : deriv γ₂ s₂ = d₂ • deriv γ₂' (ρ₂ s₂) := by
    have : γ₂ = γ₂' ∘ ρ₂ := funext h₂
    rw [this]
    exact (hγ₂.hasDerivAt.scomp s₂ hρ₂.hasDerivAt).deriv
  have hdet : planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) =
      d₁ * d₂ * planeDet (deriv γ₁' (ρ₁ s₁)) (deriv γ₂' (ρ₂ s₂)) := by
    rw [hdγ₁, hdγ₂, planeDet_smul_left, planeDet_smul_right]
    ring
  obtain ⟨δB₁, hδB₁, hB₁⟩ := exists_pos_forall_mul_pos_of_hasDerivAt hρ₁.hasDerivAt hd₁
  obtain ⟨δB₂, hδB₂, hB₂⟩ := exists_pos_forall_mul_pos_of_hasDerivAt hρ₂.hasDerivAt hd₂
  refine ⟨fun η' hη' => ?_, fun η hη => ?_⟩
  · obtain ⟨δA₁, hδA₁, hA₁⟩ :=
      exists_pos_forall_abs_sub_lt_of_continuousAt hρ₁.hasDerivAt.continuousAt hη'
    obtain ⟨δA₂, hδA₂, hA₂⟩ :=
      exists_pos_forall_abs_sub_lt_of_continuousAt hρ₂.hasDerivAt.continuousAt hη'
    refine ⟨min (min δA₁ δA₂) (min δB₁ δB₂),
      lt_min (lt_min hδA₁ hδA₂) (lt_min hδB₁ hδB₂), ?_⟩
    refine cornerSet_subset_of_forall (κ₁ := d₁) (κ₂ := d₂) (h₁ s₁) hdet
      (fun a ha ha0 => ⟨ρ₁ (s₁ + a) - ρ₁ s₁, hA₁ a ?_, by rw [h₁, add_sub_cancel], hB₁ a ?_ ha0⟩)
      (fun b hb hb0 => ⟨ρ₂ (s₂ + b) - ρ₂ s₂, hA₂ b ?_, by rw [h₂, add_sub_cancel], hB₂ b ?_ hb0⟩)
    · exact ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hb.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    · exact hb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  · obtain ⟨δC₁, hδC₁, hC₁⟩ := exists_pos_forall_exists_of_hasStrictDerivAt hρ₁ hd₁
      (lt_min hη hδB₁)
    obtain ⟨δC₂, hδC₂, hC₂⟩ := exists_pos_forall_exists_of_hasStrictDerivAt hρ₂ hd₂
      (lt_min hη hδB₂)
    have hdet' : planeDet (deriv γ₁' (ρ₁ s₁)) (deriv γ₂' (ρ₂ s₂)) =
        d₁⁻¹ * d₂⁻¹ * planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) := by
      rw [hdet]
      field_simp
    have key : ∀ {ρ : ℝ → ℝ} {s d δB η : ℝ}, d ≠ 0 →
        (∀ a, |a| < δB → a ≠ 0 → 0 < (ρ (s + a) - ρ s) * (d * a)) → ∀ a a' : ℝ,
        |a| < min η δB → ρ (s + a) = ρ s + a' → a' ≠ 0 → 0 < a * (d⁻¹ * a') := by
      intro ρ s d δB η hd hB a a' ha hρa ha'0
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [add_zero] at hρa
        exact ha'0 (by linarith)
      have h3 := hB a (ha.trans_le (min_le_right _ _)) ha0
      rw [hρa, add_sub_cancel_left] at h3
      have h4 : a * (d⁻¹ * a') = a' * (d * a) * (d⁻¹) ^ 2 := by
        field_simp
      rw [h4]
      exact mul_pos h3 (by positivity)
    refine ⟨min δC₁ δC₂, lt_min hδC₁ hδC₂, ?_⟩
    refine cornerSet_subset_of_forall (κ₁ := d₁⁻¹) (κ₂ := d₂⁻¹) (h₁ s₁).symm hdet'
      (fun a' ha' ha'0 => ?_) (fun b' hb' hb'0 => ?_)
    · obtain ⟨a, ha, hρa⟩ := hC₁ a' (ha'.trans_le (min_le_left _ _))
      exact ⟨a, ha.trans_le (min_le_left _ _), by rw [h₁, hρa], key hd₁ hB₁ a a' ha hρa ha'0⟩
    · obtain ⟨b, hb, hρb⟩ := hC₂ b' (hb'.trans_le (min_le_right _ _))
      exact ⟨b, hb.trans_le (min_le_left _ _), by rw [h₂, hρb], key hd₂ hB₂ b b' hb hρb hb'0⟩

/-- A germ of a set which is the germ of two sets is the germ of every set between them. -/
theorem germ_eq_of_subset_of_subset {X : Type*} [TopologicalSpace X] {y : X} {A B C : Set X}
    {m : Filter.Germ (𝓝 y) Prop}
    (hA : m = ((fun q => q ∈ A : X → Prop) : Filter.Germ (𝓝 y) Prop))
    (hC : m = ((fun q => q ∈ C : X → Prop) : Filter.Germ (𝓝 y) Prop)) (hAB : A ⊆ B)
    (hBC : B ⊆ C) : m = ((fun q => q ∈ B : X → Prop) : Filter.Germ (𝓝 y) Prop) := by
  rw [hC, germ_eq_iff]
  filter_upwards [germ_eq_iff.1 (hA.symm.trans hC)] with q hq
  exact ⟨fun h => hAB (hq.2 h), fun h => hBC h⟩

/-- **The marked corners do not depend on the parameters of the branches.**  If a germ of a set
is the germ of all small corners at a crossing of two plane curves, it is also the germ of all
small corners of the two curves of which they are reparametrisations. -/
theorem exists_forall_germ_cornerSet_comp
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₂ γ₁' γ₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ → ℝ} {s₁ s₂ d₁ d₂ : ℝ}
    (h₁ : ∀ u, γ₁ u = γ₁' (ρ₁ u)) (h₂ : ∀ u, γ₂ u = γ₂' (ρ₂ u))
    (hρ₁ : HasStrictDerivAt ρ₁ d₁ s₁) (hρ₂ : HasStrictDerivAt ρ₂ d₂ s₂) (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) (hγ₁ : DifferentiableAt ℝ γ₁' (ρ₁ s₁))
    (hγ₂ : DifferentiableAt ℝ γ₂' (ρ₂ s₂)) {y : F} {m : Filter.Germ (𝓝 y) Prop} {η₀ : ℝ}
    (hη₀ : 0 < η₀)
    (hm : ∀ η ∈ Ioo 0 η₀, m = ((fun q => q ∈ cornerSet e γ₁ γ₂ s₁ s₂ η : F → Prop) :
      Filter.Germ (𝓝 y) Prop)) :
    ∃ η₀' : ℝ, 0 < η₀' ∧ ∀ η' ∈ Ioo 0 η₀',
      m = ((fun q => q ∈ cornerSet e γ₁' γ₂' (ρ₁ s₁) (ρ₂ s₂) η' : F → Prop) :
        Filter.Germ (𝓝 y) Prop) := by
  obtain ⟨hfor, hrev⟩ := exists_cornerSet_subset_comp (e := e) h₁ h₂ hρ₁ hρ₂ hd₁ hd₂ hγ₁ hγ₂
  obtain ⟨η₀', hη₀', hsub⟩ := hrev (η₀ / 2) (half_pos hη₀)
  refine ⟨η₀', hη₀', fun η' hη' => ?_⟩
  obtain ⟨η₁, hη₁, hsub₁⟩ := hfor η' hη'.1
  exact germ_eq_of_subset_of_subset
    (hm (min η₁ (η₀ / 2)) ⟨lt_min hη₁ (half_pos hη₀),
      (min_le_right _ _).trans_lt (half_lt_self hη₀)⟩)
    (hm (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩)
    ((cornerSet_mono e γ₁ γ₂ s₁ s₂ (min_le_left _ _)).trans hsub₁)
    ((cornerSet_mono e γ₁' γ₂' _ _ hη'.2.le).trans hsub)

/-- **Corners are local.**  The corners of small size at a crossing of two plane curves depend
only on the germs of the two curves at the parameters of the crossing. -/
theorem exists_forall_cornerSet_eq_of_eventuallyEq
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    {γ₁ γ₂ γ₁' γ₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ} (h₁ : γ₁ =ᶠ[𝓝 s₁] γ₁')
    (h₂ : γ₂ =ᶠ[𝓝 s₂] γ₂') :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ≤ η₀,
      cornerSet e γ₁ γ₂ s₁ s₂ η = cornerSet e γ₁' γ₂' s₁ s₂ η := by
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h₁
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.eventually_nhds_iff.1 h₂
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun η hη => ?_⟩
  have d₁ : deriv γ₁ s₁ = deriv γ₁' s₁ := h₁.deriv_eq
  have d₂ : deriv γ₂ s₂ = deriv γ₂' s₂ := h₂.deriv_eq
  have e₁ : ∀ a : ℝ, |a| < η → γ₁ (s₁ + a) = γ₁' (s₁ + a) := fun a ha =>
    hb₁ (by rw [Real.dist_eq]; simpa using ha.trans_le (hη.trans (min_le_left _ _)))
  have e₂ : ∀ b : ℝ, |b| < η → γ₂ (s₂ + b) = γ₂' (s₂ + b) := fun b hb =>
    hb₂ (by rw [Real.dist_eq]; simpa using hb.trans_le (hη.trans (min_le_right _ _)))
  have e₀ : γ₁ s₁ = γ₁' s₁ := h₁.self_of_nhds
  ext q
  constructor
  · rintro ⟨hq, a, b, ha, hb, hpos, heq⟩
    exact ⟨hq, a, b, ha, hb, by rw [← d₁, ← d₂]; exact hpos,
      by rw [heq, e₁ a ha, e₂ b hb, e₀]⟩
  · rintro ⟨hq, a, b, ha, hb, hpos, heq⟩
    exact ⟨hq, a, b, ha, hb, by rw [d₁, d₂]; exact hpos,
      by rw [heq, e₁ a ha, e₂ b hb, e₀]⟩

/-! ### Changes of parameter of closed curves -/

/-- A continuous function of one real variable which shifts by `1` or by `-1` when its variable
shifts by `1` is onto. -/
theorem surjective_of_forall_add_one {ρ : ℝ → ℝ} (hc : Continuous ρ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h : ∀ s, ρ (s + 1) = ρ s + ε) : Function.Surjective ρ := by
  intro t
  obtain ⟨N, hN⟩ := exists_nat_ge |t - ρ 0|
  have h1 := apply_add_intCast_of_apply_add_one h 0 (N : ℤ)
  have h2 := apply_add_intCast_of_apply_add_one h 0 (-(N : ℤ))
  simp only [zero_add, Int.cast_natCast, Int.cast_neg] at h1 h2
  have hmem : t ∈ uIcc (ρ (-(N : ℝ))) (ρ (N : ℝ)) := by
    rw [h1, h2]
    have := abs_le.1 hN
    rcases hε with rfl | rfl
    · exact mem_uIcc_of_le (by linarith) (by linarith)
    · exact mem_uIcc_of_ge (by linarith) (by linarith)
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hc.continuousOn hmem
  exact ⟨u, hu⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **Shadow diagrams do not depend on the parametrisation of the curves.**  If the curves `c'`
are the curves `c` up to a bijection of the components and, on each of them, a smooth change of
parameter with nowhere vanishing derivative which commutes with the shift by a period up to
sign, then a shadow diagram of the curves `c` is a shadow diagram of the curves `c'`. -/
theorem IsShadowDiagram.of_reparam [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation I M} {p : M → F} {n n' : ℕ}
    {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M} (hc' : IsCoreSystem I c') {σ : Fin n ≃ Fin n'}
    {ρ : Fin n → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ s, deriv (ρ i) s ≠ 0) ∧
      ((∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1))
    (hcc : ∀ i s, c' (σ i) (ρ i s) = c i s) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p c D) : IsShadowDiagram o p c' D := by
  have hshift : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s, ρ i (s + 1) = ρ i s + ε := by
    intro i
    rcases (hρ i).2.2 with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [h s]; ring⟩
  have hsurj : ∀ i, Function.Surjective (ρ i) := fun i => by
    obtain ⟨ε, hε, h⟩ := hshift i
    exact surjective_of_forall_add_one (hρ i).1.continuous hε h
  refine ⟨hD.1.trans (Set.ext fun y => ⟨?_, ?_⟩), ?_⟩
  · rintro ⟨i, s, h⟩
    exact ⟨σ i, ρ i s, by rw [hcc]; exact h⟩
  · rintro ⟨i', t, h⟩
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨s, rfl⟩ := hsurj i t
    exact ⟨i, s, by rw [← hcc]; exact h⟩
  · intro e ψ hψ i' j' t t' heq hsrc hne hlt
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨j, rfl⟩ := σ.surjective j'
    obtain ⟨s, rfl⟩ := hsurj i t
    obtain ⟨s', rfl⟩ := hsurj j t'
    have hne' : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) := by
      rintro ⟨rfl, k, rfl⟩
      obtain ⟨ε, hε, h⟩ := hshift i
      refine hne ⟨rfl, ?_⟩
      rw [apply_add_intCast_of_apply_add_one h s k]
      rcases hε with rfl | rfl
      · exact ⟨k, by ring⟩
      · exact ⟨-k, by push_cast; ring⟩
    have hsrc' : p (c' (σ j) (ρ j s')) ∈ e.source := heq ▸ hsrc
    simp only [hcc] at heq hsrc hlt hsrc'
    obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ i j s s' heq hsrc hne' hlt
    simp only [← hcc i s] at hsrc
    simp only [← hcc j s'] at hsrc'
    rw [hcc i s]
    exact exists_forall_germ_cornerSet_comp
      (γ₁ := fun u => e (p (c i u))) (γ₂ := fun u => e (p (c j u)))
      (γ₁' := fun u => e (p (c' (σ i) u))) (γ₂' := fun u => e (p (c' (σ j) u)))
      (fun u => by simp only [hcc]) (fun u => by simp only [hcc])
      ((hρ i).1.contDiffAt.hasStrictDerivAt (by simp))
      ((hρ j).1.contDiffAt.hasStrictDerivAt (by simp)) ((hρ i).2.1 s) ((hρ j).2.1 s')
      ((hψ.contDiffAt_comp (hc'.1 (σ i)) (hc'.2.2.2.2 _ _) hsrc).differentiableAt (by simp))
      ((hψ.contDiffAt_comp (hc'.1 (σ j)) (hc'.2.2.2.2 _ _) hsrc').differentiableAt (by simp))
      hη₀ hm

/-! ### Uniqueness of the shadow diagram -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Two different points of the image of a fibre chart with the same shadow have different
heights. -/
theorem IsFibreChart.chartHeight_ne {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) {x x' : M} (hx : x ∈ range ψ) (hx' : x' ∈ range ψ)
    (hp : p x = p x') (hne : x ≠ x') : chartHeight ψ x ≠ chartHeight ψ x' := by
  intro heq
  rw [h.chartHeight_eq hx, h.chartHeight_eq hx'] at heq
  have hs : shadowL (fibreInv ψ x) = shadowL (fibreInv ψ x') := by
    rw [← h.chart_proj_fibreInv hx, ← h.chart_proj_fibreInv hx', hp]
  apply hne
  rw [← h.apply_fibreInv hx, ← h.apply_fibreInv hx']
  congr 1
  ext k
  fin_cases k
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
  · exact heq

/-- A shadow diagram marks nothing at a point where the shadows form an arc, and nothing off
the shadows. -/
theorem IsShadowDiagram.mark_eq_of_isArcAt [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D) {y : F}
    (harc : y ∈ {y | ∃ i s, p (c i s) = y} → IsArcAt {y | ∃ i s, p (c i s) = y} y) :
    D.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
  refine D.mark_eq y fun hcr => ?_
  have hmem : y ∈ D.carrier := hcr.mem
  rw [hD.1] at hmem hcr
  exact not_isCrossingAt_of_isArcAt (harc hmem) _ hcr

/-- **Uniqueness of the shadow diagram.**  Curves forming a core system whose shadows are arcs
away from their double points have at most one shadow diagram: the marked pair of corners at a
double point is determined by the heights of the two branches, and nothing is marked elsewhere. -/
theorem IsShadowDiagram.unique_of_isArcAt [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (harc : ∀ i s, p (c i s) ∉ crossingSet p c →
      IsArcAt {y | ∃ i s, p (c i s) = y} (p (c i s)))
    {D D' : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    (hD' : IsShadowDiagram o p c D') : D = D' := by
  refine SurfaceDiagram.ext' (hD.1.trans hD'.1.symm) (funext fun y => ?_)
  by_cases hy : y ∈ crossingSet p c
  · obtain ⟨i, j, s, s', rfl, hj, hne⟩ := hy
    obtain ⟨e, ψ, hψ, hsrc⟩ := hp (c i s) (hc.2.2.2.2 i s)
    have hsrc' : p (c j s') ∈ e.source := hj ▸ hsrc
    have hx : c i s ∈ range ψ := hψ.mem_range _ (hc.2.2.2.2 i s) hsrc
    have hx' : c j s' ∈ range ψ := hψ.mem_range _ (hc.2.2.2.2 j s') hsrc'
    have hne' : c i s ≠ c j s' := fun h => hne (hc.2.2.2.1 i j s s' h)
    rcases lt_or_gt_of_ne (hψ.chartHeight_ne hx hx' hj.symm hne') with hlt | hgt
    · have hne'' : ¬ (j = i ∧ ∃ k : ℤ, s = s' + k) := by
        rintro ⟨rfl, k, rfl⟩
        exact hne ⟨rfl, -k, by push_cast; ring⟩
      obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ j i s' s hj hsrc' hne'' hlt
      obtain ⟨η₀', hη₀', hm'⟩ := hD'.2 e ψ hψ j i s' s hj hsrc' hne'' hlt
      have hpos : 0 < min η₀ η₀' / 2 := half_pos (lt_min hη₀ hη₀')
      have hlt' : min η₀ η₀' / 2 < min η₀ η₀' := half_lt_self (lt_min hη₀ hη₀')
      rw [← hj, hm _ ⟨hpos, hlt'.trans_le (min_le_left _ _)⟩,
        hm' _ ⟨hpos, hlt'.trans_le (min_le_right _ _)⟩]
    · obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ i j s s' hj.symm hsrc hne hgt
      obtain ⟨η₀', hη₀', hm'⟩ := hD'.2 e ψ hψ i j s s' hj.symm hsrc hne hgt
      have hpos : 0 < min η₀ η₀' / 2 := half_pos (lt_min hη₀ hη₀')
      have hlt' : min η₀ η₀' / 2 < min η₀ η₀' := half_lt_self (lt_min hη₀ hη₀')
      rw [hm _ ⟨hpos, hlt'.trans_le (min_le_left _ _)⟩,
        hm' _ ⟨hpos, hlt'.trans_le (min_le_right _ _)⟩]
  · have harc' : y ∈ {y | ∃ i s, p (c i s) = y} → IsArcAt {y | ∃ i s, p (c i s) = y} y := by
      rintro ⟨i, s, rfl⟩
      exact harc i s hy
    rw [hD.mark_eq_of_isArcAt harc', hD'.mark_eq_of_isArcAt harc']

/-- **Uniqueness of the shadow diagram.**  A core system with regular shadows has at most one
shadow diagram. -/
theorem IsShadowDiagram.unique [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) {D D' : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p c D) (hD' : IsShadowDiagram o p c D') : D = D' :=
  hD.unique_of_isArcAt hp.1 hc (fun _ _ hy => hreg.isArcAt_shadow hp hc hy) hD'

/-- **Shadows without double points.**  A shadow diagram of a core system with
regular shadows which have no double point has no crossing. -/
theorem IsShadowDiagram.crossings_eq_empty [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) (h0 : crossingSet p c = ∅)
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D) : D.crossings = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  have hcr : IsCrossingAt D.carrier y (D.mark y) := hy
  have hmem : y ∈ D.carrier := hcr.mem
  rw [hD.1] at hmem hcr
  obtain ⟨i, s, rfl⟩ := hmem
  have hy0 : p (c i s) ∉ crossingSet p c := by
    rw [h0]
    exact Set.notMem_empty _
  exact not_isCrossingAt_of_isArcAt (hreg.isArcAt_shadow hp hc hy0) _ hcr

/-! ### Locality of the marks -/

/-- The marks of two shadow diagrams agree at a double point whose two branches in the second
system of curves are, near the double point, the two branches in the first system run through
by functions with nonzero derivatives. -/
theorem IsShadowDiagram.mark_eq_of_eventuallyEq_comp [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation I M} {p : M → F}
    {n n' : ℕ} {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c)
    (hc' : IsCoreSystem I c') {D D' : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p c D) (hD' : IsShadowDiagram o p c' D')
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {i j : Fin n'} {s s' : ℝ} {i₀ j₀ : Fin n} {θ θ' : ℝ → ℝ}
    (heq : p (c' i s) = p (c' j s')) (hsrc : p (c' i s) ∈ e.source)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k))
    (hlt : chartHeight ψ (c' j s') < chartHeight ψ (c' i s))
    (hθ : ContDiffAt ℝ ∞ θ s) (hdθ : deriv θ s ≠ 0) (hev : ∀ᶠ r in 𝓝 s, c' i r = c i₀ (θ r))
    (hθ' : ContDiffAt ℝ ∞ θ' s') (hdθ' : deriv θ' s' ≠ 0)
    (hev' : ∀ᶠ r in 𝓝 s', c' j r = c j₀ (θ' r)) :
    D'.mark (p (c' i s)) = D.mark (p (c' i s)) := by
  have hx : c' i s = c i₀ (θ s) := hev.self_of_nhds
  have hx' : c' j s' = c j₀ (θ' s') := hev'.self_of_nhds
  have hne₀ : ¬ (i₀ = j₀ ∧ ∃ k : ℤ, θ' s' = θ s + k) := by
    rintro ⟨rfl, k, hk⟩
    refine hne (hc'.2.2.2.1 i j s s' ?_)
    rw [hx, hx', hk, hc.apply_add_intCast]
  have hsrc' : p (c' j s') ∈ e.source := heq ▸ hsrc
  obtain ⟨η₁, hη₁, hm'⟩ := hD'.2 e ψ hψ i j s s' heq hsrc hne hlt
  obtain ⟨η₂, hη₂, hm⟩ := hD.2 e ψ hψ i₀ j₀ (θ s) (θ' s') (by rw [← hx, ← hx', heq])
    (by rw [← hx]; exact hsrc) hne₀ (by rw [← hx, ← hx']; exact hlt)
  -- the branches of `c'` agree near the double point with the branches of `c` after `θ`, `θ'`
  obtain ⟨η₃, hη₃, hloc⟩ := exists_forall_cornerSet_eq_of_eventuallyEq e
    (γ₁ := fun t => e (p (c' i t))) (γ₂ := fun t => e (p (c' j t)))
    (γ₁' := fun t => e (p (c i₀ (θ t)))) (γ₂' := fun t => e (p (c j₀ (θ' t)))) (s₁ := s)
    (s₂ := s') (hev.mono fun r hr => by simp only [hr])
    (hev'.mono fun r hr => by simp only [hr])
  have hm'' : ∀ η ∈ Ioo 0 (min η₁ η₃), D'.mark (p (c' i s)) =
      ((fun q => q ∈ cornerSet e (fun t => e (p (c i₀ (θ t)))) (fun t => e (p (c j₀ (θ' t))))
        s s' η : F → Prop) : Filter.Germ (𝓝 (p (c' i s))) Prop) := by
    intro η hη
    rw [← hloc η (hη.2.le.trans (min_le_right _ _))]
    exact hm' η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  obtain ⟨η₄, hη₄, hm₄⟩ := exists_forall_germ_cornerSet_comp
    (γ₁ := fun t => e (p (c i₀ (θ t)))) (γ₂ := fun t => e (p (c j₀ (θ' t))))
    (γ₁' := fun u => e (p (c i₀ u))) (γ₂' := fun u => e (p (c j₀ u))) (ρ₁ := θ) (ρ₂ := θ')
    (fun _ => rfl) (fun _ => rfl) (hθ.hasStrictDerivAt (by simp)) (hθ'.hasStrictDerivAt (by simp))
    hdθ hdθ'
    ((hψ.contDiffAt_comp (hc.1 i₀) (hc.2.2.2.2 _ _) (by rw [← hx]; exact hsrc)).differentiableAt
      (by simp))
    ((hψ.contDiffAt_comp (hc.1 j₀) (hc.2.2.2.2 _ _)
      (by rw [← hx']; exact hsrc')).differentiableAt (by simp))
    (lt_min hη₁ hη₃) hm''
  have hpos : 0 < min η₂ η₄ / 2 := half_pos (lt_min hη₂ hη₄)
  have hlt' : min η₂ η₄ / 2 < min η₂ η₄ := half_lt_self (lt_min hη₂ hη₄)
  rw [hm₄ _ ⟨hpos, hlt'.trans_le (min_le_right _ _)⟩]
  have h2 := hm _ ⟨hpos, hlt'.trans_le (min_le_left _ _)⟩
  rw [← hx] at h2
  exact h2.symm

/-- **The mark of a shadow diagram is local.**  Let `D`, `D'` be shadow diagrams of two core
systems `c`, `c'` with regular shadows which over a neighbourhood `N` of the point `y` of the
surface are the same curves up to the parameters: near every parameter of `c'` with shadow in
`N` the curve of `c'` is a curve of `c` run through by a function with nonzero derivative, and
every point of `c` with shadow in `N` is a point of `c'`.  Then `D` and `D'` have the same mark
at `y`. -/
theorem IsShadowDiagram.mark_eq_of_eventually_eq [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p) {n n' : ℕ}
    {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (hreg : IsRegularOver o p c univ) (hreg' : IsRegularOver o p c' univ)
    {D D' : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    (hD' : IsShadowDiagram o p c' D') {y : F} {N : Set F} (hN : N ∈ 𝓝 y)
    (hloc : ∀ i s, p (c' i s) ∈ N → ∃ (i₀ : Fin n) (θ : ℝ → ℝ), ContDiffAt ℝ ∞ θ s ∧
      deriv θ s ≠ 0 ∧ ∀ᶠ r in 𝓝 s, c' i r = c i₀ (θ r))
    (hsurj : ∀ i s, p (c i s) ∈ N → ∃ i' s', c' i' s' = c i s) :
    D'.mark y = D.mark y := by
  have hyN : y ∈ N := mem_of_mem_nhds hN
  by_cases hy : y ∈ crossingSet p c'
  · obtain ⟨i, j, s, s', rfl, hj, hne⟩ := hy
    obtain ⟨i₀, θ, hθ, hdθ, hev⟩ := hloc i s hyN
    obtain ⟨j₀, θ', hθ', hdθ', hev'⟩ := hloc j s' (hj ▸ hyN)
    obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 (c' i s) (hc'.2.2.2.2 i s)
    have hsrc' : p (c' j s') ∈ e.source := hj ▸ hsrc
    have hxr : c' i s ∈ range ψ := hψ.mem_range _ (hc'.2.2.2.2 i s) hsrc
    have hxr' : c' j s' ∈ range ψ := hψ.mem_range _ (hc'.2.2.2.2 j s') hsrc'
    have hne' : c' i s ≠ c' j s' := fun h => hne (hc'.2.2.2.1 i j s s' h)
    rcases lt_or_gt_of_ne (hψ.chartHeight_ne hxr hxr' hj.symm hne') with hlt | hgt
    · have hne'' : ¬ (j = i ∧ ∃ k : ℤ, s = s' + k) := by
        rintro ⟨rfl, k, rfl⟩
        exact hne ⟨rfl, -k, by push_cast; ring⟩
      have := hD.mark_eq_of_eventuallyEq_comp hc hc' hD' hψ hj hsrc' hne'' hlt hθ' hdθ' hev' hθ
        hdθ hev
      rwa [hj] at this
    · exact hD.mark_eq_of_eventuallyEq_comp hc hc' hD' hψ hj.symm hsrc hne hgt hθ hdθ hev hθ'
        hdθ' hev'
  · have hy₀ : y ∉ crossingSet p c := by
      rintro ⟨i, j, s, s', rfl, hj, hne⟩
      obtain ⟨i', t, ht⟩ := hsurj i s hyN
      obtain ⟨j', t', ht'⟩ := hsurj j s' (hj ▸ hyN)
      refine hy ⟨i', j', t, t', by rw [ht], by rw [ht', hj], ?_⟩
      rintro ⟨rfl, k, rfl⟩
      refine hne (hc.2.2.2.1 i j s s' ?_)
      rw [← ht, ← ht', hc'.apply_add_intCast]
    rw [hD'.mark_eq_of_isArcAt, hD.mark_eq_of_isArcAt]
    · rintro ⟨i, s, rfl⟩
      exact hreg.isArcAt_shadow hp hc hy₀
    · rintro ⟨i, s, rfl⟩
      exact hreg'.isArcAt_shadow hp hc' hy

/-! ### Existence and uniqueness of the value -/

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **A regular band germ has a value**: its cores have a shadow diagram and it has a
half-twist number. -/
theorem IsRegularGerm.exists_isValue [IsManifold (𝓡∂ 2) ∞ F] [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsRegularGerm o p g) : ∃ x, IsValue R A T o p g x := by
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hg.1.isCoreSystem hg.2.1
  obtain ⟨h, hh⟩ := hg.exists_isHalfTwistNumber hp
  exact ⟨_, D, h, hD, hh, rfl⟩

/-- **The value of a regular band germ is unique**: its cores have one shadow diagram
and it has one half-twist number. -/
theorem IsValue.unique [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsRegularGerm o p g)
    {x x' : LoopSkein T R A (∅ : Set F)} (hx : IsValue R A T o p g x)
    (hx' : IsValue R A T o p g x') : x = x' := by
  obtain ⟨D, k, hD, hk, rfl⟩ := hx
  obtain ⟨D', k', hD', hk', rfl⟩ := hx'
  rw [hD.unique hp hg.1.isCoreSystem hg.2.1 hD', IsHalfTwistNumber.unique hp.1 hg hk hk']

/-- **The value does not depend on the parametrisation of the band**: regular band germs
which frame the same unparametrised curves with the same tangent planes have the same value. -/
theorem SameFraming.isValue_eq [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}
    (h : SameFraming I g g') (hg : IsRegularGerm o p g) (hg' : IsRegularGerm o p g')
    {x x' : LoopSkein T R A (∅ : Set F)} (hx : IsValue R A T o p g x)
    (hx' : IsValue R A T o p g' x') : x = x' := by
  obtain ⟨D, k, hD, hk, rfl⟩ := hx
  obtain ⟨D', k', hD', hk', rfl⟩ := hx'
  have hDg' : IsShadowDiagram o p (fun i s => g' i (s, 0)) D := by
    obtain ⟨σ, ρ, hρ⟩ := h
    exact hD.of_reparam hg'.1.isCoreSystem (σ := σ) (ρ := ρ)
      (fun i => ⟨(hρ i).1, (hρ i).2.1, (hρ i).2.2.1⟩) (fun i s => ((hρ i).2.2.2 s).1)
  rw [hDg'.unique hp hg'.1.isCoreSystem hg'.2.1 hD', h.isHalfTwistNumber_eq hp.1 hg hg' hk hk']

end Skein.Fibred
