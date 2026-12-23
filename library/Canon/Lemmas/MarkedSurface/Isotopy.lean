/-
Isotopies of a space that fix a set of points: reversal, composition, and the similarities of
the Riemann sphere.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isotopies that fix marked points

An isotopy of a space `X` is a family `h : unitInterval → X ≃ₜ X` of homeomorphisms, jointly
continuous in the parameter and the point, that starts at the identity.  Ambient isotopy of subsets
of a marked surface, by isotopies that fix the points of `M`, is an equivalence relation.  The maps
`z ↦ a t * z + b t` give isotopies of the sphere `OnePoint ℂ`.

* `MarkedSurface.exists_isotopy_refl`, `MarkedSurface.exists_isotopy_symm`,
  `MarkedSurface.exists_isotopy_trans`: reflexivity, symmetry and transitivity, in unfolded form.
* `MarkedSurface.equivalence_ambientIsotopic`: ambient isotopy is an equivalence relation.
* `MarkedSurface.exists_isotopy_image`: a homeomorphism at the end of an isotopy relates a set
  to its image.
* `MarkedSurface.continuous_onePointCongr_affine`: joint continuity of the extension to the
  sphere of a continuous family of affine maps of the plane.
* `MarkedSurface.exists_isotopy_mul`: for `c ≠ 0` an isotopy of the sphere fixes `0` and `∞` and
  ends at `z ↦ c * z`.
* `MarkedSurface.exists_isotopy_add`: an isotopy of the sphere fixes `∞` and ends at
  `z ↦ z + b`.
-/

open Set Filter Topology OnePoint

namespace MarkedSurface

section General

variable {X : Type*} [TopologicalSpace X]

/-- The constant isotopy: every subset is carried onto itself by an isotopy fixing any given
set of points. -/
theorem exists_isotopy_refl (M K : Set X) :
    ∃ h : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => h x.1 x.2) ∧
      h 0 = Homeomorph.refl X ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 '' K = K :=
  ⟨fun _ => Homeomorph.refl X, continuous_snd, rfl, fun _ _ _ => rfl, by simp⟩

/-- Reversal of an isotopy: if an isotopy fixing the points of `M` carries `K` onto `K'`, then
another one carries `K'` onto `K`.  The reversed isotopy is `t ↦ h (1 - t) ∘ (h 1)⁻¹`. -/
theorem exists_isotopy_symm {M K K' : Set X}
    (H : ∃ h : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => h x.1 x.2) ∧
      h 0 = Homeomorph.refl X ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 '' K = K') :
    ∃ h : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => h x.1 x.2) ∧
      h 0 = Homeomorph.refl X ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 '' K' = K := by
  obtain ⟨h, hc, h0, hM, hK⟩ := H
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ?_, ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h 1).symm.continuous.comp continuous_snd))
  · ext x
    simp
  · intro t x hx
    have h1 : (h 1).symm x = x := by
      rw [Homeomorph.symm_apply_eq]
      exact (hM 1 x hx).symm
    simp only [Homeomorph.trans_apply, h1]
    exact hM _ x hx
  · rw [← hK]
    ext x
    simp only [unitInterval.symm_one, h0, mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨h 1 x, ⟨x, hx, rfl⟩, by simp⟩

/-- Composition of isotopies: if isotopies fixing the points of `M` carry `K` onto `K'` and `K'`
onto `K''`, then another one carries `K` onto `K''`.  The composite isotopy is
`t ↦ h' t ∘ h t`. -/
theorem exists_isotopy_trans {M K K' K'' : Set X}
    (H : ∃ h : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => h x.1 x.2) ∧
      h 0 = Homeomorph.refl X ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 '' K = K')
    (H' : ∃ h : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => h x.1 x.2) ∧
      h 0 = Homeomorph.refl X ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 '' K' = K'') :
    ∃ h : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => h x.1 x.2) ∧
      h 0 = Homeomorph.refl X ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 '' K = K'' := by
  obtain ⟨h, hc, h0, hM, hK⟩ := H
  obtain ⟨h', hc', h0', hM', hK'⟩ := H'
  refine ⟨fun t => (h t).trans (h' t), ?_, ?_, ?_, ?_⟩
  · exact hc'.comp (continuous_fst.prodMk hc)
  · ext x
    simp [h0, h0']
  · intro t x hx
    simp only [Homeomorph.trans_apply, hM t x hx, hM' t x hx]
  · rw [← hK', ← hK, image_image]
    rfl

/-- Ambient isotopy is an equivalence relation. -/
theorem equivalence_ambientIsotopic (M : Set X) : Equivalence (AmbientIsotopic M) :=
  ⟨exists_isotopy_refl M, exists_isotopy_symm, exists_isotopy_trans⟩

/-- The homeomorphism at the end of an isotopy that fixes the points of `M` relates every subset
to its image. -/
theorem exists_isotopy_image {M : Set X} (K : Set X) (h : unitInterval → X ≃ₜ X)
    (hc : Continuous (fun x : unitInterval × X => h x.1 x.2)) (h0 : h 0 = Homeomorph.refl X)
    (hM : ∀ t, ∀ x ∈ M, h t x = x) :
    ∃ g : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => g x.1 x.2) ∧
      g 0 = Homeomorph.refl X ∧ (∀ t, ∀ x ∈ M, g t x = x) ∧ g 1 '' K = h 1 '' K :=
  ⟨h, hc, h0, hM, rfl⟩

end General

section Sphere

/-- The affine homeomorphism `z ↦ a * z + b` of the plane, for `a ≠ 0`. -/
noncomputable def affineHomeomorph (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)

/-- The value of the affine homeomorphism. -/
theorem affineHomeomorph_apply (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affineHomeomorph a b ha z = a * z + b := rfl

/-- Let `a t ≠ 0` and `b t` be complex numbers depending continuously on a parameter `t` in a
compact space.  The extensions to the sphere of the affine maps `z ↦ a t * z + b t` of the
plane, each fixing `∞`, are jointly continuous in `t` and the point of the sphere. -/
theorem continuous_onePointCongr_affine {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (a b : T → ℂ) (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ t, a t ≠ 0) :
    Continuous fun p : T × OnePoint ℂ =>
      (affineHomeomorph (a p.1) (b p.1) (ha0 p.1)).onePointCongr p.2 := by
  -- uniform bounds on the coefficients
  obtain ⟨m, hm, hma⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ ‖a t‖ := by
    rcases isEmpty_or_nonempty T with hT | hT
    · exact ⟨1, one_pos, fun t => (hT.false t).elim⟩
    · obtain ⟨t₀, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty ha.norm.continuousOn
      exact ⟨‖a t₀‖, norm_pos_iff.2 (ha0 t₀), fun t => ht₀.2 (mem_univ t)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t, ‖b t‖ ≤ B := by
    rcases isEmpty_or_nonempty T with hT | hT
    · exact ⟨0, fun t => (hT.false t).elim⟩
    · obtain ⟨t₀, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hb.norm.continuousOn
      exact ⟨‖b t₀‖, fun t => ht₀.2 (mem_univ t)⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, Homeomorph.onePointCongr_apply, OnePoint.map_infty,
      OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℂ)
    have hmem : (univ : Set T) ×ˢ ((fun z : ℂ => (z : OnePoint ℂ)) ''
        (Metric.closedBall (0 : ℂ) ((R + B) / m))ᶜ ∪ {∞}) ∈ 𝓝 (t₀, (∞ : OnePoint ℂ)) :=
      prod_mem_nhds univ_mem
        (OnePoint.hasBasis_nhds_infty.mem_of_mem
          ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩)
    filter_upwards [hmem] with p hp
    obtain ⟨t, x⟩ := p
    rcases hp.2 with ⟨z, hz, rfl⟩ | hx
    · left
      refine ⟨a t * z + b t, ?_, rfl⟩
      intro hzs
      have h1 : ‖a t * z + b t‖ ≤ R := by simpa using hR hzs
      have h2 : (R + B) / m < ‖z‖ := by simpa using hz
      have h3 : R + B < m * ‖z‖ := by
        rw [div_lt_iff₀ hm] at h2
        linarith
      have h4 : m * ‖z‖ ≤ ‖a t‖ * ‖z‖ := mul_le_mul_of_nonneg_right (hma t) (norm_nonneg z)
      have h5 : ‖a t * z‖ ≤ ‖a t * z + b t‖ + ‖b t‖ := by
        have := norm_sub_le (a t * z + b t) (b t)
        simpa using this
      rw [norm_mul] at h5
      have := hB t
      linarith
    · right
      have hx' : x = ∞ := hx
      rw [hx', mem_singleton_iff]
      rfl
  | coe z₀ =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, Filter.prod_map_right,
      Filter.tendsto_map'_iff]
    have hcont : Continuous fun p : T × ℂ => ((a p.1 * p.2 + b p.1 : ℂ) : OnePoint ℂ) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    have := hcont.tendsto (t₀, z₀)
    rw [nhds_prod_eq] at this
    exact this

/-- For `c ≠ 0` there is an isotopy of the sphere `OnePoint ℂ` that fixes `0` and `∞` at all
times and ends at the map `z ↦ c * z`: the maps `z ↦ exp (t * log c) * z`. -/
theorem exists_isotopy_mul {c : ℂ} (hc : c ≠ 0) :
    ∃ h : unitInterval → OnePoint ℂ ≃ₜ OnePoint ℂ,
      Continuous (fun x : unitInterval × OnePoint ℂ => h x.1 x.2) ∧
      h 0 = Homeomorph.refl (OnePoint ℂ) ∧
      (∀ t, h t ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)) ∧
      (∀ t, h t ∞ = ∞) ∧ (∀ z : ℂ, h 1 (z : OnePoint ℂ) = ((c * z : ℂ) : OnePoint ℂ)) := by
  refine ⟨fun t => (affineHomeomorph (Complex.exp ((t : ℝ) * Complex.log c)) 0
    (Complex.exp_ne_zero _)).onePointCongr, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_onePointCongr_affine
      (fun t : unitInterval => Complex.exp ((t : ℝ) * Complex.log c))
      (fun _ => 0) (by fun_prop) continuous_const (fun _ => Complex.exp_ne_zero _)
  · ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp [affineHomeomorph_apply]
  · intro t
    simp [affineHomeomorph_apply]
  · intro t
    simp
  · intro z
    simp [affineHomeomorph_apply, Complex.exp_log hc]

/-- For every complex number `b` there is an isotopy of the sphere `OnePoint ℂ` that fixes `∞`
at all times and ends at the translation `z ↦ z + b`: the maps `z ↦ z + t * b`. -/
theorem exists_isotopy_add (b : ℂ) :
    ∃ h : unitInterval → OnePoint ℂ ≃ₜ OnePoint ℂ,
      Continuous (fun x : unitInterval × OnePoint ℂ => h x.1 x.2) ∧
      h 0 = Homeomorph.refl (OnePoint ℂ) ∧ (∀ t, h t ∞ = ∞) ∧
      (∀ z : ℂ, h 1 (z : OnePoint ℂ) = ((z + b : ℂ) : OnePoint ℂ)) := by
  refine ⟨fun t => (affineHomeomorph 1 ((t : ℝ) * b) one_ne_zero).onePointCongr, ?_, ?_, ?_, ?_⟩
  · exact continuous_onePointCongr_affine (fun _ : unitInterval => (1 : ℂ))
      (fun t : unitInterval => ((t : ℝ) : ℂ) * b) continuous_const (by fun_prop)
      (fun _ => one_ne_zero)
  · ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp [affineHomeomorph_apply]
  · intro t
    simp
  · intro z
    simp [affineHomeomorph_apply]

end Sphere

end MarkedSurface
