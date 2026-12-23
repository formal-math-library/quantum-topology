/-
General position along a diagram is an open condition, and a curve diagram has empty interior.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Mathlib.GroupTheory.CosetCover
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Two local facts on curve diagrams

* `MarkedSurface.IsGeneralAt.eventually`: if `K` and a closed set `L` are in general position
  at a point `x`, they are in general position at the points of `K` near `x`: in each of the
  three clauses of the definition, the points of `K` near `x` other than `x` are off `L`.
* `MarkedSurface.IsCurveDiagram.interior_eq_empty`: a curve diagram has empty interior.  In a
  chart at one of its points it is a line, a cross or a star of rays, which lie on finitely
  many real lines through the origin; these miss a point of the closed upper half-plane with
  all its multiples, so they are not a neighbourhood of the origin, neither in the plane nor
  in the half-plane.
-/

open scoped Topology
open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### General position is an open condition along the first set -/

/-- General position at a point of `K` is an open condition along `K`. -/
theorem IsGeneralAt.eventually {K L : Set S} (hL : IsClosed L) {x : S}
    (h : IsGeneralAt M K L x) : ∀ᶠ y in 𝓝[K] x, IsGeneralAt M K L y := by
  rw [eventually_nhdsWithin_iff]
  rcases h with h | ⟨hxM, e, hx, hex, hKe, hLe⟩ | ⟨hxM, ⟨U, hU, hKLU⟩, hstar⟩
  · filter_upwards [hL.isOpen_compl.mem_nhds h] with y hy _
    exact Or.inl hy
  · filter_upwards [e.open_source.mem_nhds hx] with y hy hyK
    by_cases hyx : y = x
    · rw [hyx]
      exact Or.inr (Or.inl ⟨hxM, e, hx, hex, hKe, hLe⟩)
    · refine Or.inl fun hyL => hyx ?_
      have h1 : e y ∈ {z : ℂ | z.im = 0} ∩ e.target := hKe ▸ mem_image_of_mem e ⟨hyK, hy⟩
      have h2 : e y ∈ {z : ℂ | z.re = 0} ∩ e.target := hLe ▸ mem_image_of_mem e ⟨hyL, hy⟩
      have h3 : e y = 0 := Complex.ext h2.1 h1.1
      exact e.injOn hy hx (h3.trans hex.symm)
  · filter_upwards [hU] with y hy hyK
    by_cases hyx : y = x
    · rw [hyx]
      exact Or.inr (Or.inr ⟨hxM, ⟨U, hU, hKLU⟩, hstar⟩)
    · refine Or.inl fun hyL => hyx ?_
      have h1 : y ∈ K ∩ L ∩ U := ⟨⟨hyK, hyL⟩, hy⟩
      rw [hKLU] at h1
      exact h1

/-! ### Finitely many real lines through the origin -/

/-- Finitely many real lines through the origin of the plane miss a point of the closed upper
half-plane with all its nonzero real multiples. -/
theorem exists_forall_mul_notMem_span (D : Finset ℂ) :
    ∃ w : ℂ, 0 ≤ w.im ∧ ∀ t : ℝ, t ≠ 0 → ∀ u ∈ D, (t : ℂ) * w ∉ Submodule.span ℝ {u} := by
  classical
  have hne : (⊤ : Subspace ℝ ℂ) ∉ D.image fun u => Submodule.span ℝ {u} := by
    intro h
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
    have h1 : (1 : ℂ) ∈ Submodule.span ℝ {u} := hu ▸ Submodule.mem_top
    have hI : Complex.I ∈ Submodule.span ℝ {u} := hu ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hI
    have h2 : a * u.im = 0 := by simpa using congrArg Complex.im ha
    have h3 : a * u.re = 1 := by simpa using congrArg Complex.re ha
    have h4 : b * u.im = 1 := by simpa using congrArg Complex.im hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at h3
    have h5 : u.im = 0 := by simpa [ha0] using h2
    rw [h5] at h4
    simp at h4
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ,
      w₀ ∉ ⋃ p ∈ D.image fun u => Submodule.span ℝ {u}, (p : Set ℂ) := by
    by_contra hall
    push Not at hall
    exact Subspace.biUnion_ne_univ_of_top_notMem hne (eq_univ_of_forall hall)
  have key : ∀ w : ℂ, w = w₀ ∨ w = -w₀ → ∀ t : ℝ, t ≠ 0 → ∀ u ∈ D,
      (t : ℂ) * w ∉ Submodule.span ℝ {u} := by
    intro w hw t ht u hu hmem
    apply hw₀
    refine mem_iUnion₂.2 ⟨Submodule.span ℝ {u}, Finset.mem_image_of_mem _ hu, ?_⟩
    have h1 : (t⁻¹ : ℝ) • ((t : ℂ) * w) ∈ Submodule.span ℝ {u} := Submodule.smul_mem _ _ hmem
    have h2 : (t⁻¹ : ℝ) • ((t : ℂ) * w) = w := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ht,
        Complex.ofReal_one, one_mul]
    rw [h2] at h1
    rcases hw with rfl | rfl
    · exact h1
    · simpa using Submodule.neg_mem _ h1
  by_cases h : 0 ≤ w₀.im
  · exact ⟨w₀, h, key w₀ (Or.inl rfl)⟩
  · exact ⟨-w₀, by rw [Complex.neg_im]; linarith [not_le.1 h], key (-w₀) (Or.inr rfl)⟩

/-- A subset of finitely many real lines through the origin of the plane is not a neighbourhood
of the origin in the closed upper half-plane. -/
theorem preimage_val_notMem_nhds {A : Set ℂ} {D : Finset ℂ}
    (hA : ∀ z ∈ A, ∃ u ∈ D, z ∈ Submodule.span ℝ {u}) {z₀ : halfPlane} (hz₀ : (z₀ : ℂ) = 0) :
    (fun z : halfPlane => (z : ℂ)) ⁻¹' A ∉ 𝓝 z₀ := by
  obtain ⟨w, hw, hD⟩ := exists_forall_mul_notMem_span D
  intro hmem
  have hγ : Continuous fun t : ℝ => (⟨((|t| : ℝ) : ℂ) * w, by
      show 0 ≤ (((|t| : ℝ) : ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg (abs_nonneg t) hw⟩ : halfPlane) :=
    Continuous.subtype_mk (by fun_prop) _
  have h1 := hγ.continuousAt.preimage_mem_nhds (x := 0)
    (t := (fun z : halfPlane => (z : ℂ)) ⁻¹' A) (by
      have e : (⟨((|(0 : ℝ)| : ℝ) : ℂ) * w, by simp [halfPlane]⟩ : halfPlane) = z₀ :=
        Subtype.ext (by simp [hz₀])
      rw [e]
      exact hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  have h2 : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨u, hu, hmem'⟩ := hA _ (hball h2)
  exact hD |ε / 2| (abs_pos.2 (half_pos hε).ne').ne' u hu hmem'

/-- A subset of finitely many real lines through the origin of the plane is not a neighbourhood
of the origin. -/
theorem notMem_nhds_zero_of_forall_mem_span {A : Set ℂ} {D : Finset ℂ}
    (hA : ∀ z ∈ A, ∃ u ∈ D, z ∈ Submodule.span ℝ {u}) : A ∉ 𝓝 (0 : ℂ) := fun h =>
  preimage_val_notMem_nhds hA (z₀ := ⟨0, le_refl (0 : ℝ)⟩) rfl
    (continuous_subtype_val.continuousAt.preimage_mem_nhds h)

/-- The real axis is a real line through the origin. -/
theorem exists_mem_span_of_im_eq_zero (z : ℂ) (hz : z ∈ {z : ℂ | z.im = 0}) :
    ∃ u ∈ ({1} : Finset ℂ), z ∈ Submodule.span ℝ {u} :=
  ⟨1, Finset.mem_singleton_self 1, Submodule.mem_span_singleton.2
    ⟨z.re, Complex.ext (by simp) (by simpa using (show z.im = 0 from hz).symm)⟩⟩

/-- The cross lies on two real lines through the origin. -/
theorem exists_mem_span_of_mem_cross (z : ℂ) (hz : z ∈ cross) :
    ∃ u ∈ ({1, Complex.I} : Finset ℂ), z ∈ Submodule.span ℝ {u} := by
  rcases hz with hz | hz
  · exact ⟨Complex.I, by simp, Submodule.mem_span_singleton.2
      ⟨z.im, Complex.ext (by simpa using hz.symm) (by simp)⟩⟩
  · exact ⟨1, by simp, Submodule.mem_span_singleton.2
      ⟨z.re, Complex.ext (by simp) (by simpa using hz.symm)⟩⟩

/-- A star of rays lies on the real lines of its directions. -/
theorem exists_mem_span_of_mem_star (dirs : Finset ℂ) (z : ℂ) (hz : z ∈ star dirs) :
    ∃ u ∈ dirs, z ∈ Submodule.span ℝ {u} := by
  obtain ⟨u, hu, t, -, rfl⟩ := hz
  exact ⟨u, hu, Submodule.mem_span_singleton.2 ⟨t, Complex.real_smul⟩⟩

/-! ### A curve diagram has empty interior -/

/-- A point at which a chart carries the set `K` into a set that is not a neighbourhood of the
image of the point is not an interior point of `K`. -/
theorem notMem_interior_of_image_subset {X : Type*} [TopologicalSpace X] {K : Set S} {p : S}
    (e : OpenPartialHomeomorph S X) (hp : p ∈ e.source) {B : Set X}
    (hK : e '' (K ∩ e.source) ⊆ B) (hB : B ∉ 𝓝 (e p)) : p ∉ interior K := by
  intro hpi
  refine hB (Filter.mem_of_superset ((e.isOpen_image_of_subset_source
    (isOpen_interior.inter e.open_source) inter_subset_right).mem_nhds ⟨p, ⟨hpi, hp⟩, rfl⟩) ?_)
  exact (image_mono (inter_subset_inter_left _ interior_subset)).trans hK

/-- A point at which a set is, in a planar chart, a subset of finitely many real lines through
the origin is not an interior point of the set. -/
theorem PlanarAt.notMem_interior_of_span {K : Set S} {p : S} {A : Set ℂ} {D : Finset ℂ}
    (h : PlanarAt K p A) (hA : ∀ z ∈ A, ∃ u ∈ D, z ∈ Submodule.span ℝ {u}) :
    p ∉ interior K := by
  obtain ⟨e, hp, hep, he⟩ := h
  exact notMem_interior_of_image_subset e hp (he.subset.trans inter_subset_left)
    (hep ▸ notMem_nhds_zero_of_forall_mem_span hA)

/-- A point at which a set is, in a half-planar chart, a subset of finitely many real lines
through the origin is not an interior point of the set. -/
theorem HalfPlanarAt.notMem_interior_of_span {K : Set S} {p : S} {A : Set ℂ} {D : Finset ℂ}
    (h : HalfPlanarAt K p A) (hA : ∀ z ∈ A, ∃ u ∈ D, z ∈ Submodule.span ℝ {u}) :
    p ∉ interior K := by
  obtain ⟨e, hp, hep, he⟩ := h
  exact notMem_interior_of_image_subset e hp (he.subset.trans inter_subset_left)
    (preimage_val_notMem_nhds hA hep)

/-- A curve diagram has empty interior. -/
theorem IsCurveDiagram.interior_eq_empty {K : Set S} (hK : IsCurveDiagram M K) :
    interior K = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have hpK : p ∈ K := interior_subset hp
  by_cases hM : p ∈ M
  · obtain ⟨dirs, -, -, h | ⟨-, h⟩⟩ := hK.marked p hpK hM
    · exact h.notMem_interior_of_span (exists_mem_span_of_mem_star dirs) hp
    · exact h.notMem_interior_of_span (exists_mem_span_of_mem_star dirs) hp
  · rcases hK.unmarked p hpK hM with h | h
    · exact h.notMem_interior_of_span exists_mem_span_of_im_eq_zero hp
    · exact h.notMem_interior_of_span exists_mem_span_of_mem_cross hp

end MarkedSurface
