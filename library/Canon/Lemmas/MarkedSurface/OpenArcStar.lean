/-
The open arcs along the rays of a curve diagram at a marked point of the interior.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The open arcs at a marked point of the interior

At a marked point where a subset `K` of a space is a star of rays in a planar chart, and near
which `K` has no other marked point, each ray without its origin gives an open arc of the
unmarked part of `K`: an open embedding of the real line. These arcs cover the unmarked part of
`K` near the marked point.

## Main results

* `MarkedSurface.PlanarAt.exists_isOpenEmbedding_of_star`: the open arcs along the rays.
-/

open Topology

namespace MarkedSurface

section diagrams

variable {S : Type*} [TopologicalSpace S]

/-- Multiplication of real numbers by a complex number of norm one is an isometry. -/
private theorem isometry_ofReal_mul {u : ℂ} (hu : ‖u‖ = 1) :
    Isometry fun s : ℝ => (s : ℂ) * u := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [dist_eq_norm, ← sub_mul, norm_mul, hu, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    dist_eq_norm]

/-- The parametrisation `t ↦ r * sigmoid t` of the open interval from `0` to `r` by the real
line is an embedding. -/
private theorem isEmbedding_mul_sigmoid {r : ℝ} (hr : 0 < r) :
    IsEmbedding fun t : ℝ => r * Real.sigmoid t :=
  (Homeomorph.mulLeft₀ r hr.ne').isEmbedding.comp
    (Real.sigmoid_strictMono.isEmbedding_of_ordConnected
      (by rw [Real.range_sigmoid]; exact Set.ordConnected_Ioo))

/-- Every number between `0` and `r` is a value of `t ↦ r * sigmoid t`. -/
private theorem exists_mul_sigmoid_eq {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ t : ℝ, r * Real.sigmoid t = s := by
  have hr : 0 < r := hs.trans hsr
  have hmem : s / r ∈ Set.range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact ⟨div_pos hs hr, (div_lt_one hr).2 hsr⟩
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [ht, mul_div_cancel₀ s hr.ne']⟩

/-- Two closed rays in the directions of different complex numbers of norm one meet only at the
origin. -/
private theorem eq_of_ofReal_mul_eq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (h : (a : ℂ) * u = (b : ℂ) * v) : a = b ∧ u = v := by
  have hab : a = b := by
    have h2 := congrArg norm h
    rwa [norm_mul, norm_mul, hu, hv, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb] at h2
  subst hab
  exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h⟩

/-- The closed ray in the direction of a complex number of norm one is closed. -/
private theorem isClosed_ray {v : ℂ} (hv : ‖v‖ = 1) :
    IsClosed {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = t * v} := by
  have h := (isometry_ofReal_mul hv).isClosedEmbedding.isClosedMap _ (isClosed_Ici (a := (0 : ℝ)))
  convert h using 1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

/-- At a marked point `p` where `K` is a star of rays in a planar chart and near which
`K` has no other marked point, the unmarked part of `K` near `p` is covered by finitely many
open arcs of the unmarked part of `K`, one for each ray. -/
theorem PlanarAt.exists_isOpenEmbedding_of_star {M K : Set S} {p : S} {dirs : Finset ℂ}
    (hdirs : ∀ u ∈ dirs, ‖u‖ = 1) (h : PlanarAt K p (star dirs))
    (hM : ∃ O₀ : Set S, IsOpen O₀ ∧ p ∈ O₀ ∧ K ∩ M ∩ O₀ = {p}) :
    ∃ (O : Set S) (F : Set (ℝ → ↥(K \ M))), IsOpen O ∧ p ∈ O ∧ F.Finite ∧
      (∀ φ ∈ F, IsOpenEmbedding φ) ∧
      ∀ x : ↥(K \ M), (x : S) ∈ O → ∃ φ ∈ F, x ∈ Set.range φ := by
  classical
  obtain ⟨e, hp, h0, himg⟩ := h
  obtain ⟨O₀, hO₀, hpO₀, hKM⟩ := hM
  have hpKM : p ∈ K ∩ M ∩ O₀ := hKM ▸ Set.mem_singleton p
  have h0t : (0 : ℂ) ∈ e.target := h0 ▸ e.map_source hp
  have h0mem : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' O₀ := by
    refine ⟨h0t, ?_⟩
    show e.symm 0 ∈ O₀
    rw [← h0, e.left_inv hp]
    exact hpO₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm hO₀) 0 h0mem
  -- the neighbourhood of `p`, and the part of the unmarked part of `K` in it
  have hOopen : IsOpen (e.source ∩ e ⁻¹' Metric.ball 0 r) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  have hpO : p ∈ e.source ∩ e ⁻¹' Metric.ball 0 r :=
    ⟨hp, by show e p ∈ Metric.ball (0 : ℂ) r; rw [h0]; exact Metric.mem_ball_self hr⟩
  let W : Set ↥(K \ M) := {x | (x : S) ∈ e.source ∩ e ⁻¹' Metric.ball 0 r}
  have hW : IsOpen W := hOopen.preimage continuous_subtype_val
  -- the chart on `W`
  let E : W → ℂ := fun x => e ((x : ↥(K \ M)) : S)
  have hE : IsEmbedding E :=
    e.isEmbedding_restrict.comp ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict
      e.source fun x : W => x.2.1)
  -- the image of `W` is the punctured star in the ball
  have hB : ∀ x : W, ∃ v ∈ dirs, ∃ s : ℝ, 0 < s ∧ s < r ∧ E x = s * v := by
    intro x
    have hx1 : E x ∈ star dirs ∩ e.target := by
      rw [← himg]
      exact Set.mem_image_of_mem e ⟨x.1.2.1, x.2.1⟩
    obtain ⟨v, hv, s, hs, hsv⟩ := hx1.1
    have hne : E x ≠ 0 := by
      intro h0'
      have hxp : ((x : ↥(K \ M)) : S) = p := e.injOn x.2.1 hp (h0'.trans h0.symm)
      exact x.1.2.2 (hxp ▸ hpKM.1.2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hne (by rw [hsv]; simp)
    have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hnorm : ‖E x‖ < r := mem_ball_zero_iff.mp x.2.2
    rw [hsv, norm_mul, hdirs v hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hs] at hnorm
    exact ⟨v, hv, s, hspos, hnorm, hsv⟩
  have hA : ∀ v ∈ dirs, ∀ s : ℝ, 0 < s → s < r → ∃ x : W, E x = s * v := by
    intro v hv s hs hsr
    have hz : ((s : ℂ) * v) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, hdirs v hv, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
      exact hsr
    have hz2 := hball hz
    have hz3 : ((s : ℂ) * v) ∈ e '' (K ∩ e.source) := by
      rw [himg]
      exact ⟨⟨v, hv, s, hs.le, rfl⟩, hz2.1⟩
    obtain ⟨y, ⟨hyK, hys⟩, hy⟩ := hz3
    have hyM : y ∉ M := by
      intro hyM
      have hyO₀ : y ∈ O₀ := by
        have := hz2.2
        rwa [Set.mem_preimage, ← hy, e.left_inv hys] at this
      have hyp : y = p := by
        have : y ∈ K ∩ M ∩ O₀ := ⟨⟨hyK, hyM⟩, hyO₀⟩
        rw [hKM] at this
        exact this
      rw [hyp, h0] at hy
      have h1 := congrArg norm hy
      rw [norm_zero, norm_mul, hdirs v hv, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.le] at h1
      exact hs.ne h1
    exact ⟨⟨⟨y, hyK, hyM⟩, hys, by show e y ∈ Metric.ball (0 : ℂ) r; rw [hy]; exact hz⟩, hy⟩
  -- the arcs
  have key : ∀ u : dirs, ∃ ψ : ℝ → W, ∀ t, E (ψ t) = ((r * Real.sigmoid t : ℝ) : ℂ) * u := by
    intro u
    have : ∀ t : ℝ, ∃ x : W, E x = ((r * Real.sigmoid t : ℝ) : ℂ) * u := fun t =>
      hA u u.2 _ (mul_pos hr (Real.sigmoid_pos t))
        (by simpa using mul_lt_mul_of_pos_left (Real.sigmoid_lt_one t) hr)
    choose ψ hψ using this
    exact ⟨ψ, hψ⟩
  choose ψ hψ using key
  have hC : ∀ (u : dirs) (x : W) (s : ℝ), 0 < s → s < r → E x = s * u → ∃ t, ψ u t = x := by
    intro u x s hs hsr hx
    obtain ⟨t, ht⟩ := exists_mul_sigmoid_eq hs hsr
    exact ⟨t, hE.injective (by rw [hψ, ht, hx])⟩
  have hψemb : ∀ u : dirs, IsOpenEmbedding (ψ u) := by
    intro u
    have hcomp : E ∘ ψ u = (fun s : ℝ => (s : ℂ) * u) ∘ fun t : ℝ => r * Real.sigmoid t :=
      funext fun t => hψ u t
    have hcemb : IsEmbedding (E ∘ ψ u) := by
      rw [hcomp]
      exact (isometry_ofReal_mul (hdirs u u.2)).isEmbedding.comp (isEmbedding_mul_sigmoid hr)
    have hcont : Continuous (ψ u) := hE.isInducing.continuous_iff.2 hcemb.continuous
    refine ⟨IsEmbedding.of_comp hcont hE.continuous hcemb, ?_⟩
    have hrange : Set.range (ψ u) =
        E ⁻¹' (⋃ v ∈ dirs.erase u, {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = t * v})ᶜ := by
      ext x
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists, Finset.mem_erase]
      constructor
      · rintro ⟨t, rfl⟩ v ⟨hvu, hv⟩ s ⟨hs, hsv⟩
        rw [hψ] at hsv
        exact hvu (eq_of_ofReal_mul_eq (hdirs u u.2) (hdirs v hv)
          (mul_pos hr (Real.sigmoid_pos t)) hs hsv).2.symm
      · intro hx
        obtain ⟨v, hv, s, hs, hsr, hsv⟩ := hB x
        have hvu : v = u := by
          by_contra hvu
          exact hx v ⟨hvu, hv⟩ s ⟨hs.le, hsv⟩
        exact hC u x s hs hsr (hvu ▸ hsv)
    rw [hrange]
    refine (IsClosed.isOpen_compl (self := ?_)).preimage hE.continuous
    exact Set.Finite.isClosed_biUnion (dirs.erase u).finite_toSet fun v hv =>
      isClosed_ray (hdirs v (Finset.mem_of_mem_erase hv))
  refine ⟨e.source ∩ e ⁻¹' Metric.ball 0 r,
    Set.range fun (u : dirs) (t : ℝ) => ((ψ u t : W) : ↥(K \ M)), hOopen, hpO,
    Set.finite_range _, ?_, ?_⟩
  · rintro φ ⟨u, rfl⟩
    exact hW.isOpenEmbedding_subtypeVal.comp (hψemb u)
  · intro x hx
    obtain ⟨v, hv, s, hs, hsr, hsv⟩ := hB ⟨x, hx⟩
    obtain ⟨t, ht⟩ := hC ⟨v, hv⟩ ⟨x, hx⟩ s hs hsr hsv
    exact ⟨_, ⟨⟨v, hv⟩, rfl⟩, t, congrArg Subtype.val ht⟩

end diagrams

end MarkedSurface

