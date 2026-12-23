/-
Outer families of half-spaces as locally finite polyhedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Construct
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Polyhedral

/-!
# The body of an outer family

An outer family of a hull is a locally finite polyhedron whose body is invariant, holds the hull,
and has as its directions the rays that miss the limit points of the orbit.

## Main results

* `LowDimensionalTopology.Polyhedron.IsOuterFamily.isPolyhedron`
* `LowDimensionalTopology.Polyhedron.IsOuterFamily.directions_eq`
-/

open Set Metric Hyperbolic Hyperbolic.UpperHalfSpace
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- A point has its coordinate in the body exactly when it satisfies the inequalities. -/
theorem klein_mem_body_iff {A : Set E3} {p : UpperHalfSpace} :
    klein p ∈ body A ↔ ∀ a ∈ A, ⟪a, klein p⟫ ≤ 1 :=
  ⟨fun h => h.2, fun h => ⟨norm_klein_lt_one p, h⟩⟩

variable {G : Type*} [Group G] {ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {S : Set UpperHalfSpace} {A : Set E3} {d η : ℝ}

/-- An outer family is a locally finite polyhedron. -/
theorem IsOuterFamily.isPolyhedron (h : IsOuterFamily ρ S η A) : IsPolyhedron A where
  one_lt_norm := h.one_lt_norm
  finite_norm := h.finite_le_norm
  inner_lt_one u hu hle a ha :=
    h.inner_lt_one a ha u (closure_mono (subset_convexHull ℝ _) (h.mem_closure u hu hle))

/-- The body of an outer family is invariant. -/
theorem IsOuterFamily.klein_apply_mem_body (h : IsOuterFamily ρ S η A) (g : G) {p : UpperHalfSpace}
    (hp : klein p ∈ body A) : klein (ρ g p) ∈ body A :=
  klein_mem_body_iff.2 ((h.forall_inner_le_one_apply g p).2 hp.2)

/-- The planes of an outer family are permuted. -/
theorem IsOuterFamily.exists_transport_plane (h : IsOuterFamily ρ S η A) (g : G) :
    ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ⟪a, klein p⟫ = 1 → ⟪a', klein (ρ g p)⟫ = 1 := fun a ha => by
  obtain ⟨a', ha', hk⟩ := h.exists_transport g a ha
  refine ⟨a', ha', fun p hp => ?_⟩
  obtain ⟨k, -, e⟩ := hk p
  rw [hp, sub_self, mul_zero] at e
  linarith

/-- The hull lies in the body. -/
theorem IsOuterFamily.klein_mem_body (h : IsOuterFamily ρ S η A) {p : UpperHalfSpace}
    (hp : p ∈ hullPoints S) : klein p ∈ body A :=
  klein_mem_body_iff.2 fun a ha => (h.inner_lt_one a ha _ hp).le

/-- The directions of an outer family of a set near the orbit are the rays off its limit
points. -/
theorem IsOuterFamily.directions_eq (h : IsOuterFamily ρ S η A) (ho : basePoint ∈ S)
    (hinv : ∀ g, ∀ s ∈ S, ρ g s ∈ S) (hd : ∀ s ∈ S, ∃ g, dist s (ρ g basePoint) ≤ d) :
    directions A = {u | u ≠ 0 ∧
      ‖u‖⁻¹ • u ∉ closure (klein '' range fun g => ρ g basePoint) ∩ sphere 0 1} := by
  ext u
  constructor
  · rintro ⟨a, ha, hlt⟩
    have hu : u ≠ 0 := by rintro rfl; simp at hlt
    refine ⟨hu, fun ⟨hcl, _⟩ => ?_⟩
    have horb : klein '' range (fun g => ρ g basePoint) ⊆ convexHull ℝ (klein '' S) := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact subset_convexHull ℝ _ ⟨_, hinv g _ ho, rfl⟩
    have h1 := h.inner_lt_one a ha _ (closure_mono horb hcl)
    rw [real_inner_smul_right, inv_mul_lt_iff₀ (norm_pos_iff.2 hu), mul_one] at h1
    linarith
  · rintro ⟨hu, hn⟩
    by_contra hA
    simp only [directions, mem_ofPred_eq, not_exists, not_and, not_lt] at hA
    have hn1 : ‖(‖u‖⁻¹ • u)‖ = 1 := norm_smul_inv_norm hu
    refine hn ⟨mem_closure_of_forall_exists_dist_le (d := d) hn1
      (h.mem_closure _ hn1 fun a ha => ?_) fun s hs => ?_, by simpa using hn1⟩
    · rw [real_inner_smul_right, inv_mul_le_iff₀ (norm_pos_iff.2 hu), mul_one]
      exact hA a ha
    · obtain ⟨g, hg⟩ := hd s hs
      exact ⟨_, mem_range_self g, hg⟩

end LowDimensionalTopology.Polyhedron
