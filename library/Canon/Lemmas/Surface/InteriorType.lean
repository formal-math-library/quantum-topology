/-
The interior of a surface with boundary circles is a surface without boundary: each boundary
circle becomes a puncture.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.StandardModel

/-!
# The interior of a surface of type `(g, n, p)`

The interior of a compact surface with `n` boundary circles is a closed surface with `n` points
removed: in the closed surface the planar points of the surface with boundary are the points off
the closed discs, and each closed disc can be collapsed onto its centre
(`Surface.nonempty_homeomorph_compl_closedDiscs`).

## Main statements

* `Surface.IsOfType.setOf_isPlanarAt`: the planar points of a space of type `(g, n, p)` form a
  space of type `(g, 0, n + p)`.
* `Surface.interior_eq_setOf_isPlanarAt`: the interior of a manifold modelled on a space of
  dimension two is the set of its planar points.
* `Surface.IsOfType.interior`: the interior of a manifold with boundary of type `(g, n, p)` has
  type `(g, 0, n + p)`.
-/

open Set Metric Topology

namespace Surface

/-- **The planar points of a surface of type `(g, n, p)`.**  The points of a surface of genus
`g` with `n` boundary circles and `p` punctures that have a neighbourhood homeomorphic to an
open subset of the plane, the points off the boundary circles, form a surface of genus `g`
without boundary and with `n + p` punctures: each boundary circle has become a puncture. -/
theorem IsOfType.setOf_isPlanarAt {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) : IsOfType {x : S // IsPlanarAt x} g 0 (n + p) := by
  classical
  obtain ⟨D, P, hD, hdisj, hDP, hcard, ⟨e⟩⟩ := h
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  -- the planar points are the points off the closed discs, and each closed disc collapses
  have e₁ : {x : S // IsPlanarAt x} ≃ₜ
      {y : ↥((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ // IsPlanarAt y} :=
    e.subtype fun _ => (isPlanarAt_homeomorph_iff e).symm
  have e₂ := planarHomeomorphComplClosedDiscs D (P : Set (standard g)) hM
    (fun j => (hD j).continuous) P.finite_toSet
  obtain ⟨e₃⟩ := nonempty_homeomorph_compl_closedDiscs D (P : Set (standard g)) hD hdisj
    P.finite_toSet hDP
  have h0 : ∀ j, D j 0 ∈ D j '' closedBall 0 1 := fun j =>
    mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  have hinj : Function.Injective fun j => D j 0 := by
    intro i j hij
    have hij' : D i 0 = D j 0 := hij
    by_contra hne
    exact (hdisj hne).le_bot ⟨h0 i, hij' ▸ h0 j⟩
  refine ⟨fun j => Fin.elim0 j, P ∪ Finset.univ.image (fun j => D j 0), fun j => Fin.elim0 j,
    fun i => Fin.elim0 i, fun j => Fin.elim0 j, ?_, ⟨?_⟩⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, hcard, add_comm]
    rw [Finset.disjoint_right]
    intro z hz hzP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    exact (hDP j).le_bot ⟨h0 j, Finset.mem_coe.2 hzP⟩
  · refine (e₁.trans (e₂.trans e₃)).trans (Homeomorph.setCongr ?_)
    simp [Finset.coe_union, Finset.coe_image]

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The interior of a manifold modelled on a space of dimension two is the set of its planar
points. -/
theorem interior_eq_setOf_isPlanarAt (hE : Module.finrank ℝ E = 2) :
    I.interior S = {x : S | IsPlanarAt x} := by
  ext x
  exact (isPlanarAt_iff_isInteriorPoint I hE).symm

/-- **The interior of a surface with boundary.**  Let `S` be a manifold with boundary, modelled
on a space of dimension two, which is a surface of genus `g` with `n` boundary circles and `p`
punctures.  Its interior is a surface of genus `g` without boundary and with `n + p` punctures:
the interior of a compact surface is a closed surface with finitely many points removed. -/
theorem IsOfType.interior (hE : Module.finrank ℝ E = 2) {g n p : ℕ} (h : IsOfType S g n p) :
    IsOfType (I.interior S) g 0 (n + p) :=
  h.setOf_isPlanarAt.of_homeomorph
    (Homeomorph.setCongr (interior_eq_setOf_isPlanarAt I hE)).symm

end Surface
