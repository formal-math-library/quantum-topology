/-
Hulls, frontiers and transversals for equivariant triangulations of polyhedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Basic
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Polyhedral
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Wedge
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Equivariance of hulls, frontiers and transversals

Hulls of Klein coordinates move with the isometries.  The frontier of the points with coordinates
in a locally finite body consists of points of its boundary.  A free group acting properly moves
finite sets of points off themselves, and a finite set that meets all orbits of a free action
contains a transversal.

## Main results

* `LowDimensionalTopology.Polyhedron.klein_apply_mem_convexHull`
* `LowDimensionalTopology.Polyhedron.IsPolyhedron.frontier_preimage_subset`
* `LowDimensionalTopology.Polyhedron.eq_one_of_mapsTo`, `LowDimensionalTopology.Polyhedron.exists_transversal`
-/

open Real Set Metric Topology Hyperbolic UpperHalfSpace
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- An isometry carries hulls of Klein coordinates to the hulls of the images. -/
theorem klein_apply_mem_convexHull (e : UpperHalfSpace ≃ᵢ UpperHalfSpace) {s : Set UpperHalfSpace}
    {x : UpperHalfSpace}
    (hx : klein x ∈ convexHull ℝ (klein '' s)) :
    klein (e x) ∈ convexHull ℝ (klein '' (e '' s)) := by
  set K : Set UpperHalfSpace := {y | klein (e y) ∈ convexHull ℝ (klein '' (e '' s))}
  have hK : Convex ℝ (klein '' K) := convex_image_klein fun a ha b hb u hu =>
    (convex_convexHull ℝ _).segment_subset ha hb (klein_mem_segment_of_between (by
      simpa only [IsometryEquiv.dist_eq] using hu))
  have hsub : klein '' s ⊆ klein '' K := image_mono fun y hy =>
    subset_convexHull ℝ _ (mem_image_of_mem klein (mem_image_of_mem e hy))
  obtain ⟨y, hy, he⟩ := convexHull_min hsub hK hx
  rwa [klein_injective he] at hy

/-- Near a point of the frontier of the points of a body a covector is tight. -/
theorem IsPolyhedron.frontier_preimage_subset {A : Set E3} (h : IsPolyhedron A) :
    frontier (klein ⁻¹' body A) ⊆ klein ⁻¹' boundary A := by
  have hclosed : IsClosed (klein ⁻¹' body A) := by
    have he : klein ⁻¹' body A = ⋂ a ∈ A, {p | ⟪a, klein p⟫ ≤ 1} := by
      ext p; simp [body, norm_klein_lt_one]
    rw [he]
    exact isClosed_biInter fun a _ =>
      isClosed_le (continuous_const.inner lipschitzWith_klein.continuous) continuous_const
  intro p hp
  have hpb : klein p ∈ body A := hclosed.frontier_subset hp
  refine ⟨hpb, nonempty_iff_ne_empty.2 fun he => hp.2 ?_⟩
  refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (lipschitzWith_klein.continuous
    |>.continuousAt.preimage_mem_nhds (h.eventually_subset (klein p) hpb.1)) fun q hq => ?_)
  refine ⟨norm_klein_lt_one q, fun a ha => le_of_not_gt fun hlt => ?_⟩
  exact eq_empty_iff_forall_notMem.1 he a ⟨ha, le_antisymm (hpb.2 a ha) (hq.2 a ha hlt.le)⟩

/-- A free group acting properly moves every nonempty finite set of points off itself. -/
theorem eq_one_of_mapsTo {α X : Type*} [PseudoMetricSpace X] {ρ : FreeGroup α →* (X ≃ᵢ X)}
    {o : X} (hfin : ∀ r : ℝ, {g | dist o (ρ g o) ≤ r}.Finite) {g : FreeGroup α} {s : Set X}
    (hs : s.Finite) (hne : s.Nonempty) (hmaps : MapsTo (ρ g) s s) : g = 1 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨D, hD⟩ := (hs.image fun q => dist o q).bddAbove
  have hmem : ∀ n : ℕ, ρ (g ^ n) p ∈ s := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [pow_succ', map_mul, IsometryEquiv.mul_apply]
      exact hmaps ih
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (α := ℕ) (β := (hfin (D + D)).toFinset) fun n => ⟨g ^ n, (hfin _).mem_toFinset.2 (by
      have h1 := dist_triangle o (ρ (g ^ n) p) (ρ (g ^ n) o)
      rw [(ρ (g ^ n)).dist_eq, dist_comm p o] at h1
      show dist o (ρ (g ^ n) o) ≤ D + D
      linarith [hD ⟨_, hmem n, rfl⟩, hD ⟨_, hp, rfl⟩])⟩
  by_contra hg
  exact hij (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree hg)
    (Subtype.ext_iff.1 he))

/-- A finite set that meets all orbits of a free action contains a transversal. -/
theorem exists_transversal {G X : Type*} [Group G] [MulAction G X]
    {s : Set X} (hfree : ∀ x ∈ s, ∀ g : G, g • x = x → g = 1) {F : Set X} (hF : F.Finite)
    (hcover : ∀ x ∈ s, ∃ g : G, g • x ∈ F) :
    ∃ R : Finset X, ↑R ⊆ F ∧ ∀ x ∈ s, ∃! g : G, g • x ∈ R := by
  classical
  set rep : X → X := fun x =>
    if h : (MulAction.orbit G x ∩ F).Nonempty then h.some else x with hdef
  have horb : ∀ x y, y ∈ MulAction.orbit G x → (MulAction.orbit G x ∩ F).Nonempty →
      rep y = rep x := fun x y hy hne => by
    simp only [hdef, MulAction.orbit_eq_iff.2 hy, dif_pos hne]
  refine ⟨hF.toFinset.image rep, ?_, fun x hx => ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have hne : (MulAction.orbit G x ∩ F).Nonempty :=
      ⟨x, MulAction.mem_orbit_self x, hF.mem_toFinset.1 hx⟩
    simp only [hdef, dif_pos hne]
    exact hne.some_mem.2
  · obtain ⟨g₀, hg₀⟩ := hcover x hx
    have hne : (MulAction.orbit G x ∩ F).Nonempty :=
      ⟨g₀ • x, MulAction.mem_orbit x g₀, hg₀⟩
    have hmem : rep x ∈ MulAction.orbit G x := by
      simp only [hdef, dif_pos hne]
      exact hne.some_mem.1
    obtain ⟨g, hg : g • x = rep x⟩ := hmem
    refine ⟨g, ?_, fun g' hg' => ?_⟩
    · show g • x ∈ _
      rw [hg]
      exact Finset.mem_image.2 ⟨g₀ • x, hF.mem_toFinset.2 hg₀,
        horb x _ (MulAction.mem_orbit x g₀) hne⟩
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hg'
      have hne' : (MulAction.orbit G y ∩ F).Nonempty :=
        ⟨y, MulAction.mem_orbit_self y, hF.mem_toFinset.1 hy⟩
      have h1 : rep y ∈ MulAction.orbit G y := by
        simp only [hdef, dif_pos hne']
        exact hne'.some_mem.1
      have h2 : y ∈ MulAction.orbit G x := by
        rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff.2 h1, he,
          MulAction.orbit_eq_iff]
        exact MulAction.mem_orbit x g'
      rw [horb x y h2 hne, ← hg] at he
      refine inv_mul_eq_one.1 (hfree x hx (g⁻¹ * g') ?_) |>.symm
      rw [mul_smul, ← he, inv_smul_smul]

end LowDimensionalTopology.Polyhedron
