/-
The genus of a closed surface is the one of its type.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Basic
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardCup
import Canon.Lemmas.Surface.TypeGenus

/-!
# The genus of a closed surface

`Surface.genus` is read off the polygon models with holes.  Near a point on the rim of a hole such
a model is not planar, so a closed surface can only be a model without holes, and the polygon
model without holes has the type of its genus.

## Main results

* `hasGenus_iff_of_isOfType`: a closed surface of type `(g, 0, 0)` has the genus `g` alone.
* `genus_eq_of_isOfType`: its genus is `g`.
-/

open Set Metric Topology
open Canon.Skein (Disc ClosedSurface BorderedSurface)

noncomputable section

namespace StableMappingClass.Moduli.PolygonModel

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- A polygon model with holes is not planar everywhere. -/
theorem holes_eq_zero_of_forall_isPlanarAt (B : BorderedSurface)
    (hB : ∀ x : B.Carrier, Surface.IsPlanarAt x) : B.holes = 0 := by
  by_contra hne
  let i : Fin B.holes := ⟨0, Nat.pos_of_ne_zero hne⟩
  set A : Set (ClosedSurface B.genus) := {x | ∀ j (z : Disc), ‖(z : ℂ)‖ < 1 → B.hole j z ≠ x}
  let z₀ : Disc := ⟨1, by simp⟩
  have hmem : B.hole i z₀ ∈ A := fun j z hz h => by
    rcases eq_or_ne j i with rfl | hji
    · rw [(B.isEmbedding_hole _).injective h] at hz
      simp [z₀] at hz
    · exact (B.pairwise_disjoint_hole hji).le_bot ⟨mem_range_self z, h ▸ mem_range_self z₀⟩
  have hn : A ∈ 𝓝 (B.hole i z₀) := Surface.IsPlanarAt.mem_nhds_of_subtype hmem
    ((isOfType_closedSurface B.genus).isPlanarAt_of_closed _) (hB ⟨_, hmem⟩)
  have hpre := (B.isEmbedding_hole i).continuous.continuousAt.preimage_mem_nhds hn
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨ε, hε, hball⟩ := hpre
  have hr : 0 ≤ 1 - min ε 1 / 2 := by linarith [min_le_right ε 1]
  have hr' : 1 - min ε 1 / 2 < 1 := sub_lt_self _ (div_pos (lt_min hε one_pos) zero_lt_two)
  let z : Disc := ⟨((1 - min ε 1 / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_of_nonneg hr]; exact hr'.le)⟩
  refine hball (show z ∈ ball z₀ ε from ?_) i z ?_ rfl
  · rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    show ‖((1 - min ε 1 / 2 : ℝ) : ℂ) - 1‖ < ε
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 hr'.le)]
    linarith [min_le_left ε 1, lt_min hε one_pos]
  · show ‖((1 - min ε 1 / 2 : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
    exact hr'

/-- The polygon model without holes. -/
def unholed (g : ℕ) : BorderedSurface where
  genus := g
  holes := 0
  hole i := i.elim0
  isEmbedding_hole i := i.elim0
  pairwise_disjoint_hole i := i.elim0

/-- A polygon model without holes is the whole polygon model. -/
def carrierHomeomorph (B : BorderedSurface) (h : B.holes = 0) :
    B.Carrier ≃ₜ ClosedSurface B.genus where
  toFun x := x.1
  invFun x := ⟨x, fun i => absurd i.pos (by omega)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- **A closed surface of type `(g, 0, 0)` has the genus `g` alone.** -/
theorem hasGenus_iff_of_isOfType (h : Surface.IsOfType S g 0 0) {k : ℕ} :
    Surface.HasGenus S k ↔ k = g := by
  constructor
  · rintro ⟨B, rfl, ⟨e⟩⟩
    have hB := holes_eq_zero_of_forall_isPlanarAt B fun x => by
      rw [← Surface.isPlanarAt_homeomorph_iff e.symm]
      exact h.isPlanarAt_of_closed _
    exact ((isOfType_closedSurface B.genus).of_homeomorph
      ((carrierHomeomorph B hB).symm.trans e.symm)).genus_unique h
  · rintro rfl
    obtain ⟨-, ⟨e⟩⟩ := h.homeomorph_standard_of_isPlanarAt h.isPlanarAt_of_closed
    obtain ⟨-, ⟨e'⟩⟩ := (isOfType_closedSurface k).homeomorph_standard_of_isPlanarAt
      (isOfType_closedSurface k).isPlanarAt_of_closed
    exact ⟨unholed k, rfl, ⟨(e.trans e'.symm).trans (carrierHomeomorph (unholed k) rfl).symm⟩⟩

/-- **The genus of a closed surface is that of its type.** -/
theorem genus_eq_of_isOfType (h : Surface.IsOfType S g 0 0) : Surface.genus S = g := by
  have e : {k | Surface.HasGenus S k} = {g} := Set.ext fun k => hasGenus_iff_of_isOfType h
  rw [Surface.genus, e, csInf_singleton]

end StableMappingClass.Moduli.PolygonModel
