import Canon.Lemmas.Links3.Proofs.Polytope.CornerModel
import Canon.Lemmas.NormalSurfaces.Crushing.FlagMap

/-!
# The barycentric subdivision of a polytope with marked corners

In the proofs about crushing a polytope is given by affine forms and by its corners, a face by the
set of the forms that vanish on it, and a point by weights on a chain of such sets.  When no corner
lies in the convex hull of the others, this is the official barycentric subdivision.

## Main results

* `Published3.Links.CornerSubdivision.flagPoint_eq`: the point with given weights.
* `Published3.Links.CornerSubdivision.coe_flagHomeomorph_eq`: the homeomorphism onto the polytope.
-/

open Set NormalSurfaces

namespace Published3.Links.CornerSubdivision

variable {I J V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {T : J → Finset I} {H : I → V → ℝ} {W : Set V} {v : J → V}

variable (H W) in
/-- The cells of the polytope on which no form is negative. -/
abbrev Cells : Set (Set V) :=
  polytopeCells fun _ : Unit => {y | y ∈ W ∧ ∀ i, 0 ≤ H i y}

/-- The forms that vanish on a cell. -/
noncomputable def vanishing (F : Cells H W) : Finset I :=
  (toFinite {i | ∀ y ∈ F.1, H i y = 0}).toFinset

variable (h : IsCornerModel T H W v)
include h

/-- The forms that vanish on the face of a set of forms of a corner are those in the set. -/
theorem vanishing_eq {F : Cells H W} {S : Finset I} (hS : ∃ j, S ⊆ T j)
    (hF : F.1 = {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ S, H i y = 0}) : vanishing F = S := by
  ext i
  rw [vanishing, Finite.mem_toFinset, hF]
  exact ⟨fun hi => (h.form_faceCentre_eq_zero hS).1 (hi _ ⟨⟨h.faceCentre_mem hS,
    h.form_faceCentre_nonneg hS⟩, fun i => (h.form_faceCentre_eq_zero hS).2⟩),
    fun hi y hy => hy.2 i hi⟩

/-- A cell is the face of the set of the forms that vanish on it, and these belong to a corner. -/
theorem cell_eq (F : Cells H W) : (∃ j, vanishing F ⊆ T j) ∧
    F.1 = {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ vanishing F, H i y = 0} := by
  obtain ⟨hne, _, hF⟩ := F.2
  obtain ⟨S, hS, hFS⟩ := CellFamily.exists_face_eq h (e := LinearMap.id) (F := F.1)
    (by simpa using hF) hne
  rw [LinearMap.id_coe, image_id] at hFS
  rw [vanishing_eq h hS hFS]
  exact ⟨hS, hFS⟩

/-- The polytope and its faces make up an official complex. -/
theorem isPolytopalComplex [Nonempty J] :
    IsPolytopalComplex fun _ : Unit => {y | y ∈ W ∧ ∀ i, 0 ≤ H i y} := by
  classical
  refine ⟨fun _ => ⟨Finset.univ.image v, Finset.univ_nonempty.image v, ?_⟩, fun _ _ => ?_⟩
  · simpa using CellFamily.image_eq_convexHull h LinearMap.id
  · rw [inter_self]

theorem vanishing_injective : Function.Injective (vanishing : Cells H W → Finset I) :=
  fun F G hFG => Subtype.ext (by rw [(cell_eq h F).2, (cell_eq h G).2, hFG])

variable [FiniteDimensional ℝ V] {l : Finset I → ℝ} (hl : l ∈ flags T)

/-- Every set of forms of a corner belongs to a cell. -/
theorem exists_vanishing_eq {S : Finset I} (hS : ∃ j, S ⊆ T j) :
    ∃ F : Cells H W, vanishing F = S := by
  have hF := CellFamily.isExposed_face h (e := LinearMap.id) Function.injective_id S
  rw [LinearMap.id_coe, image_id, image_id] at hF
  refine ⟨⟨_, ?_, (), hF⟩, vanishing_eq h hS rfl⟩
  exact ⟨faceCentre T v S, ⟨h.faceCentre_mem hS, h.form_faceCentre_nonneg hS⟩,
    fun i => (h.form_faceCentre_eq_zero hS).2⟩

include hl

theorem eq_zero_of_notMem_range {S : Finset I} (hS : S ∉ range (vanishing : Cells H W → Finset I)) :
    l S = 0 :=
  by_contra fun h0 => hS (exists_vanishing_eq h (hl.2.2.1 S h0))

/-- Weights on chains of faces are official weights on chains of cells. -/
theorem comp_vanishing_mem : l ∘ vanishing ∈ chainWeights (Cells H W) := by
  have := Finite.of_injective _ (vanishing_injective h)
  have := Fintype.ofFinite (Cells H W)
  have hle (F G : Cells H W) (hFG : vanishing F ⊆ vanishing G) : G ≤ F := by
    change G.1 ⊆ F.1
    rw [(cell_eq h F).2, (cell_eq h G).2]
    exact fun y hy => ⟨hy.1, fun i hi => hy.2 i (hFG hi)⟩
  refine mem_chainWeights_iff.2 ⟨fun F => hl.1 _, fun F G hF hG =>
    (hl.2.2.2 _ _ hF hG).symm.imp (hle G F) (hle F G), ?_⟩
  exact (Fintype.sum_of_injective _ (vanishing_injective h) _ l
    (fun S => eq_zero_of_notMem_range h hl) fun _ => rfl).trans hl.2.1

variable (hv : ConvexIndependent ℝ v)
include hv

/-- **Points and weights.** The point with given weights on a chain of faces is the official one. -/
theorem flagPoint_eq :
    flagPoint T v l = chainPoint (l ∘ vanishing : Cells H W → ℝ) := by
  have := Finite.of_injective _ (vanishing_injective h)
  have := Fintype.ofFinite (Cells H W)
  rw [chainPoint, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective _ (vanishing_injective h) _ _ (fun S hS => ?_) fun F => ?_).symm
  · rw [eq_zero_of_notMem_range h hl hS, zero_smul]
  · rw [CornerModel.faceCentre_eq hv h, ← (cell_eq h F).2]
    rfl

omit hl in
/-- **The barycentric subdivision.** The homeomorphism from the weights on chains of faces to the
polytope is the official barycentric subdivision of the polytope. -/
theorem coe_flagHomeomorph_eq [Nonempty J] (l : flags T) :
    (h.flagHomeomorph l : V) =
      barycentricSubdivision (isPolytopalComplex h) ⟨l.1 ∘ vanishing, comp_vanishing_mem h l.2⟩ :=
  flagPoint_eq h l.2 hv

end Published3.Links.CornerSubdivision
