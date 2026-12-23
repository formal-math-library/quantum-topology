import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.LinearAlgebra.Determinant

/-!
# The charts of a graph clasper

A positive embedding is injective, smooth and preserves the orientation of space, and so do the
turns of coordinates at a node and in an edge.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon.Clasper

open UnknotTube (V)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] {o : ManifoldOrientation J M}
  {U : Set V} {e : V → M}

theorem IsPositiveEmbeddingOn.injOn (he : IsPositiveEmbeddingOn o U e) : InjOn e U :=
  fun p hp q hq h => congrArg Subtype.val
    (he.1.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)

theorem IsPositiveEmbeddingOn.contMDiffAt (he : IsPositiveEmbeddingOn o U e) (hU : IsOpen U)
    {p : V} (hp : p ∈ U) : ContMDiffAt (𝓡 3) J ∞ e p :=
  he.2.1.contMDiffAt (hU.mem_nhds hp)

theorem IsPositiveEmbeddingOn.preservesOrientationAt (he : IsPositiveEmbeddingOn o U e) {p : V}
    (hp : p ∈ U) : PreservesOrientationAt (standardOrientation 3) o e p := by
  obtain ⟨h, hv⟩ := he.2.2
  have hv := hv p hp
  unfold PreservesOrientationAt
  set A := (differential (𝓡 3) J e p).toLinearMap with hA
  change PreservesOrientation A (euclideanOrientation 3) _
  generalize o.orient (e p) = r at hv
  induction r using Module.Ray.ind with | h g hg =>
  rw [isPositiveFrame_rayOfNeZero] at hv
  rw [euclideanOrientation, Basis.orientation, preservesOrientation_rayOfNeZero_iff _ hg rfl
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)),
    Basis.det_self, one_mul]
  refine lt_of_lt_of_eq hv (congrArg g (funext fun i => ?_))
  simp [frameMap, hA]

/-- A map with linear part of positive determinant preserves the orientation of space. -/
theorem preservesOrientationAt_affine {f : V → V} {L : V →L[ℝ] V} {p : V}
    (hf : HasFDerivAt f L p) (hL : 0 < LinearMap.det L.toLinearMap) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f p := by
  unfold PreservesOrientationAt
  rw [show differential (𝓡 3) (𝓡 3) f p = L from hf.hasMFDerivAt.mfderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2 hL

/-- The turn at a node is linear of positive determinant. -/
theorem exists_nodeTurn_linear (j : Fin 3) :
    ∃ L : V →L[ℝ] V, ⇑L = nodeTurn j ∧ 0 < LinearMap.det L.toLinearMap := by
  let L : V →ₗ[ℝ] V :=
    { toFun := nodeTurn j
      map_add' := fun p q => by ext i; simp [nodeTurn]
      map_smul' := fun c p => by ext i; simp [nodeTurn] }
  refine ⟨LinearMap.toContinuousLinearMap L, rfl, ?_⟩
  show 0 < LinearMap.det L
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  fin_cases j <;> simp [L, nodeTurn, LinearMap.toMatrix_apply,
    show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
    show (1 : Fin 3) - 2 = 2 from rfl]

/-- The turn in an edge is linear of positive determinant. -/
theorem exists_edgeTurn_linear (b : Bool) :
    ∃ L : V →L[ℝ] V, ⇑L = edgeTurn b ∧ 0 < LinearMap.det L.toLinearMap := by
  let L : V →ₗ[ℝ] V :=
    { toFun := edgeTurn b
      map_add' := fun p q => by cases b <;> ext i <;> fin_cases i <;> simp [edgeTurn, add_comm]
      map_smul' := fun c p => by cases b <;> ext i <;> fin_cases i <;> simp [edgeTurn] }
  refine ⟨LinearMap.toContinuousLinearMap L, rfl, ?_⟩
  show 0 < LinearMap.det L
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases b <;> simp [L, edgeTurn, LinearMap.toMatrix_apply]

/-- A positive embedding composed with an affine map of positive determinant is smooth and
preserves orientation. -/
theorem IsPositiveEmbeddingOn.smooth_comp (he : IsPositiveEmbeddingOn o U e) (hU : IsOpen U)
    {g : V → V} {L : V →L[ℝ] V} {p : V} (hg : g p ∈ U) (hgs : ContDiff ℝ ∞ g)
    (hd : HasFDerivAt g L p) (hL : 0 < LinearMap.det L.toLinearMap) :
    ContMDiffAt (𝓡 3) J ∞ (e ∘ g) p ∧
      PreservesOrientationAt (standardOrientation 3) o (e ∘ g) p :=
  ⟨(he.contMDiffAt hU hg).comp p hgs.contMDiff.contMDiffAt,
    (he.preservesOrientationAt hg).comp (preservesOrientationAt_affine hd hL)
      ((he.contMDiffAt hU hg).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt⟩

theorem nodeTurn_injective (j : Fin 3) : Function.Injective (nodeTurn j) := fun p q h => by
  ext i
  simpa [nodeTurn] using congrArg (fun r : V => r (i + j)) h

theorem edgeTurn_injective (b : Bool) : Function.Injective (edgeTurn b) := fun p q h => by
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  cases b <;> simp [edgeTurn] at h0 h1 h2 <;> ext i <;> fin_cases i <;> assumption

theorem Constituent.turn_eq (k : Constituent) (j : Fin k.numEnds) :
    k.turn j = nodeTurn (Fin.castLE k.numEnds_le j) := rfl

/-- A hairpin's box, turned to an end of a constituent and off the cylinder of a leaf, lies
in the region and in the chart's domain. -/
theorem Constituent.turn_mem' (k : Constituent) (j : Fin k.numEnds) {p : V} (hp : p ∈ slab)
    (hr : k = .leaf → 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2) :
    k.turn j p ∈ k.region ∧ k.turn j p ∈ k.domain := by
  cases k with
  | node => exact ⟨mem_iUnion.2 ⟨_, p, hp, rfl⟩, mem_univ _⟩
  | leaf =>
    have e : Constituent.leaf.turn j p = p := by
      obtain rfl : j = ⟨0, by simp [numEnds]⟩ :=
        Fin.ext (Nat.lt_one_iff.1 j.isLt)
      ext i
      simp [turn_eq, nodeTurn, Fin.castLE]
    rw [e]
    replace hr := hr rfl
    refine ⟨⟨hp, hr⟩, ?_⟩
    by_contra h
    obtain ⟨h0, h1⟩ : p 0 = 0 ∧ p 1 = 0 := by simpa [domain, not_or] using h
    rw [h0, h1] at hr
    norm_num at hr
  | diskLeaf =>
    have e : Constituent.diskLeaf.turn j p = p := by
      obtain rfl : j = ⟨0, by simp [numEnds]⟩ :=
        Fin.ext (Nat.lt_one_iff.1 j.isLt)
      ext i
      simp [turn_eq, nodeTurn, Fin.castLE]
    rw [e]
    exact ⟨hp, mem_univ _⟩

/-- A hairpin's box, turned to an end of any constituent and off the cylinder, lies in the region
and in the chart's domain. -/
theorem Constituent.turn_mem (k : Constituent) (j : Fin k.numEnds) {p : V} (hp : p ∈ slab)
    (hr : 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2) : k.turn j p ∈ k.region ∧ k.turn j p ∈ k.domain :=
  k.turn_mem' j hp fun _ => hr

/-- Each piece of the region of a node, disk-leaf or leaf lies in the chart's domain. -/
theorem Constituent.region_subset_domain (k : Constituent) : k.region ⊆ k.domain := by
  cases k with
  | leaf =>
    rintro p ⟨-, hp⟩
    by_contra h
    obtain ⟨h0, h1⟩ : p 0 = 0 ∧ p 1 = 0 := by simpa [domain, not_or] using h
    simp only [mem_ofPred_eq] at hp
    rw [h0, h1] at hp
    norm_num at hp
  | node => exact subset_univ _
  | diskLeaf => exact subset_univ _

/-- Off the joints a hairpin's box turned to one end of a constituent misses the joints at the
other ends. -/
theorem turn_joint_eq_turn {k : Constituent} {j j' : Fin k.numEnds} {p q : V} (hp : p ∈ joint)
    (hq : |q 1| < 2 ∧ |q 2| < 2) (h : k.turn j' p = k.turn j q) : j' = j ∧ p = q := by
  by_cases hj : j' = j
  · subst hj
    exact ⟨rfl, nodeTurn_injective _ h⟩
  exfalso
  have hne : (Fin.castLE k.numEnds_le j') ≠ Fin.castLE k.numEnds_le j := fun e =>
    hj (Fin.castLE_injective _ e)
  rw [Constituent.turn_eq, Constituent.turn_eq] at h
  have h' := congrArg (fun r : V => r (Fin.castLE k.numEnds_le j')) h
  simp only [nodeTurn, sub_self] at h'
  have hd : ∀ a b : Fin 3, a ≠ b → a - b = 1 ∨ a - b = 2 := by decide
  rcases hd _ _ hne with e | e <;> rw [e] at h' <;>
    linarith [hp.1.1, abs_lt.1 hq.1, abs_lt.1 hq.2]

end Canon.Clasper
