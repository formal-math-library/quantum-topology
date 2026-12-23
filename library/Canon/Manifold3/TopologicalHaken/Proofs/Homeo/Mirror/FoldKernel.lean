/-
The kernel of the fold of a double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Crossings of a double

The defect of a class of paths compares it with the copy of its fold; it does not change along a
path that stays in that copy.  Every point of the seam has small neighbourhoods whose points are
joined to it within their copies, and a loop put before a path twists its crossing by the flip.

## Main results

* `LowDimensionalTopology.Doubling.crossing_trans_loop`, `LowDimensionalTopology.Doubling.defect_trans`.
* `LowDimensionalTopology.Doubling.exists_nhds_joined`.
-/

noncomputable section

open Set Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) (a₀ : D.seam)

/-- A copy at the base point. -/
theorem base_eq (b : Bool) : D.base a₀ = D.copy b (D.fold (D.base a₀)) := by
  rw [D.fold_copy]
  exact D.copy_seam a₀.2 false b

/-- A loop in front of the path of a crossing. -/
theorem crossing_trans_loop (g : FundamentalGroup M (D.base a₀)) {a : D.seam}
    (p : Quotient (D.base a₀) (D.copy false a)) :
    D.crossing a₀ (g.toPath.trans p) = g⁻¹ * D.crossing a₀ p * D.flipHom a₀ g := by
  show FundamentalGroup.fromPath ((D.flipTo a₀ (g.toPath.trans p)).trans (g.toPath.trans p).symm) =
    FundamentalGroup.fromPath ((D.flipHom a₀ g).toPath.trans
      (((D.flipTo a₀ p).trans p.symm).trans g.toPath.symm))
  rw [D.flipTo_trans_loop, D.toPath_flipHom]
  congr 1
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  generalize D.flipTo a₀ (a := a₀) g.toPath = A, D.flipTo a₀ (qmk p) = B
  generalize g.toPath = C
  induction C using Path.Homotopic.Quotient.ind with | mk C => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- A path class compared with the copy of its fold. -/
def defect (b : Bool) {z : M} (hz : D.copy b (D.fold z) = z) (p : Quotient (D.base a₀) z) :
    FundamentalGroup M (D.base a₀) :=
  FundamentalGroup.fromPath
    (p.trans (((p.map D.fold).map (D.copy b)).cast (D.base_eq a₀ b) hz.symm).symm)

/-- A path inside one copy keeps the defect there. -/
theorem defect_trans (b : Bool) {y z : M} (hy : D.copy b (D.fold y) = y)
    (hz : D.copy b (D.fold z) = z) (p : Quotient (D.base a₀) y) (η : Path y z)
    (hη : ∀ t, D.copy b (D.fold (η t)) = η t) :
    D.defect a₀ b hz (p.trans (qmk η)) = D.defect a₀ b hy p := by
  unfold defect
  congr 1
  rw [map_trans_quotient, map_trans_quotient, trans_cast (D.base_eq a₀ b) hy.symm hz.symm]
  have h : (((qmk η).map D.fold).map (D.copy b)).cast hy.symm hz.symm = qmk η := by
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext hη))
  rw [h]
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (qmk η), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable [LocallyPathConnectedSpace X]

/-- Near a seam point each point is joined to it inside its copy. -/
theorem exists_nhds_joined {x : X} (hx : x ∈ D.seam) {N : Set M}
    (hN : N ∈ 𝓝 (D.copy false x)) :
    ∃ O ∈ 𝓝 (D.copy false x), O ⊆ N ∧ ∀ b y, D.copy b y ∈ O →
      ∃ η : Path (D.copy b y) (D.copy false x), ∀ t,
        η t ∈ N ∧ D.copy b (D.fold (η t)) = η t := by
  have hU : ∀ b, pathComponentIn (D.copy b ⁻¹' N) x ∈ 𝓝 x := fun b =>
    pathComponentIn_mem_nhds ((D.copy b).continuous.continuousAt.preimage_mem_nhds
      (by rw [D.copy_seam hx b false]; exact hN))
  refine ⟨N ∩ D.fold ⁻¹' (pathComponentIn (D.copy false ⁻¹' N) x ∩
    pathComponentIn (D.copy true ⁻¹' N) x), Filter.inter_mem hN
    (D.fold.continuous.continuousAt.preimage_mem_nhds (by
      rw [D.fold_copy]; exact Filter.inter_mem (hU false) (hU true))),
    inter_subset_left, fun b y hy => ?_⟩
  have hy' : JoinedIn (D.copy b ⁻¹' N) x y := by
    have h := hy.2
    rw [mem_preimage, D.fold_copy] at h
    cases b
    exacts [h.1, h.2]
  obtain ⟨γ, hγ⟩ := hy'.symm
  refine ⟨(γ.map (D.copy b).continuous).cast rfl (D.copy_seam hx false b), fun t => ⟨hγ t, ?_⟩⟩
  show D.copy b (D.fold (D.copy b (γ t))) = _
  rw [D.fold_copy]
  rfl

end LowDimensionalTopology.Doubling

end
