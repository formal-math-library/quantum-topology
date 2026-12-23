/-
The mirror group of a piece as the group of its double extended by the flip.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.FlipIso
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Bridge
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.MirrorParity

/-!
# The piece group and the double

For a double of the space of a piece along its boundary the presented mirror group of the piece is
the group of the double extended by the flip, the parity being the projection.

## Main results

* `LowDimensionalTopology.Refuter.exists_pieceGroup_flipGroup`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open FundamentalGroup (fundamentalGroupMulEquivOfPath peripheralSubgroupB)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {x : PieceInput} {a : ℕ} {P : List (List ℕ)}

/-- **The mirror group of a piece is the group of its double extended by the flip.** -/
theorem exists_pieceGroup_flipGroup (hx : IsPiece x) (hP : treeTest x.1 a P = true) {M : Type}
    [TopologicalSpace M] [T2Space M] {D : Doubling x.space M}
    (hseam : D.seam = manifoldBoundary 3 x.space) {a₀ : D.seam} {C : Canon.TwoSidedCut M}
    (hC : D.IsFlipCut a₀ C) :
    ∃ e : pieceGroup x P ≃* D.FlipGroup a₀,
      IsMirrorParity x P (SemidirectProduct.rightHom.comp e.toMonoidHom) := by
  have := hx.pathConnectedSpace
  obtain ⟨B⟩ := hx.exists_boundaryModel hP
  let b : Fin B.num → D.seam := fun j => ⟨(B.point j : x.space), hseam.symm ▸ (B.point j).2⟩
  let q : Path (labelVertex (treeTest_iff.1 hP).2.1) (a₀ : x.space) :=
    PathConnectedSpace.somePath _ _
  let γ : ∀ j, Path (b j : x.space) (a₀ : x.space) := fun j => (B.path j).trans q
  have hset : ∀ {s t : Set x.space}, s = t → ∀ (p : x.space) (hs : p ∈ s) (ht : p ∈ t)
      (δ : Path p (a₀ : x.space)),
      peripheralSubgroupB s ⟨p, hs⟩ δ = peripheralSubgroupB t ⟨p, ht⟩ δ := by
    rintro s t rfl p hs ht δ
    rfl
  have hgroup : ∀ j, D.seamGroups b γ j =
      (boundaryGroups B.point B.path j).map (fundamentalGroupMulEquivOfPath q).toMonoidHom :=
    fun j => (hset hseam _ _ (B.point j).2 _).trans
      (FundamentalGroup.peripheralSubgroup_trans _ _ _ q)
  have hjoin : ∀ s : D.seam, ∃! j, Joined (b j) s := by
    have hloc : LocallyPathConnectedSpace (Manifold3.tetrahedraSpace x.sides) := by
      let _ := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 2))
        (Manifold3.tetrahedraSpace x.sides) hx.isSignedSurface.chart
      exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    let E : D.seam ≃ₜ Manifold3.tetrahedraSpace x.sides :=
      (Homeomorph.setCongr hseam).trans hx.boundaryEquiv
    have hE : ∀ (u v : D.seam), Joined u v ↔ Joined (E u) (E v) := fun u v =>
      ⟨fun ⟨p⟩ => ⟨p.map E.continuous⟩, fun ⟨p⟩ => ⟨(p.map E.symm.continuous).cast
        (E.symm_apply_apply u).symm (E.symm_apply_apply v).symm⟩⟩
    intro s
    refine (existsUnique_congr fun j => ?_).2 (B.exists_joined (E s))
    rw [hE, show E (b j) = labelVertex (B.rep_mem j) from
      Subtype.ext (congrArg Subtype.val (hx.boundaryEquiv.apply_symm_apply _) :)]
  obtain ⟨Θ, -, -, hΘ⟩ := hC.exists_mulEquiv_flipGroup b γ hjoin
  obtain ⟨Ψ, hΨi, hΨm, -⟩ := MirrorGroup.exists_mulEquiv (H := boundaryGroups B.point B.path)
    (H' := D.seamGroups b γ) (fundamentalGroupMulEquivOfPath q) (Equiv.refl _) (fun _ => 1)
    fun j g => by
      rw [inv_one, one_mul, mul_one, Equiv.refl_apply, hgroup]
      exact (Subgroup.mem_map_iff_mem (fundamentalGroupMulEquivOfPath q).injective).symm
  have hpar : (MirrorGroup.parity _).comp Ψ.toMonoidHom = MirrorGroup.parity _ :=
    MirrorGroup.hom_ext (MonoidHom.ext fun g => by simp [hΨi])
      fun j => by simp [hΨm]
  refine ⟨B.equiv.trans (Ψ.trans Θ), ?_⟩
  obtain ⟨π, hπ⟩ := exists_isMirrorParity hP
  have h : SemidirectProduct.rightHom.comp (B.equiv.trans (Ψ.trans Θ)).toMonoidHom = π := by
    rw [B.eq_parity hπ, ← hpar]
    exact MonoidHom.ext fun g => hΘ _
  exact h.symm ▸ hπ

end LowDimensionalTopology.Refuter
