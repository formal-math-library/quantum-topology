/-
A manifold bounded by the sphere with a cylinder over the sphere glued on.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.Concatenation
import Canon.Lemmas.Topology.GluedSpace
import Mathlib.Topology.Homotopy.Equiv

/-!
# Adding a collar does not change the homotopy type

Gluing `S³ × [0, 1]` along its bottom onto the boundary of a space gives a space homotopy
equivalent to it: the cylinder slides down to its bottom.

## Main results

* `FarTopology.CG.exists_homotopyEquiv_collarExtension`.
-/

open Set Metric Topology Function
open scoped unitInterval

noncomputable section

namespace FarTopology.CG

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] {e : C(S3, Q)}

omit [CompactSpace Q] in
/-- The inclusion of a space in it with a cylinder glued on is a homotopy equivalence. -/
theorem exists_homotopyEquiv_collarExtension (he : IsEmbedding e) :
    ∃ h : ContinuousMap.HomotopyEquiv Q (GluedSpace e cylinderBottom),
      ∀ x, h.toFun x = GluedSpace.inl e cylinderBottom x := by
  classical
  have hec : IsClosedEmbedding e := e.continuous.isClosedEmbedding he.injective
  have hbc : IsClosedEmbedding cylinderBottom :=
    cylinderBottom.continuous.isClosedEmbedding isEmbedding_cylinderBottom.injective
  set l := GluedSpace.inl e cylinderBottom
  set r := GluedSpace.inr e cylinderBottom
  have hl : IsClosedEmbedding l := GluedSpace.isClosedEmbedding_inl hec hbc
  have hr : IsClosedEmbedding r := GluedSpace.isClosedEmbedding_inr hec hbc
  let ρ : C(GluedSpace e cylinderBottom, Q) :=
    ⟨GluedSpace.desc (fun x => x) (fun z => e z.1) fun _ => rfl,
      GluedSpace.continuous_desc (a := e) (b := cylinderBottom) (f := fun x => x)
        (g := fun z => e z.1) (fun _ => rfl) continuous_id (e.continuous.comp continuous_fst)⟩
  let H : I × GluedSpace e cylinderBottom → GluedSpace e cylinderBottom := fun p =>
    GluedSpace.desc (fun x => l x) (fun z => r (z.1, p.1 * z.2))
      (fun y => by
        rw [show ((cylinderBottom y).1, p.1 * (cylinderBottom y).2) = cylinderBottom y from
          Prod.ext rfl (mul_zero p.1)]
        exact GluedSpace.inl_seam y) p.2
  have hcont : Continuous H := by
    have c₁ : ContinuousOn H (univ ×ˢ range l) := by
      let F : I × GluedSpace e cylinderBottom → GluedSpace e cylinderBottom := fun p => p.2
      refine (continuous_snd.continuousOn : ContinuousOn F _).congr ?_
      rintro ⟨t, x⟩ ⟨-, y, rfl⟩
      rfl
    have c₂ : ContinuousOn H (univ ×ˢ range r) := by
      have hp : range (Prod.map id r : I × (S3 × I) → _) = univ ×ˢ range r := by
        rw [range_prodMap, range_id]
      rw [← hp]
      have hemb : IsEmbedding (Prod.map id r : I × (S3 × I) → _) :=
        IsEmbedding.id.prodMap hr.isEmbedding
      rw [← image_univ]
      refine hemb.isInducing.continuousOn_image_iff.2 ?_
      exact (hr.continuous.comp (Continuous.prodMk (by fun_prop)
        (by fun_prop : Continuous fun p : I × (S3 × I) => p.1 * p.2.2))).continuousOn
    rw [← continuousOn_univ]
    refine (c₁.union_of_isClosed c₂ (isClosed_univ.prod hl.isClosed_range)
      (isClosed_univ.prod hr.isClosed_range)).mono fun p _ => ?_
    rcases GluedSpace.exists_inl_or_inr p.2 with ⟨x, hx⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨trivial, x, hx.symm⟩
    · exact Or.inr ⟨trivial, z, hz.symm⟩
  refine ⟨⟨⟨l, hl.continuous⟩, ρ, ContinuousMap.Homotopic.refl _,
    ⟨⟨⟨H, hcont⟩, fun x => ?_, fun x => ?_⟩⟩⟩, fun _ => rfl⟩
  · rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rfl
    · show r (z.1, 0 * z.2) = l (e z.1)
      rw [zero_mul]
      exact (GluedSpace.inl_seam z.1).symm
  · rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rfl
    · show r (z.1, 1 * z.2) = r z
      rw [one_mul]

end FarTopology.CG
