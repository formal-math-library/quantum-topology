/-
The common boundary of a part of the boundary and of the rest.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Corners of a part of the boundary

A part `Y` of the boundary of a manifold and the rest of the boundary meet in `∂Y`, which is the
boundary of the rest too.

## Main results

* `PLBlob.BoundaryPart.exists_corner`: the inclusion of `∂Y` in the rest.
-/

open Set PLTopology Topology

noncomputable section

namespace PLBlob.BoundaryPart

variable {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

/-- The rest of the boundary of `M`, as a set. -/
theorem image_range_restIncl :
    Subtype.val '' range p.restIncl = closure (M.boundary.carrier \ p.partSet) := by
  have hcl : IsClosedEmbedding (Subtype.val : M.boundary → Fin M.ambientDim → ℝ) :=
    M.boundary.isCompact.isClosed.isClosedEmbedding_subtypeVal
  rw [p.range_restIncl, ← hcl.closure_image_eq,
    image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, image_eq_range]
  rfl

/-- The inclusion of `∂Y` in the rest of the boundary. -/
theorem exists_corner : ∃ ι : Y.bdry → p.rest, IsPL ι ∧ (∀ y, ι y ∈ p.rest.rim) ∧
    ∀ x y, p.restIncl x = p.incl y ↔ ∃ z, x = ι z ∧ y = Y.bdryIncl z := by
  have hN : ∀ x ∈ M.boundary.carrier, ∃ z,
      SameGerm M.boundary.carrier x (univ : Set (Fin k → ℝ)) z := fun x hx =>
    exists_sameGerm_boundarySet (M.isLocallyCube x (boundarySet_subset _ hx)) hx
  have hYN : p.partSet ⊆ M.boundary.carrier := by
    rintro _ ⟨y, rfl⟩
    exact (p.incl y).2
  have hY : ∀ x ∈ p.partSet, IsLocallyCube k p.partSet x := by
    rw [partSet, ← image_eq_range]
    exact fun x => isLocallyCube_image p.isPL_incl p.incl_injective
  have hYc : IsClosed p.partSet := (isCompact_range
    (continuous_subtype_val.comp (M.isPL_incl.comp p.isPL_incl).continuous)).isClosed
  have h1 := inter_eq_rimSet hN hYN hY p.image_range_restIncl
  have h2 := inter_eq_rimSet_closure hN M.boundary.isCompact.isClosed hYN hYc hY
    (fun x => isLocallyCube_image p.isPL_restIncl p.restIncl_injective) p.image_range_restIncl
  obtain ⟨ι, hι, hιp⟩ := exists_lift p.isPL_restIncl p.restIncl_injective
    (p.isPL_incl.comp Y.isPL_bdryIncl) fun y => by
      obtain ⟨x, hx, hxy⟩ := (h1.superset (p.mem_rimSet_partSet.2 ⟨y, rfl⟩)).2
      exact (Subtype.ext hxy : x = (p.incl ∘ Y.bdryIncl) y) ▸ hx
  refine ⟨ι, hι, fun y => ?_, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · have h : (p.restIncl (ι y)).1 ∈ p.partSet ∩ Subtype.val '' range p.restIncl :=
      ⟨⟨_, congrArg Subtype.val (hιp y).symm⟩, _, ⟨_, rfl⟩, rfl⟩
    obtain ⟨z, hz, hzy⟩ := p.rest.mem_bdry_carrier.2
      ((mem_rimSet_image p.isPL_restIncl p.restIncl_injective).1 (h2 ▸ h))
    exact Subtype.ext hzy ▸ hz
  · have h' : (M.incl (p.incl y)).1 ∈ p.partSet ∩ Subtype.val '' range p.restIncl :=
      ⟨⟨y, rfl⟩, _, ⟨x, rfl⟩, congrArg Subtype.val h⟩
    obtain ⟨z, rfl⟩ := p.mem_rimSet_partSet.1 (h1 ▸ h')
    exact ⟨z, p.restIncl_injective (h.trans (hιp z).symm), rfl⟩
  · rintro ⟨z, rfl, rfl⟩
    exact hιp z

theorem collarRest_injective (J : OneBall) {m : ℝ} (hm : m = J.1.fst ∨ m = J.1.snd) :
    Function.Injective (p.collarRest J hm) := fun _ _ h =>
  p.restIncl_injective (M.incl_injective (Subtype.ext
    (congrArg (fun q : p.collar J m hm => Fin.tail q.1) h)))

/-- The rest of the boundary and the side of the collar meet in an end of the side. -/
theorem collarRest_eq_iff {J : OneBall} {m : ℝ} {hm : m = J.1.fst ∨ m = J.1.snd}
    {ι : Y.bdry → p.rest} (hι : ∀ x y, p.restIncl x = p.incl y ↔ ∃ z, x = ι z ∧ y = Y.bdryIncl z)
    {s : Y.bdry → Y.bdry.cylinder J} (hs : ∀ y, Y.bdry.cylinderProj J (s y) = y)
    (hs' : ∀ y, (Y.bdry.cylinderHeight J (s y)).1 = m) (x : p.rest) (q : Y.bdry.cylinder J) :
    p.collarRest J hm x = p.collarCylinder J hm (Y.cylinderSide J q) ↔
      ∃ y, x = ι y ∧ q = s y := by
  constructor
  · intro h
    have h' := congrArg (fun q : p.collar J m hm => q.1) h
    have h0 : m = (Y.bdry.cylinderHeight J q).1 := congrFun h' (0 : Fin (M.ambientDim + 1))
    obtain ⟨z, rfl, hz⟩ :=
      (hι _ _).1 (M.incl_injective (Subtype.ext (congrArg (fun z => Fin.tail z) h')))
    exact ⟨z, rfl, Manifold.cylinder_ext (Subtype.ext (h0.symm.trans (hs' z).symm))
      (.trans (Y.bdryIncl_injective hz) (hs z).symm)⟩
  · rintro ⟨y, rfl, rfl⟩
    have h1 : Y.cylinderProj J (Y.cylinderSide J (s y)) = Y.bdryIncl y :=
      congrArg Y.bdryIncl (hs y)
    exact Subtype.ext (congrArg₂ (fun t (b : M.boundary) =>
      (Fin.cons t (M.incl b).1 : Fin (M.ambientDim + 1) → ℝ)) (hs' y).symm
        (((hι _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg p.incl h1.symm)))

end PLBlob.BoundaryPart

end
