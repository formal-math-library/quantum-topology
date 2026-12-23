import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferUp

/-!
# An extension commutes with the lift

A map that extends another to more marks outside agrees with it on all lifted chains, as lifting
commutes with the raising operators of the outside.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

open Outside

variable {D D' : LinkDiagram} {L M : DiagramMatching D D'} {R : L.Refinement M} {p h : ZMod 2}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- An extension commutes with the lift. -/
theorem Extends.comp_lift (hg : M.IsOutsideLinear p h g) (hf : L.IsOutsideLinear p h f)
    (he : R.Extends g f) : g ∘ₗ R.left.lift = R.right.lift ∘ₗ f := by
  classical
  have := Fintype.ofFinite L.OuterIndex
  refine L.isFermionFamily_source.ext_of_skew (ε := L.mapSign p h)
    (up' := Sum.elim (fun x => M.marking'.rowUp (R.right.row x.1.2))
      fun y => M.marking'.wideUp y.1.2) (fun i => ?_) (fun i => ?_)
    fun v hv => he v ((L.mem_outerFree_iff v).2 hv)
  · rcases i with ⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩
    · refine .of_apply fun u => ?_
      show g (R.left.lift (L.marking.rowUp r u)) = _
      rw [R.left.lift_rowUp]
      exact LinearMap.congr_fun (hg.2.1 _ _ (R.rowsMatch_row hr)).1 _
    · refine .of_apply fun u => ?_
      show g (R.left.lift (L.marking.wideUp c u)) = _
      rw [R.left.lift_wideUp]
      exact LinearMap.congr_fun (hg.2.2 c c' (R.crossings_eq ▸ hc)).1 _
  · rcases i with ⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩
    · refine .of_apply fun u => ?_
      show R.right.lift (f (L.marking.rowUp r u)) = _
      rw [show f (L.marking.rowUp r u) = (-1 : ℚ) ^ p.val • L.marking'.rowUp r' (f u) from
        LinearMap.congr_fun (hf.2.1 r r' hr).1 u, map_smul, R.right.lift_rowUp]
      rfl
    · refine .of_apply fun u => ?_
      show R.right.lift (f (L.marking.wideUp c u)) = _
      rw [show f (L.marking.wideUp c u) = (-1 : ℚ) ^ h.val • L.marking'.wideUp c' (f u) from
        LinearMap.congr_fun (hf.2.2 c c' hc).1 u, map_smul, R.right.lift_wideUp]
      rfl

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

end
