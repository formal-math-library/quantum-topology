import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Subcomplex

/-!
# The Khovanov bracket as a graded complex

The bracket of a planar diagram, graded by height and degree, is a complex: its differential
squares to zero and raises the bidegree by `(1, 0)`.
-/

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {D : UnorientedDiagram}

/-- The bracket is the sum of its chain groups. -/
theorem iSup_bracketChains_eq_top : ⨆ p, bracketChains R D p = ⊤ :=
  eq_top_iff.2 <| (show (⊤ : Submodule R _) ≤ supportedChains R D fun _ => True from
    fun _ _ _ hg => absurd trivial hg).trans
    ((iSup_inf_supportedChains (R := R) (D := D) fun _ => True).symm.le.trans
      (iSup_mono fun _ => inf_le_right))

/-- The chain groups of the bracket are independent. -/
theorem iSupIndep_bracketChains : iSupIndep (bracketChains R D) := by
  refine iSupIndep_def.2 fun p => disjoint_iff_inf_le.2 fun v hv => ?_
  have h0 : ⨆ q, ⨆ (_ : q ≠ p), bracketChains R D q ≤ LinearMap.ker (bidegreePart (R := R) p) :=
    iSup₂_le fun q hq w hw => supportProjection_eq_zero hw fun g hg hg' =>
      hq (Prod.ext (hg.1.symm.trans hg'.1).symm (hg.2.symm.trans hg'.2).symm)
  simpa [bidegreePart_of_mem hv.1] using h0 hv.2

/-- A submodule of the bracket of a planar diagram that the differential preserves and that is
the sum of its homogeneous parts is a subcomplex. -/
theorem IsSubcomplex.of_bracket (hD : D.IsPlanar)
    {X : Submodule R (KhovanovGenerator D → R)}
    (h₁ : X.map (bracketDifferential R D 0 0) ≤ X) (h₂ : ⨆ p, X ⊓ bracketChains R D p = X) :
    IsSubcomplex (bracketDifferential R D 0 0) (bracketChains R D) X :=
  ⟨bracketDifferential_comp_self 0 0 hD, iSupIndep_bracketChains, iSup_bracketChains_eq_top,
    ⟨(· + (1, 0)), fun _ => Submodule.map_le_iff_le_comap.2 fun _ hv =>
      (raisesBidegree_bracketDifferential hD).map_mem hv⟩, h₁, h₂⟩

end Canon.LinkHomology
