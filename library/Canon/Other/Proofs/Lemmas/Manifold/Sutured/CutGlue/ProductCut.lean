import Canon.Other.Proofs.Lemmas.Manifold.Disc.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.TautChildren
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Cuts along product discs and annuli keep taut

A product disc crosses the sutures twice and a product annulus joins `R₊` and `R₋` off the
sutures, so in both cases the Euler characteristic of the sheet is half the number of crossings.
Competitors of the children then glue to one of the piece with `χ T = Σ χ Tᵢ - χ S`, and by
tautness their total is at most `χ R₊ + χ S`.

## Main results

* `Canon.Sutured.Piece.IsTaut.isTaut_child_productDisc`
* `Canon.Sutured.Piece.IsTaut.isTaut_child_productAnnulus`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A connected sheet with a boundary meets the edge in each component. -/
theorem meetsEdge_of_isConnected (hconn : IsPreconnected (P.sheet φ))
    (hrim : (P.rim φ).Nonempty) : P.MeetsEdge φ := fun x hx => by
  obtain ⟨y, hy⟩ := hrim
  exact ⟨y, hconn.subset_connectedComponentIn hx subset_rfl ⟨hy.1.ge, hy.2⟩, hy.1⟩

/-- A cut along a sheet whose boundary circles meet the sutures or are essential, and whose Euler
characteristic is half the number of its crossings with the sutures, keeps a piece taut. -/
theorem IsTaut.isTaut_child_of_two_mul_eq (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hχ : 2 * eulerCharacteristic (P.sheet φ) = (P.rim φ ∩ P.sutures).ncard)
    (hess : ∀ x ∈ P.rim φ, (connectedComponentIn (P.rim φ) x ∩ P.sutures).Nonempty ∨
      ¬ ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
        InjOn f (sphere 0 1) ∧ f '' sphere 0 1 = connectedComponentIn (P.rim φ) x)
    (hc : P.IsChildOfWidth φ ε P')
    (hfree : ∀ Q, P.IsChildOfWidth φ ε Q → SphereFree Q.rPlus ∧ SphereFree Q.rMinus) :
    P'.IsTaut := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  refine hP.isTaut_child_of_sum_le O hφ hm hc hfree fun m Q g hQ hd hcover hg => ?_
  obtain ⟨T, hT, h⟩ := hc.1.exists_isCompetitor_glue hφ
    (isOrientableManifold_of_manifoldOrientation O) hm hess hQ hd hcover hg
  have := hP.chi_le T hT
  linarith

/-- The boundary of a disc sheet is connected. -/
theorem IsSheet.isPreconnected_rim (hφ : P.IsSheet φ)
    (hdisc : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1)) : IsPreconnected (P.rim φ) := by
  obtain ⟨e⟩ := hdisc
  let ι := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hι : ι '' closedBall (0 : ℂ) 1 = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    refine ⟨?_, fun hx => ⟨ι.symm x, ?_, ι.apply_symm_apply x⟩⟩
    · rintro ⟨z, hz, rfl⟩
      simpa [ι] using hz
    · exact mem_closedBall_zero_iff.2 ((Complex.orthonormalBasisOneI.repr.symm.norm_map x).trans_le
        (mem_closedBall_zero_iff.1 hx))
  have hc : IsConnected (manifoldBoundary 2 (P.sheet φ)) := by
    rw [← image_manifoldBoundary ((e.trans (ι.image _)).trans (Homeomorph.setCongr hι)).symm]
    exact DiscSurface.isConnected_manifoldBoundary_closedDisc.image _
      (Homeomorph.continuous _).continuousOn
  obtain ⟨-, hb⟩ := isTopologicalManifoldWithBoundary_levelPart P.isCompactSide hφ.contMDiff_im
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet (fun x hx => hφ.regular x hx.1 hx.2)
    (fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (hφ.transverse x h0 hx.2))
  rw [hb] at hc
  have := hc.2.image Subtype.val continuous_subtype_val.continuousOn
  rwa [show Subtype.val '' {x : P.sheet φ | P.height x = 0} = P.rim φ from Set.ext fun x =>
    ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2.2⟩, fun h => ⟨⟨x, h.1.ge, h.2⟩, h.1, rfl⟩⟩] at this

/-- The cut along a product disc keeps a piece taut. -/
theorem IsTaut.isTaut_child_productDisc (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hφ : P.IsSheet φ) (hdisc : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1))
    (htwo : (P.rim φ ∩ P.sutures).ncard = 2) (hc : P.IsChildOfWidth φ ε P')
    (hfree : ∀ Q, P.IsChildOfWidth φ ε Q → SphereFree Q.rPlus ∧ SphereFree Q.rMinus) :
    P'.IsTaut := by
  obtain ⟨e⟩ := hdisc
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    Convex.contractibleSpace (convex_closedBall _ _) ⟨0, by simp⟩
  have : ContractibleSpace (P.sheet φ) := e.contractibleSpace
  obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero (htwo.trans_ne two_ne_zero)
  refine hP.isTaut_child_of_two_mul_eq O hφ
    (meetsEdge_of_isConnected (isPreconnected_iff_preconnectedSpace.2 inferInstance) ⟨q, hq.1⟩)
    (by rw [eulerCharacteristic_of_contractible, htwo]; norm_num)
    (fun x hx => Or.inl ⟨q, (hφ.isPreconnected_rim ⟨e⟩).subset_connectedComponentIn hx
      subset_rfl hq.1, hq.2⟩) hc hfree

/-- The cut along a product annulus with essential boundary circles keeps a piece taut. -/
theorem IsTaut.isTaut_child_productAnnulus (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hφ : P.IsSheet φ) (hann : Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1))
    (hoff : Disjoint (P.rim φ) P.sutures) (hne : (P.rim φ).Nonempty)
    (hess : ∀ x ∈ P.rim φ, ¬ ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) P.side ∧ InjOn f (sphere 0 1) ∧
      f '' sphere 0 1 = connectedComponentIn (P.rim φ) x)
    (hc : P.IsChildOfWidth φ ε P')
    (hfree : ∀ Q, P.IsChildOfWidth φ ε Q → SphereFree Q.rPlus ∧ SphereFree Q.rMinus) :
    P'.IsTaut := by
  obtain ⟨e⟩ := hann
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    Convex.contractibleSpace (convex_Icc _ _) ⟨0, by simp⟩
  have : ConnectedSpace (P.sheet φ) := e.symm.surjective.connectedSpace e.symm.continuous
  refine hP.isTaut_child_of_two_mul_eq O hφ
    (meetsEdge_of_isConnected (isPreconnected_iff_preconnectedSpace.2 inferInstance) hne) ?_
    (fun x hx => Or.inr (hess x hx)) hc hfree
  rw [((hasEulerChar_circle.prod_contractible (Y := Icc (0 : ℝ) 1)).of_homeomorph
    e.symm).eulerCharacteristic_eq, hoff.inter_eq, ncard_empty]
  norm_num

end Canon.Sutured.Piece

end
