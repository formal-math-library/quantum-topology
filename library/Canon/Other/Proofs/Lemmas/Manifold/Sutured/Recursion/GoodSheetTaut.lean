import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.ProductCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.SphereFreeChild
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.TautChild

/-!
# The children along good sheets are taut

A normal rim has no trivial circle: a disc in `R₊` or in `R₋` meets the sutures only on its
boundary, as its interior is open in the edge. So the parts of the children have no spheres, and
step sheets and product sheets both cut a taut piece into taut pieces.

## Main results

* `Canon.Sutured.Piece.HasNormalRim.not_hasTrivialCircle`
* `Canon.Sutured.IsProductSheet.isTaut_child`
* `Canon.Sutured.IsGoodSheet.isTaut_child_of_sphereFree`
* `Canon.Sutured.IsGoodSheet.isTaut_child`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

namespace Piece

omit [T2Space N] in
/-- A disc in one part of the edge meets the sutures only on its boundary. -/
theorem sign_ne_zero_of_disc {D : ℂ → N} (hD : IsDiscMap D) {a : ℝ} (ha : |a| = 1)
    (hDR : MapsTo D (closedBall 0 1) {x | P.height x = 0 ∧ 0 ≤ a * P.sign x}) {z : ℂ}
    (hz : z ∈ ball 0 1) : P.sign (D z) ≠ 0 := fun h0 => by
  obtain ⟨U, hU, S, hSE, -, hSpos, -, hcl⟩ := P.exists_nhds_isPreconnected_part (a := -a)
    (by rwa [abs_neg]) (x := D z) ⟨(hDR (ball_subset_closedBall hz)).1, h0⟩
  have hxS : D z ∈ closure S :=
    hcl _ (mem_of_mem_nhds hU) (hDR (ball_subset_closedBall hz)).1 (by rw [h0, mul_zero])
  have hopen : IsOpen (Subtype.val ⁻¹' (D '' ball 0 1) : Set P.edge) := by
    let D' : ℂ → P.edge := fun w => if hw : P.height (D w) = 0 then ⟨D w, hw⟩
      else ⟨D z, (hDR (ball_subset_closedBall hz)).1⟩
    have hD'eq : ∀ w ∈ closedBall (0 : ℂ) 1, (D' w : N) = D w := fun w hw => by
      simp [D', (hDR hw).1]
    have hd' : IsDiscMap D' := ⟨IsInducing.subtypeVal.continuousOn_iff.2
      (hD.continuousOn.congr hD'eq), fun u hu v hv h => hD.injOn hu hv
        (by rw [← hD'eq u hu, ← hD'eq v hv, h])⟩
    rw [show Subtype.val ⁻¹' (D '' ball 0 1) = D' '' ball 0 1 from Set.ext fun y => by
      constructor
      · rintro ⟨w, hw, e⟩
        exact ⟨w, hw, Subtype.ext ((hD'eq w (ball_subset_closedBall hw)).trans e)⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, (hD'eq w (ball_subset_closedBall hw)).symm⟩]
    exact hd'.isOpen_image_ball P.hasPlaneCharts_edge
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hopen
  have hzO : D z ∈ O :=
    (Set.ext_iff.1 hOeq ⟨D z, (hDR (ball_subset_closedBall hz)).1⟩).2 ⟨z, hz, rfl⟩
  obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.1 hxS O hO hzO
  obtain ⟨w, hw, hwy⟩ := (Set.ext_iff.1 hOeq ⟨y, hSE hyS⟩).1 hyO
  have h1 := (hDR (ball_subset_closedBall hw)).2
  have h2 := hSpos y hyS
  rw [show D w = y from hwy] at h1
  linarith

omit [T2Space N] in
/-- A normal rim has no trivial circle. -/
theorem HasNormalRim.not_hasTrivialCircle (hn : P.HasNormalRim φ) (hφ : P.IsSheet φ) :
    ¬ P.HasTrivialCircle (P.rim φ) := by
  rintro ⟨f, hf, hi, hR, hc⟩
  have hD : IsDiscMap f := ⟨hf, hi⟩
  refine hn.1 f hD (fun z hz => ⟨?_, fun hfill => ?_⟩) fun z hz => hc (mem_image_of_mem f hz)
  · exact hR.elim (fun h => (h hz).1) fun h => (h hz).1
  rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h1 | h1
  · exact hφ.ne_one_of_filled _ hfill (hc (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 h1))).2
  · rcases hR with h | h
    · exact sign_ne_zero_of_disc hD abs_one (fun w hw => ⟨(h hw).1, by simpa using (h hw).2⟩)
        (mem_ball_zero_iff.2 h1) (P.filled_subset hfill).2
    · exact sign_ne_zero_of_disc hD (a := -1) (by simp)
        (fun w hw => ⟨(h hw).1, by simpa using (h hw).2⟩)
        (mem_ball_zero_iff.2 h1) (P.filled_subset hfill).2

end Piece

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A piece with connected edge and a product sheet has a suture. -/
theorem IsProductSheet.sutures_nonempty (hE : IsConnected P.edge) (h : IsProductSheet P φ) :
    P.sutures.Nonempty := by
  rcases h.2 with ⟨-, -, -, -, -, ⟨p, hp, hpR⟩, ⟨q, hq, hqR⟩, -⟩ | ⟨-, -, -, -, h2⟩
  · obtain ⟨x, hx, hx0⟩ := hE.isPreconnected.intermediate_value hq.1 hp.1
      P.continuous_sign.continuousOn (show (0 : ℝ) ∈ Icc (P.sign q) (P.sign p) from
        ⟨hqR.2, hpR.2⟩)
    exact ⟨x, hx, hx0⟩
  · exact (nonempty_of_ncard_ne_zero (h2.trans_ne two_ne_zero)).mono inter_subset_right

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
theorem IsProductSheet.isSheet (h : IsProductSheet P φ) : P.IsSheet φ :=
  h.2.elim (fun h => h.1) fun h => h.1

/-- The children along a product sheet of a taut piece are taut, if the parts of the children
have no spheres. -/
theorem IsProductSheet.isTaut_child (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (h : IsProductSheet P φ) (hc : P.IsChildOfWidth φ ε P')
    (hfree : ∀ Q, P.IsChildOfWidth φ ε Q → SphereFree Q.rPlus ∧ SphereFree Q.rMinus) :
    P'.IsTaut := by
  rcases h.2 with ⟨hφ, -, -, hann, hoff, hp, -, hess⟩ | ⟨hφ, -, -, hdisc, htwo⟩
  · exact hP.isTaut_child_productAnnulus O hφ hann hoff (hp.mono inter_subset_left) hess hc hfree
  · exact hP.isTaut_child_productDisc O hφ hdisc htwo hc hfree

/-- The children along a good sheet of a taut piece are taut, if the parts of the children have
no spheres. -/
theorem IsGoodSheet.isTaut_child_of_sphereFree (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (h : IsGoodSheet P φ) (hc : P.IsChildOfWidth φ ε P')
    (hfree : ∀ Q, P.IsChildOfWidth φ ε Q → SphereFree Q.rPlus ∧ SphereFree Q.rMinus) :
    P'.IsTaut :=
  h.2.2.2.2.elim (fun hs => hs.1.isTaut_of_sphereFree O hP hc hfree)
    fun hp => hp.isTaut_child O hP hc hfree

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A piece with connected edge and a good sheet has a suture. -/
theorem IsGoodSheet.sutures_nonempty (hE : IsConnected P.edge) (h : IsGoodSheet P φ) :
    P.sutures.Nonempty :=
  h.2.2.2.2.elim (fun hs => hs.2.2) (IsProductSheet.sutures_nonempty hE)

/-- The children along a good sheet of a taut piece with connected edge are taut. -/
theorem IsGoodSheet.isTaut_child (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hE : IsConnected P.edge) (h : IsGoodSheet P φ) (hc : P.IsChild φ P') : P'.IsTaut :=
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have ⟨_, hc⟩ := hc
  h.isTaut_child_of_sphereFree O hP hc fun _ hQ =>
    hQ.sphereFree (isOrientableManifold_of_manifoldOrientation O) hP hE (h.sutures_nonempty hE)
      h.1 h.2.1 (h.2.2.1.not_hasTrivialCircle h.1)

end Canon.Sutured

end
