/-
The uniform inverse at the configurations glued from monopoles on the pieces of a cut.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedInverse.Stretched
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.PieceOperator

/-!
# The inverse at configurations glued from the pieces of a cut

On the stretched frames of the seams of a cut manifold let a configuration be glued from a
reference, the constant solution near the middle tori, and the differences to it of the
configuration given by monopoles on the pieces.  For all long necks the operators there are
bijective with one bound.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_eventually_bijective_glued`: the inverse.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion ENNReal
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- **The uniform inverse at glued configurations of a cut**: one constant bounds, for all long
necks, the inverses of the operators at the configurations glued from a reference with the value
of the constant solution in the middle half of the seams and from the differences to it of the
configuration of the pieces. -/
theorem exists_eventually_bijective_glued [CompactSpace M.carrier] [Finite ι] (N : C.Neck d)
    (h : C.IsMatched d r) (hr : 0 < r) {u : M.Field}
    (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
    {v : ∀ a, (P a).Field} (hv : ∀ a, IsEndField (d a).isFrame (d a).endField (v a))
    (hvu : ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (v a) z)
    {T : ι → ℝ} (hdir : ∀ a z, T a < (d a).exhaustion z →
      direction (d a).isFrame (v a) z = direction (d a).isFrame (d a).endField z)
    {f : ∀ a, (P a).carrier → C₇}
    (hlim : ∀ a, Tendsto (f a) (comap (d a).exhaustion atTop)
      (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)))
    (hmon : ∀ a, IsEndMonopole (d a).isFrame (v a) ((d a).form (v a)) (d a).reference (f a))
    {c' : endPiece hU → C₇}
    (hc' : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), c' ⟨C.pushed d a z, hz⟩ =
      (rotQ (frameMatrix (d a).isFrame (N.pieceFrame a) z) (f a z).1,
        fun m => ∑ l, frameMatrix (d a).isFrame (N.pieceFrame a) z m l *
          ((f a z).2 l - frameRotationForm (d a).isFrame (N.pieceFrame a) (v a) l z)))
    {α : Type*} {l : Filter α} {m : α → ℝ}
    {j : α → OpenPartialHomeomorph (endPiece hU) M.carrier} (hj0 : ∀ k, ⇑(j k) = Subtype.val)
    {δ : α → ℝ} {χ : α → endPiece hU → ℝ} {χ' ψ : α → M.carrier → ℝ}
    (hj : ∀ k, IsFrameIdentification (endFrame hU)
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (m k)) N.frame) (j k))
    (hχ : ∀ k, IsSharedCutoff
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (m k)) N.frame)
      (j k) (δ k) (χ k) (χ' k))
    (hψ : ∀ k, IsSharedCutoff
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (m k)) N.frame)
      (OpenPartialHomeomorph.ofSet (C.seamRegion d 1) hU.isOpen) (δ k) (ψ k) (ψ k))
    (hsum : ∀ k y, χ' k y ^ 2 + ψ k y ^ 2 = 1)
    (hfar : ∀ k y, (y ∈ C.seamRegion d 1 → 1 / 4 ≤ |C.seamHeight d y|) → χ' k y = 1)
    (hone : ∀ K, IsCompact K → ∀ᶠ k in l, ∀ x ∈ K, χ k =ᶠ[𝓝 x] fun _ => 1)
    (hδ : Tendsto δ l (𝓝 0)) {F : M.carrier → C₇}
    (hF : ∀ y ∈ C.seamRegion d 1, |C.seamHeight d y| ≤ 1 / 4 →
      F y = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))
    {R : ∀ k, Configuration (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (m k)))}
    (hR : ∀ k, ∀ᵐ y ∂frameVolume
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (m k)) N.frame),
        ((R k).1 y).1 = F y)
    {g : Configuration hU.isLocalFrameOn_endFrame}
    (hg : ∀ᵐ x : endPiece hU ∂frameVolume (endFrame hU),
      c' x = F (x : M.carrier) + (g.1 x).1)
    {c : ∀ k, Configuration (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (m k)))}
    (hc : ∀ k, IsGlued (j k) (χ' k) (R k) g (c k)) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ᶠ k in l, ∀ T' : ↥(frameSobolevJets V₈
          (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (m k)))) →L[ℝ]
        Lp TripleSpace 2 (frameVolume
          (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (m k)) N.frame)),
      (∀ J, T' J =ᵐ[frameVolume
          (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (m k)) N.frame)]
        fun y => tripleEquiv (linearizationSymbol
          (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (m k))) u y
            ((c k).1 y).1.1 ((c k).1 y).1.2 (J.1 y))) →
      Function.Bijective T' ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T' J‖ := by
  have hρ := fun k => isNeckProfile_cappedProfile (m k)
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  have hs : (0 : ℝ) < 2 * Real.sqrt r := mul_pos two_pos (Real.sqrt_pos.2 hr)
  obtain ⟨hb, a₀, ha₀, hbound⟩ :=
    N.exists_norm_le_boundedLinearization_endPiece h hU hv hvu hdir hc' hlim hu hmon hr
  have hsf : Continuous fun x => ∑ i, ∑ k, ∑ l, |structureFunction N.isFrame i k l x| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun l _ => (contMDiff_structureFunction N.isFrame i k l).continuous.abs
  obtain ⟨B, hB⟩ := (isCompact_univ.image hsf).bddAbove
  have hB' : ∀ x ∈ C.seamRegion d 1, ∀ i k l, |structureFunction N.isFrame i k l x| ≤ B :=
    fun x _ i k l => by
      refine le_trans ?_ (hB (mem_image_of_mem _ (mem_univ x)))
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ k))
      exact Finset.single_le_sum (f := fun l => |structureFunction N.isFrame i k l x|)
        (fun l _ => by positivity) (Finset.mem_univ l)
  refine ⟨4 * (a₀ + neckConstant (2 * Real.sqrt r) B),
    mul_nonneg (by norm_num) (add_nonneg ha₀ (neckConstant_nonneg _ _)),
    hU.eventually_bijective_glued finrank_euclideanSpace_fin hρ (u := fun _ => u) (fun _ => hu)
      hj hχ (fun k x _ => by rw [hU.direction_endFrame, hU.direction_stretchFrame (hρ k), hj0])
      hψ hsum hfar hone hδ
      (fun k => (hU.isRotatedFlatRegion_stretchFrame (hρ k)).isParallelRegion)
      hB' hs.ne' (R := R) (fun k => ?_) (fun ε hε => ?_) hc (fun k => ?_)
      (coeFn_boundedLinearization hb) ha₀ hbound⟩
  · filter_upwards [hR k] with y hy hyU hy4
    rw [hy, hF y hyU hy4]
  · obtain ⟨K, hK, hKε⟩ := N.exists_compact_norm_sub_le h hU hv hvu hdir hc' hlim hε
    refine ⟨K, hK, ?_⟩
    filter_upwards [hg] with x hx hxK
    obtain ⟨h1, h2, h3⟩ := hKε x hxK
    rwa [hx, hF _ h1 h2, add_sub_cancel_left] at h3
  · filter_upwards [hg, (hj k).ae_eq_comp (F := fun y => ((R k).1 y).1) (G := F) (hR k)]
      with x hx hRx hxs
    rw [hx, hRx hxs, hj0]

end SeibergWitten.TorsionSide.TorusCut.Neck

end
