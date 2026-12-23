/-
The index at a crossing, read in coordinates along a surface.
-/
import Canon.Lemmas.Sutured.Decomposition.Outer.CrossingIndex

/-!
# The index at a crossing of a surface

A trajectory from a saddle crosses a level `ψ = 0` upwards at the time zero.  In positive
coordinates whose first entry is positive on the field, the index of the points where a
modification of the field is opposite to any `ν` with positive first entry is `-1` there.

## Main results

* `Sutured.Outer.exists_nhd_oppositeIndex_crossing`: the index.
-/

open Module Set Filter Bundle AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace Sutured.Outer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
  {df : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ} {N C : Set M} {a b : M} {c : ℝ → M}

/-- The first coordinate. -/
private abbrev firstCoord : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- **The index at a crossing of a surface.**  Let `L` be positive coordinates on `NS` and `ν` a
field read in them with positive first entry, and let a trajectory from a saddle cross `ψ = 0`
upwards at `c 0`, where the first entry of the field is positive, and meet it nowhere else.  A
modification of the field near `C` has index `-1` near `c 0`. -/
theorem exists_nhd_oppositeIndex_crossing (h : IsSaddleTrajectory w f df N C a b c)
    (hC : IsClosed C) (hf : Continuous f)
    (hdf : Continuous fun p : TangentBundle (𝓡∂ 3) M => df p.1 p.2)
    (hwc : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {NS VB : Set M} {L LB : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ}
    (hL : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o NS L)
    {ψ : M → ℝ} (hψ : ContinuousOn ψ NS) {ν : M → Fin 3 → ℝ} (hν : ContinuousOn ν NS)
    (hν0 : ∀ q ∈ NS, 0 < ν q 0) (h₀ : c 0 ∈ NS) (hw0 : 0 < L (c 0) (w (c 0)) 0)
    (hsign : ∀ᶠ τ in 𝓝 0, (τ < 0 → ψ (c τ) < 0) ∧ (0 < τ → 0 < ψ (c τ)))
    (hlevel : ∀ q ∈ C, q ∈ N → q ∈ NS → ψ q = 0 → q = c 0)
    (hLB : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o VB LB)
    (hVB : range c ⊆ VB) {U : Set M} (hU : U ∈ 𝓝 (c 0)) :
    ∃ W : Set M, IsOpen W ∧ c 0 ∈ W ∧ W ⊆ U ∩ NS ∧
      ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsFieldModification G₀ w u →
        oppositeIndex finrank_euclideanSpace_fin o W ψ ν (readField L u)
          (fun _ => firstCoord) = -1 := by
  -- where the field is positive
  set V₀ : Set M := (NS ∩ N) ∩ readField L w ⁻¹' {v | 0 < v 0}
  have hV₀ : IsOpen V₀ := ((continuousOn_readField hL hwc.continuousOn).mono
    inter_subset_left).isOpen_inter_preimage (hL.1.inter h.isOpen)
      (isOpen_lt continuous_const (continuous_apply 0))
  have hV₀NS : V₀ ⊆ NS := fun q hq => hq.1.1
  have hL₀ := hL.mono hV₀ hV₀NS
  let ℓ : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ := fun q => firstCoord.comp (L q)
  have hℓ : ∀ q ∈ V₀, readCovector L ℓ q = firstCoord := fun q hq => by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨P, -, hP⟩ := hL₀.2.2 q hq
    obtain ⟨z, rfl⟩ : ∃ z, L q z = v := ⟨P v, hP v⟩
    exact readCovector_apply hL₀ hq z
  have hd : IsFieldData V₀ w ψ w ℓ :=
    ⟨hV₀, hψ.mono hV₀NS, hwc.continuousOn, firstCoord.continuous.comp_continuousOn hL₀.2.1,
      fun q hq => ⟨hq.2, hq.2⟩⟩
  have hc₀ : c 0 ∈ V₀ := ⟨⟨h₀, h.range_subset ⟨0, rfl⟩⟩, hw0⟩
  obtain ⟨W, hW, hcW, hWU, hWc, hWV, G₁, hG₁, hCG₁, e₁⟩ :=
    exists_nhd_fieldIndex_crossing h hC hf hdf hwc hL₀ hd hc₀ hsign hLB hVB hU
  have hWi : ∀ q ∈ closure W, (𝓡∂ 3).IsInteriorPoint q := fun q hq =>
    h.isInteriorPoint q (hWV hq).1.2
  -- the normal moves from the field to `ν`
  obtain ⟨G₂, hG₂, hCG₂, e₂⟩ := exists_nhd_oppositeIndex_eq (I := 𝓡∂ 3) (w := readField L w)
    (W := W) (V := V₀) finrank_euclideanSpace_fin o hC (Ψ := fun p => ψ p.2)
    (N := fun p => (1 - p.1) • readField L w p.2 + p.1 • ν p.2)
    (L := fun _ => firstCoord) (hd.2.1.comp continuousOn_snd fun p hp => hp.2)
    (((continuousOn_const.sub continuousOn_fst).smul ((continuousOn_readField hL₀
      hwc.continuousOn).comp continuousOn_snd fun p hp => hp.2)).add
        (continuousOn_fst.smul ((hν.mono hV₀NS).comp continuousOn_snd fun p hp => hp.2)))
    continuousOn_const
    (fun s hs q hq => by
      have hqV := hWV (subset_closure hq)
      refine ⟨?_, hqV.2⟩
      show 0 < (1 - s) * readField L w q 0 + s * ν q 0
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hqV.2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (le_of_lt hqV.2))
          (mul_pos hs0 (hν0 q hqV.1.1)))
    hW hWc hWV hWi fun s _ q hqC hq h0 =>
      hlevel q hqC (hWV hq).1.2 (hWV hq).1.1 h0 ▸ hcW
  refine ⟨W, hW, hcW, fun q hq => ⟨hWU hq, (hWV (subset_closure hq)).1.1⟩, G₁ ∩ G₂,
    hG₁.inter hG₂, subset_inter hCG₁ hCG₂, fun u hu => ?_⟩
  have k₁ := e₁ u (hu.mono inter_subset_left)
  have k₂ := e₂ (readField L u) ((hu.mono inter_subset_right).isModificationOn hL₀)
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at k₂
  rw [← k₂, ← k₁, fieldIndex]
  exact oppositeIndex_congr _ o (eqOn_refl _ _) (eqOn_refl _ _) (eqOn_refl _ _) fun q hq =>
    (hℓ q (hWV (subset_closure hq))).symm

end Sutured.Outer
