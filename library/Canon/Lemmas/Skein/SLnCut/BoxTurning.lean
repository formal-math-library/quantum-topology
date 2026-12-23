import Canon.Lemmas.Skein.SLnCut.FoldFrames
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse

/-!
# One turning for two webs equal outside a box

Let two webs in transverse position be equal outside a box of the chart with upward framing
inside, let the first have no points in the box near the level `x = 0`, and let the crossings of
the second outside the box be far from it in height.  Then one angle of turning, zero at the
heights of the box, serves both: it fixes the box and the turned webs have lifts and are still
equal outside.

## Main results

* `Skein.SLnCut.exists_turned_boxPair`: the turned webs.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {nC nE nC' nE' : ℕ} {cp : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {ep : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {cm : Fin nC' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {em : Fin nE' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {Wp Wm : FramedWeb (𝓡∂ 2) S n} {Box : Set (S × ℝ)} {h ν δ d : ℝ}

/-- **One turning for two webs equal outside a box.** -/
theorem exists_turned_boxPair (hψ : IsWallChart o A ch ψ) (hj : IsCutMap pr A) (hn : 0 < n)
    (hpp : IsWebParam n cp ep) (hTrp : IsTransversePosition A cp ep)
    (hfp : Wp.frames = webFrames cp ep) (hvp : Wp.vertices = webVertices ep)
    (hpm : IsWebParam n cm em) (hTrm : IsTransversePosition A cm em)
    (hfm : Wm.frames = webFrames cm em) (hvm : Wm.vertices = webVertices em)
    (hran : ∀ q ∈ Sigma.fst '' Wm.frames, q.1 ∈ A → q ∈ range ψ)
    (hν : 0 ≤ ν) (hνd : 2 * ν < d) (hδ : 0 < δ) (hbox : Box ⊆ range ψ)
    (hboxh : ∀ q, ψ q ∈ Box → |q 2 - h| ≤ ν)
    (hrayP : ∀ y ∈ Wp.frames, y.1 ∈ Box → ∃ q v, y ∈ upRays ψ q v)
    (hrayM : ∀ y ∈ Wm.frames, y.1 ∈ Box → ∃ q v, y ∈ upRays ψ q v)
    (hoff : ∀ q, ψ q ∈ Box → ψ q ∈ Sigma.fst '' Wp.frames ∪ Wp.vertices → δ ≤ |q 0|)
    (hdiff : Wp.frames \ pairsOver Box = Wm.frames \ pairsOver Box)
    (hvdiff : Wp.vertices \ Box = Wm.vertices \ Box)
    (hfar : ∀ y ∈ Wm.frames, y.1.1 ∈ A → y.1 ∉ Box → ∀ q, ψ q = y.1 → d ≤ |q 2 - h|) :
    ∃ K β θ, ∃ Zp Zm : FramedWeb (𝓡∂ 2) S n,
      IsTurning A ψ K β θ Wp.frames Wp.vertices ∧ IsTurning A ψ K β θ Wm.frames Wm.vertices ∧
      IsTurned ψ β θ Wp Zp ∧ IsTurned ψ β θ Wm Zm ∧ (Zp.lifts pr).Nonempty ∧
      (Zm.lifts pr).Nonempty ∧
      Zp.frames ∩ pairsOver Box = Wp.frames ∩ pairsOver Box ∧
      Zm.frames ∩ pairsOver Box = Wm.frames ∩ pairsOver Box ∧
      Zp.frames \ pairsOver Box = Zm.frames \ pairsOver Box ∧
      ∀ q ∈ Zm.crossings A, |q.2 - h| < d → q ∈ Box := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF := hψ.isFibreChart
  have hd0 : 0 < d := by linarith
  have hlev : ∀ q : Coords, (ψ q).1 ∈ A → q 0 = 0 := fun q hq => by
    have := (hψ.mem_wall_iff _ (hF.proj_mem_source q)).1 hq
    rw [hF.chart_proj] at this
    simpa using this
  -- the crossings of the second web
  have hcross : ∀ y ∈ Wm.frames, y.1.1 ∈ A → ∀ q, ψ q = y.1 → q 0 = 0 ∧
      ((y.1 ∈ Box ∧ |q 2 - h| ≤ ν) ∨ (y.1 ∉ Box ∧ d ≤ |q 2 - h|)) := fun y hy hyA q hq => by
    refine ⟨hlev q (by rw [hq]; exact hyA), ?_⟩
    by_cases hyB : y.1 ∈ Box
    exacts [.inl ⟨hyB, hboxh q (hq ▸ hyB)⟩, .inr ⟨hyB, hfar y hy hyA hyB q hq⟩]
  -- an angle which is zero at the heights of the box
  obtain ⟨K₀, β₀, θ₀, h₀, -⟩ := exists_isTurning_of_isTransversePosition hψ hj.isClosed_wall hpm
    hTrm (by rw [← hfm]; exact hran) isOpen_univ fun q _ _ => mem_univ q
  set cut : Coords → ℝ := fun q => max 0 (min 1 ((|q 2 - h| - d / 2) / (d / 2))) with hcut
  have hcut0 : ∀ q : Coords, |q 2 - h| ≤ d / 2 → cut q = 0 := fun q h' => by
    simp only [hcut]
    rw [max_eq_left]
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hcut1 : ∀ q : Coords, d ≤ |q 2 - h| → cut q = 1 := fun q h' => by
    have : 1 ≤ (|q 2 - h| - d / 2) / (d / 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    simp [hcut, min_eq_left this]
  have hc2 : Continuous fun q : Coords => |q 2 - h| :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).sub continuous_const).abs
  have hαc : Continuous fun q => θ₀ q * cut q :=
    h₀.continuous_θ.mul (continuous_const.max
      (continuous_const.min ((hc2.sub continuous_const).div_const _)))
  obtain ⟨K, β, θ, hturn, hKN, hθ⟩ := exists_isTurning hψ hj.isClosed_wall hpm hTrm
    (by rw [← hfm]; exact hran) hαc (fun y hy hyA q hq => by
      obtain ⟨q', hq', h1⟩ := h₀.one _ ⟨y, hy, rfl⟩ hyA
      obtain rfl : q' = q := hF.injective (hq'.trans hq.symm)
      have hqK : q' ∈ K₀ := by_contra fun hn' => by
        have := h1.self_of_nhds
        rw [(h₀.eq_zero q' hn').1] at this
        exact zero_ne_one this
      obtain ⟨hv0, hup⟩ := h₀.frames y hy q' hqK hq
      refine ⟨hv0, ?_⟩
      rw [← hfm] at hy
      rcases (hcross y hy hyA q' hq).2 with ⟨hyB, h3⟩ | ⟨-, h3⟩
      · rw [hcut0 q' (by linarith), mul_zero]
        obtain ⟨q₁, v, hyu⟩ := hrayM y hy hyB
        obtain ⟨α, β', γ, hα, hβ', e1, e2⟩ := fibreCoord_of_mem_upRays hψ hyu
        rw [e1] at hv0
        simp only [PiLp.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hv0
        rw [e1, e2, upPart_zero_of_up hv0.2 hα.ne']
        exact hβ'
      · rw [hcut1 q' h3, mul_one]
        exact hup h1.self_of_nhds)
    (N := {q | |q 0| < δ ∧ |q 2 - h| < d / 2} ∪ {q | d / 2 < |q 2 - h|})
    (((isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs continuous_const).inter
      (isOpen_lt hc2 continuous_const)).union (isOpen_lt continuous_const hc2))
    (fun q hqF hqA => by
      rw [← hfm] at hqF
      obtain ⟨y, hy, hye⟩ := hqF
      obtain ⟨h0, ⟨-, h3⟩ | ⟨-, h3⟩⟩ := hcross y hy (by rw [hye]; exact hqA) q hye.symm
      · exact .inl ⟨by rw [h0, abs_zero]; exact hδ, by linarith⟩
      · exact .inr (show d / 2 < |q 2 - h| by linarith))
  set θ' : Coords → ℝ := fun q => if |q 2 - h| < d / 2 then 0 else θ q with hθ'
  have hθeq : ∀ q, β q ≠ 0 → θ' q = θ q := fun q hq => by
    simp only [hθ']
    split_ifs with h'
    · rw [hθ q hq, hcut0 q h'.le, mul_zero]
    · rfl
  have hθK : ∀ q ∉ K, β q = 0 ∧ θ' q = 0 := fun q hq =>
    ⟨(hturn.eq_zero q hq).1, by simp [hθ', (hturn.eq_zero q hq).2]⟩
  have hθc : Continuous θ' := by
    refine Continuous.if (fun q hq => ?_) continuous_const hturn.continuous_θ
    have hqd : |q 2 - h| = d / 2 := frontier_lt_subset_eq hc2 continuous_const hq
    refine ((hturn.eq_zero q fun hqK => ?_).2).symm
    rcases hKN hqK with ⟨-, h'⟩ | h'
    · exact h'.ne hqd
    · exact (ne_of_gt h') hqd
  have hsafe : ∀ q, ψ q ∈ Box → θ' q = 0 := fun q hq => if_pos (by linarith [hboxh q hq])
  have hTm : IsTurning A ψ K β θ' Wm.frames Wm.vertices := by
    rw [hfm, hvm]
    refine ⟨hturn.isCompact, hturn.continuous_β, hθc, hturn.mem_Icc, hθK, hturn.notMem_vertices,
      fun y hy q hq hqy => ⟨(hturn.frames y hy q hq hqy).1, fun h1 => ?_⟩, hturn.one⟩
    rw [hθeq q (by rw [h1]; exact one_ne_zero)]
    exact (hturn.frames y hy q hq hqy).2 h1
  -- the points of the first web in the box are not turned
  have hPK : ∀ q, ψ q ∈ Box → ψ q ∈ Sigma.fst '' Wp.frames ∪ Wp.vertices → q ∉ K := by
    intro q hqB hq hqK
    rcases hKN hqK with ⟨h0, -⟩ | h2
    · exact absurd h0 (not_lt.2 (hoff q hqB hq))
    · have h2' : d / 2 < |q 2 - h| := h2
      linarith [hboxh q hqB]
  have hTp : IsTurning A ψ K β θ' Wp.frames Wp.vertices := by
    refine ⟨hTm.isCompact, hTm.continuous_β, hθc, hTm.mem_Icc, hθK, fun q hqK hqV => ?_,
      fun y hy => ?_, fun p hp hpA => ?_⟩
    · by_cases hqB : ψ q ∈ Box
      · exact hPK q hqB (.inr hqV) hqK
      · exact hTm.notMem_vertices q hqK (hvdiff.subset ⟨hqV, hqB⟩).1
    · by_cases hyB : y.1 ∈ Box
      · intro q hqK hqy
        exact absurd hqK (hPK q (hqy ▸ hyB) (.inl ⟨y, hy, hqy.symm⟩))
      · exact hTm.frames y (hdiff.subset ⟨hy, hyB⟩).1
    · obtain ⟨y, hy, rfl⟩ := hp
      by_cases hyB : y.1 ∈ Box
      · obtain ⟨q, hq⟩ := hbox hyB
        have h0 := hoff q (hq ▸ hyB) (.inl ⟨y, hy, hq.symm⟩)
        rw [hlev q (by rw [hq]; exact hpA), abs_zero] at h0
        linarith
      · exact hTm.one _ (mem_image_of_mem _ (hdiff.subset ⟨hy, hyB⟩).1) hpA
  obtain ⟨Zp, -, hZp⟩ := hTp.exists_turned hψ
  obtain ⟨Zm, -, hZm⟩ := hTm.exists_turned hψ
  -- the lifts
  have hlifts : ∀ {a b : ℕ} {c₁ : Fin a → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
      {e₁ : Fin b → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
      {W₁ Z : FramedWeb (𝓡∂ 2) S n}, IsWebParam n c₁ e₁ → IsTransversePosition A c₁ e₁ →
      W₁.frames = webFrames c₁ e₁ → W₁.vertices = webVertices e₁ →
      IsTurning A ψ K β θ' W₁.frames W₁.vertices → IsTurned ψ β θ' W₁ Z →
      (Z.lifts pr).Nonempty := by
    intro a b c₁ e₁ W₁ Z h1 h2 h3 h4 h5 h6
    rw [h3, h4] at h5
    exact hj.lifts_nonempty_of_isTransverseDrawing hn (h5.isWebParam hψ h1)
      (h5.isTransverseDrawing hψ h2)
      (by rw [h6.1, h3, (h5.isTurnableDrawing hψ).webFrames_turn hψ]) (h6.2.1.trans h4)
  -- the box is not turned
  have himg : ∀ F : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      (∀ y ∈ F, IsUpright ψ K β θ' y.1 y.2.1 y.2.2) →
      (∀ y ∈ F, y.1 ∈ Box → ∃ q v, y ∈ upRays ψ q v) →
      turnPair ψ β θ' '' F ∩ pairsOver Box = F ∩ pairsOver Box ∧
      turnPair ψ β θ' '' F \ pairsOver Box = turnPair ψ β θ' '' (F \ pairsOver Box) := by
    intro F hup hray
    have hfix : ∀ y ∈ F, y.1 ∈ Box → turnPair ψ β θ' y = y := fun y hy hyB => by
      obtain ⟨q, v, hyu⟩ := hray y hy hyB
      have hq := (fst_of_mem_upRays hyu).symm
      refine turnPair_eq_self_of_mem_upRays hψ hyu fun hne => ?_
      have hqK : q ∈ K := by_contra fun h' =>
        hne.elim (fun h1 => h1 (hθK _ h').1) fun h1 => h1 (hθK _ h').2
      have hv := (hup y hy q hqK hq).1
      obtain ⟨α, β', γ, -, -, e1, -⟩ := fibreCoord_of_mem_upRays hψ hyu
      rw [e1] at hv
      exact ⟨fun h0 => hv (by simp [h0]), hsafe q (hq ▸ hyB)⟩
    refine ⟨Subset.antisymm ?_ fun y hy => ⟨⟨y, hy.1, hfix y hy.1 hy.2⟩, hy.2⟩,
      Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, hyB⟩
      rw [hfix y hy hyB]
      exact ⟨hy, hyB⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, hyB⟩
      exact ⟨y, ⟨hy, hyB⟩, rfl⟩
    · rintro _ ⟨y, ⟨hy, hyB⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hyB⟩
  obtain ⟨hP1, hP2⟩ := himg _ hTp.frames hrayP
  obtain ⟨hM1, hM2⟩ := himg _ hTm.frames hrayM
  refine ⟨K, β, θ', Zp, Zm, hTp, hTm, hZp, hZm, hlifts hpp hTrp hfp hvp hTp hZp,
    hlifts hpm hTrm hfm hvm hTm hZm, by rw [hZp.1, hP1], by rw [hZm.1, hM1],
    by rw [hZp.1, hZm.1, hP2, hM2, hdiff], ?_⟩
  rintro q ⟨⟨y, hy, rfl⟩, hqA⟩ hqd
  rw [hZm.1] at hy
  obtain ⟨y, hy', rfl⟩ := hy
  obtain ⟨q', hq', -⟩ := hTm.one _ (mem_image_of_mem _ hy') hqA
  rcases (hcross y hy' hqA q' hq').2 with ⟨hB, -⟩ | ⟨-, h3⟩
  · exact hB
  · exfalso
    have h2 : (turnPair ψ β θ' y).1.2 = q' 2 :=
      (show y.1.2 = (ψ q').2 by rw [hq']).trans (hψ.height q')
    rw [h2] at hqd
    linarith

end Skein.SLnCut
