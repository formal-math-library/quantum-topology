import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField
import Canon.Other.Proofs.Lemmas.Manifold.LevelDomain
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Slices

/-!
# Regular levels as slices

A regular value of a function on a closed oriented four-manifold with a field along which it rises
has as its level a closed oriented three-manifold, which is a slice of that field. So both levels of
a handle order are slices.

## Main results

* `Canon.exists_isFlowSlice_level`: a regular level is a slice;
* `Canon.IsHandleOrder.exists_levelSlices`: the levels of a handle order.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)}

/-- A regular level, oriented by the frames which the reversed field completes to positive ones,
is a slice. -/
theorem exists_isFlowSlice_level (oM : ManifoldOrientation (𝓡 4) M)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (hX : ∀ x, f x = c → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f x (X x)) :
    ∃ (N : ClosedOrientedManifold 3) (κ : N.carrier → M),
      IsFlowSlice oM X N.orientation κ ∧ Topology.IsEmbedding κ ∧ range κ = f ⁻¹' {c} := by
  -- the level has a band without critical points
  obtain ⟨ε, hε, hband⟩ : ∃ ε, 0 < ε ∧ ∀ x ∈ f ⁻¹' Icc (c - ε) (c + ε),
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    obtain ⟨Y, K, V, -, -, -, hV, hCV, -, hY⟩ := exists_field_mfderiv_eq_one isOpen_univ
      hf.contMDiffOn (isClosed_singleton.preimage hf.continuous).isCompact (subset_univ _)
      fun x (hx : f x = c) h0 => lt_irrefl (0 : ℝ) (lt_of_lt_of_eq (hX x hx)
        (DFunLike.congr_fun h0 (X x)))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (hV.isClosed_compl.isCompact.image hf.continuous).isClosed.isOpen_compl c
      fun ⟨x, hx, hxc⟩ => hx (hCV hxc)
    refine ⟨r / 2, by linarith, fun x hx h0 => ?_⟩
    refine hball ?_ ⟨x, fun hxV => ?_, rfl⟩
    swap
    · have := (hY x hxV).symm.trans (DFunLike.congr_fun h0 (Y x))
      exact one_ne_zero (α := ℝ) this
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hK : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) :=
    (isClosed_Icc.preimage hf.continuous).isCompact
  obtain ⟨Φ, Y, hc⟩ := exists_isFlowCollar_band hf hK hband
  set δ := ((c + ε) - (c - ε)) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hmid : ((c - ε) + (c + ε)) / 2 = c := by ring
  have hrange : range hc.levelPoint = f ⁻¹' {c} := by
    rw [hc.range_levelPoint]
    ext x
    simp only [mem_preimage, mem_Ioo, mem_ofPred_eq, mem_singleton_iff, sub_eq_zero, hmid]
    exact ⟨And.right, fun h => ⟨⟨by linarith, by linarith⟩, h⟩⟩
  have : CompactSpace hc.clock.Section := isCompact_univ_iff.1 (by
    rw [hc.isEmbedding_levelPoint.isInducing.isCompact_iff, image_univ, hrange]
    exact (isClosed_singleton.preimage hf.continuous).isCompact)
  set C : hc.clock.Section × ℝ → M := hc.collar
  have hCl : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ C :=
    hc.isLocalDiffeomorph_collar
  have hbij : ∀ z, Bijective (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) C z) := fun z =>
    bijective_differential (hCl z) (by simp)
  obtain ⟨o, ho⟩ := ManifoldOrientation.exists_prod_eq ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) (oM.comap C (hCl.contMDiff.of_le (by simp)) hbij)
  let N : ClosedOrientedManifold 3 := { carrier := hc.clock.Section, orientation := -o }
  let κ : N.carrier → M := hc.levelPoint
  refine ⟨N, κ, ⟨hc.contMDiff_levelPoint, fun e he => ?_⟩, hc.isEmbedding_levelPoint, hrange⟩
  obtain ⟨x, h3, hx, hpos⟩ := he
  have hC0 : C (x, 0) = κ x := hc.collar_zero x
  have hd : ∀ v : EuclideanSpace ℝ (Fin 3), differential (𝓡 3) (𝓡 4) κ x v =
      differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) C (x, 0) (v, 0) := fun v => by
    rw [show κ = C ∘ fun z : hc.clock.Section => (z, (0 : ℝ)) from
      funext fun z => (hc.collar_zero z).symm]
    show mfderiv (𝓡 3) (𝓡 4) _ x v = _
    erw [mfderiv_comp x (hCl.contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
    rfl
  obtain ⟨⟨q, r⟩, hqr⟩ := (hbij (x, 0)).2 (-X (κ x))
  have hr : r < 0 := by
    have hh : ∀ p, f (C p) = collarHeight δ p.2 + c := fun p => by
      have := hc.height_collar p
      simp only [hmid] at this
      exact sub_eq_iff_eq_add.1 this
    have hg : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ C) (x, (0 : ℝ))
        ((δ * (2 / Real.pi)) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) := by
      have h1 := (((hasDerivAt_collarHeight_zero δ).add_const c).hasFDerivAt.hasMFDerivAt).comp
        (x, (0 : ℝ)) (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (x := (x, (0 : ℝ))))
      refine (h1.congr_of_eventuallyEq (.of_forall hh)).congr_mfderiv ?_
      exact ContinuousLinearMap.ext fun z : EuclideanSpace ℝ (Fin 3) × ℝ => mul_comm z.2 _
    have h2 : differential (𝓡 4) 𝓘(ℝ, ℝ) f (C (x, 0))
        (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) C (x, 0) (q, r)) =
          δ * (2 / Real.pi) * r := by
      show ((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (C (x, 0))).comp
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) C (x, 0))) (q, r) = _
      rw [← mfderiv_comp _ (hf.mdifferentiableAt (by simp))
        (hCl.contMDiff.mdifferentiableAt (by simp)), hg.mfderiv]
      rfl
    rw [hqr, hC0, map_neg] at h2
    have hX' := hX (κ x) (hrange.le (mem_range_self x))
    have : δ * (2 / Real.pi) * r < 0 := lt_of_eq_of_lt h2.symm (neg_neg_of_pos hX')
    exact neg_of_mul_neg_right this (by positivity)
  obtain ⟨h4, hA⟩ := oM.isOrientationPreserving_comap C
    (hCl.contMDiff.of_le (by simp)) hbij (x, 0)
  rw [← ho] at hA
  have key := (hA _).1 (isPositiveFrame_prod_real (o := o.orient x) hpos q hr)
  have h44 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  refine ⟨κ x, h44, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [sliceTuple_last, hx 0]
    · rw [sliceTuple_castSucc]; exact congrArg κ (hx j)
  rw [hC0] at key
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 key
  obtain ⟨σ, hσ⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 3)) ℝ).surjective (Fin.cast h4 i)
  rw [frameMap, comp_apply, ← hσ, Equiv.symm_apply_apply]
  rcases σ with a | b
  · have hi : Fin.cast h44 i = Fin.castSucc (Fin.cast h3 a) := by
      apply Fin.ext
      have := congrArg Fin.val hσ
      simp [prodFrameEquiv] at this ⊢
      omega
    rw [hi, sliceTuple_castSucc, Sum.elim_inl]
    show differential (𝓡 3) (𝓡 4) κ (e (Fin.cast h3 a)).proj (e (Fin.cast h3 a)).2 = _
    rw [hx (Fin.cast h3 a)]
    exact hd _
  · have hi : Fin.cast h44 i = Fin.last 3 := by
      apply Fin.ext
      have := congrArg Fin.val hσ
      have hb := b.isLt
      simp [prodFrameEquiv] at this hb ⊢
      omega
    rw [hi, sliceTuple_last, Sum.elim_inr]
    show -X (κ (e 0).proj) = _
    rw [hx 0]
    exact hqr.symm

/-- The two levels of a handle order are slices of its field. -/
theorem IsHandleOrder.exists_levelSlices {φ : ℝ → M → M} {a b : ℝ} (h : IsHandleOrder f X φ a b)
    (oM : ManifoldOrientation (𝓡 4) M) :
    ∀ c ∈ ({a, b} : Set ℝ), ∃ (N : ClosedOrientedManifold 3) (κ : N.carrier → M),
      IsFlowSlice oM X N.orientation κ ∧ Topology.IsEmbedding κ ∧ range κ = f ⁻¹' {c} := by
  rintro c (rfl | rfl) <;> refine exists_isFlowSlice_level oM h.isMorse.1 _ fun x hx =>
    h.isGradientLike.2.1 x fun hp => ?_
  exacts [h.ne_low hp hx, h.ne_high hp hx]

end Canon

end
