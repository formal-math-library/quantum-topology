/-
Images of families of variants of the field of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MetricPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildImages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantFamily

/-!
# Images of families of variants

An isotopy that moves nothing off the handles, and only turns the space near the zeros, carries
variants of the field of a plug to variants. We may change the frames of the images away from the
zeros. So the images of a smooth family of variants form such a family again.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_image`: the image of one variant.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariantFamily.exists_images`: the images of a family.
-/

open Filter Manifold Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A C : Set M} {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **The image of a variant** under a stage of an isotopy that moves nothing off the handles, and
only turns the space near the zeros. The frame can be chosen so that it stays the same there. -/
theorem PlugField.IsVariant.exists_image [SigmaCompactSpace M] {G : ExactField o}
    (h : F.IsVariant A G E μ) (ha : ∀ i, c.symm 0 ∉ range (a i))
    (hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ) (hC : IsClosed C) (hCA : C ⊆ A) {s : ℝ}
    (hΦC : ∀ x ∉ C, Φ s x = x)
    (hz : ∀ x, G.field x = 0 → Φ s x = x ∧ ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R * Rᵀ = 1 ∧ ∀ᶠ y in 𝓝 x, ∀ i,
        mfderiv (𝓡 3) (𝓡 3) (Φ s) y (G.frame i y) = ∑ k, R k i • G.frame k (Φ s y)) :
    ∃ G' : ExactField o, F.IsVariant A G' E μ ∧ pullback (𝓡 3) (𝓡 3) (Φ s) G'.form = G.form ∧
      ∀ x, G.field x = 0 → ∀ᶠ y in 𝓝 x, ∀ k, G'.frame k y = G.frame k y := by
  obtain ⟨K, P, -, hK, -, -, hP⟩ := G.exists_copies hΦ
  have h1 {x : M} (hx : ∀ y, Φ s y = x → ∀ u v, mfderiv (𝓡 3) (𝓡 3) (Φ s) y (G.vector u y) =
      G.vector v x → u ⬝ᵥ u = v ⬝ᵥ v) (k : Fin 3) : (K s).frame k x = G.frame k x := by
    rw [(hP s x).2.1, (hP s x).2.2 hx]
    simp [Matrix.one_apply]
  have h2 {x : M} (hx : x ∉ C) (k : Fin 3) : (K s).frame k x = G.frame k x := by
    refine h1 (fun y hy u v huv => ?_) k
    obtain rfl : y = x := (Φ s).injective (hy.trans (hΦC x hx).symm)
    have h3 : mfderiv (𝓡 3) (𝓡 3) (Φ s) y = .id ℝ _ := ((hasMFDerivAt_id y).congr_of_eventuallyEq
      (eventually_of_mem (hC.isOpen_compl.mem_nhds hx) hΦC)).mfderiv
    rw [h3] at huv
    rw [← G.coord_vector y u, ← G.coord_vector y v, ← huv]
    rfl
  -- near the zeros, the vectors are turned by a matrix
  have h3 {x : M} (hx : G.field x = 0) : ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧
      ∀ᶠ y in 𝓝 x, ∀ v, mfderiv (𝓡 3) (𝓡 3) (Φ s) y (G.vector v y) =
        G.vector (R *ᵥ v) (Φ s y) := by
    obtain ⟨-, R, hR, h3⟩ := hz x hx
    refine ⟨R, mul_eq_one_comm.1 hR, h3.mono fun y hy v => ?_⟩
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) (Φ s) y) _ _).trans
      ((Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (hy i))).trans ?_)
    simp only [ExactField.vector, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h4 {x : M} (hx : G.field x = 0) : ∀ᶠ y in 𝓝 x, ∀ k, (K s).frame k y = G.frame k y := by
    obtain ⟨R, hR, h4⟩ := h3 hx
    have h5 : Tendsto (Φ s).symm (𝓝 x) (𝓝 x) :=
      (Φ s).symm.continuous.tendsto' x x ((Φ s).symm_apply_eq.2 (hz x hx).1.symm)
    filter_upwards [h5.eventually h4] with y hy
    refine h1 fun w hw u v huv => ?_
    rw [show (Φ s).symm y = w from (Φ s).symm_apply_eq.2 hw.symm, hw] at hy
    have h6 : G.vector (R *ᵥ u) y = G.vector v y := (hy u).symm.trans huv
    rw [← G.coord_vector y v, ← h6, G.coord_vector, Matrix.dotProduct_mulVec,
      Matrix.vecMul_mulVec, hR, Matrix.vecMul_one]
  refine ⟨K s, h.of_isCopy (hK s) ha hC hCA hΦC (fun x hx => h2 hx) fun x hx => ?_,
    funext fun x => ?_, fun x hx => h4 hx⟩
  · obtain ⟨R, -, hR⟩ := h3 hx
    refine ⟨(hz x hx).1, R, ?_⟩
    filter_upwards [hR, ((Φ s).continuous.tendsto' x x (hz x hx).1).eventually (h4 hx)]
      with y hy hy' v
    rw [hy]
    simp only [ExactField.vector, hy']
  · ext v
    rw [show v = fun _ => v 0 from funext fun i => congrArg v (Fin.eq_zero i)]
    exact (hK s).form_apply x (v 0)

/-- **Images of a family of variants** under an isotopy, in other frames. -/
theorem PlugField.IsVariantFamily.exists_images [CompactSpace M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : V → ExactField o} (h : F.IsVariantFamily A E μ K)
    (ha : ∀ i, c.symm 0 ∉ range (a i)) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : ∀ p, (K p).frame = e) (hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ) {σ : V → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {Q : V × M → Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : ∀ i j, ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => Q p i j)
    (hQ0 : ∀ p, 0 < (Q p).det) (hC : IsClosed C) (hCA : C ⊆ A)
    (hΦC : ∀ s, ∀ x ∉ C, Φ s x = x) (hQC : ∀ p, ∀ x ∉ C, Q (p, x) = 1)
    (hQz : ∀ p x, (K p).field x = 0 → ∀ᶠ y in 𝓝 x, Q (p, y) = 1)
    (hz : ∀ p x, (K p).field x = 0 → ∀ s, Φ s x = x ∧ ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R * Rᵀ = 1 ∧ ∀ᶠ y in 𝓝 x, ∀ i,
        mfderiv (𝓡 3) (𝓡 3) (Φ s) y (e i y) = ∑ k, R k i • e k (Φ s y)) :
    ∃ K' : V → ExactField o, F.IsVariantFamily A E μ K' ∧ ∀ p,
      (∀ k x, (K' p).frame k x = ∑ i, Q (p, x) k i • e i x) ∧
        pullback (𝓡 3) (𝓡 3) (Φ (σ p)) (K' p).form = (K p).form := by
  obtain ⟨hs, h0, -⟩ := id hΦ
  have hs' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := fun p =>
    contMDiffAt_symm_family hs BoundarylessManifold.isInteriorPoint
  have hep : IsPositiveFrame o e := he 0 ▸ (K 0).isPositiveFrame
  choose K' hKe hKf using fun p => exists_exactField (hep.sum_smul (R := fun x => Q (p, x))
    (fun i j => (hQ i j).comp (contMDiff_const.prodMk contMDiff_id)) fun x => hQ0 (p, x))
    ((K p).isSmoothForm.pullback (Φ (σ p)).symm.contMDiff)
  have hKk (p k x) : (K' p).frame k x = ∑ i, Q (p, x) k i • e i x := by rw [hKe]
  have hK (p) : pullback (𝓡 3) (𝓡 3) (Φ (σ p)) (K' p).form = (K p).form := by
    rw [hKf]
    exact pullback_symm_pullback (Φ (σ p)).symm _
  have hN (i j : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : V × M => frameMatrix F.isFrame (K' p.1).frame p.2 i j := by
    have h1 (p : V × M) : frameMatrix F.isFrame (K' p.1).frame p.2 =
        Q p * frameMatrix F.isFrame e p.2 := by
      rw [← frameMatrix_mul F.isFrame hep.isFrame,
        frameMatrix_eq_of_forall_eq_sum_smul hep.isFrame fun i => hKk p.1 i p.2]
    simp only [h1, Matrix.mul_apply]
    exact contMDiff_finsetSum fun k _ => (hQ i k).mul
      ((contMDiff_frameMatrix F.isFrame hep.isFrame k j).comp contMDiff_snd)
  have hm {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) : IsMildPath (K' ∘ γ) := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ (σ (γ p.1)) p.2 :=
      hs.comp ((hσ.comp hγ).contMDiff.prodMap contMDiff_id)
    have h2 (i j : Fin 3) := (hN i j).comp (hγ.contMDiff.prodMap contMDiff_id)
    have h3 : IsFrameFamily fun t => (K' (γ t)).frame := ⟨_, F.isFrame, h2⟩
    exact (h.isMildPath hγ).of_pullback_eq h1
      (fun t => o.preserves_of_diffeomorph_family Φ hs h0 _) h3 fun t => hK _
  refine ⟨K', ⟨fun p => ?_, hN, fun i => ?_, hm⟩, fun p => ⟨hKk p, hK p⟩⟩
  · have hp := h.isVariant p
    obtain ⟨G, hG, hGf, hGe⟩ := hp.exists_image ha hΦ hC hCA (hΦC (σ p))
      fun x hx => (he p).symm ▸ hz p x hx _
    have hf : (K' p).form = G.form := by
      rw [hKf, ← hGf, pullback_symm_pullback]
    have h1 {x : M} (hx : (K p).field x = 0) :
        ∀ᶠ y in 𝓝 x, ∀ k, (K' p).frame k y = G.frame k y := by
      filter_upwards [hQz p x hx, hGe x hx] with y hy hy' k
      rw [hKk, hy, hy', he]
      simp [Matrix.one_apply]
    refine hG.of_form_eq hG.isClosed hG.handles_subset hG.disjoint (fun x hx k => ?_) hG.form_eq hf
      ((hm (contDiff_const (c := p))).hasMildZeros 0 (by simp))
      (fun i => (hG.isSimpleZero_lower i).congr hf (h1 (hp.isSimpleZero_lower i).1))
      fun i => (hG.isSimpleZero_upper i).congr hf (h1 (hp.isSimpleZero_upper i).1)
    rw [hKk, hQC p x fun h => hx (hCA h), ← hp.frame_eq x hx, he]
    simp [Matrix.one_apply]
  · -- the one-form on the frame of `F` that is carried back
    obtain ⟨f, hf, -, hfk⟩ := F.isPositiveFrame.exists_carriedFrame (Φ := fun s => (Φ s).symm) hs'
      (o.preserves_of_diffeomorph_family (fun s => (Φ s).symm) hs' (by rw [h0]; rfl))
    have h1 : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × M => σ p.1 :=
      hσ.contMDiff.comp contMDiff_fst
    have h2 := hs'.comp (h1.prodMk contMDiff_snd)
    refine (contMDiff_finsetSum (t := Finset.univ) fun k _ => ((hf i k).comp (h1.prodMk h2)).mul
      ((h.contMDiff_form k).comp (contMDiff_fst.prodMk h2))).congr fun p => ?_
    have h3 := (hfk (σ p.1) p.2 i).trans (sum_frameMatrix_smul F.isFrame _ i _).symm
    rw [hKf]
    exact (congrArg (fun u => (K p.1).form ((Φ (σ p.1)).symm p.2) fun _ => u) h3).trans
      (oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) ((K p.1).form _) _ _)

end SeibergWitten.HeegaardPlug
