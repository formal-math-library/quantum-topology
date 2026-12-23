/-
Metrics in which the lines of an aligned field are shorter.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths

/-!
# Faster aligned fields

If the metric of an exact field is made shorter along the field, then the components of the field in
a frame do not change.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_faster`: the new frame.
* `SeibergWitten.HeegaardPlug.ExactField.joinedFrames_faster`: a path to the new frame.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_faster`: faster aligned fields.
-/

open Manifold Matrix Metric Set Topology
open scoped ContDiff

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The vectors of a frame are made longer in the direction `n`. -/
private def lengthen (l : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 + l • vecMulVec n n

private theorem det_lengthen (l : ℝ) (n : Fin 3 → ℝ) : (lengthen l n).det = 1 + l * (n ⬝ᵥ n) := by
  simp [lengthen, det_fin_three, vecMulVec_apply, dotProduct, Fin.sum_univ_three]
  ring

private theorem det_lengthen_pos {l : ℝ} (hl : 0 ≤ l) (n : Fin 3 → ℝ) : 0 < (lengthen l n).det := by
  have h := mul_nonneg hl (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (n i))
  rw [det_lengthen, dotProduct]
  linarith

private theorem sum_lengthen {V : Type*} [AddCommGroup V] [Module ℝ V] (l : ℝ) (n : Fin 3 → ℝ)
    (e : Fin 3 → V) (k : Fin 3) :
    ∑ j, lengthen l n k j • e j = e k + (l * n k) • ∑ j, n j • e j := by
  simp only [lengthen, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.smul_sum, smul_smul, mul_assoc]

/-- The frame of an exact field can be made longer in the direction of the field. Then the field has
the same components in the new frame. -/
theorem ExactField.exists_faster (N : ExactField o) {Λ : M → ℝ} (hΛ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Λ)
    (h1 : ∀ x, 1 ≤ Λ x) : ∃ E : ExactField o, E.field = N.field ∧ E.form = N.form ∧
      ∀ k x, E.frame k x = N.frame k x + ((Λ x - 1) * N.field x k) • N.vector (N.field x) x := by
  have hn (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => N.field x i :=
    contMDiff_pi_space.1 N.contMDiff i
  have h2 := N.isPositiveFrame.sum_smul (R := fun x => lengthen (Λ x - 1) (N.field x))
    (fun i j => contMDiff_const.add ((hΛ.sub contMDiff_const).mul ((hn i).mul (hn j)))) fun x =>
      det_lengthen_pos (sub_nonneg.2 (h1 x)) _
  obtain ⟨E, hE, hEf⟩ := exists_exactField h2 N.isSmoothForm
  refine ⟨E, funext fun x => funext fun k => ?_, hEf, fun k x => ?_⟩
  · rw [E.field_apply, hE, hEf, N.extDeriv_apply]
    fin_cases k <;>
      simp [lengthen, cross_apply, vecMulVec_apply, dotProduct, Fin.sum_univ_three] <;> ring
  · rw [hE]
    exact sum_lengthen _ _ _ _

/-- The frame of a faster field is joined to that of the field. -/
theorem ExactField.joinedFrames_faster (N : ExactField o) {Λ : M → ℝ}
    (hΛ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Λ) (h1 : ∀ x, 1 ≤ Λ x) {Z : Set M}
    (hZ : ∀ z ∈ Z, ∀ᶠ x in 𝓝 z, Λ x = 1) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : ∀ k x, e k x =
      N.frame k x + ((Λ x - 1) * N.field x k) • N.vector (N.field x) x) :
    JoinedFrames Z N.frame e := by
  have hn (i : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => N.field p.2 i :=
    (contMDiff_pi_space.1 N.contMDiff i).comp contMDiff_snd
  have hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => p.1 ^ 2 * (Λ p.2 - 1) :=
    (contMDiff_fst.pow 2).mul ((hΛ.comp contMDiff_snd).sub contMDiff_const)
  refine ⟨fun p => lengthen (p.1 ^ 2 * (Λ p.2 - 1)) (N.field p.2),
    fun i j => contMDiff_const.add (hs.mul ((hn i).mul (hn j))),
    fun p => det_lengthen_pos (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h1 _))) _,
    fun x => by simp [lengthen], fun i x => ?_,
    fun z hz => ⟨fun _ => 1, fun _ => one_pos, (hZ z hz).mono fun x hx s => by simp [lengthen, hx]⟩⟩
  change e i x = ∑ j, lengthen (1 ^ 2 * (Λ x - 1)) (N.field x) i j • N.frame j x
  rw [one_pow, one_mul, sum_lengthen]
  exact he i x

/-- In an aligned field the metric can be changed such that the lines behind the pages are run
through in a shorter time, except near the curves and in the handles. -/
theorem AlignedField.exists_faster (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hd : 0 ≤ d)
    {Λ : M → ℝ} (hΛ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Λ) (h1 : ∀ x, 1 ≤ Λ x) (hA : ∀ x ∉ A, Λ x = 1)
    {δ' B' : ℝ} (hδ' : δ' ≤ δ) (hB : B' ≤ B)
    (hH : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B', Λ (N.handle j p) = 1)
    (hn : ∀ j, ∀ p ∈ lineDomain δ' μ (-δ') (N.delay j), Λ (N.line j p) = 1) :
    ∃ N' : AlignedField F A H P ν ε δ' μ B', N'.field = N.field ∧ N'.form = N.form ∧
      N'.line = N.line ∧ N'.delay = N.delay ∧ (∀ j p, N'.handle j p = N.handle j p) ∧
      ∀ k x, N'.frame k x =
        N.frame k x + ((Λ x - 1) * N.field x k) • N.vector (N.field x) x := by
  obtain ⟨E, hEn, hEf, hE⟩ := N.toExactField.exists_faster hΛ h1
  have hs : ball (0 : EuclideanSpace ℝ (Fin 3)) B' ⊆ ball 0 B := ball_subset_ball hB
  have hE1 {x : M} (hx : Λ x = 1) (k : Fin 3) : E.frame k x = N.frame k x := by
    rw [hE, hx, sub_self, zero_mul, zero_smul, add_zero]
  obtain ⟨r, hr⟩ := Finite.exists_le fun j => (N.delay j + δ') / μ
  have hD (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ≤ N.delay j) :
      wideDomain δ' μ (N.delay j - μ * r) (-δ') t ⊆ lineDomain δ' μ (-δ') (N.delay j) :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_le ht⟩, hp.2.resolve_left fun h => by
      have h2 := (div_le_iff₀ hμ).1 (hr j)
      linarith [h.1, hp.1.1]⟩
  have hD' (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ≤ N.delay j) :
      wideDomain δ' μ (N.delay j - μ * r) (-δ') t ⊆
        wideDomain δ μ (N.delay j - μ * N.reach) (-δ) t := fun p hp =>
    ⟨⟨by linarith [hp.1.1], hp.1.2⟩, .inr ((hD j ht hp).2.trans_le
      (mul_le_mul_of_nonneg_right hδ' (Real.exp_pos _).le))⟩
  refine ⟨{
    toExactField := E
    handle j := (N.handle j).restrOpen (ball 0 B') isOpen_ball
    line := N.line
    delay := N.delay
    reach := r
    frame_eq x hx k := (hE1 (hA x hx) k).trans (N.frame_eq x hx k)
    form_eq x hx := hEf ▸ N.form_eq x hx
    abs_form_sub_le x u hu := hEf ▸ N.abs_form_sub_le x u hu
    exists_path := ?_
    vector_ne x hx k hk := ?_
    isScaled j :=
      { isSmoothChart := (N.isScaled j).isSmoothChart.restrOpen isOpen_ball
        source_eq := by
          rw [OpenPartialHomeomorph.restrOpen_source, (N.isScaled j).source_eq,
            inter_eq_right.2 hs]
        mfderiv_frame p hp k := ?_
        field_apply p hp := hEn ▸ (N.isScaled j).field_apply p (hs hp) }
    handle_zero := N.handle_zero
    handle_subset j := inter_subset_left.trans (N.handle_subset j)
    exists_page_eq_axis j r hr := N.exists_page_eq_axis j r ⟨hr.1, hr.2.trans_le hB⟩
    dotProduct_self x hx := hEn ▸ N.dotProduct_self x hx
    lt_delay := N.lt_delay
    turn_eq j z t hz ht := N.turn_eq j z t (hz.trans_le hδ') ht
    exp_le j t ht := (mul_le_mul_of_nonneg_right hδ' (Real.exp_pos _).le).trans (N.exp_le j t ht)
    height_eq_zero j z hz := N.height_eq_zero j z (hz.trans_le hδ')
    page_mem j z t hz ht := N.page_mem j z t (hz.trans_le hδ') ⟨by linarith [ht.1], ht.2⟩
    line_eq_page j z t hz ht := N.line_eq_page j z t (hz.trans_le hδ') ⟨by linarith [ht.1], ht.2⟩
    line_eq_handle j z t ht hz hB := N.line_eq_handle j z t ht hz (hs hB)
    isLineStrip_wide j := ((N.isLineStrip_wide j).mono (isOpen_wideDomain _ _ _ _ _)
      (hD' j le_rfl)).congr fun p hp => by rw [hEf]
    isLineMap_wide j p hp := ?_
    exists_page_eq_line_wide j p hp := N.exists_page_eq_line_wide j p (hD' j le_rfl hp)
    line_mem_wide j p hp := N.line_mem_wide j p (hD' j le_rfl hp)
    line_notMem_wide j p hp := N.line_notMem_wide j p (hD' j le_rfl hp)
    disjoint_wide i j hij := (N.disjoint_wide hij).mono
      (union_subset_union inter_subset_left (image_mono (hD' i le_rfl)))
      (union_subset_union inter_subset_left (image_mono (hD' j le_rfl))) },
    hEn, hEf, rfl, rfl, fun _ _ => rfl, hE⟩
  · obtain ⟨Q, hQ, hQp, hQ0, hQe, hQ1⟩ := N.exists_path
    have hF (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => N.field x i :=
      contMDiff_pi_space.1 N.contMDiff i
    refine ⟨fun p => lengthen (Real.smoothTransition p.1 * (Λ p.2 - 1)) (N.field p.2) * Q p,
      fun i j => ?_, fun p => ?_, fun x => ?_, fun i x => ?_, fun s x hx => ?_⟩
    · simp only [Matrix.mul_apply]
      exact contMDiff_finsetSum fun k _ => (contMDiff_const.add
        (((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
          ((hΛ.comp contMDiff_snd).sub contMDiff_const)).mul
            (((hF i).comp contMDiff_snd).mul ((hF k).comp contMDiff_snd)))).mul (hQ k j)
    · rw [det_mul]
      exact mul_pos (det_lengthen_pos (mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.2 (h1 _))) _) (hQp p)
    · simp [lengthen, hQ0]
    · simp only [Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [← smul_smul, ← Finset.smul_sum, ← hQe]
      rw [Real.smoothTransition.one, one_mul, sum_lengthen]
      exact hE i x
    · simp [lengthen, hQ1 s x hx, hA x hx]
  · rw [hEn] at hx ⊢
    have h2 : E.vector (N.field x) x =
        (1 + (Λ x - 1) * (N.field x ⬝ᵥ N.field x)) • N.vector (N.field x) x := by
      change ∑ k, N.field x k • E.frame k x = _
      simp only [hE, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [add_smul, one_smul]
      congr 2
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := det_lengthen_pos (sub_nonneg.2 (h1 x)) (N.field x)
    rw [det_lengthen] at h3
    rw [h2]
    intro h4
    refine N.vector_ne x hx (k / (1 + (Λ x - 1) * (N.field x ⬝ᵥ N.field x))) (by positivity) ?_
    rw [← inv_smul_smul₀ h3.ne' (N.vector (N.field x) x), h4, smul_smul]
    congr 1
    ring
  · refine ((N.isScaled j).mfderiv_frame p (hs hp) k).trans (congrArg (μ • ·) ?_)
    exact (hE1 (hH j p hp) k).symm
  · have h2 : N.delay j - μ * (d + 1) ≤ N.delay j := by nlinarith
    have h3 := N.isLineMap_wide j p (hD' j h2 hp)
    have h4 := hE1 (hn j p (hD j h2 hp))
    have h5 : E.vector (E.field (N.line j p)) (N.line j p) =
        N.vector (N.field (N.line j p)) (N.line j p) := by
      rw [hEn]
      exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (h4 k)
    refine ⟨h3.contMDiffAt, hEn ▸ h3.dotProduct_self, h5 ▸ h3.mfderiv_apply, ?_,
      hEf ▸ h3.extDeriv_apply⟩
    rw [EmbeddedContact.Flat.leftMul_congr (he := N.isFrame) (v := N.field) h4 (by rw [hEn])]
    exact h3.leftMul_apply

end SeibergWitten.HeegaardPlug
