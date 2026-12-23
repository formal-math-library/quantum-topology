import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Pieces

/-!
# Pieces that are not seen against a sign

If a region of the discs off the sheet sees no suture, the edge with one sign only and the sheet
from the side that goes with it, then its part in a cut of small width holds no new suture: these
cluster only at sutures and at corners of the rim, and at a corner the region sees both.

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_cutSign_ne_zero`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] {F : Frame O P} {φ : N → ℂ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- Near the sheet the new sutures stay by the edge: there the height is at most twice the product
of `Im φ` and the suture function, in absolute values. -/
private theorem height_le_of_cutSign_eq_zero (hφ : P.IsSheet φ) {y : N} (hy : 0 ≤ P.height y)
    (hre : 0 < (φ y).re) (hv : (φ y).im ≠ 0) (h0 : P.cutSign φ y = 0) :
    P.height y ≤ 2 * |(φ y).im| * |P.sign y| := by
  have hn : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one y hy, one_pow]
  have hg : Piece.cutGauge φ y ≤ 2 * ((φ y).im * (φ y).im) := by
    simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    nlinarith [mul_nonneg hre.le (sub_nonneg.2 (show (φ y).re ≤ 1 by
      nlinarith [mul_self_nonneg (φ y).im]))]
  have hg0 : 0 ≤ Piece.cutGauge φ y := Complex.normSq_nonneg _
  have heq : Piece.cutGauge φ y * P.sign y = P.height y * (φ y).im := sub_eq_zero.1 h0
  have habs : P.height y * |(φ y).im| = Piece.cutGauge φ y * |P.sign y| := by
    rw [← abs_of_nonneg hy, ← abs_mul, ← heq, abs_mul, abs_of_nonneg hg0]
  refine le_of_mul_le_mul_right ?_ (abs_pos.2 hv)
  calc P.height y * |(φ y).im| = Piece.cutGauge φ y * |P.sign y| := habs
    _ ≤ 2 * ((φ y).im * (φ y).im) * |P.sign y| :=
      mul_le_mul_of_nonneg_right hg (abs_nonneg _)
    _ = 2 * |(φ y).im| * |P.sign y| * |(φ y).im| := by
      rw [← abs_mul_abs_self (φ y).im]; ring

omit [SigmaCompactSpace N] in
/-- A piece that is not seen against some sign crosses no new suture at small width. -/
theorem Frame.IsTransversal.eventually_cutSign_ne_zero (hF : F.IsTransversal φ)
    (hφ : P.IsSheet φ) {z : N} {τ : ℝ}
    (hseen : ¬ P.IsSeenAgainst φ
      (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) z) τ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ y ∈ F.openPiece φ z, P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0 := by
  set A := discSet P F.core F.disc \ φ ⁻¹' {1}
  set Y := connectedComponentIn A z
  simp only [Piece.IsSeenAgainst, not_or, not_exists, not_and, not_le] at hseen
  obtain ⟨hedge, hsheet⟩ := hseen
  have hsubA : F.openPiece φ z ⊆ A := fun y hy =>
    ⟨(F.openPiece_subset φ z hy).1, Piece.ne_one_of_mem_openCut (F.openPiece_subset φ z hy).2⟩
  have hYA : Y ⊆ A := connectedComponentIn_subset _ _
  have hOY : F.openPiece φ z ⊆ Y := fun y hy => by
    have hz : z ∈ F.openPiece φ z :=
      Frame.mem_openPiece (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)
    exact (F.isPreconnected_openPiece φ z).subset_connectedComponentIn hz hsubA hy
  have hsub : ∀ {S : Set N}, IsPreconnected S → S ⊆ A → ∀ y ∈ S, y ∈ Y → S ⊆ Y :=
    fun {S} hS hSA y hy hyY => (hS.subset_connectedComponentIn hy hSA).trans
      (connectedComponentIn_eq hyY).ge
  have hphi := hφ.contMDiff.continuous
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have huc : Continuous u :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height
  have hsc : Continuous (P.cutSign φ) := (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  -- a place where new sutures cluster
  suffices h : ∀ p ∈ closure Y, u p = 0 → P.cutSign φ p = 0 →
      ∀ᶠ y in 𝓝 p, y ∈ Y → 0 < u y → P.cutSign φ y ≠ 0 by
    have hK : IsCompact (closure Y) := F.isCompact_discSet.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy => (hYA hy).1) F.isCompact_discSet.isClosed)
    have hloc : ∀ p ∈ closure Y, ∀ᶠ q in 𝓝 (p, (0 : ℝ)),
        q.1 ∈ Y → 0 < q.2 → u q.1 = q.2 → P.cutSign φ q.1 ≠ 0 := fun p hp => by
      by_cases hu : u p = 0
      · by_cases hs : P.cutSign φ p = 0
        · exact ((h p hp hu hs).prod_inl_nhds 0).mono fun q hq hqY hq0 he => hq hqY (he ▸ hq0)
        · exact ((hsc.continuousAt.eventually_ne hs).prod_inl_nhds 0).mono fun q hq _ _ _ => hq
      · exact ((((huc.comp continuous_fst).sub continuous_snd).continuousAt (x := (p, (0 : ℝ)))
          ).eventually_ne (show u p - 0 ≠ 0 by simpa using hu)).mono
            fun q hq _ _ he => absurd (sub_eq_zero.2 he) hq
    have := hK.eventually_forall_of_forall_eventually
      (P := fun (δ : ℝ) (y : N) => y ∈ Y → 0 < δ → u y = δ → P.cutSign φ y ≠ 0)
      (x₀ := (0 : ℝ)) fun p hp => (continuous_swap.tendsto ((0 : ℝ), p)).eventually (hloc p hp)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with δ hall (hδ : 0 < δ) y hy h0
    exact hall y (subset_closure (hOY hy)) (hOY hy) hδ (sub_eq_zero.1 h0)
  intro p hp hu hs
  have hps : p ∈ discSet P F.core F.disc :=
    F.isCompact_discSet.isClosed.closure_subset (closure_mono (fun y hy => (hYA hy).1) hp)
  rcases eq_or_ne (φ p) 1 with h1 | h1
  swap
  · -- a suture would lie in the piece
    have hh : P.height p = 0 := (mul_eq_zero.1 hu).resolve_left
      (Complex.normSq_pos.2 (sub_ne_zero.2 h1)).ne'
    have hsp : P.sign p = 0 := by
      have : Piece.cutGauge φ p * P.sign p = 0 := by simpa [Piece.cutSign, hh] using hs
      exact (mul_eq_zero.1 this).resolve_left (Complex.normSq_pos.2 (sub_ne_zero.2 h1)).ne'
    obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨p, hp⟩
    have hpY : p ∈ Y := by
      have hsub' := (isPreconnected_connectedComponentIn (F := A) (x := z)).subset_closure
        (subset_insert p Y) (insert_subset hp subset_closure)
      exact hsub hsub' (insert_subset (show p ∈ A from ⟨hps, h1⟩) hYA) w
        (mem_insert_of_mem p hw) hw (mem_insert p Y)
    exact absurd (hedge p hpY hh) (by simp [hsp])
  rcases hps.1.1.lt_or_eq with hh | hh
  · -- inside, at the sheet, there is none
    have hcont : ContinuousAt (fun y => P.height y - 2 * |(φ y).im| * |P.sign y|) p :=
      (P.continuous_height.sub ((continuous_const.mul (hφ.contMDiff_im.continuous.abs)).mul
        P.contMDiff_sign.continuous.abs)).continuousAt
    filter_upwards [hcont.eventually_const_lt (show (0 : ℝ) < _ by simpa [h1] using hh),
      (Complex.continuous_re.comp hphi).continuousAt.eventually_const_lt
        (show (0 : ℝ) < (φ p).re by simp [h1])] with y hy hre hyY _ h0
    refine (height_le_of_cutSign_eq_zero hφ (hYA hyY).1.1.1 hre (fun hv => (hYA hyY).2 ?_)
      h0).not_gt (sub_pos.1 hy)
    exact hφ.eq_one_of_im_eq_zero (hYA hyY).1.1.1 hv hre.le
  -- at a corner the piece sees the edge and the sheet
  have hh0 : P.height p = 0 := hh.symm
  have hsg : P.sign p ≠ 0 := fun h0 => hF.off_sutures p hps ⟨hh0, h0⟩ h1
  have hcore : ∀ i, F.core i p < 0 := fun i =>
    not_le.1 fun h0 => hF.off_cores i p hps.1.1 h0 h1
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hdp : (F.disc p).im = 0 := by simp [show F.disc p = 1 from hps.2]
  obtain ⟨W, hW, hpW, hWU, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space (hφ.contMDiff_im.prodMk_space hd))
    (hF.transverse_edge p hps hh0 h1)
    ((F.eventually_mem_discSet_iff hps).and
      (((Complex.continuous_re.comp hphi).continuousAt.eventually_const_lt
        (show (0 : ℝ) < (φ p).re by simp [h1])).and
        ((continuous_const.mul P.contMDiff_sign.continuous).continuousAt.eventually_const_lt
          (show (0 : ℝ) < P.sign p * P.sign p from mul_self_pos.2 hsg))))
  filter_upwards [hW.mem_nhds hpW] with y hyW hyY hu0 h0
  have hhy : 0 < P.height y := pos_of_mul_pos_right hu0 (Complex.normSq_nonneg _)
  have hv : (φ y).im ≠ 0 := fun hv => (hYA hyY).2
    (hφ.eq_one_of_im_eq_zero (hYA hyY).1.1.1 hv (hWU hyW).2.1.le)
  have hgy : 0 < Piece.cutGauge φ y :=
    Complex.normSq_pos.2 (sub_ne_zero.2 fun h => hv (by simp [h]))
  set G : N → ℝ × ℝ × ℝ := fun q => (P.height q, (φ q).im, (F.disc q).im)
  set I : Set ℝ := {a | 0 < (φ y).im * a}
  have hI : Convex ℝ I :=
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (φ y).im)
  have hI0 : (0 : ℝ) ∈ closure I := by
    refine mem_closure_of_tendsto (f := fun t => t * (φ y).im) (b := 𝓝[>] (0 : ℝ))
      (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show 0 < (φ y).im * (t * (φ y).im)
    nlinarith [mul_pos ht (mul_self_pos.2 hv)]
  set S := W ∩ G ⁻¹' (Ici (0 : ℝ) ×ˢ I ×ˢ ({0} : Set ℝ))
  have hyS : y ∈ S :=
    ⟨hyW, hhy.le, mul_self_pos.2 hv, by simp [G, show F.disc y = 1 from (hYA hyY).1.2]⟩
  have hSY : S ⊆ Y := hsub (hbox _ ((convex_Ici _).prod (hI.prod (convex_singleton _)))).1
    (fun q hq => ⟨(hWU hq.1).1.2 ⟨hq.2.1, fun i hi => absurd hi (hcore i).ne, hq.2.2.2⟩,
      fun hq1 => by
        have h : 0 < (φ y).im * (φ q).im := hq.2.2.1
        simp [show φ q = 1 from hq1] at h⟩) y hyS hyY
  -- an edge point of the region
  obtain ⟨e, heW, he⟩ := Set.Nonempty.of_closure ⟨p, (hbox _
    ((convex_singleton (0 : ℝ)).prod (hI.prod (convex_singleton (0 : ℝ))))).2 p hpW
      (by simp [closure_prod_eq, hh0, h1, hdp, hI0])⟩
  have heS : e ∈ S := ⟨heW, le_of_eq he.1.symm, he.2⟩
  have hτe : 0 < τ * P.sign e := hedge e (hSY heS) he.1
  -- a point of the sheet in its closure
  obtain ⟨w, hwW, hw⟩ := Set.Nonempty.of_closure ⟨p, (hbox _
    ((convex_Ioi (0 : ℝ)).prod ((convex_singleton (0 : ℝ)).prod (convex_singleton (0 : ℝ))))).2
      p hpW (by simp [closure_prod_eq, hh0, h1, hdp])⟩
  have hwh : 0 < P.height w := hw.1
  have hw1 : φ w = 1 := hφ.eq_one_of_im_eq_zero hwh.le hw.2.1 (hWU hwW).2.1.le
  have hwcl : w ∈ closure S :=
    (hbox _ ((convex_Ici _).prod (hI.prod (convex_singleton _)))).2 w hwW (by
      simp [closure_prod_eq, hwh.le, show (φ w).im = 0 from hw.2.1, hI0,
        show (F.disc w).im = 0 from hw.2.2])
  have hev := not_frequently.1 (hsheet w (closure_mono hSY hwcl) hw1 hwh)
  obtain ⟨q, hqS, hqev⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually hev).exists
  have hτq : τ * (φ q).im < 0 := not_le.1 fun hle => hqev ⟨hSY hqS, hle⟩
  -- the signs disagree with the equation of a new suture
  have hvq : 0 < (φ y).im * (φ q).im := hqS.2.2.1
  have hτy : τ * (φ y).im < 0 := by
    by_contra! hle
    nlinarith [mul_neg_of_pos_of_neg hvq hτq, mul_nonneg hle (mul_self_nonneg (φ q).im)]
  have hτs : 0 < τ * P.sign y := by
    have h₁ : 0 < P.sign p * P.sign e := (hWU heW).2.2
    have h₂ : 0 < P.sign p * P.sign y := (hWU hyW).2.2
    by_contra! hle
    nlinarith [mul_pos (mul_pos h₁ h₂) hτe,
      mul_nonpos_of_nonpos_of_nonneg hle (mul_self_nonneg (P.sign e * P.sign p))]
  have heq : Piece.cutGauge φ y * P.sign y = P.height y * (φ y).im := sub_eq_zero.1 h0
  nlinarith [mul_pos hgy hτs, mul_neg_of_pos_of_neg hhy hτy, congrArg (τ * ·) heq]

end Canon.Sutured

end
