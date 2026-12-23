/-
Flat strips of variable length.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.StatementNotions.OpenModuli.RadialFamily
import Canon.Lemmas.StatementNotions.OpenModuli.Strips
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat strips

A flat strip is a half-annulus `1 < |z| < 8 l` whose incoming collar is its inner part and whose
outgoing collar is its outer part.  The length `l ≥ 1` can vary in a family, so that the thinnest
strips, with `l = 1`, are joined to longer ones.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_flatStrip`
-/

open ChainFactorization Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A map of the half-annulus that multiplies all points by a number multiplies tangent vectors by
it. -/
theorem mfderiv_apply_of_smul {f : halfAnnulus → EuclideanHalfSpace 2} {t : ℝ}
    (h : ∀ w, (f w).1 = t • w.1.1) {z : halfAnnulus} (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f z)
    (v : Plane) : (mfderiv (𝓡∂ 2) (𝓡∂ 2) f z v : Plane) = t • v := by
  have hval : ∀ x : EuclideanHalfSpace 2, HasMFDerivAt (𝓡∂ 2) (𝓡 2)
      (fun x : EuclideanHalfSpace 2 => x.1) x (ContinuousLinearMap.id ℝ Plane) := fun x => by
    rw [← FurtherNotions.RelativeHandlebody.mfderiv_val_halfSpace x]
    exact (((𝓡∂ 2).contMDiff (n := 1) x).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h1 := (hval (f z)).comp z hf.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : halfAnnulus → EuclideanHalfSpace 2) z
      (ContinuousLinearMap.id ℝ Plane) := by
    rw [← mfderiv_opens_subtype_val]
    exact ((contMDiff_subtype_val (n := 1) z).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := ((hval z.1).comp z h2).const_smul t
  rw [show (fun x : EuclideanHalfSpace 2 => x.1) ∘ f = t • ((fun x : EuclideanHalfSpace 2 => x.1) ∘
    Subtype.val) from funext h] at h1
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) v

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- Flat strips of variable length `1 + q²`. -/
theorem exists_flatStrip (e : BoundaryIso α β) (hα : α.numClosed = 0) {q : ExtendedSimplex n → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) : ∃ X : SurfaceFamily α β n,
      (∀ k k' b z w, X.incoming k b z = X.outgoing (e.intervals k') b w ↔
        k = k' ∧ z.1.1 = (1 + q b ^ 2) • w.1.1) ∧
      ∀ b, q b ^ 2 < 7 → ∀ x, ∃ k z,
        X.incoming k b z = x ∨ X.outgoing (e.intervals k) b z = x := by
  have hv : IsEmbeddingFamily fun _ : ExtendedSimplex n =>
      (Subtype.val : halfAnnulus → EuclideanHalfSpace 2) :=
    .const n (isLocalDiffeomorph_subtype_val halfAnnulus) Subtype.val_injective
  let σ : ℝ → ℝ := fun r => Real.smoothTransition ((r - 2) / 2)
  have hσ0 : ∀ r, 0 ≤ σ r := fun r => Real.smoothTransition.nonneg _
  have hσ1 : ∀ r, σ r ≤ 1 := fun r => Real.smoothTransition.le_one _
  have hσ2 : ∀ r ≤ 2, σ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ4 : ∀ r, 4 ≤ r → σ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨G, hG, hGs, hG'⟩ := exists_radialFamily (σ := σ)
    (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun r s h => Real.smoothTransition.monotone (by linarith)) two_pos hσ2 hq
  obtain ⟨M, hM, -, hM'⟩ := exists_radialFamily (σ := fun r => Real.smoothTransition (2 * r - 1))
    (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun r s h => Real.smoothTransition.monotone (by linarith)) (a := 1 / 2) (by norm_num)
    (fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)) hq
  have hM1 : ∀ b (w : halfAnnulus), (M b w.1).1 = (1 + q b ^ 2) • w.1.1 := fun b w => by
    rw [hM', Real.smoothTransition.one_of_one_le (by linarith [w.2.1]), mul_one]
  have hpos : ∀ b r, 0 < 1 + q b ^ 2 * σ r := fun b r => by
    have := hσ0 r
    positivity
  have hGn : ∀ b x, ‖(G b x).1‖ = (1 + q b ^ 2 * σ ‖x.1‖) * ‖x.1‖ := fun b x => by
    rw [hG', norm_smul, Real.norm_of_nonneg (hpos _ _).le]
  have hGr : ∀ b (y : EuclideanHalfSpace 2), 1 < ‖y.1‖ → ‖y.1‖ < (1 + q b ^ 2) * 8 →
      ∃ z : halfAnnulus, G b z.1 = y := fun b y h1 h8 => by
    obtain ⟨x, rfl⟩ := hGs b y
    rw [hGn] at h1 h8
    refine ⟨⟨x, ?_, ?_⟩, rfl⟩
    · by_contra! hx
      rw [hσ2 _ (hx.trans one_le_two), mul_zero, add_zero, one_mul] at h1
      exact hx.not_gt h1
    · by_contra! hx
      rw [hσ4 _ (by linarith), mul_one] at h8
      exact (mul_le_mul_of_nonneg_left hx (by positivity)).not_gt h8
  have hψ := hG.comp hv
  obtain ⟨I, hI, hIψ⟩ := IsComplexFamily.exists_pullback hψ
    (isComplexFamily_planeI n (M := EuclideanHalfSpace 2) fun _ _ => rfl)
  obtain ⟨c, hc, hc'⟩ := hψ.exists_lift hv fun b z =>
    hGr b z.1 z.2.1 (z.2.2.trans_le (by nlinarith [sq_nonneg (q b)]))
  obtain ⟨d, hd, hd'⟩ := hψ.exists_lift (hM.comp hv) fun b w => by
    have h := hM1 b w
    have hn : ‖(M b w.1).1‖ = (1 + q b ^ 2) * ‖w.1.1‖ := by
      rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine hGr b (M b w.1) ?_ ?_ <;> rw [hn]
    · nlinarith [sq_nonneg (q b), w.2.1]
    · exact mul_lt_mul_of_pos_left w.2.2 (by positivity)
  replace hc' : ∀ b z, G b (c b z).1 = z.1 := hc'
  replace hd' : ∀ b w, G b (d b w).1 = M b w.1 := hd'
  have hcol : ∀ {C : ExtendedSimplex n → halfAnnulus → halfAnnulus}
      {f : ExtendedSimplex n → halfAnnulus → EuclideanHalfSpace 2} {t : ExtendedSimplex n → ℝ}
      {E : Set halfAnnulus}, IsEmbeddingFamily C → IsEmbeddingFamily f →
      (∀ b z, G b (C b z).1 = f b z) → (∀ b w, (f b w).1 = t b • w.1.1) →
      (∀ b, ∀ z ∈ E, C b z = z) → IsCollar I C E := by
    intro C f t E hC hf h ht hE
    refine ⟨hC, fun b z v => ?_, fun b b' z hz => by rw [hE b z hz, hE b' z hz]⟩
    have h1 := mfderiv_comp z (hψ.mdifferentiableAt b (C b z)) (hC.mdifferentiableAt b z)
    have h2 : ∀ v : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G b ∘ Subtype.val) (C b z)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (C b) z v) : Plane) = t b • v := fun v => by
      rw [← mfderiv_apply_of_smul (ht b) (hf.mdifferentiableAt b z) v,
        ← show (G b ∘ Subtype.val) ∘ C b = f b from funext (h b), h1]
      rfl
    refine ((hψ.isLocalDiffeomorph_apply b (C b z)).mfderivToContinuousLinearEquiv
      (by simp)).injective ?_
    exact (h2 _).trans ((map_smul planeI (t b) v).symm.trans
      ((congrArg planeI (h2 v)).symm.trans (hIψ b _ _).symm))
  have hinj : ∀ b (x y : halfAnnulus), G b x.1 = G b y.1 → x = y := fun b x y h =>
    hψ.injective b h
  have hc2 : ∀ b z, radius z < 2 → c b z = z := fun b z hz => hinj b _ _ <| by
    rw [hc']
    refine Subtype.ext ?_
    rw [hG', hσ2 ‖z.1.1‖ (le_of_lt hz), mul_zero, add_zero, one_smul]
  have hd4 : ∀ b z, 4 < radius z → d b z = z := fun b z hz => hinj b _ _ <| by
    rw [hd']
    refine Subtype.ext ?_
    rw [hG', hM1, hσ4 ‖z.1.1‖ (le_of_lt hz), mul_one]
  have hcd : ∀ b z w, c b z = d b w ↔ z.1.1 = (1 + q b ^ 2) • w.1.1 := fun b z w => by
    rw [← hM1, ← hd', ← hc' b z, Subtype.ext_iff.symm]
    exact ⟨fun h => by rw [h], hinj b _ _⟩
  have hsign : ∀ {s t : ℝ} {x y : Plane}, 0 < s → 0 < t → s • x = t • y → (x 1 < 0 ↔ y 1 < 0) :=
    fun {s t x y} hs ht h => by
      have h1 : s * x 1 = t * y 1 := congrArg (fun v : Plane => v 1) h
      constructor <;> intro h2 <;> by_contra! h3
      · linarith [mul_neg_of_pos_of_neg hs h2, mul_nonneg ht.le h3]
      · linarith [mul_neg_of_pos_of_neg ht h2, mul_nonneg hs.le h3]
  obtain ⟨X, a, ha, hin, hout⟩ := exists_strips e hα hI
    (hcol hc hv hc' (t := fun _ => 1) (fun b w => (one_smul _ _).symm) hc2)
    (hcol hd (hM.comp hv) hd' hM1 hd4) hc2 hd4
    (fun b z => hsign (hpos b _) one_pos (by rw [← hG', hc', one_smul]))
    (fun b z => hsign (hpos b _) (t := 1 + q b ^ 2) (by positivity) (by rw [← hG', hd', hM1]))
    fun b z w h => by
      have h1 := (hcd b z w).1 h
      rw [radius, radius, h1, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg (q b)])
  refine ⟨X, fun k k' b z w => ?_, fun b hb x => ?_⟩
  · rw [hin, hout, ha.injective.eq_iff, Prod.mk.injEq, hcd]
  · obtain ⟨⟨k, y⟩, rfl⟩ := ha.surjective x
    have h1 : 1 ≤ 1 + q b ^ 2 * σ ‖y.1.1‖ :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hσ0 _))
    have hY := hGn b y.1
    have hY1 : 1 < ‖(G b y.1).1‖ := by
      rw [hY]
      exact y.2.1.trans_le (le_mul_of_one_le_left (norm_nonneg _) h1)
    by_cases h8 : ‖(G b y.1).1‖ < 8
    · refine ⟨k, ⟨G b y.1, hY1, h8⟩, .inl ?_⟩
      rw [hin]
      exact congrArg (fun y => a (k, y)) (hinj b _ _ (hc' b _))
    · have hl : 0 < 1 + q b ^ 2 := by positivity
      have hn : ‖(1 + q b ^ 2)⁻¹ • (G b y.1).1‖ = (1 + q b ^ 2)⁻¹ * ‖(G b y.1).1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
      refine ⟨k, ⟨⟨(1 + q b ^ 2)⁻¹ • (G b y.1).1, mul_nonneg (inv_nonneg.2 hl.le) (G b y.1).2⟩,
        ?_, ?_⟩, .inr ?_⟩
      · show 1 < ‖_‖
        rw [hn, lt_inv_mul_iff₀ hl]
        linarith
      · show ‖_‖ < 8
        rw [hn, inv_mul_lt_iff₀ hl, hY]
        exact mul_lt_mul' (by nlinarith [hσ1 ‖y.1.1‖, sq_nonneg (q b)]) y.2.2 (norm_nonneg _) hl
      · rw [hout]
        refine congrArg (fun y => a (k, y)) (hinj b _ _ ((hd' b _).trans (Subtype.ext ?_)))
        rw [hM1]
        exact smul_inv_smul₀ hl.ne' _

end SurfaceFamily

end StatementNotions.OpenModuli

end
