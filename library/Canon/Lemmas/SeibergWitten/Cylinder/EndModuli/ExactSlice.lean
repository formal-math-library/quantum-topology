/-
The gauge fixed difference of a configuration is a solution of class `L²_1` up to its residual.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Perturbed
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Phase
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndFields

/-!
# Exact slices

Let `c` be a configuration with bounded defect on a manifold with an end, `b` and `f`
configurations with differences from `c` of class `L²_1`, the residual at `f` at most `ε` in
square mean, and `k` a function of class `L²_1` such that the difference `Y` from `b` of the
transform of `f` by the phase of `k` is orthogonal to the gauge directions at `b`.  Then the
gauge Laplacian shows that `dk` is of class `L²_1`, so `Y` is of class `L⁴`; approximating `k` by
functions with compact support, `Y` solves weakly, up to `ε`, the equation expanded at `b`
together with the gauge condition: phases keep the size of the residual.  So it is of class
`L²_1` and solves the equation up to `ε`, exactly if `f` is a monopole.

## Main definitions

* `SeibergWitten.Cylinder.phaseShift`: the difference after moving by a phase.

## Main results

* `SeibergWitten.Cylinder.exists_approxSlice`: the solution up to the residual.
* `SeibergWitten.Cylinder.exists_exactSlice`: the exact solution for monopoles.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The difference from `b` of the pair `f` moved by the phase with jet `j`, as a triple. -/
def phaseShift (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (f b : M → C₇) (x : M) (j : ℝ × (Fin 3 → ℝ)) : V₈ :=
  ((f x).1 * phaseQuat (direction he u x) j.1 - (b x).1, (f x).2 - (b x).2 + (2 : ℝ) • j.2, 0)

section Pointwise

omit [FiniteDimensional ℝ E] in
/-- The bilinear part is symmetric. -/
private theorem inner_tripleCross_symm
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (x : M) (p v w : V₈) :
    ⟪tripleCross he u x p v, tripleEquiv w⟫ = ⟪tripleEquiv v, tripleCross he u x p w⟫ := by
  simp only [tripleCross_apply, ← potentialAt_apply]
  exact inner_potentialAt he hu x _ v w

omit [FiniteDimensional ℝ E] in
/-- The diagonal of the bilinear part has no function. -/
private theorem inner_tripleCross_self_function (x : M) (v : V₈) (k : ℝ) :
    ⟪tripleCross he u x v v, tripleEquiv ((0, 0, k) : V₈)⟫ = 0 := by
  rw [tripleCross_apply, inner_tripleEquiv 0, linearizationCross_apply]
  simp [linearizationCrossFun, spinorInner, spinorSMul, imQ_re]
  refine Or.inl ?_
  ring

omit [FiniteDimensional ℝ E] in
/-- Against a function the bilinear part is a spinor. -/
private theorem tripleCross_function (x : M) (v : V₈) (k : ℝ) :
    tripleCross he u x v ((0, 0, k) : V₈) =
      tripleEquiv (k • (v.1 * imQ (direction he u x)), 0, 0) := by
  rw [tripleCross_apply, linearizationCross_function, tripleToPair_apply]

/-- Phases about a unit vector are Lipschitz in the angle. -/
private theorem norm_phaseQuat_sub_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (a b : ℝ) :
    ‖phaseQuat n a - phaseQuat n b‖ ≤ 2 * |a - b| := by
  have hq : ‖imQ n‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self (imQ n)
    have h1 : normSq (imQ n) = 1 := by
      rw [← hn]
      simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct,
        Fin.sum_univ_three]
      ring
    rw [h1] at h
    nlinarith [norm_nonneg (imQ n)]
  have h : phaseQuat n a - phaseQuat n b = ((Real.cos a - Real.cos b : ℝ) : ℍ[ℝ]) +
      (Real.sin a - Real.sin b) • imQ n := by
    simp only [phaseQuat, Quaternion.coe_sub, sub_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [Quaternion.norm_coe, norm_smul, hq, mul_one, two_mul, Real.norm_eq_abs]
  exact add_le_add (Real.abs_cos_sub_cos_le a b) (Real.abs_sin_sub_sin_le a b)

omit [FiniteDimensional ℝ E] in
/-- The difference after moving by a phase is Lipschitz in the jet. -/
private theorem norm_phaseShift_sub_le (f b : M → C₇) {x : M}
    (hn : direction he u x ⬝ᵥ direction he u x = 1) (j j' : ℝ × (Fin 3 → ℝ)) :
    ‖phaseShift he u f b x j - phaseShift he u f b x j'‖ ≤ (2 * ‖f x‖ + 2) * ‖j - j'‖ := by
  have h1 : ‖(f x).1 * phaseQuat (direction he u x) j.1 -
      (f x).1 * phaseQuat (direction he u x) j'.1‖ ≤ (2 * ‖f x‖ + 2) * ‖j - j'‖ := by
    rw [← mul_sub, norm_mul]
    calc ‖(f x).1‖ * ‖phaseQuat (direction he u x) j.1 - phaseQuat (direction he u x) j'.1‖
        ≤ ‖f x‖ * (2 * ‖j - j'‖) :=
          mul_le_mul (norm_fst_le _) ((norm_phaseQuat_sub_le hn _ _).trans
            (mul_le_mul_of_nonneg_left (norm_fst_le (j - j')) zero_le_two)) (norm_nonneg _)
            (norm_nonneg _)
      _ ≤ _ := by nlinarith [norm_nonneg (f x), norm_nonneg (j - j')]
  have h2 : ‖(2 : ℝ) • j.2 - (2 : ℝ) • j'.2‖ ≤ (2 * ‖f x‖ + 2) * ‖j - j'‖ := by
    rw [← smul_sub, norm_smul, Real.norm_ofNat]
    exact mul_le_mul (by linarith [norm_nonneg (f x)]) (norm_snd_le (j - j')) (norm_nonneg _)
      (by positivity)
  simp only [phaseShift, Prod.mk_sub_mk, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub,
    sub_self, norm_prod_le_iff]
  exact ⟨h1, h2, by simp only [norm_zero]; positivity⟩

/-- The norm of a combination with nonnegative coefficients. -/
private theorem norm_add_smul_add_smul_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a b c : W) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖a + r • b + s • c‖ ≤ ‖a‖ + r * ‖b‖ + s * ‖c‖ := by
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]

/-- Bounded data give a bounded difference: the bookkeeping of the constants. -/
private theorem exists_bound_of_steps {F X Xk L W₄ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Xk] [NormedSpace ℝ Xk]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup W₄] [NormedSpace ℝ W₄]
    {m K A₀ κ C₁ : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁)
    (T₄ : X →L[ℝ] W₄) (G : Xk →L[ℝ] X) (incl : X →L[ℝ] L) (P : Xk →L[ℝ] L) (T : X →L[ℝ] L)
    (N : L →L[ℝ] L) (hest : ∀ J, ‖J‖ ≤ C₁ * (‖T J‖ + ‖incl J‖))
    {H₁ H₂ : F → F → X → Prop} {H₃ H₄ : F → F → X → Xk → L → Prop}
    {Out : F → F → Xk → W₄ → Prop}
    (h : ∀ (f b : F) (B D₀ : X) (k : Xk) (Y : L), H₁ b f B → H₂ f b D₀ → H₃ f b B k Y →
      H₄ f b B k Y → ∃ (z : W₄) (R : L) (J : X) (w : W₄),
        ‖z‖ ≤ ‖T₄ D₀‖ + 2 * K * ‖T₄ (G k)‖ + 2 * ‖T₄ B‖ ∧ ‖R‖ ≤ A₀ * ‖T₄ B‖ * ‖z‖ ∧
        ‖T J‖ ≤ κ * ‖-(R + T D₀ + N (Y - incl D₀ - P k))‖ ∧ incl J = P k ∧
        ‖w‖ ≤ ‖z‖ + ‖T₄ D₀ + T₄ J‖ ∧ Out f b k w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f b : F) (B D₀ : X) (k : Xk) (Y : L), H₁ b f B → H₂ f b D₀ →
      H₃ f b B k Y → H₄ f b B k Y → ‖B‖ ≤ m → ‖D₀‖ ≤ m → ‖k‖ ≤ m → ‖Y‖ ≤ m →
      ∃ w : W₄, Out f b k w ∧ ‖w‖ ≤ C := by
  set z₀ := ‖T₄‖ * m + 2 * K * (‖T₄‖ * (‖G‖ * m)) + 2 * (‖T₄‖ * m)
  set w₀ := A₀ * (‖T₄‖ * m) * z₀ + ‖T‖ * m + ‖N‖ * (m + ‖incl‖ * m + ‖P‖ * m)
  set j₀ := C₁ * (κ * w₀ + ‖P‖ * m)
  refine ⟨z₀ + (‖T₄‖ * m + ‖T₄‖ * j₀), by positivity,
    fun f b B D₀ k Y h1 h2 h3 h4 hBm hDm hkm hYm => ?_⟩
  obtain ⟨z, R, J, w, hz, hR, hT, hJ, hw, hout⟩ := h f b B D₀ k Y h1 h2 h3 h4
  have hT₄n : ∀ J, ‖J‖ ≤ m → ‖T₄ J‖ ≤ ‖T₄‖ * m := fun J hJ => T₄.le_opNorm_of_le hJ
  have hz' : ‖z‖ ≤ z₀ := hz.trans (by
    simp only [z₀]
    gcongr
    · exact hT₄n _ hDm
    · exact T₄.le_opNorm_of_le (G.le_opNorm_of_le hkm)
    · exact hT₄n _ hBm)
  have hW : ‖-(R + T D₀ + N (Y - incl D₀ - P k))‖ ≤ w₀ := by
    rw [norm_neg]
    refine norm_add₃_le.trans (add_le_add (add_le_add ?_ (T.le_opNorm_of_le hDm))
      (N.le_opNorm_of_le ?_))
    · refine hR.trans ?_
      gcongr
      · exact hT₄n _ hBm
    · exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add hYm (incl.le_opNorm_of_le hDm))) (P.le_opNorm_of_le hkm))
  have hJ' : ‖J‖ ≤ j₀ := by
    refine (hest J).trans ?_
    simp only [j₀, hJ]
    gcongr
    · exact hT.trans (mul_le_mul_of_nonneg_left hW hκ)
    · exact P.le_opNorm_of_le hkm
  exact ⟨w, hout, hw.trans (add_le_add hz' ((norm_add_le _ _).trans
    (add_le_add (hT₄n _ hDm) (T₄.le_opNorm_of_le hJ'))))⟩

/-- The pair part of a triple is shorter. -/
private theorem norm_pairPart_le (v : V₈) :
    ‖tripleEquiv (pairToTriple (tripleToPair v))‖ ≤ ‖tripleEquiv v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_tripleEquiv 0,
    inner_tripleEquiv 0]
  simp [spinorInner, mul_self_nonneg]

/-- A value with the pair part of another one is shorter. -/
private theorem norm_le_of_pairPart {a b : TripleSpace} {j j' : V₈ × (Fin 3 → V₈)}
    {t : Fin 3 → V₈} (ha : a = tripleEquiv j'.1) (hb : b = tripleEquiv j.1)
    (h : j' = ((pairToTriple ∘L tripleToPair) j.1, t)) : ‖a‖ ≤ ‖b‖ := by
  subst ha hb h
  exact norm_pairPart_le _

/-- A triple pairs with pairs by its pair part at most. -/
private theorem abs_inner_le_of_pair (r : TripleSpace) (w : V₈) (hw : w.2.2 = 0) :
    |⟪r, tripleEquiv w⟫| ≤ ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ *
      ‖tripleToPair (tripleEquiv.symm r)‖ * ‖tripleEquiv w‖ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective r
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h : ⟪tripleEquiv v, tripleEquiv w⟫ =
      ⟪tripleEquiv (pairToTriple (tripleToPair v)), tripleEquiv w⟫ := by
    simp [inner_tripleEquiv 0, hw]
  rw [h]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (pairToTriple.le_opNorm _) (norm_nonneg _))

/-- The constant of the pairing with pairs is nonnegative. -/
private theorem pairingConst_nonneg :
    0 ≤ ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ :=
  mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)

/-- The terms of the bound of a slice. -/
private theorem slice_bound_le {a m κ A ε y t : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hy : y ≤ m) (ht : t ≤ a + A + κ * ε) :
    t + y ≤ (a + m + 1 + κ) * (1 + A + ε) := by
  have := mul_nonneg (add_nonneg (add_nonneg ha hm) hκ) hA
  have := mul_nonneg (add_nonneg (add_nonneg ha hm) zero_le_one) hε
  linarith

/-- A sum with the image of a bounded point, bounded by its first term. -/
private theorem norm_add_image_le {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (Z : K →L[ℝ] L) (T : L →L[ℝ] L) (W : L) (k : K)
    {c : ℝ} (hc : 0 ≤ c) (hk : ‖k‖ ≤ c * ‖T W‖) :
    ‖T W + Z k‖ ≤ (1 + ‖Z‖ * c) * ‖T‖ * ‖W‖ :=
  calc ‖T W + Z k‖ ≤ ‖T W‖ + ‖Z‖ * (c * ‖T W‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (Z.le_opNorm_of_le hk))
    _ = (1 + ‖Z‖ * c) * ‖T W‖ := by ring
    _ ≤ (1 + ‖Z‖ * c) * (‖T‖ * ‖W‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm W) (by positivity)
    _ = _ := by ring

/-- A square integrable triple pairs with pairs by its pair part at most. -/
private theorem abs_inner_le_of_pair_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S W : Lp TripleSpace 2 μ) (hW : ∀ᵐ x ∂μ, (tripleEquiv.symm (W x)).2.2 = 0) {ε : ℝ}
    (hε : 0 ≤ ε) {g : X → C₇} (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal ε)
    (hS : ∀ᵐ x ∂μ, ‖tripleToPair (tripleEquiv.symm (S x))‖ = ‖g x‖) :
    |⟪S, W⟫| ≤ ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε * ‖W‖ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ := ⟨_, rfl⟩
  rw [← hκ]
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨p, hp, hpn⟩ : ∃ p : Lp C₇ 2 μ,
      (∀ᵐ x ∂μ, p x = tripleToPair (tripleEquiv.symm (S x))) ∧ ‖p‖ ≤ ε := by
    refine ⟨(tripleToPair.comp (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).compLpL 2 μ S,
      ContinuousLinearMap.coeFn_compLpL _ _, ?_⟩
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hε (le_of_eq_of_le (eLpNorm_congr_norm_ae ?_) hg)
    filter_upwards [(tripleToPair.comp
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).coeFn_compLpL (p := 2) (μ := μ) S, hS] with x e1 e2
    rw [e1]
    exact e2
  obtain ⟨a, ha, han⟩ : ∃ a : Lp ℝ 2 μ, a =ᵐ[μ] (fun x => ‖p x‖) ∧ ‖a‖ = ‖p‖ :=
    ⟨(Lp.memLp p).norm.toLp, (Lp.memLp p).norm.coeFn_toLp, by
      rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]⟩
  obtain ⟨t, ht, htn⟩ : ∃ t : Lp ℝ 2 μ, t =ᵐ[μ] (fun x => ‖W x‖) ∧ ‖t‖ = ‖W‖ :=
    ⟨(Lp.memLp W).norm.toLp, (Lp.memLp W).norm.coeFn_toLp, by
      rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]⟩
  calc |⟪S, W⟫| ≤ κ * ⟪a, t⟫ := by
        rw [L2.inner_def, L2.inner_def, ← integral_const_mul, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((L2.integrable_inner a t).const_mul κ) ?_
        filter_upwards [hW, hp, ha, ht] with x e2 e1 e4 e5
        rw [Real.norm_eq_abs, e4, e5, e1, RCLike.inner_apply, conj_trivial, mul_comm ‖W x‖, hκ,
          ← mul_assoc, ← tripleEquiv.apply_symm_apply (W x)]
        exact abs_inner_le_of_pair _ _ e2
    _ ≤ κ * (‖a‖ * ‖t‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hκ0
    _ ≤ _ := by
        rw [han, htn, mul_assoc κ]
        gcongr

end Pointwise

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {τ : M → ℝ} {c b f : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  {B D₀ : ↥(frameSobolevJets V₈ he)} {k : ↥(frameSobolevJets ℝ he)}
  {Y A : Lp TripleSpace 2 (frameVolume e)}
  {T₄ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp V₈ 4 (frameVolume e)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
/-- A continuous map with a limit along the end is bounded. -/
theorem exists_norm_le_of_tendsto_end (hK : ∀ R, IsCompact {x | τ x ≤ R}) {V : Type*}
    [NormedAddCommGroup V] {g : M → V} (hg : Continuous g) {l : V}
    (hlim : Tendsto g (comap τ atTop) (𝓝 l)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖g x‖ ≤ K := by
  obtain ⟨s, hs, hsub⟩ := mem_comap.1 (hlim.norm.eventually (eventually_le_nhds
    (lt_add_one ‖l‖)))
  obtain ⟨r, hr⟩ := mem_atTop_sets.1 hs
  obtain ⟨K, hK'⟩ := ((hK r).image hg.norm).bddAbove
  refine ⟨max K (‖l‖ + 1), le_trans (by positivity) (le_max_right _ _), fun x => ?_⟩
  rcases le_total (τ x) r with h | h
  · exact (hK' (mem_image_of_mem (fun y => ‖g y‖) h)).trans (le_max_left _ _)
  · exact (hsub (hr _ h)).trans (le_max_right _ _)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The bilinear part of two functions of class `L⁴`, with the bound of the product. -/
private theorem exists_crossLp (hqm : AEStronglyMeasurable (tripleCross he u) (frameVolume e))
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hA : ∀ x v w, ‖tripleCross he u x v w‖ ≤ A₀ * ‖v‖ * ‖w‖)
    (v w : Lp V₈ 4 (frameVolume e)) :
    ∃ R : Lp TripleSpace 2 (frameVolume e),
      R =ᵐ[frameVolume e] (fun x => tripleCross he u x (v x) (w x)) ∧
        ‖R‖ ≤ A₀ * ‖v‖ * ‖w‖ := by
  obtain ⟨P, hP⟩ := exists_bilinLp_of_four (ContinuousLinearMap.id ℝ (Lp V₈ 4 (frameVolume e)))
    hqm hA
  exact ⟨P v w, hP v w, norm_endBilinLp_le _ hA₀ hA hP v w⟩

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The norm of a function of class `L⁴` as a function of class `L⁴`. -/
private theorem exists_norm_four (v : Lp V₈ 4 (frameVolume e)) :
    ∃ a : Lp ℝ 4 (frameVolume e), a =ᵐ[frameVolume e] (fun x => ‖v x‖) ∧ ‖a‖ = ‖v‖ :=
  ⟨(Lp.memLp v).norm.toLp, (Lp.memLp v).norm.coeFn_toLp, by
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]⟩

variable (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
  (hT₄ : ∀ J, T₄ J =ᵐ[frameVolume e] fun x => (J.1 x).1)
  (hqm : AEStronglyMeasurable (tripleCross he u) (frameVolume e))
  (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
  (hB : ∀ᵐ x ∂frameVolume e, B.1 x =
    (pairToTriple (b x - c x), fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x))
  (hD₀ : ∀ᵐ x ∂frameVolume e, D₀.1 x =
    (pairToTriple (f x - b x), fun i => frameDeriv e i (fun y => pairToTriple (f y - b y)) x))
  (hY : Y =ᵐ[frameVolume e] fun x => tripleEquiv (phaseShift he u f b x (k.1 x)))
  (horth : ∀ h, ⟪Y, (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) h⟫ = 0)
  (hA : A =ᵐ[frameVolume e] fun x => tripleEquiv
    (pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x))))

omit [T2Space M] [SigmaCompactSpace M] in
include hu hT₄ hB hD₀ hY in
/-- The spinor of the difference is of class `L⁴`, with a bound. -/
private theorem exists_four_spinor {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, ‖c x‖ ≤ K) :
    ∃ z : Lp V₈ 4 (frameVolume e),
      z =ᵐ[frameVolume e] (fun x => ((phaseShift he u f b x (k.1 x)).1, 0, 0)) ∧
        ‖z‖ ≤ ‖T₄ D₀‖ + 2 * K * ‖T₄ (jetCompL he functionTriple k)‖ + 2 * ‖T₄ B‖ := by
  obtain ⟨a₁, ha₁, hn₁⟩ := exists_norm_four (T₄ D₀)
  obtain ⟨a₂, ha₂, hn₂⟩ := exists_norm_four (T₄ (jetCompL he functionTriple k))
  obtain ⟨a₃, ha₃, hn₃⟩ := exists_norm_four (T₄ B)
  set g := a₁ + (2 * K) • a₂ + (2 : ℝ) • a₃
  have hm : AEStronglyMeasurable
      (fun x => (((phaseShift he u f b x (k.1 x)).1, 0, 0) : V₈)) (frameVolume e) := by
    have hL : Continuous fun v : TripleSpace => ((((tripleEquiv.symm v).1, 0, 0)) : V₈) := by
      fun_prop
    refine (hL.comp_aestronglyMeasurable (Lp.memLp Y).1).congr ?_
    filter_upwards [hY] with x hx
    simp [hx]
  have hle : ∀ᵐ x ∂frameVolume e,
      ‖(((phaseShift he u f b x (k.1 x)).1, 0, 0) : V₈)‖ ≤ ‖g x‖ := by
    filter_upwards [hB, hD₀, coeFn_jetCompL he functionTriple k, hT₄ D₀,
      hT₄ (jetCompL he functionTriple k), hT₄ B, ha₁, ha₂, ha₃,
      Lp.coeFn_add (a₁ + (2 * K) • a₂) ((2 : ℝ) • a₃), Lp.coeFn_add a₁ ((2 * K) • a₂),
      Lp.coeFn_smul (2 * K) a₂, Lp.coeFn_smul (2 : ℝ) a₃]
      with x h1 h2 h3 t1 t2 t3 n1 n2 n3 g1 g2 g3 g4
    have hn := dotProduct_direction_self he u (hu.2 x)
    refine le_trans ?_ (le_abs_self (g x))
    simp only [g, g1, g2, g3, g4, Pi.add_apply, Pi.smul_apply, n1, n2, n3, t1, t2, t3, smul_eq_mul,
      phaseShift]
    have e : (f x).1 * phaseQuat (direction he u x) (k.1 x).1 - (b x).1 =
        ((f x).1 - (b x).1) * phaseQuat (direction he u x) (k.1 x).1 +
          (b x).1 * (phaseQuat (direction he u x) (k.1 x).1 - 1) := by
      noncomm_ring
    have hd : ‖(f x).1 - (b x).1‖ ≤ ‖(D₀.1 x).1‖ := by
      rw [h2]
      exact norm_fst_le (pairToTriple (f x - b x))
    have hk1 : |(k.1 x).1| ≤ ‖((jetCompL he functionTriple k).1 x).1‖ := by
      rw [h3]
      simp
    have hb1 : ‖(b x).1 - (c x).1‖ ≤ ‖(B.1 x).1‖ := by
      rw [h1]
      exact norm_fst_le (pairToTriple (b x - c x))
    have hg1 : ‖phaseQuat (direction he u x) (k.1 x).1 - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_phaseQuat hn, norm_one]
      norm_num
    have hg2 : ‖phaseQuat (direction he u x) (k.1 x).1 - 1‖ ≤ 2 * |(k.1 x).1| := by
      have := norm_phaseQuat_sub_le hn (k.1 x).1 0
      rwa [phaseQuat_zero, sub_zero] at this
    have h5 : ‖(b x).1 * (phaseQuat (direction he u x) (k.1 x).1 - 1)‖ ≤
        2 * K * |(k.1 x).1| + 2 * ‖(B.1 x).1‖ := by
      rw [norm_mul]
      calc ‖(b x).1‖ * ‖phaseQuat (direction he u x) (k.1 x).1 - 1‖
          ≤ (‖(c x).1‖ + ‖(b x).1 - (c x).1‖) *
            ‖phaseQuat (direction he u x) (k.1 x).1 - 1‖ :=
            mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub' _ _) (norm_nonneg _)
        _ ≤ K * (2 * |(k.1 x).1|) + ‖(B.1 x).1‖ * 2 := by
            rw [add_mul]
            exact add_le_add (mul_le_mul ((norm_fst_le _).trans (hK x)) hg2 (norm_nonneg _) hK0)
              (mul_le_mul hb1 hg1 (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    rw [norm_prod_le_iff]
    refine ⟨?_, by simp; positivity⟩
    rw [e]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl h5)).trans ?_
    rw [norm_mul, norm_phaseQuat hn, mul_one]
    linarith [mul_le_mul_of_nonneg_left hk1 (mul_nonneg zero_le_two hK0)]
  refine ⟨((Lp.memLp g).of_le hm hle).toLp, ((Lp.memLp g).of_le hm hle).coeFn_toLp, ?_⟩
  refine (Lp.norm_le_norm_of_ae_le (g := g) ?_).trans ?_
  · filter_upwards [((Lp.memLp g).of_le hm hle).coeFn_toLp, hle] with x hx hx'
    rw [hx]
    exact hx'
  · exact (norm_add_smul_add_smul_le a₁ a₂ a₃ (mul_nonneg zero_le_two hK0) zero_le_two).trans_eq
      (by rw [hn₁, hn₂, hn₃])

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hlim hend hcs hqm in
/-- The bilinear part at the base, as a bounded field. -/
private theorem memLp_top_crossField :
    MemLp (fun x => tripleCross he u x (pairToTriple (c x)) ∘L
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)) ∞ (frameVolume e) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_tendsto_end hend.isCompact_le hcs.continuous hlim
  obtain ⟨A, hA0, hA⟩ := exists_norm_tripleCross_le he u
  have hm : AEStronglyMeasurable (fun x => tripleCross he u x (pairToTriple (c x)))
      (frameVolume e) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V₈)
      (F := V₈ →L[ℝ] TripleSpace)).continuous.comp_aestronglyMeasurable₂ hqm
      (Continuous.aestronglyMeasurable (f := fun x => pairToTriple (c x))
        (pairToTriple.continuous.comp hcs.continuous))
  refine memLp_top_of_bound
    (((ContinuousLinearMap.compL ℝ TripleSpace V₈ TripleSpace).flip
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).continuous.comp_aestronglyMeasurable hm)
    (A * (‖pairToTriple‖ * K) * ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖)
    (ae_of_all _ fun x => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (hA x _ v).trans ?_)
    (ContinuousLinearMap.opNorm_nonneg _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((pairToTriple.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hK x) (ContinuousLinearMap.opNorm_nonneg _))) hA0) (norm_nonneg v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hu in
/-- A triple with spinor alone pairs with gauge directions as with the bilinear part. -/
private theorem inner_function_of_spinor (x : M) (p : V₈) (z : ℍ[ℝ]) (h : ℝ) (dh : Fin 3 → ℝ) :
    ⟪tripleEquiv ((z, 0, 0) : V₈),
        tripleEquiv (h • (p.1 * imQ (direction he u x)), (2 : ℝ) • dh, 0)⟫ =
      ⟪tripleCross he u x p ((z, 0, 0) : V₈), tripleEquiv ((0, 0, h) : V₈)⟫ := by
  rw [inner_tripleCross_symm hu, tripleCross_function]
  simp [inner_tripleEquiv 0]

omit [T2Space M] [SigmaCompactSpace M] in
include hu hQ hY horth in
/-- The difference against the gauge directions at `c`. -/
private theorem inner_shift_gaugeImage {z : M → V₈}
    (hz : z =ᵐ[frameVolume e] fun x => ((phaseShift he u f b x (k.1 x)).1, 0, 0))
    {R : Lp TripleSpace 2 (frameVolume e)}
    (hR : R =ᵐ[frameVolume e] fun x => tripleCross he u x (B.1 x).1 (z x))
    (h : ↥(frameSobolevJets ℝ he)) :
    ⟪Y, gaugeImage he u c hc h⟫ = -⟪R, tripleIncl he (jetCompL he functionTriple h)⟫ := by
  have h0 := horth h
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, inner_add_right] at h0
  rw [eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ h0
  congr 1
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hY, hQ B (jetCompL he functionTriple h), hR, hz,
    coeFn_tripleIncl he (jetCompL he functionTriple h),
    coeFn_jetCompL he functionTriple h] with x e1 e2 e3 e3' e4 e5
  rw [e1, e2, e3, e3', e4, e5, functionTriple_apply, inner_tripleCross_symm hu,
    tripleCross_function]
  simp [inner_tripleEquiv 0]

omit [T2Space M] [SigmaCompactSpace M] in
include hu hlim hend hcs hqm hD₀ hY in
/-- The rest of the difference against the gauge directions at `c`. -/
private theorem inner_rest_gaugeImage {Z : Lp TripleSpace 2 (frameVolume e)}
    (hZ : Z = Y - tripleIncl he D₀ - gaugeImage he u c hc k) (h : ↥(frameSobolevJets ℝ he)) :
    ⟪Z, gaugeImage he u c hc h⟫ =
      ⟪fieldMulL (frameVolume e) _ (memLp_top_crossField hend hlim hcs hqm) Z,
        tripleIncl he (jetCompL he functionTriple h)⟫ := by
  have hz : ∀ᵐ x ∂frameVolume e, Z x = tripleEquiv ((phaseShift he u f b x (k.1 x)).1 -
      ((f x).1 - (b x).1) - (k.1 x).1 • ((c x).1 * imQ (direction he u x)), 0, 0) := by
    subst hZ
    filter_upwards [Lp.coeFn_sub (Y - tripleIncl he D₀) (gaugeImage he u c hc k),
      Lp.coeFn_sub Y (tripleIncl he D₀), hY, coeFn_tripleIncl he D₀, hD₀,
      coeFn_gaugeImage hc k] with x e1 e2 e3 e4 e5 e6
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, e4, e5, e6, ← map_sub, ← map_sub]
    refine congrArg tripleEquiv ?_
    simp [phaseShift, Prod.ext_iff]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hz, coeFn_gaugeImage hc h,
    coeFn_fieldMulL (memLp_top_crossField hend hlim hcs hqm) Z,
    coeFn_tripleIncl he (jetCompL he functionTriple h),
    coeFn_jetCompL he functionTriple h] with x e1 e7 e8 e9 e10
  rw [e8, e1, e7, e9, e10, functionTriple_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact inner_function_of_spinor hu x (pairToTriple (c x)) _ _ _

omit [T2Space M] [SigmaCompactSpace M] in
/-- The function part of a square integrable triple pairs with functions as the triple. -/
private theorem inner_functionPart (W₀ : Lp TripleSpace 2 (frameVolume e))
    (h : ↥(frameSobolevJets ℝ he)) :
    ⟪((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple).compLpL 2 (frameVolume e)
        ((functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).compLpL 2 (frameVolume e) W₀),
      tripleIncl he (jetCompL he functionTriple h)⟫ =
      ⟪W₀, tripleIncl he (jetCompL he functionTriple h)⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple).coeFn_compLpL
      (p := 2) (μ := frameVolume e)
      ((functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).compLpL 2 (frameVolume e) W₀),
    (functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).coeFn_compLpL
      (p := 2) (μ := frameVolume e) W₀,
    coeFn_tripleIncl he (jetCompL he functionTriple h),
    coeFn_jetCompL he functionTriple h] with x e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  obtain ⟨v, hv⟩ := tripleEquiv.surjective (W₀ x)
  simp [← hv, inner_tripleEquiv 0, spinorInner]

variable (hZd : MemLp (gaugeDefect he u c) ∞ (frameVolume e))

omit [T2Space M] [SigmaCompactSpace M] in
/-- The defect has no function. -/
private theorem inner_gaugeDefectImage (k h : ↥(frameSobolevJets ℝ he)) :
    ⟪gaugeDefectImage he u c hZd k, tripleIncl he (jetCompL he functionTriple h)⟫ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_gaugeDefectImage hZd k,
    coeFn_tripleIncl he (jetCompL he functionTriple h),
    coeFn_jetCompL he functionTriple h] with x e1 e2 e3
  rw [e1, e2, e3, real_inner_smul_left]
  simp [inner_tripleEquiv 0, spinorInner]

include hend hs hu hlim hcs hZd in
/-- A gauge direction which pairs with gauge directions as a square integrable function is the
value of a jet, with the image bounded by that function. -/
private theorem exists_jet_of_inner_gaugeImage
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ h, ‖h‖ ≤ C * ‖gaugeImage he u c hc h‖) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (k : ↥(frameSobolevJets ℝ he)) (W₀ : Lp TripleSpace 2 (frameVolume e)),
      (∀ h, ⟪gaugeImage he u c hc k, gaugeImage he u c hc h⟫ =
        ⟪W₀, tripleIncl he (jetCompL he functionTriple h)⟫) →
      ∃ J : ↥(frameSobolevJets V₈ he), tripleIncl he J = gaugeImage he u c hc k ∧
        ‖boundedLinearization he u c hc J‖ ≤ κ * ‖W₀‖ := by
  set Λ := ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple).compLpL 2 (frameVolume e) ∘L
    (functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).compLpL 2 (frameVolume e)
  set F := tripleIncl he ∘L jetCompL he functionTriple
  refine ⟨(1 + ‖gaugeDefectImage he u c hZd‖ * (C * (‖F‖ * C))) * ‖Λ‖,
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (mul_nonneg hC (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hC))))
      (ContinuousLinearMap.opNorm_nonneg _), fun k W₀ h1 => ?_⟩
  obtain ⟨k', J, hJk, hJT, hkn⟩ := exists_gaugeSolution_add hu hc hend hs hlim hcs hZd hC hCb
    ((functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).compLpL 2 (frameVolume e) W₀)
  have h2 : ∀ h, ⟪gaugeImage he u c hc k', gaugeImage he u c hc h⟫ =
      ⟪W₀, tripleIncl he (jetCompL he functionTriple h)⟫ := fun h => by
    refine Eq.trans ?_ (inner_functionPart W₀ h)
    refine Eq.trans ?_ (add_zero _)
    rw [← inner_gaugeDefectImage hZd k' h, ← inner_add_left, ← hJk, ← hJT]
    exact (inner_boundedLinearization hend hu hc J _).symm
  refine ⟨J, hJk.trans ?_, ?_⟩
  swap
  · rw [hJT]
    refine norm_add_image_le (gaugeDefectImage he u c hZd) Λ W₀ k'
      (mul_nonneg hC (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hC)) ?_
    exact ((hCb k').trans (mul_le_mul_of_nonneg_left hkn hC)).trans_eq (mul_assoc _ _ _).symm
  have h3 : ⟪gaugeImage he u c hc k' - gaugeImage he u c hc k,
      gaugeImage he u c hc (k' - k)⟫ = 0 := by
    rw [inner_sub_left, h1, h2, sub_self]
  rw [map_sub, inner_self_eq_zero] at h3
  exact sub_eq_zero.1 h3

omit [T2Space M] [SigmaCompactSpace M] in
include hD₀ hT₄ in
/-- The form of the difference adds to its spinor in `L⁴`. -/
private theorem exists_four_add_form {z : Lp V₈ 4 (frameVolume e)}
    (hz : z =ᵐ[frameVolume e] fun x => ((phaseShift he u f b x (k.1 x)).1, 0, 0))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : tripleIncl he J = gaugeImage he u c hc k) :
    ∃ w : Lp V₈ 4 (frameVolume e),
      w =ᵐ[frameVolume e] (fun x => phaseShift he u f b x (k.1 x)) ∧
        ‖w‖ ≤ ‖z‖ + ‖T₄ D₀ + T₄ J‖ := by
  set L : V₈ →L[ℝ] V₈ := (0 : V₈ →L[ℝ] ℍ[ℝ]).prod
    (((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).prod 0) with hL
  refine ⟨z + L.compLpL 4 (frameVolume e) (T₄ D₀ + T₄ J), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add z (L.compLpL 4 (frameVolume e) (T₄ D₀ + T₄ J)), hz,
      L.coeFn_compLpL (p := 4) (μ := frameVolume e) (T₄ D₀ + T₄ J),
      Lp.coeFn_add (T₄ D₀) (T₄ J), hT₄ D₀, hT₄ J, hD₀, coeFn_tripleIncl he J,
      coeFn_gaugeImage hc k] with x g1 g2 g3 g4 t1 t2 h1 h2 h3
    rw [hJ] at h2
    have h4 := tripleEquiv.injective (h2.symm.trans h3)
    rw [g1, Pi.add_apply, g2, g3, g4, Pi.add_apply, t1, t2]
    simp [L, h1, h4, phaseShift]
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [L.coeFn_compLpL (p := 4) (μ := frameVolume e) (T₄ D₀ + T₄ J)] with x hx
    rw [hx]
    simp only [hL, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      norm_prod_le_iff]
    exact ⟨by simp, (norm_fst_le _).trans (norm_snd_le _), by simp⟩

omit [T2Space M] [SigmaCompactSpace M] in
include hQ hT₄ in
/-- The product of two jets is bounded by their values in `L⁴`. -/
private theorem norm_product_le {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA₀b : ∀ x v w, ‖tripleCross he u x v w‖ ≤ A₀ * ‖v‖ * ‖w‖)
    (J J' : ↥(frameSobolevJets V₈ he)) : ‖Q J J'‖ ≤ A₀ * ‖T₄ J‖ * ‖T₄ J'‖ :=
  norm_endBilinLp_le T₄ hA₀ hA₀b (fun a b => (hQ a b).trans (by
    filter_upwards [hT₄ a, hT₄ b] with x h1 h2
    rw [h1, h2])) J J'

include hend hu hlim hcs hqm hQ hD₀ hY horth in
/-- The gauge direction of the phase against gauge directions. -/
private theorem inner_gaugeImage_phase {z : M → V₈}
    (hz : z =ᵐ[frameVolume e] fun x => ((phaseShift he u f b x (k.1 x)).1, 0, 0))
    {R : Lp TripleSpace 2 (frameVolume e)}
    (hR : R =ᵐ[frameVolume e] fun x => tripleCross he u x (B.1 x).1 (z x))
    {Z : Lp TripleSpace 2 (frameVolume e)}
    (hZ : Z = Y - tripleIncl he D₀ - gaugeImage he u c hc k) (h : ↥(frameSobolevJets ℝ he)) :
    ⟪gaugeImage he u c hc k, gaugeImage he u c hc h⟫ =
      ⟪-(R + boundedLinearization he u c hc D₀ +
          fieldMulL (frameVolume e) _ (memLp_top_crossField hend hlim hcs hqm) Z),
        tripleIncl he (jetCompL he functionTriple h)⟫ := by
  have hdec : gaugeImage he u c hc k = Y - tripleIncl he D₀ - Z := by rw [hZ]; abel
  have hDh : ⟪tripleIncl he D₀, gaugeImage he u c hc h⟫ =
      ⟪boundedLinearization he u c hc D₀, tripleIncl he (jetCompL he functionTriple h)⟫ :=
    (inner_boundedLinearization hend hu hc D₀ _).symm
  rw [hdec, inner_sub_left, inner_sub_left, hDh,
    inner_shift_gaugeImage hu hc hQ hY horth hz hR h,
    inner_rest_gaugeImage hend hu hc hlim hcs hqm hD₀ hY hZ h, inner_neg_left, inner_add_left,
    inner_add_left]
  ring

-- the statement quantifies over jets of two bundles: elaborating it is expensive
set_option maxHeartbeats 600000 in
include hend hs hu hlim hcs hqm hQ hT₄ hZd in
/-- The difference is of class `L⁴`, bounded on bounded data. -/
private theorem exists_four_phaseShift {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ h, ‖h‖ ≤ C * ‖gaugeImage he u c hc h‖)
    (hε : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ J, ‖T₄ J‖ ≤ ε * ‖J‖ + C * ‖tripleIncl he J‖)
    {m : ℝ} (hm : 0 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f b : M → C₇) (B D₀ : ↥(frameSobolevJets V₈ he))
      (k : ↥(frameSobolevJets ℝ he)) (Y : Lp TripleSpace 2 (frameVolume e)),
      (∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x)) →
      (∀ᵐ x ∂frameVolume e, D₀.1 x = (pairToTriple (f x - b x),
        fun i => frameDeriv e i (fun y => pairToTriple (f y - b y)) x)) →
      (Y =ᵐ[frameVolume e] fun x => tripleEquiv (phaseShift he u f b x (k.1 x))) →
      (∀ h, ⟪Y, (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) h⟫ = 0) →
      ‖B‖ ≤ m → ‖D₀‖ ≤ m → ‖k‖ ≤ m → ‖Y‖ ≤ m →
      ∃ w : Lp V₈ 4 (frameVolume e),
        w =ᵐ[frameVolume e] (fun x => phaseShift he u f b x (k.1 x)) ∧ ‖w‖ ≤ L := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_tendsto_end hend.isCompact_le hcs.continuous hlim
  obtain ⟨A₀, hA₀, hA₀b⟩ := exists_norm_tripleCross_le he u
  obtain ⟨κ, hκ, hsol⟩ := exists_jet_of_inner_gaugeImage hend hs hu hc hlim hcs hZd hC hCb
  obtain ⟨C₁, hC₁, hest⟩ := exists_norm_le_perturbed hc hend hs hlim hε hA₀
    (norm_product_le hT₄ hQ hA₀ hA₀b) le_rfl
  refine exists_bound_of_steps hm hK0 hA₀ hκ hC₁ T₄ (jetCompL (V := ℝ) (W := V₈) he functionTriple)
    (tripleIncl he) (gaugeImage he u c hc) (boundedLinearization he u c hc)
    (fieldMulL (frameVolume e) _ (memLp_top_crossField hend hlim hcs hqm))
    (fun J => (hest 0 (by simp) J).trans_eq (by simp))
    fun f b B D₀ k Y hB hD₀ hY horth => ?_
  obtain ⟨z, hz, hzn⟩ := exists_four_spinor hu hT₄ hB hD₀ hY hK0 hK
  obtain ⟨R, hR, hRn⟩ := exists_crossLp hqm hA₀ hA₀b (T₄ B) z
  have hR' : R =ᵐ[frameVolume e] fun x => tripleCross he u x (B.1 x).1 (z x) := by
    filter_upwards [hR, hT₄ B] with x h1 h2
    rw [h1, h2]
  obtain ⟨J, hJ, hJn⟩ := hsol k _
    (inner_gaugeImage_phase hend hu hc hlim hcs hqm hQ hD₀ hY horth hz hR' rfl)
  obtain ⟨w, hw, hwn⟩ := exists_four_add_form hc hT₄ hD₀ hz hJ
  exact ⟨z, R, J, w, hzn, hRn, hJn, hJ, hwn, hw⟩

variable {θ : M → ℝ} {W : M → V₈}

omit [SigmaCompactSpace M] in
include hu in
/-- The difference, cut off, as a map of the jets of functions to `L²`. -/
private theorem exists_cutShift (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b)
    (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    ∃ Φ : ↥(frameSobolevJets ℝ he) → Lp TripleSpace 2 (frameVolume e), Continuous Φ ∧
      ∀ j, Φ j =ᵐ[frameVolume e]
        fun x => θ x • tripleEquiv (phaseShift he u f b x (j.1 x)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu.1 hu.2
  set G : M × (ℝ × (Fin 3 → ℝ)) → TripleSpace := fun p =>
    θ p.1 • tripleEquiv (phaseShift he u f b p.1 p.2)
  set G' : (ℝ × C₇ × C₇ × (Fin 3 → ℝ)) × (ℝ × (Fin 3 → ℝ)) → TripleSpace := fun p =>
    p.1.1 • tripleEquiv (p.1.2.1.1 * phaseQuat p.1.2.2.2 p.2.1 - p.1.2.2.1.1,
      p.1.2.1.2 - p.1.2.2.1.2 + (2 : ℝ) • p.2.2, 0)
  have hG' : Continuous G' := by
    have := continuous_imQ
    have := Quaternion.continuous_coe
    refine (continuous_fst.comp continuous_fst).smul (tripleEquiv.continuous.comp ?_)
    simp only [phaseQuat]
    fun_prop
  have hdata : Continuous fun x => (θ x, f x, b x, direction he u x) :=
    hθ.prodMk (hf.continuous.prodMk (hb.continuous.prodMk hdir.continuous))
  have hG : Continuous G :=
    hG'.comp ((hdata.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R, hR⟩ := (hθc.mul_right (f' := fun x => ‖f x‖ * 2 + 2)).exists_bound_of_continuous
    (hθ.mul ((hf.continuous.norm.mul continuous_const).add continuous_const))
  set R' := max R 0 * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
  have hlip : ∀ x (j j' : ℝ × (Fin 3 → ℝ)), ‖G (x, j) - G (x, j')‖ ≤ R' * ‖j - j'‖ :=
      fun x j j' => by
    simp only [G, ← smul_sub, ← map_sub, norm_smul]
    calc ‖θ x‖ * ‖tripleEquiv (phaseShift he u f b x j - phaseShift he u f b x j')‖
        ≤ ‖θ x‖ * (‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ *
            ((2 * ‖f x‖ + 2) * ‖j - j'‖)) :=
          mul_le_mul_of_nonneg_left (((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_phaseShift_sub_le f b
              (dotProduct_direction_self he u (hu.2 x)) j j') (norm_nonneg _))) (norm_nonneg _)
      _ = ‖θ x‖ * (‖f x‖ * 2 + 2) * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖j - j'‖ := by ring
      _ ≤ R' * ‖j - j'‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (ContinuousLinearMap.opNorm_nonneg _)) (norm_nonneg _)
        refine le_trans (le_of_eq ?_) ((hR x).trans (le_max_left _ _))
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ ‖f x‖ * 2 + 2 by positivity)]
  have hG0 : MemLp (fun x => G (x, 0)) 2 (frameVolume e) :=
    (hG.comp (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hθc fun x hx => by
        simp [G, image_eq_zero_of_notMem_tsupport hx])
  have hmem : ∀ j : ↥(frameSobolevJets ℝ he),
      MemLp (fun x => G (x, j.1 x)) 2 (frameVolume e) := fun j => by
    have hd : MemLp (fun x => G (x, j.1 x) - G (x, 0)) 2 (frameVolume e) :=
      (Lp.memLp j.1).of_le_mul (c := R')
        ((hG'.comp_aestronglyMeasurable
          (hdata.aestronglyMeasurable.prodMk (Lp.memLp j.1).1)).sub hG0.1)
        (ae_of_all _ fun x => (hlip x _ _).trans_eq (by rw [sub_zero]))
    exact (memLp_congr_ae (ae_of_all _ fun x => sub_add_cancel _ _)).1 (hd.add hG0)
  refine ⟨fun j => (hmem j).toLp, (LipschitzWith.of_dist_le_mul (K := R'.toNNReal)
    fun j j' => ?_).continuous, fun j => (hmem j).coeFn_toLp⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := (j - j').1) ?_).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal R') (norm_nonneg _))
  filter_upwards [Lp.coeFn_sub ((hmem j).toLp _) ((hmem j').toLp _), (hmem j).coeFn_toLp,
    (hmem j').coeFn_toLp, Lp.coeFn_sub j.1 j'.1] with x h1 h2 h3 h4
  rw [Submodule.coe_sub, h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  exact hlip x _ _

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
/-- The phase of a smooth function is smooth. -/
private theorem contMDiff_phase (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => phaseQuat (direction he u y) (φ y) := by
  have h : (fun y => phaseQuat (direction he u y) (φ y)) =
      fun y => Real.cos (φ y) • (1 : ℍ[ℝ]) + Real.sin (φ y) • imQ (direction he u y) :=
    funext fun y => by simp [phaseQuat, ← Quaternion.coe_mul_eq_smul]
  rw [h]
  exact ((Real.contDiff_cos.contMDiff.comp hφ).smul contMDiff_const).add
    ((Real.contDiff_sin.contMDiff.comp hφ).smul (imQCLM.contMDiff.comp hdir))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
include hu in
/-- The transform by a phase with compact support, with a residual of the same size. -/
private theorem exists_phase_transform (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ∃ f' : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧
      (∀ x, ‖seibergWittenAt he u η x (f' x, fun i => frameDeriv e i f' x)‖ =
        ‖seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)‖) ∧
      (∀ x ∉ tsupport φ, f' x = f x) ∧
      ∀ x, f' x = ((f x).1 * phaseQuat (direction he u x) (φ x),
        (f x).2 + (2 : ℝ) • fun i => frameDeriv e i φ x) :=
  ⟨phaseGauge he u φ f, contMDiff_phaseGauge hu hf hφ, norm_seibergWittenAt_phaseGauge hu
    (fun x => dotProduct_direction_self he u (hu.2 x)) hf hφ, fun x hx => by
      have h0 : (fun i => frameDeriv e i φ x) = 0 :=
        funext fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx
      simp [phaseGauge, image_eq_zero_of_notMem_tsupport hx, h0], fun x => rfl⟩

include hD₀ in
/-- The difference from `b` of a pair which agrees with `f` off a compact set has a jet. -/
private theorem exists_jet_sub (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    {f' : M → C₇} (hs' : ContMDiff I 𝓘(ℝ, C₇) ∞ f') {L : Set M} (hL : IsCompact L)
    (hL' : ∀ x ∉ L, f' x = f x) :
    ∃ D : ↥(frameSobolevJets V₈ he), ∀ᵐ x ∂frameVolume e, D.1 x =
      pairJetToTriple (f' x - b x, fun i => frameDeriv e i (fun y => f' y - b y) x) := by
  obtain ⟨G, hG⟩ := exists_jet_of_hasCompactSupport he
    (F := fun x => pairToTriple (f' x - f x)) (pairToTriple.contMDiff.comp (hs'.sub hf))
    (HasCompactSupport.intro hL fun x hx => by simp [hL' x hx])
  refine ⟨D₀ + G, ?_⟩
  filter_upwards [Lp.coeFn_add D₀.1 G.1, hD₀, hG] with x h1 h2 h3
  have hd : ∀ i, frameDeriv e i (fun y => f y - b y) x +
      frameDeriv e i (fun y => f' y - f y) x = frameDeriv e i (fun y => f' y - b y) x := fun i => by
    rw [← frameDeriv_fun_add e i ((hf.sub hb).mdifferentiableAt (by simp))
      ((hs'.sub hf).mdifferentiableAt (by simp))]
    exact congrArg (fun F => frameDeriv e i F x) (funext fun y => sub_add_sub_cancel' _ _ _)
  rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3]
  refine Prod.ext ?_ (funext fun i => ?_)
  · show pairToTriple (f x - b x) + pairToTriple (f' x - f x) = pairToTriple (f' x - b x)
    rw [← map_add, sub_add_sub_cancel']
  · show frameDeriv e i (fun y => pairToTriple (f y - b y)) x +
      frameDeriv e i (fun y => pairToTriple (f' y - f y)) x =
        pairToTriple (frameDeriv e i (fun y => f' y - b y) x)
    rw [frameDeriv_clm_apply e i pairToTriple ((hf.sub hb).mdifferentiableAt (by simp)),
      frameDeriv_clm_apply e i pairToTriple ((hs'.sub hf).mdifferentiableAt (by simp)),
      ← map_add, hd]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
/-- The equations, expanded at another configuration. -/
private theorem tripleToPair_equation_sub (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) {f' : M → C₇}
    (hf' : ContMDiff I 𝓘(ℝ, C₇) ∞ f') (x : M) :
    tripleToPair (linearizationSymbol he u x (c x).1 (c x).2
        (pairJetToTriple (f' x - b x, fun i => frameDeriv e i (fun y => f' y - b y) x))) +
      tripleToPair (linearizationCross (direction he u x) (b x - c x)
        (pairToTriple (f' x - b x))) +
      (1 / 2 : ℝ) • tripleToPair (linearizationCross (direction he u x) (f' x - b x)
        (pairToTriple (f' x - b x))) +
      seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x) =
      seibergWittenAt he u η x (f' x, fun i => frameDeriv e i f' x) := by
  have hd : (fun i => frameDeriv e i b x) + (fun i => frameDeriv e i (fun y => f' y - b y) x) =
      fun i => frameDeriv e i f' x := funext fun i => by
    rw [Pi.add_apply, ← frameDeriv_fun_add e i (hb.mdifferentiableAt (by simp))
      ((hf'.sub hb).mdifferentiableAt (by simp))]
    exact congrArg (fun F => frameDeriv e i F x) (funext fun y => add_sub_cancel _ _)
  have h := seibergWittenAt_add he u η x (b x, fun i => frameDeriv e i b x)
    (f' x - b x, fun i => frameDeriv e i (fun y => f' y - b y) x)
  rw [Prod.mk_add_mk, add_sub_cancel, hd] at h
  have hlin := linearizationSymbol_add_cross (he := he) (u := u) x (c x) (b x - c x)
    (pairJetToTriple (f' x - b x, fun i => frameDeriv e i (fun y => f' y - b y) x))
  rw [add_sub_cancel] at hlin
  rw [hlin, map_add] at h
  rw [eq_comm, add_assoc, add_comm] at h
  exact h

include hu hB hD₀ hQ hA in
/-- For a phase with compact support the difference is the value of a jet which solves the
equation, read without the gauge condition. -/
private theorem exists_jet_equation (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ D : ↥(frameSobolevJets V₈ he),
      (∀ᵐ x ∂frameVolume e,
        (D.1 x).1 = phaseShift he u f b x (φ x, fun i => frameDeriv e i φ x)) ∧
      ∀ᵐ x ∂frameVolume e, ‖tripleToPair (tripleEquiv.symm (boundedLinearization he u c hc D x +
        Q B D x + (1 / 2 : ℝ) • Q D D x + A x))‖ =
        ‖seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)‖ := by
  obtain ⟨f', hs', hres', hL', hval⟩ := exists_phase_transform (he := he) (η := η) hu hf hφ
  obtain ⟨D, hD⟩ := exists_jet_sub hD₀ hb hf hs' hφc.isCompact hL'
  refine ⟨D, ?_, ?_⟩
  · filter_upwards [hD] with x hx
    rw [hx, pairJetToTriple_apply, hval]
    simp [phaseShift, add_sub_right_comm]
  · filter_upwards [hD, hB, coeFn_boundedLinearization hc D, hQ B D, hQ D D, hA]
      with x hx hBx e1 e2 e3 e4
    rw [e1, e2, e3, e4, hx, hBx]
    simp only [tripleCross_apply, map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    refine Eq.trans (congrArg norm ?_) (hres' x)
    exact tripleToPair_equation_sub hb hs' x

omit [T2Space M] [SigmaCompactSpace M] in
include hQ in
/-- The terms of the weak equation against a test, from the difference cut off where the test
lives. -/
private theorem inner_cut_eq {q : ↥(frameSobolevJets V₈ he)}
    (hq : ∀ᵐ x ∂frameVolume e, q.1 x = (W x, fun i => frameDeriv e i W x))
    (hθ1 : ∀ x ∈ tsupport W, θ x = 1) {N : M → V₈ →L[ℝ] TripleSpace}
    (hN : MemLp N ∞ (frameVolume e))
    (hNW : ∀ x p, N x p = tripleCross he u x p (W x))
    (hu' : ∀ x p v w, ⟪tripleCross he u x p v, tripleEquiv w⟫ =
      ⟪tripleEquiv v, tripleCross he u x p w⟫)
    {v : M → V₈} {Φ Z R₁ R₂ : Lp TripleSpace 2 (frameVolume e)}
    (hΦ : Φ =ᵐ[frameVolume e] fun x => θ x • tripleEquiv (v x))
    (hZ : Z =ᵐ[frameVolume e] fun x => tripleEquiv (v x))
    (h₁ : R₁ =ᵐ[frameVolume e] fun x => tripleCross he u x (B.1 x).1 (v x))
    (h₂ : R₂ =ᵐ[frameVolume e] fun x => tripleCross he u x (v x) (v x)) :
    ⟪Φ, boundedLinearization he u c hc q⟫ + ⟪Φ, Q B q⟫ +
        (1 / 2 : ℝ) * ⟪fieldMulL (frameVolume e) N hN
          ((tripleEquiv.symm : TripleSpace →L[ℝ] V₈).compLpL 2 (frameVolume e) Φ), Φ⟫ =
      ⟪Z, boundedLinearization he u c hc q⟫ + ⟪R₁, tripleIncl he q⟫ +
        (1 / 2 : ℝ) * ⟪R₂, tripleIncl he q⟫ := by
  have hzero : ∀ x, x ∉ tsupport W → W x = 0 ∧ ∀ i, frameDeriv e i W x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx⟩
  congr 1
  · congr 1
    · rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΦ, hZ, coeFn_boundedLinearization_eq hc q, hq] with x e1 e2 e3 e4
      rw [e1, e2]
      by_cases hx : x ∈ tsupport W
      · rw [hθ1 x hx, one_smul]
      · have h0 : boundedLinearization he u c hc q x = 0 := by
          rw [e3, e4, show ((W x, fun i => frameDeriv e i W x) : V₈ × (Fin 3 → V₈)) = 0 from
            Prod.ext (hzero x hx).1 (funext (hzero x hx).2)]
          simp
        rw [h0, inner_zero_right, inner_zero_right]
    · rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΦ, hQ B q, h₁, coeFn_tripleIncl he q, hq] with x e1 e2 e3 e4 e5
      rw [e1, e2, e3, e4, e5, hu']
      by_cases hx : x ∈ tsupport W
      · rw [hθ1 x hx, one_smul]
      · rw [(hzero x hx).1]
        simp
  · congr 1
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ, coeFn_fieldMulL hN
        ((tripleEquiv.symm : TripleSpace →L[ℝ] V₈).compLpL 2 (frameVolume e) Φ),
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).coeFn_compLpL (p := 2) (μ := frameVolume e) Φ,
      h₂, coeFn_tripleIncl he q, hq] with x e1 e2 e2' e3 e4 e5
    rw [e2, e2', e1, e3, e4, e5, ← map_smul, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hNW, hu', real_inner_comm]
    by_cases hx : x ∈ tsupport W
    · rw [hθ1 x hx, one_smul]
    · rw [(hzero x hx).1]
      simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hu in
/-- The bilinear part is continuous in the point. -/
private theorem continuous_tripleCross : Continuous (tripleCross he u) :=
  (continuous_const (y := ContinuousLinearMap.compL ℝ V₈ V₈ TripleSpace
      (tripleEquiv : V₈ →L[ℝ] TripleSpace))).clm_comp
        ((continuous_linearizationCross_direction he hu.1 hu.2).clm_comp
          (continuous_const (y := tripleToPair)))

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hu in
/-- The bilinear part against a test, as a bounded field. -/
private theorem exists_testField (hW : ContMDiff I 𝓘(ℝ, V₈) ∞ W) (hWc : HasCompactSupport W) :
    ∃ (N : M → V₈ →L[ℝ] TripleSpace) (_ : MemLp N ∞ (frameVolume e)),
      ∀ x p, N x p = tripleCross he u x p (W x) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_tripleCross_le he u
  obtain ⟨R, hR⟩ := hWc.exists_bound_of_continuous hW.continuous
  refine ⟨fun x => (tripleCross he u x).flip (W x), ?_, fun x p => rfl⟩
  refine memLp_top_of_bound (f := fun x => (tripleCross he u x).flip (W x))
    (Continuous.aestronglyMeasurable ?_) (A * max R 0)
    (ae_of_all _ fun x => ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hA0 (le_max_right _ _)) fun p => ?_)
  · refine continuous_clm_apply.2 fun p => ?_
    have h : Continuous fun x => tripleCross he u x p (W x) :=
      (((continuous_tripleCross hu (he := he)).clm_apply
        (continuous_const (y := p))).clm_apply hW.continuous)
    exact h.congr fun x => rfl
  · refine (hA x p (W x)).trans ?_
    rw [mul_assoc, mul_assoc, mul_comm ‖p‖]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((hR x).trans (le_max_left _ _)) (norm_nonneg p)) hA0

include hu hend in
/-- A jet solving the equation without the gauge condition up to `ε` satisfies the weak equation
against pairs up to `ε`. -/
private theorem abs_inner_equation_pair {q D : ↥(frameSobolevJets V₈ he)} {ε : ℝ} (hε : 0 ≤ ε)
    (hq0 : ∀ᵐ x ∂frameVolume e, (q.1 x).1.2.2 = 0)
    (hD : ∀ᵐ x ∂frameVolume e, ‖tripleToPair (tripleEquiv.symm (boundedLinearization he u c hc D x +
      Q B D x + (1 / 2 : ℝ) • Q D D x + A x))‖ =
        ‖seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)‖)
    (hres : eLpNorm (fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) 2
      (frameVolume e) ≤ ENNReal.ofReal ε) :
    |⟪tripleIncl he D, boundedLinearization he u c hc q⟫ + ⟪Q B D, tripleIncl he q⟫ +
      (1 / 2 : ℝ) * ⟪Q D D, tripleIncl he q⟫ + ⟪A, tripleIncl he q⟫| ≤
      ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε * ‖tripleIncl he q‖ := by
  rw [← inner_boundedLinearization hend hu hc, ← inner_add_left, ← real_inner_smul_left,
    ← inner_add_left, ← inner_add_left]
  refine abs_inner_le_of_pair_Lp _ _ ?_ hε hres ?_
  · filter_upwards [hq0, coeFn_tripleIncl he q] with x e1 e2
    rw [e2, ContinuousLinearEquiv.symm_apply_apply]
    exact e1
  filter_upwards [hD,
    Lp.coeFn_add (boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D) A,
    Lp.coeFn_add (boundedLinearization he u c hc D + Q B D) ((1 / 2 : ℝ) • Q D D),
    Lp.coeFn_add (boundedLinearization he u c hc D) (Q B D),
    Lp.coeFn_smul (1 / 2 : ℝ) (Q D D)] with x e1 e4 e5 e6 e7
  rw [e4, Pi.add_apply, e5, Pi.add_apply, e6, Pi.add_apply, e7, Pi.smul_apply]
  exact e1

include hu hB hD₀ hQ hY hend hA in
/-- The weak equation up to `ε` against a smooth pair with compact support. -/
private theorem abs_inner_pairTest (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hres : eLpNorm (fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) 2
      (frameVolume e) ≤ ENNReal.ofReal ε)
    {q : ↥(frameSobolevJets V₈ he)} (hW : ContMDiff I 𝓘(ℝ, V₈) ∞ W) (hWc : HasCompactSupport W)
    (hW0 : ∀ x, (W x).2.2 = 0)
    (hq : ∀ᵐ x ∂frameVolume e, q.1 x = (W x, fun i => frameDeriv e i W x))
    {R₁ R₂ : Lp TripleSpace 2 (frameVolume e)}
    (h₁ : R₁ =ᵐ[frameVolume e]
      fun x => tripleCross he u x (B.1 x).1 (phaseShift he u f b x (k.1 x)))
    (h₂ : R₂ =ᵐ[frameVolume e] fun x =>
      tripleCross he u x (phaseShift he u f b x (k.1 x)) (phaseShift he u f b x (k.1 x))) :
    |⟪Y, boundedLinearization he u c hc q⟫ + ⟪R₁, tripleIncl he q⟫ +
        (1 / 2 : ℝ) * ⟪R₂, tripleIncl he q⟫ + ⟪A, tripleIncl he q⟫| ≤
      ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε * ‖tripleIncl he q‖ := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hWL⟩ := exists_compact_superset hWc.isCompact
  obtain ⟨θ', hθ'1, hθ'0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    (n := (⊤ : ℕ∞)) (isClosed_tsupport W) hWL
  have hθ1 : ∀ x ∈ tsupport W, θ' x = 1 := fun x hx =>
    (hθ'1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hθc : HasCompactSupport (θ' : M → ℝ) := HasCompactSupport.intro hL hθ'0
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_cutShift hu hf hb θ'.contMDiff.continuous hθc (he := he)
  obtain ⟨N, hN, hNW⟩ := exists_testField hu hW hWc (he := he)
  have hu' : ∀ x p v w, ⟪tripleCross he u x p v, tripleEquiv w⟫ =
      ⟪tripleEquiv v, tripleCross he u x p w⟫ := inner_tripleCross_symm hu
  rw [← inner_cut_eq hc hQ hq hθ1 hN hNW hu' (hΦ k) hY h₁ h₂]
  refine induction_on_smooth_function hend (P := fun j =>
      |⟪Φ j, boundedLinearization he u c hc q⟫ + ⟪Φ j, Q B q⟫ +
        (1 / 2 : ℝ) * ⟪fieldMulL (frameVolume e) N hN
          ((tripleEquiv.symm : TripleSpace →L[ℝ] V₈).compLpL 2 (frameVolume e) (Φ j)),
            Φ j⟫ + ⟪A, tripleIncl he q⟫| ≤
      ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε * ‖tripleIncl he q‖)
    (isClosed_le ((((hΦc.inner continuous_const).add (hΦc.inner continuous_const)).add
      (continuous_const.mul (((fieldMulL (frameVolume e) N hN ∘L
        (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).compLpL 2 (frameVolume e)).continuous.comp
          hΦc).inner hΦc))).add continuous_const).abs
      continuous_const) (fun j φ hφ hφc hj => ?_) k
  obtain ⟨D, hD, hDeq⟩ := exists_jet_equation hu hc hQ hB hD₀ hA hb hf hφ hφc
  have hΦD : Φ j =ᵐ[frameVolume e] fun x => θ' x • tripleEquiv (D.1 x).1 := by
    filter_upwards [hΦ j, hj, hD] with x e1 e2 e3
    rw [e1, e2, e3]
  rw [inner_cut_eq hc hQ hq hθ1 hN hNW hu' hΦD (coeFn_tripleIncl he D) (hQ B D) (hQ D D)]
  exact abs_inner_equation_pair hend hu hc hε (hq.mono fun x hx => by rw [hx]; exact hW0 x) hDeq
    hres

omit [T2Space M] [SigmaCompactSpace M] in
include hu hQ hY horth hA in
/-- The weak equation against functions is the orthogonality. -/
private theorem inner_functionTest {R₁ R₂ : Lp TripleSpace 2 (frameVolume e)}
    (h₁ : R₁ =ᵐ[frameVolume e]
      fun x => tripleCross he u x (B.1 x).1 (phaseShift he u f b x (k.1 x)))
    (h₂ : R₂ =ᵐ[frameVolume e] fun x =>
      tripleCross he u x (phaseShift he u f b x (k.1 x)) (phaseShift he u f b x (k.1 x)))
    (h : ↥(frameSobolevJets ℝ he)) :
    ⟪Y, boundedLinearization he u c hc (jetCompL he functionTriple h)⟫ +
        ⟪R₁, tripleIncl he (jetCompL he functionTriple h)⟫ +
        (1 / 2 : ℝ) * ⟪R₂, tripleIncl he (jetCompL he functionTriple h)⟫ +
        ⟪A, tripleIncl he (jetCompL he functionTriple h)⟫ = 0 := by
  have h0 : ⟪R₂, tripleIncl he (jetCompL he functionTriple h)⟫ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h₂, coeFn_tripleIncl he (jetCompL he functionTriple h),
      coeFn_jetCompL he functionTriple h] with x e1 e2 e3
    rw [e1, e2, e3, functionTriple_apply, inner_tripleCross_self_function]
    rfl
  have h1 : ⟪R₁, tripleIncl he (jetCompL he functionTriple h)⟫ =
      ⟪Y, Q B (jetCompL he functionTriple h)⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁, hY, hQ B (jetCompL he functionTriple h),
      coeFn_tripleIncl he (jetCompL he functionTriple h)] with x e1 e2 e3 e4
    rw [e1, e2, e3, e4, inner_tripleCross_symm hu]
  have h2 := horth h
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, inner_add_right] at h2
  have hA0 : ⟪A, tripleIncl he (jetCompL he functionTriple h)⟫ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hA, coeFn_tripleIncl he (jetCompL he functionTriple h),
      coeFn_jetCompL he functionTriple h] with x e1 e2 e3
    rw [e1, e2, e3]
    simp [inner_tripleEquiv 0, spinorInner]
  rw [h0, mul_zero, add_zero, hA0, add_zero, h1]
  exact h2

omit [T2Space M] [SigmaCompactSpace M] in
/-- The pair part of a jet is shorter in square mean. -/
private theorem norm_incl_pairPart_le (q : ↥(frameSobolevJets V₈ he)) :
    ‖tripleIncl he (jetCompL he (pairToTriple ∘L tripleToPair) q)‖ ≤ ‖tripleIncl he q‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_tripleIncl he (jetCompL he (pairToTriple ∘L tripleToPair) q),
    coeFn_tripleIncl he q, coeFn_jetCompL he (pairToTriple ∘L tripleToPair) q] with x e1 e2 e3
  exact norm_le_of_pairPart e1 e2 e3

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A linear expression which vanishes on one part is bounded by the other part. -/
private theorem abs_le_of_split {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T ι : X →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {Y R₁ R₂ A : Lp TripleSpace 2 (frameVolume e)} {q q₁ q₂ : X} {κ : ℝ} (hq : q = q₁ + q₂)
    (h₁ : |⟪Y, T q₁⟫ + ⟪R₁, ι q₁⟫ + (1 / 2 : ℝ) * ⟪R₂, ι q₁⟫ + ⟪A, ι q₁⟫| ≤ κ * ‖ι q₁‖)
    (h₂ : ⟪Y, T q₂⟫ + ⟪R₁, ι q₂⟫ + (1 / 2 : ℝ) * ⟪R₂, ι q₂⟫ + ⟪A, ι q₂⟫ = 0) (hκ : 0 ≤ κ)
    (hn : ‖ι q₁‖ ≤ ‖ι q‖) :
    |⟪Y, T q⟫ + ⟪R₁, ι q⟫ + (1 / 2 : ℝ) * ⟪R₂, ι q⟫ + ⟪A, ι q⟫| ≤ κ * ‖ι q‖ := by
  refine le_trans (le_of_eq ?_) (h₁.trans (mul_le_mul_of_nonneg_left hn hκ))
  rw [hq, map_add, map_add, inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  congr 1
  linarith

include hu hB hD₀ hQ hY horth hend hA in
/-- **The difference is a weak solution up to the residual.** -/
private theorem abs_inner_weakEquation (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hres : eLpNorm (fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) 2
      (frameVolume e) ≤ ENNReal.ofReal ε)
    {R₁ R₂ : Lp TripleSpace 2 (frameVolume e)}
    (h₁ : R₁ =ᵐ[frameVolume e]
      fun x => tripleCross he u x (B.1 x).1 (phaseShift he u f b x (k.1 x)))
    (h₂ : R₂ =ᵐ[frameVolume e] fun x =>
      tripleCross he u x (phaseShift he u f b x (k.1 x)) (phaseShift he u f b x (k.1 x)))
    (q : ↥(frameSobolevJets V₈ he)) :
    |⟪Y, boundedLinearization he u c hc q⟫ + ⟪R₁, tripleIncl he q⟫ +
        (1 / 2 : ℝ) * ⟪R₂, tripleIncl he q⟫ + ⟪A, tripleIncl he q⟫| ≤
      ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε * ‖tripleIncl he q‖ := by
  refine induction_on_smooth hend (P := fun q => |⟪Y, boundedLinearization he u c hc q⟫ +
      ⟪R₁, tripleIncl he q⟫ + (1 / 2 : ℝ) * ⟪R₂, tripleIncl he q⟫ + ⟪A, tripleIncl he q⟫| ≤
        ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε * ‖tripleIncl he q‖)
    (isClosed_le ((((continuous_const.inner (boundedLinearization he u c hc).continuous).add
      (continuous_const.inner (tripleIncl he).continuous)).add
        (continuous_const.mul (continuous_const.inner (tripleIncl he).continuous))).add
        (continuous_const.inner (tripleIncl he).continuous)).abs
      (continuous_const.mul (tripleIncl he).continuous.norm)) (fun q W hW hWc hq => ?_) q
  have hsplit : q = jetCompL he (pairToTriple ∘L tripleToPair) q +
      jetCompL he functionTriple (jetCompL he functionPart q) := by
    refine Subtype.ext (Lp.ext ?_)
    rw [Submodule.coe_add]
    filter_upwards [Lp.coeFn_add (jetCompL he (pairToTriple ∘L tripleToPair) q).1
        (jetCompL he functionTriple (jetCompL he functionPart q)).1,
      coeFn_jetCompL he (pairToTriple ∘L tripleToPair) q,
      coeFn_jetCompL he functionTriple (jetCompL he functionPart q),
      coeFn_jetCompL he functionPart q] with x e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, e3, e4]
    refine Prod.ext ?_ (funext fun i => ?_) <;> simp
  have hq' : ∀ᵐ x ∂frameVolume e, (jetCompL he (pairToTriple ∘L tripleToPair) q).1 x =
      ((pairToTriple ∘L tripleToPair) (W x),
        fun i => frameDeriv e i (fun y => (pairToTriple ∘L tripleToPair) (W y)) x) := by
    filter_upwards [coeFn_jetCompL he (pairToTriple ∘L tripleToPair) q, hq] with x e1 e2
    rw [e1, e2]
    exact Prod.ext rfl (funext fun i => (frameDeriv_clm_apply e i (pairToTriple ∘L tripleToPair)
      (hW.mdifferentiableAt (by simp))).symm)
  have k1 := abs_inner_pairTest hend hu hc hQ hB hD₀ hY hA hb hf hε hres
    ((pairToTriple ∘L tripleToPair).contMDiff.comp hW) (hWc.comp_left (map_zero _))
    (fun x => rfl) hq' h₁ h₂
  exact abs_le_of_split hsplit k1
    (inner_functionTest hu hc hQ hY horth hA h₁ h₂ (jetCompL he functionPart q))
    (mul_nonneg pairingConst_nonneg hε) (norm_incl_pairPart_le q)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A functional bounded on an image by the norm of the image is represented by an element within
that bound. -/
private theorem exists_inner_eq_of_weak {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : X →L[ℝ] Lp TripleSpace 2 (frameVolume e)) (φ : X →L[ℝ] ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hφ : ∀ q, |φ q| ≤ K * ‖ι q‖) :
    ∃ R : Lp TripleSpace 2 (frameVolume e), ‖R‖ ≤ K ∧ ∀ q, ⟪R, ι q⟫ = φ q := by
  have hle : ∃ C, ∀ q, ‖φ.toLinearMap q‖ ≤ C * ‖ι.toLinearMap q‖ :=
    ⟨K, fun q => (Real.norm_eq_abs _).trans_le (hφ q)⟩
  set g₀ := φ.toLinearMap.compLeftInverse ι.toLinearMap
  have hg₀ : ‖g₀‖ ≤ K := g₀.opNorm_le_bound hK fun y => by
    obtain ⟨y, q, rfl⟩ := y
    rw [show g₀ ⟨ι.toLinearMap q, q, rfl⟩ = φ q from
      LinearMap.compLeftInverse_apply_of_bdd _ _ hle q _ rfl]
    exact (Real.norm_eq_abs _).trans_le (hφ q)
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range ι.toLinearMap) g₀
  refine ⟨(InnerProductSpace.toDual ℝ (Lp TripleSpace 2 (frameVolume e))).symm g, ?_, fun q => ?_⟩
  · exact ((InnerProductSpace.toDual ℝ _).symm.norm_map g).trans_le (hgn.trans_le hg₀)
  · rw [InnerProductSpace.toDual_symm_apply]
    exact (hg ⟨_, q, rfl⟩).trans (LinearMap.compLeftInverse_apply_of_bdd _ _ hle q _ rfl)

-- the statement quantifies over jets of two bundles: elaborating it is expensive
set_option maxHeartbeats 600000 in
include hend hs hu hlim hT₄ hqm hQ hB hD₀ hY horth hA in
/-- A difference of class `L⁴` is of class `L²_1` and a solution up to the residual. -/
private theorem exists_solution_of_four {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA₀b : ∀ x v w, ‖tripleCross he u x v w‖ ≤ A₀ * ‖v‖ * ‖w‖)
    (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hres : eLpNorm (fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) 2
      (frameVolume e) ≤ ENNReal.ofReal ε)
    {w : Lp V₈ 4 (frameVolume e)}
    (hw : w =ᵐ[frameVolume e] fun x => phaseShift he u f b x (k.1 x)) :
    ∃ (D : ↥(frameSobolevJets V₈ he)) (R : Lp TripleSpace 2 (frameVolume e)),
      tripleIncl he D = Y ∧
        boundedLinearization he u c hc D = -(Q B D + (1 / 2 : ℝ) • Q D D + A) + R ∧
        ‖R‖ ≤ ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε ∧
        ‖Q D D‖ ≤ A₀ * ‖w‖ * ‖w‖ := by
  obtain ⟨R₁, hR₁, -⟩ := exists_crossLp hqm hA₀ hA₀b (T₄ B) w
  obtain ⟨R₂, hR₂, hR₂n⟩ := exists_crossLp hqm hA₀ hA₀b w w
  have h₁ : R₁ =ᵐ[frameVolume e]
      fun x => tripleCross he u x (B.1 x).1 (phaseShift he u f b x (k.1 x)) := by
    filter_upwards [hR₁, hT₄ B, hw] with x a1 a2 a3
    rw [a1, a2, a3]
  have h₂ : R₂ =ᵐ[frameVolume e] fun x =>
      tripleCross he u x (phaseShift he u f b x (k.1 x)) (phaseShift he u f b x (k.1 x)) := by
    filter_upwards [hR₂, hw] with x a1 a2
    rw [a1, a2]
  obtain ⟨R, hR, hRe⟩ := exists_inner_eq_of_weak
    (K := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖ * ε) (tripleIncl he)
    (((innerSL ℝ Y) ∘L boundedLinearization he u c hc) +
      ((innerSL ℝ (R₁ + (1 / 2 : ℝ) • R₂ + A)) ∘L tripleIncl he))
    (mul_nonneg pairingConst_nonneg hε) fun q => by
      refine le_of_eq_of_le (congrArg abs ?_)
        (abs_inner_weakEquation hend hu hc hQ hB hD₀ hY horth hA hb hf hε hres h₁ h₂ q)
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        inner_add_left, real_inner_smul_left]
      ring
  obtain ⟨D, hD, hT⟩ := exists_jet_of_weakSolution hend hs hu hc hlim Y
    (-(R₁ + (1 / 2 : ℝ) • R₂ + A) + R) fun q => by
      have h := hRe q
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        inner_add_left, real_inner_smul_left] at h
      rw [inner_add_left, inner_neg_left, inner_add_left, inner_add_left, real_inner_smul_left]
      linarith
  have hv : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = phaseShift he u f b x (k.1 x) := by
    filter_upwards [coeFn_tripleIncl he D, hY] with x e1 e2
    rw [hD] at e1
    exact tripleEquiv.injective (e1.symm.trans e2)
  have e1 : Q B D = R₁ := Lp.ext (by
    filter_upwards [hQ B D, h₁, hv] with x a1 a2 a3
    rw [a1, a2, a3])
  have e2 : Q D D = R₂ := Lp.ext (by
    filter_upwards [hQ D D, h₂, hv] with x a1 a2 a3
    rw [a1, a2, a3])
  exact ⟨D, R, hD, by rw [hT, e1, e2], hR, by rw [e2]; exact hR₂n⟩

-- the statement quantifies over jets of two bundles: elaborating it is expensive
set_option maxHeartbeats 600000 in
include hend hs hu hlim hcs hZd hqm hQ in
/-- **Slices up to the residual**: at a base with bounded defect the orthogonal difference of a
configuration from `b` is of class `L²_1`, solves the equation expanded there up to the residual of
the configuration, and is bounded on bounded data. -/
theorem exists_approxSlice {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ h, ‖h‖ ≤ C * ‖gaugeImage he u c hc h‖) (m : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (f b : M → C₇),
      ContMDiff I 𝓘(ℝ, C₇) ∞ f → ContMDiff I 𝓘(ℝ, C₇) ∞ b →
      ∀ (ε : ℝ), 0 ≤ ε →
      eLpNorm (fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) 2
        (frameVolume e) ≤ ENNReal.ofReal ε →
      ∀ (B D₀ : ↥(frameSobolevJets V₈ he)) (k : ↥(frameSobolevJets ℝ he))
        (Y A : Lp TripleSpace 2 (frameVolume e)),
      (∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x)) →
      (∀ᵐ x ∂frameVolume e, D₀.1 x = (pairToTriple (f x - b x),
        fun i => frameDeriv e i (fun y => pairToTriple (f y - b y)) x)) →
      (Y =ᵐ[frameVolume e] fun x => tripleEquiv (phaseShift he u f b x (k.1 x))) →
      (∀ h, ⟪Y, (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) h⟫ = 0) →
      (A =ᵐ[frameVolume e] fun x => tripleEquiv
        (pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x)))) →
      ‖B‖ ≤ m → ‖D₀‖ ≤ m → ‖k‖ ≤ m → ‖Y‖ ≤ m →
      ∃ (D : ↥(frameSobolevJets V₈ he)) (R : Lp TripleSpace 2 (frameVolume e)),
        tripleIncl he D = Y ∧
        boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D + A = R ∧
        ‖R‖ ≤ L * ε ∧ ‖D‖ ≤ L * (1 + ‖A‖ + ε) := by
  obtain ⟨T₄, hT₄, hε⟩ := exists_valueFour hsob
  obtain ⟨A₀, hA₀, hA₀b⟩ := exists_norm_tripleCross_le he u
  obtain ⟨w₀, hw₀, hfour⟩ := exists_four_phaseShift hend hs hu hc hlim hcs hT₄ hqm hQ hZd hC hCb
    hε (le_max_right m 0)
  obtain ⟨C₂, hC₂, hest⟩ := exists_norm_le_perturbed hc hend hs hlim hε hA₀
    (norm_product_le hT₄ hQ hA₀ hA₀b)
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg T₄) (le_max_right m 0))
  set κ := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖pairToTriple‖
  have hκ : 0 ≤ κ := pairingConst_nonneg
  have hm0 : 0 ≤ max m 0 := le_max_right _ _
  have ha0 : 0 ≤ A₀ * w₀ ^ 2 := mul_nonneg hA₀ (sq_nonneg _)
  refine ⟨max (C₂ * (A₀ * w₀ ^ 2 + max m 0 + 1 + κ)) κ, le_max_of_le_right hκ,
    fun η f b hf hb ε hε0 hres B D₀ k Y A hB hD₀ hY horth hA hBm hDm hkm hYm => ?_⟩
  have le_m : ∀ {r : ℝ}, r ≤ m → r ≤ max m 0 := fun h => h.trans (le_max_left _ _)
  obtain ⟨w, hw, hwn⟩ := hfour f b B D₀ k Y hB hD₀ hY horth (le_m hBm) (le_m hDm) (le_m hkm)
    (le_m hYm)
  obtain ⟨D, R, hD, hT, hRn, hR₂n⟩ := exists_solution_of_four hend hs hu hc hlim hT₄ hqm hQ hB
    hD₀ hY horth hA hA₀ hA₀b hb hf hε0 hres hw
  refine ⟨D, R, hD, by rw [hT]; abel,
    hRn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε0), ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg (add_nonneg zero_le_one (norm_nonneg A)) hε0))
  have h3 : boundedLinearization he u c hc D + Q B D = -((1 / 2 : ℝ) • Q D D + A) + R := by
    rw [hT]
    abel
  have h := hest B (T₄.le_opNorm_of_le (le_m hBm)) D
  rw [h3, hD] at h
  refine h.trans ?_
  rw [mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  have hR : ‖(1 / 2 : ℝ) • Q D D + A‖ ≤ A₀ * w₀ ^ 2 + ‖A‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc 1 / 2 * ‖Q D D‖ ≤ 1 * ‖Q D D‖ := by gcongr; norm_num
      _ ≤ A₀ * w₀ ^ 2 := by
        rw [one_mul, sq, ← mul_assoc]
        exact hR₂n.trans (by gcongr)
  exact slice_bound_le ha0 hm0 hκ (norm_nonneg A) hε0 (le_m hYm)
    ((norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le hR) hRn))

include hend hs hu hlim hcs hqm hQ in
/-- **Exact slices**: the orthogonal difference of a monopole from a configuration is of class
`L²_1`, solves the equation expanded there, and is bounded on bounded data. -/
theorem exists_exactSlice {ηc : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (heqc : ∀ x, seibergWittenAt he u ηc x (c x, fun i => frameDeriv e i c x) = 0) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ h, ‖h‖ ≤ C * ‖gaugeImage he u c hc h‖) (m : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (f b : M → C₇),
      ContMDiff I 𝓘(ℝ, C₇) ∞ f → ContMDiff I 𝓘(ℝ, C₇) ∞ b →
      (∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0) →
      ∀ (B D₀ : ↥(frameSobolevJets V₈ he)) (k : ↥(frameSobolevJets ℝ he))
        (Y A : Lp TripleSpace 2 (frameVolume e)),
      (∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x)) →
      (∀ᵐ x ∂frameVolume e, D₀.1 x = (pairToTriple (f x - b x),
        fun i => frameDeriv e i (fun y => pairToTriple (f y - b y)) x)) →
      (Y =ᵐ[frameVolume e] fun x => tripleEquiv (phaseShift he u f b x (k.1 x))) →
      (∀ h, ⟪Y, (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) h⟫ = 0) →
      (A =ᵐ[frameVolume e] fun x => tripleEquiv
        (pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x)))) →
      ‖B‖ ≤ m → ‖D₀‖ ≤ m → ‖k‖ ≤ m → ‖Y‖ ≤ m →
      ∃ D : ↥(frameSobolevJets V₈ he), tripleIncl he D = Y ∧
        boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D + A = 0 ∧
        ‖D‖ ≤ L * (1 + ‖A‖) := by
  obtain ⟨L, hL, h⟩ := exists_approxSlice hend hs hu hc hlim hcs hqm hQ
    (memLp_gaugeDefect_of_monopole heqc) hsob hC hCb m
  refine ⟨L, hL, fun η f b hf hb heqf B D₀ k Y A hB hD₀ hY horth hA hBm hDm hkm hYm => ?_⟩
  obtain ⟨D, R, hD, hT, hR, hDn⟩ := h η f b hf hb 0 le_rfl (by simp [heqf]) B D₀ k Y A hB hD₀ hY
    horth hA hBm hDm hkm hYm
  rw [mul_zero, norm_le_zero_iff] at hR
  exact ⟨D, hD, hT.trans hR, hDn.trans_eq (by rw [add_zero])⟩

end SeibergWitten.Cylinder
