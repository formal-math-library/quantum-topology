/-
Two gradient-like fields with heights that agree near the bottom.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.BottomHeight
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.Spinc.BallForm

/-!
# A common bottom

Two gradient-like fields of one sutured manifold have a common height near `R₋`.  Grafted below
their own heights, scaled down, it gives heights of the two fields that agree below some level
under all zeros and are the old ones above the middle.

## Main results

* `Sutured.IsGradientLike.exists_common_bottom`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {d d' : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f f' : M → ℝ}
  {a b : Fin d → M} {a' b' : Fin d' → M}

/-- The height is the bottom value exactly on `R₋`. -/
theorem IsGradientLike.neg_one_lt_of_notMem_rMinus (hgl : IsGradientLike γ w f a b)
    (hT : γ.tori = ∅) {q : M} (hq : q ∉ γ.rMinus) : -1 < f q := by
  obtain ⟨hb, -, hp, -⟩ := hgl.2.2.2.2.2.2.1
  refine lt_of_le_of_ne (hb q).1 fun he => ?_
  by_cases hqb : q ∈ (𝓡∂ 3).boundary M
  swap
  · have h1 := hgl.abs_lt_one_of_interior (fun _ => hgl.abs_lt_one_of_zero)
      (by rw [← ModelWithCorners.compl_boundary]; exact hqb)
    rw [← he] at h1
    norm_num at h1
  have hbd := γ.boundary_eq.subset hqb
  rw [hT, union_empty] at hbd
  rcases hbd with (h | h) | h
  · linarith [hp q h]
  · exact hq h
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hw0 : w (γ.collar i (z, t)) ≠ 0 := fun h0 =>
    SuturedManifold.IsBoundaryVector.ne_zero hqb (by simp [hT])
      (hgl.2.2.2.2.2.2.2.2 _) h0
  have hedge : γ.collar i (z, t) ∉
      {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} := by
    rintro ⟨j, z', h' | h'⟩
    · exact hq (by rw [h']; exact (γ.mem_rMinus_iff j (z', -1)).2 le_rfl)
    · linarith [hp _ (show γ.collar i (z, t) ∈ γ.rPlus by
        rw [h']; exact (γ.mem_rPlus_iff j (z', 1)).2 le_rfl)]
  obtain ⟨r, hr, hv⟩ := (hgl.2.2.2.2.2.2.2.2 _).2.2 i z t ht' rfl
  have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (z, s) :=
    (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : HasDerivAt (fun s => f (γ.collar i (z, s)))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ))) t :=
    Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hgl.2.1 _).mdifferentiableAt (by simp))
      (((hline t).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm))
  have h0 := (show IsLocalMin (fun s => f (γ.collar i (z, s))) t from
    Eventually.of_forall fun s => by
      show f _ ≤ f _; rw [← he]; exact (hb _).1).hasDerivAt_eq_zero hd
  refine (hgl.2.2.2.2.2.2.2.1 _ hedge hw0).ne' ?_
  have h2 := congrArg (fun v => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, t)) v)) hv
  refine Eq.trans h2 ?_
  show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, t))
    (r • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ))) = 0
  rw [map_smul]
  exact (congrArg (r * ·) h0).trans (mul_zero r)

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The derivative of a height grafted on a function along a vector. -/
theorem mfderiv_graft {G f : M → ℝ} (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {δ : ℝ} {q : M}
    {u : TangentSpace (𝓡∂ 3) q} :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun p => χ (G p) * (-1 + δ * G p) + (1 - χ (G p)) * f p) q u) =
      (deriv χ (G q) * (-1 + δ * G q - f q) + χ (G q) * δ) *
          (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q u) +
        (1 - χ (G q)) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q u) := by
  let F : ℝ × ℝ → ℝ := fun x => χ x.1 * (-1 + δ * x.1) + (1 - χ x.1) * x.2
  have hc : HasFDerivAt (fun x : ℝ × ℝ => χ x.1) _ (G q, f q) :=
    ((hχ.differentiable (by simp) _).hasDerivAt).hasFDerivAt.comp (G q, f q)
      (hasFDerivAt_fst (p := (G q, f q)))
  have hF : HasFDerivAt F _ (G q, f q) :=
    (hc.mul (((hasFDerivAt_fst (p := (G q, f q))).const_mul δ).const_add (-1))).add
      ((hc.const_sub 1).mul (hasFDerivAt_snd (p := (G q, f q))))
  have hGd := ((hG q).mdifferentiableAt (by simp)).hasMFDerivAt
  have hfd := ((hf q).mdifferentiableAt (by simp)).hasMFDerivAt
  have hGf : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (G p, f p)) q _ :=
    ⟨hGd.1.prodMk hfd.1, hGd.2.prodMk hfd.2⟩
  have h := hF.hasMFDerivAt.comp q hGf
  rw [show (fun p => χ (G p) * (-1 + δ * G p) + (1 - χ (G p)) * f p) =
    F ∘ fun p => (G p, f p) from rfl, h.mfderiv]
  set gu := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q u)
  set fu := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q u)
  show χ (G q) * (δ * gu) + (-1 + δ * G q) * (gu * deriv χ (G q)) +
    ((1 - χ (G q)) * fu + f q * -(gu * deriv χ (G q))) = _
  ring

/-- The height grafted on a given function: below, the scaled down function; above, the height. -/
theorem IsGradientLike.exists_graft (hgl : IsGradientLike γ w f a b) {G : M → ℝ}
    (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G) (hG0 : ∀ q, 0 ≤ G q)
    (hGR : ∀ q, G q = 0 ↔ q ∈ γ.rMinus) {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : η < 1)
    (hδη : δ * ε ≤ η)
    (hlow : ∀ q, G q < ε → f q < 0 ∧
      (q ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q (w q))))
    (hfar : ∀ q, ε / 2 ≤ G q → -1 + η ≤ f q) :
    ∃ g : M → ℝ, IsGradientLike γ w g a b ∧ (∀ q, G q ≤ ε / 2 → g q = -1 + δ * G q) ∧
      (∀ q, ε / 2 ≤ G q → -1 + δ * (ε / 2) ≤ g q) ∧ (∀ q, 0 ≤ f q → g q = f q) ∧
      (∀ q, g q < 0 ↔ f q < 0) ∧ ∀ i, -1 + δ * (ε / 2) ≤ g (a i) := by
  obtain ⟨hw, hf, hinj, hzero, hlz, huz, ⟨hb, hm, hp, hsut⟩, hinc, hbd⟩ := id hgl
  let χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (2 * s / ε - 1)
  have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const))
  have hχ1 : ∀ s, s ≤ ε / 2 → χ s = 1 := fun s hs => by
    have : 2 * s / ε ≤ 1 := (div_le_one hε).2 (by linarith)
    simp only [χ, Real.smoothTransition.zero_of_nonpos
      (show 2 * s / ε - 1 ≤ 0 by linarith), sub_zero]
  have hχ0 : ∀ s, ε ≤ s → χ s = 0 := fun s hs => by
    have : 2 ≤ 2 * s / ε := (le_div_iff₀ hε).2 (by linarith)
    simp only [χ, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2 * s / ε - 1 by linarith), sub_self]
  have hχI : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hχd : ∀ s, deriv χ s ≤ 0 := fun s => Antitone.deriv_nonpos fun x y hxy =>
    sub_le_sub_left (Real.smoothTransition.monotone (by
      linarith [div_le_div_of_nonneg_right (show 2 * x ≤ 2 * y by linarith) hε.le])) _
  let g : M → ℝ := fun q => χ (G q) * (-1 + δ * G q) + (1 - χ (G q)) * f q
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g :=
    ((hχs.contMDiff.comp hG).mul (contMDiff_const.add (contMDiff_const.mul hG))).add
      ((contMDiff_const.sub (hχs.contMDiff.comp hG)).mul hf)
  have hg1 : ∀ q, G q ≤ ε / 2 → g q = -1 + δ * G q := fun q hq => by simp [g, hχ1 _ hq]
  have hg0 : ∀ q, ε ≤ G q → g q = f q := fun q hq => by simp [g, hχ0 _ hq]
  have hlowG : ∀ q, G q < ε → -1 ≤ -1 + δ * G q ∧ -1 + δ * G q < 0 := fun q hq =>
    ⟨by linarith [mul_nonneg hδ.le (hG0 q)],
      by linarith [mul_le_mul_of_nonneg_left hq.le hδ.le]⟩
  have hneg : ∀ q, G q < ε → g q < 0 := fun q hq => by
    rcases (hχI (G q)).1.lt_or_eq with h | h
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (hlowG q hq).2)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hχI _).2) (hlow q hq).1.le)
    · show χ (G q) * _ + _ < 0
      rw [← h, zero_mul, zero_add, sub_zero, one_mul]
      exact (hlow q hq).1
  have hnonneg : ∀ q, 0 ≤ f q → g q = f q := fun q hq =>
    hg0 q (not_lt.1 fun h => hq.not_gt (hlow q h).1)
  have hiff : ∀ q, g q < 0 ↔ f q < 0 := fun q => by
    rcases lt_or_ge (G q) ε with h | h
    · exact iff_of_true (hneg q h) (hlow q h).1
    · rw [hg0 q h]
  have hbound : ∀ q, ε / 2 ≤ G q → -1 + δ * (ε / 2) ≤ g q := fun q hq => by
    have h1 : -1 + δ * (ε / 2) ≤ -1 + δ * G q := by
      linarith [mul_le_mul_of_nonneg_left hq hδ.le]
    have h2 : -1 + δ * (ε / 2) ≤ f q := le_trans (by nlinarith) (hfar q hq)
    have h3 := mul_le_mul_of_nonneg_left h1 (hχI (G q)).1
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (hχI (G q)).2)
    show _ ≤ χ (G q) * (-1 + δ * G q) + (1 - χ (G q)) * f q
    linarith
  refine ⟨g, ⟨hw, hg, hinj, hzero, fun i => ⟨(hlz i).1, (hiff _).2 (hlz i).2⟩,
    fun j => ⟨(huz j).1, by rw [hnonneg _ (huz j).2.le]; exact (huz j).2⟩,
    ⟨fun q => ⟨?_, ?_⟩, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩, fun q hq hq0 => ?_, hbd⟩,
    hg1, hbound, hnonneg, hiff, fun i => hbound _ (not_lt.1 fun h => ?_)⟩
  · rcases lt_or_ge (G q) ε with h | h
    · have h1 := mul_le_mul_of_nonneg_left (hlowG q h).1 (hχI (G q)).1
      have h2 := mul_le_mul_of_nonneg_left (hb q).1 (sub_nonneg.2 (hχI (G q)).2)
      show _ ≤ χ (G q) * (-1 + δ * G q) + (1 - χ (G q)) * f q
      linarith
    · rw [hg0 q h]; exact (hb q).1
  · rcases lt_or_ge (G q) ε with h | h
    · exact (hneg q h).le.trans zero_le_one
    · rw [hg0 q h]; exact (hb q).2
  · rw [hg1 q (by rw [(hGR q).2 hq]; linarith), (hGR q).2 hq]; ring
  · rw [hnonneg q (by rw [hp q hq]; norm_num)]; exact hp q hq
  · rw [hnonneg _ (hsut i z).ge]; exact hsut i z
  · by_cases hG' : ε ≤ G q
    · -- away from the bottom both terms have vanishing weight derivative or are the height
      have hd0 : deriv χ (G q) = 0 := (show IsLocalMin χ (G q) from Eventually.of_forall fun s => by
        rw [hχ0 _ hG']; exact (hχI s).1).deriv_eq_zero
      rw [mfderiv_graft hG hf hχs, hd0, hχ0 _ hG', zero_mul, zero_mul, add_zero, zero_mul,
        zero_add, sub_zero, one_mul]
      exact hinc q hq hq0
    · obtain ⟨hf0, hGp⟩ := hlow q (not_le.1 hG')
      have hdf := hinc q hq hq0
      rw [mfderiv_graft hG hf hχs]
      have h1 : 0 ≤ deriv χ (G q) * (-1 + δ * G q - f q) := by
        rcases le_or_gt (G q) (ε / 2) with h | h
        · rw [show deriv χ (G q) = 0 from (show IsLocalMax χ (G q) from
            Eventually.of_forall fun s => by rw [hχ1 _ h]; exact (hχI s).2).deriv_eq_zero,
            zero_mul]
        · exact mul_nonneg_of_nonpos_of_nonpos (hχd _)
            (by linarith [hfar q h.le, mul_le_mul_of_nonneg_left (not_le.1 hG').le hδ.le])
      rcases (hχI (G q)).1.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos
          (add_pos_of_nonneg_of_pos h1 (mul_pos h hδ)) (hGp hq))
          (mul_nonneg (sub_nonneg.2 (hχI _).2) hdf.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg
          (add_nonneg h1 (mul_nonneg (hχI _).1 hδ.le)) (hGp hq).le)
          (mul_pos (by rw [← h]; norm_num) hdf)
  · obtain ⟨-, hGp⟩ := hlow (a i) (h.trans (half_lt_self hε))
    have hai : a i ∈ (𝓡∂ 3).interior M := (hlz i).1.1
    refine (hGp ?_).ne' ?_
    · rintro ⟨j, z, he | he⟩ <;> rw [← ModelWithCorners.compl_boundary] at hai <;>
        exact hai (he ▸ γ.collar_subset j ⟨_, rfl⟩)
    · rw [(hzero (a i)).2 (Or.inl ⟨i, rfl⟩)]
      exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (a i)).map_zero

/-- **A common bottom.** -/
theorem IsGradientLike.exists_common_bottom (hgl : IsGradientLike γ w f a b)
    (hgl' : IsGradientLike γ w' f' a' b') (hT : γ.tori = ∅) :
    ∃ (g g' : M → ℝ) (c : ℝ), IsGradientLike γ w g a b ∧ IsGradientLike γ w' g' a' b' ∧
      -1 < c ∧ c < 0 ∧ (∀ i, c < g (a i)) ∧ (∀ i, c < g' (a' i)) ∧
      (∀ q, g q ≤ c ∨ g' q ≤ c → g' q = g q) ∧
      (∀ q, g q < 0 ↔ f q < 0) ∧ (∀ q, 0 ≤ f q → g q = f q) ∧
      (∀ q, g' q < 0 ↔ f' q < 0) ∧ ∀ q, 0 ≤ f' q → g' q = f' q := by
  obtain ⟨G, U, hG, hG0, hGR, hU, hRU, hpos⟩ := γ.exists_bottomHeight hT hgl.1 hgl'.1
    hgl.2.2.2.2.2.2.2.2 hgl'.2.2.2.2.2.2.2.2
  obtain ⟨-, hfm, -, -⟩ := hgl.2.2.2.2.2.2.1
  obtain ⟨-, hfm', -, -⟩ := hgl'.2.2.2.2.2.2.1
  set V := U ∩ {q | f q < 0} ∩ {q | f' q < 0}
  have hV : IsOpen V := (hU.inter (isOpen_lt hgl.2.1.continuous continuous_const)).inter
    (isOpen_lt hgl'.2.1.continuous continuous_const)
  obtain ⟨ε, hε, hεV⟩ := hV.isClosed_compl.isCompact.exists_forall_le' hG.continuous.continuousOn
    (a := 0) fun q hq => (hG0 q).lt_of_ne fun h => hq ⟨⟨hRU ((hGR q).1 h.symm),
      show f q < 0 by rw [hfm q ((hGR q).1 h.symm)]; norm_num⟩,
      show f' q < 0 by rw [hfm' q ((hGR q).1 h.symm)]; norm_num⟩
  have hin : ∀ q, G q < ε → q ∈ V := fun q hq => by_contra fun h => (hεV q h).not_gt hq
  have hout : ∀ q ∈ {q | ε / 2 ≤ G q}, q ∉ γ.rMinus := fun q hq h => by
    rw [mem_ofPred_eq, (hGR q).2 h] at hq; linarith
  obtain ⟨η₀, hη₀, hη₀f⟩ := (isClosed_le continuous_const hG.continuous).isCompact.exists_forall_le'
    (f := fun q => min (f q + 1) (f' q + 1)) (hgl.2.1.continuous.add continuous_const |>.min
      (hgl'.2.1.continuous.add continuous_const)).continuousOn (a := 0) fun q hq =>
      lt_min (by linarith [hgl.neg_one_lt_of_notMem_rMinus hT (hout q hq)])
        (by linarith [hgl'.neg_one_lt_of_notMem_rMinus hT (hout q hq)])
  obtain ⟨η, hη, hη1, hηη⟩ : ∃ η, 0 < η ∧ η < 1 ∧ η ≤ η₀ :=
    ⟨min η₀ (1 / 2), lt_min hη₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      min_le_left _ _⟩
  have hδ : 0 < η / ε := div_pos hη hε
  have hδη : η / ε * ε ≤ η := le_of_eq (div_mul_cancel₀ η hε.ne')
  obtain ⟨g, hg, hg1, hg2, hg3, hg4, hg5⟩ := hgl.exists_graft hG hG0 hGR hε hδ hη1 hδη
    (fun q hq => ⟨(hin q hq).1.2, fun he => (hpos q (hin q hq).1.1 he).1⟩)
    fun q hq => by linarith [(le_min_iff.1 (hη₀f q hq)).1]
  obtain ⟨g', hg', hg1', hg2', hg3', hg4', hg5'⟩ := hgl'.exists_graft hG hG0 hGR hε hδ hη1 hδη
    (fun q hq => ⟨(hin q hq).2, fun he => (hpos q (hin q hq).1.1 he).2⟩)
    fun q hq => by linarith [(le_min_iff.1 (hη₀f q hq)).2]
  have hc : η / ε * (ε / 2) = η / 2 := by field_simp
  refine ⟨g, g', -1 + η / 4, hg, hg', by linarith, by linarith,
    fun i => by linarith [hg5 i], fun i => by linarith [hg5' i], fun q hq => ?_, hg4, hg3, hg4',
    hg3'⟩
  have hlow : G q ≤ ε / 2 := not_lt.1 fun h => by
    rcases hq with hq | hq
    · linarith [hg2 q h.le]
    · linarith [hg2' q h.le]
  rw [hg1 q hlow, hg1' q hlow]

end Sutured

end
