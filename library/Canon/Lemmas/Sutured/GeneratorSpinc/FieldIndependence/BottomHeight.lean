/-
A height near the bottom which increases along two fields with the boundary behaviour.
-/
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.BottomCoordinates

/-!
# A common height near the bottom

With the depth `X` and the coordinate `T` across the annuli the function `φ (T + 1) + X exp (k T)`,
where `φ` is flat and zero below zero, vanishes exactly on `R₋`.  For large `k` it increases near
`R₋` along any given smooth field with the boundary behaviour, off the edges of the annuli.

## Main results

* `Sutured.SuturedManifold.exists_bottomHeight`: such a function for two fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The derivative of the bottom height along a vector. -/
theorem mfderiv_bottomProfile {X T : M → ℝ} {q : M}
    (hX : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) X q) (hT : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) T q)
    (k : ℝ) (u : TangentSpace (𝓡∂ 3) q) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun p => expNegInvGlue (T p + 1) + X p * Real.exp (k * T p)) q u) =
      deriv expNegInvGlue (T q + 1) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T q u) +
        Real.exp (k * T q) * ((show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) X q u) +
          k * X q * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T q u)) := by
  let F : ℝ × ℝ → ℝ := fun a => expNegInvGlue (a.2 + 1) + a.1 * Real.exp (k * a.2)
  have hF : HasFDerivAt F _ (X q, T q) :=
    ((((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt).hasFDerivAt.comp
      (X q, T q) ((hasFDerivAt_snd (p := (X q, T q))).add_const 1)).add
      ((hasFDerivAt_fst (p := (X q, T q))).mul
        ((hasFDerivAt_snd (p := (X q, T q))).const_mul k).exp)
  have hXT : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (X p, T p)) q _ :=
    ⟨hX.hasMFDerivAt.1.prodMk hT.hasMFDerivAt.1, hX.hasMFDerivAt.2.prodMk hT.hasMFDerivAt.2⟩
  have h := hF.hasMFDerivAt.comp q hXT
  rw [show (fun p => expNegInvGlue (T p + 1) + X p * Real.exp (k * T p)) =
    F ∘ fun p => (X p, T p) from rfl, h.mfderiv]
  show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T q u) * deriv expNegInvGlue (T q + 1) +
    (X q * (Real.exp (k * T q) * (k * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T q u))) +
      Real.exp (k * T q) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) X q u)) = _
  ring

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

namespace SuturedManifold

variable (γ : SuturedManifold o)

/-- At the bottom a field with the boundary behaviour does not point out of the manifold, and off
the annuli it points in. -/
theorem apply_zero_nonneg_of_isBoundaryVector (hT : γ.tori = ∅) {q : M}
    (hq : q ∈ (𝓡∂ 3).boundary M) (hqp : q ∉ γ.rPlus) {u : TangentSpace (𝓡∂ 3) q}
    (hu : γ.IsBoundaryVector q u) :
    0 ≤ (show EuclideanSpace ℝ (Fin 3) from u) 0 ∧
      (q ∈ γ.rMinus \ γ.annuli → 0 < (show EuclideanSpace ℝ (Fin 3) from u) 0) := by
  have hpos : q ∈ γ.rMinus \ γ.annuli → 0 < (show EuclideanSpace ℝ (Fin 3) from u) 0 := fun h => by
    have h1 : -(show EuclideanSpace ℝ (Fin 3) from u) 0 < 0 :=
      ((Manifold.isOutwardPointing_iff_apply_zero_neg (W := M) q
        (show EuclideanSpace ℝ (Fin 3) from -u)).1 (hu.2.1 h)).2
    linarith
  refine ⟨?_, hpos⟩
  by_cases ha : q ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 ha
    obtain ⟨r, -, hr⟩ := hu.2.2 i z t ht rfl
    have h0 := velocity_apply_zero_of_mem_boundary (c := fun s : ℝ => γ.collar i (z, s)) (t := t)
      (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) fun s => γ.collar_subset i ⟨_, rfl⟩
    change (show EuclideanSpace ℝ (Fin 3) from u) = _ at hr
    rw [hr, PiLp.smul_apply, h0, smul_zero]
  · have hb := γ.boundary_eq.subset hq
    rw [hT, union_empty] at hb
    rcases hb with (h | h) | h
    · exact absurd h hqp
    · exact (hpos ⟨h, ha⟩).le
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact absurd (show γ.collar i p ∈ γ.annuli from
        mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩) ha

/-- **A height near the bottom for two fields.** -/
theorem exists_bottomHeight (hT : γ.tori = ∅) {w w' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    (hw' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w' q⟩ : TangentBundle (𝓡∂ 3) M))
    (hb : ∀ q, γ.IsBoundaryVector q (w q)) (hb' : ∀ q, γ.IsBoundaryVector q (w' q)) :
    ∃ (G : M → ℝ) (U : Set M), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G ∧ (∀ q, 0 ≤ G q) ∧
      (∀ q, G q = 0 ↔ q ∈ γ.rMinus) ∧ IsOpen U ∧ γ.rMinus ⊆ U ∧
      ∀ q ∈ U, q ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q (w q)) ∧
          0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q (w' q)) := by
  obtain ⟨X, T, hX, hTs, hX0, hXb, hTm, hTe, hTp, hTc, hXd, hLip⟩ := γ.exists_bottomCoordinates hT
  have hRb : ∀ q ∈ γ.rMinus, q ∈ (𝓡∂ 3).boundary M := fun q hq =>
    γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq)))
  set E := (𝓡∂ 3).boundary M ∩ {q | T q = -1}
  have hE : IsCompact E := ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞)
    (by simp)).inter (isClosed_eq hTs.continuous continuous_const)).isCompact
  have hEe : ∀ q ∈ E, ∃ i z, q = γ.collar i (z, -1) := fun q hq =>
    hTe q ((hTm q hq.1).1 hq.2.le) hq.2
  suffices key : ∀ {w : ∀ q : M, TangentSpace (𝓡∂ 3) q},
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) →
      (∀ q, γ.IsBoundaryVector q (w q)) → ∃ k₀ : ℝ, ∀ k, k₀ ≤ k → ∃ U, IsOpen U ∧ γ.rMinus ⊆ U ∧
        ∀ q ∈ U, q ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} →
          0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
            (fun p => expNegInvGlue (T p + 1) + X p * Real.exp (k * T p)) q (w q)) by
    obtain ⟨k₁, h₁⟩ := key hw hb
    obtain ⟨k₂, h₂⟩ := key hw' hb'
    obtain ⟨U₁, hU₁, hR₁, hp₁⟩ := h₁ _ (le_max_left k₁ k₂)
    obtain ⟨U₂, hU₂, hR₂, hp₂⟩ := h₂ _ (le_max_right k₁ k₂)
    refine ⟨fun p => expNegInvGlue (T p + 1) + X p * Real.exp (max k₁ k₂ * T p), U₁ ∩ U₂, ?_,
      fun q => add_nonneg (expNegInvGlue.nonneg _) (mul_nonneg (hX0 q) (Real.exp_pos _).le),
      fun q => ?_, hU₁.inter hU₂, subset_inter hR₁ hR₂,
      fun q hq he => ⟨hp₁ q hq.1 he, hp₂ q hq.2 he⟩⟩
    · exact ((expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.comp hTs).add
        (hX.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp hTs))
    · rw [add_eq_zero_iff_of_nonneg (expNegInvGlue.nonneg _)
        (mul_nonneg (hX0 q) (Real.exp_pos _).le), mul_eq_zero, hXb]
      constructor
      · rintro ⟨h1, h2⟩
        refine (hTm q (h2.resolve_right (Real.exp_pos _).ne')).1 ?_
        by_contra hlt
        exact (expNegInvGlue.pos_of_pos (by linarith : (0 : ℝ) < T q + 1)).ne' h1
      · exact fun h => ⟨expNegInvGlue.zero_of_nonpos (by linarith [(hTm q (hRb q h)).2 h]),
          Or.inl (hRb q h)⟩
  intro w hw hb
  set A := fun q => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) X q (w q))
  set B := fun q => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T q (w q))
  have hAs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ A :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hX hw.contMDiffOn)
  have hBc : Continuous B :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hTs hw.contMDiffOn)).continuous
  have hA0 : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ γ.rPlus →
      0 ≤ A q ∧ (q ∈ γ.rMinus \ γ.annuli → 0 < A q) := fun q hq hqp => by
    obtain ⟨r, hr, hd⟩ := hXd q hq
    obtain ⟨h1, h2⟩ := γ.apply_zero_nonneg_of_isBoundaryVector hT hq hqp (hb q)
    exact ⟨(mul_nonneg hr.le h1).trans_eq (hd (w q)).symm,
      fun h => (mul_pos hr (h2 h)).trans_eq (hd (w q)).symm⟩
  have hBE : ∀ q ∈ E, 0 < B q := fun q hq => by
    obtain ⟨i, z, rfl⟩ := hEe q hq
    obtain ⟨r, hr, hv⟩ := (hb _).2.2 i z (-1) ⟨le_rfl, by norm_num⟩ rfl
    have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (z, s) :=
      (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hd : HasDerivAt (fun s => T (γ.collar i (z, s)))
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T (γ.collar i (z, -1))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) (-1) (1 : ℝ))) (-1) :=
      Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hTs _).mdifferentiableAt (by simp))
        (((hline (-1)).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
          (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm))
    have h1 : HasDerivAt (fun s => T (γ.collar i (z, s))) 1 (-1) :=
      (hasDerivAt_id (-1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhds (show (-3 / 2 : ℝ) < -1 by norm_num)
          (show (-1 : ℝ) < 3 / 2 by norm_num)] with s hs
        rw [hTc, id, Profile.saturate_of_abs_le (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)])
    have h2 := congrArg (fun v => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T (γ.collar i (z, -1)) v)) hv
    refine lt_of_lt_of_eq hr (Eq.trans ?_ h2.symm)
    show r = (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) T (γ.collar i (z, -1))
      (r • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) (-1) (1 : ℝ)))
    rw [map_smul]
    exact ((congrArg (r * ·) (hd.unique h1)).trans (mul_one r)).symm
  obtain ⟨b₀, hb₀, hb₀E⟩ := hE.exists_forall_le' hBc.continuousOn hBE
  obtain ⟨C, UL, hUL, hbUL, hC⟩ := hLip A hAs
  refine ⟨max 0 (2 * (|C| + 1) / b₀), fun k hk => ?_⟩
  have hk0 : 0 ≤ k := (le_max_left _ _).trans hk
  have hkb : |C| + 1 ≤ k * (b₀ / 2) := by
    have := (div_le_iff₀ hb₀).1 ((le_max_right _ _).trans hk)
    linarith
  set G := fun p => expNegInvGlue (T p + 1) + X p * Real.exp (k * T p)
  have hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G :=
    ((expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.comp hTs).add
      (hX.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp hTs))
  have hD := fun q => mfderiv_bottomProfile ((hX q).mdifferentiableAt (by simp))
    ((hTs q).mdifferentiableAt (by simp)) k (w q)
  have hφ : ∀ x : ℝ, 0 ≤ deriv expNegInvGlue x ∧ (x ≤ 0 → deriv expNegInvGlue x = 0) ∧
      (0 < x → 0 < deriv expNegInvGlue x) := fun x => by
    have h0 : x ≤ 0 → deriv expNegInvGlue x = 0 := fun hx =>
      (show IsLocalMin expNegInvGlue x from Eventually.of_forall fun y => by
        rw [expNegInvGlue.zero_of_nonpos hx]; exact expNegInvGlue.nonneg y).deriv_eq_zero
    have h1 : 0 < x → 0 < deriv expNegInvGlue x := fun hx => by
      rw [(Profile.hasDerivAt_expNegInvGlue hx).deriv]
      exact mul_pos (Real.exp_pos _) (inv_pos.2 (by positivity))
    exact ⟨(le_or_gt x 0).elim (fun hx => (h0 hx).ge) fun hx => (h1 hx).le, h0, h1⟩
  set U₁ := UL ∩ {q | b₀ / 2 < B q} ∩ {q | T q < 1}
  have hU₁ : IsOpen U₁ := (hUL.inter (isOpen_lt continuous_const hBc)).inter
    (isOpen_lt hTs.continuous continuous_const)
  have hpos : Continuous fun q => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q (w q)) :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hG hw.contMDiffOn)).continuous
  refine ⟨U₁ ∪ {q | 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q (w q))},
    hU₁.union (isOpen_lt continuous_const hpos), fun q hq => ?_, fun q hq he => ?_⟩
  · by_cases hqE : q ∈ E
    · exact Or.inl ⟨⟨hbUL hqE.1, show b₀ / 2 < B q by linarith [hb₀E q hqE]⟩,
        show T q < 1 by rw [show T q = -1 from hqE.2]; norm_num⟩
    · refine Or.inr ?_
      have hTle := (hTm q (hRb q hq)).2 hq
      have hna : q ∉ γ.annuli := fun ha => by
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 ha
        have := (γ.mem_rMinus_iff i p).1 hq
        exact hqE ⟨hRb _ hq, by
          show T (γ.collar i p) = -1
          rw [hTc, Profile.saturate_of_abs_le (abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩)]
          linarith [hp.1]⟩
      show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q (w q))
      rw [hD q, (hφ _).2.1 (by linarith), (hXb q).2 (hRb q hq)]
      show 0 < 0 * B q + Real.exp (k * T q) * (A q + k * 0 * B q)
      rw [zero_mul, zero_add, mul_zero, zero_mul, add_zero]
      exact mul_pos (Real.exp_pos (k * T q))
        ((hA0 q (hRb q hq) fun h => γ.disjoint_rPlus_rMinus.ne_of_mem h hq rfl).2 ⟨hq, hna⟩)
  rcases hq with ⟨⟨hqL, hqB⟩, hqT⟩ | hq
  swap
  · exact hq
  rw [hD q]
  obtain ⟨y, hy, hyT, hyC⟩ := hC q hqL
  have hyp : y ∉ γ.rPlus := fun h => by linarith [hTp y h, show T q < 1 from hqT]
  have hA := (hA0 y hy hyp).1
  have hkX : k * X q * (b₀ / 2) ≤ k * X q * B q :=
    mul_le_mul_of_nonneg_left (le_of_lt hqB) (mul_nonneg hk0 (hX0 q))
  have hB : 0 < B q := lt_trans (half_pos hb₀) hqB
  rcases (hX0 q).lt_or_eq with hXq | hXq
  · refine add_pos_of_nonneg_of_pos (mul_nonneg (hφ _).1 hB.le) (mul_pos (Real.exp_pos _) ?_)
    have : C * X q ≤ |C| * X q := mul_le_mul_of_nonneg_right (le_abs_self C) hXq.le
    nlinarith
  · have hqb : q ∈ (𝓡∂ 3).boundary M := (hXb q).1 hXq.symm
    have hqp : q ∉ γ.rPlus := fun h => by linarith [hTp q h, show T q < 1 from hqT]
    show 0 < deriv expNegInvGlue (T q + 1) * B q + Real.exp (k * T q) * (A q + k * X q * B q)
    rw [← hXq, mul_zero, zero_mul, add_zero]
    rcases le_or_gt (T q) (-1) with hle | hgt
    · rw [(hφ _).2.1 (by linarith), zero_mul, zero_add]
      refine mul_pos (Real.exp_pos _) ((hA0 q hqb hqp).2 ⟨(hTm q hqb).1 hle, fun ha => he ?_⟩)
      obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 ha
      rw [hTc, Profile.saturate_of_abs_le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
        at hle
      exact ⟨i, z, Or.inl (by rw [show t = -1 from le_antisymm hle ht.1])⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos ((hφ _).2.2 (by linarith)) hB)
        (mul_nonneg (Real.exp_pos _).le (hA0 q hqb hqp).1)

end SuturedManifold

end Sutured

end
