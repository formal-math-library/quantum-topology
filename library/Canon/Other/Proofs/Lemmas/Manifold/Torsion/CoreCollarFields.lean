import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTubeVectors
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShiftSecant

/-!
# The collar fields of a shifted tube

In the logarithmic coordinates of a shifted tube whose curve spans the subcomplex let the field
next to the subcomplex be along the first coordinate and the second field outwards. Then near every
point of the curve neighbouring fields of the collar shift have no zero on their segments, and near
a point of an edge at which the shifts have the slope of the curve no convex combination of the
collar fields vanishes.

## Main results

* `Canon.ShiftedTube.segment_along_out_ne_zero`;
* `Canon.ShiftedTube.eventually_segment_out_scaleOff_ne_zero`;
* `Canon.ShiftedTube.eventually_collar_combination_ne_zero`;
* `Canon.ShiftedTube.exists_width_collar_segments_ne_zero`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

namespace ShiftedTube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  {T' : SmoothTriangulation 3 M} {D : Finset (Fin T'.numVertices)} (S : ShiftedTube M)
  {b R : ∀ q : M, TangentSpace (𝓡 3) q}

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- A field along the first logarithmic coordinate and one outwards have no zero on their segment
in the collar. -/
theorem segment_along_out_ne_zero
    (hb : ∀ p ∈ logDomain, ∃ β : ℝ, β ≠ 0 ∧
      b (S.logTube p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p ((β, 0, 0) : ℝ × ℝ × ℝ))
    (hR : ∀ p ∈ logDomain, ∃ γ : ℝ, 0 < γ ∧
      R (S.logTube p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p ((0, 0, γ) : ℝ × ℝ × ℝ))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ logDomain) (s : ℝ) :
    (1 - s) • b (S.logTube p) + s • R (S.logTube p) ≠ 0 := by
  obtain ⟨β, hβ, eb⟩ := hb p hp
  obtain ⟨γ, hγ, eR⟩ := hR p hp
  intro h
  rw [eb, eR] at h
  let d : ℝ × ℝ × ℝ →L[ℝ] TangentSpace (𝓡 3) (S.logTube p) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p
  have hinj : Function.Injective d :=
    ((S.isLocalDiffeomorphAt_logTube p).mfderivToContinuousLinearEquiv (by simp)).injective
  have h' : (1 - s) • ((β, 0, 0) : ℝ × ℝ × ℝ) + s • ((0, 0, γ) : ℝ × ℝ × ℝ) = 0 := hinj (by
    rw [map_add, map_smul, map_smul, map_zero]
    exact h)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero, mul_eq_zero] at h'
  rcases h'.1 with h1 | h1
  · rcases h'.2.2 with h2 | h2 <;> linarith
  · exact hβ h1

omit [Nonempty M] in
/-- Near a point of the curve the tube has inverse coordinates, in which the points off the
subcomplex are those with logarithmic coordinates. -/
theorem exists_tube_inverse
    (hK : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → (T'.offWeight D (S.tube p) = 0 ↔ p.2 = S.curve p.1)) (t₀ : ℝ) :
    ∃ (V : Set M) (P : M → ℝ × ℂ), IsOpen V ∧ S.tube (t₀, S.curve t₀) ∈ V ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) 1 P V ∧
      Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P (S.tube (t₀, S.curve t₀))) ∧
      P (S.tube (t₀, S.curve t₀)) = (t₀, S.curve t₀) ∧
      (∀ q ∈ V, T'.offWeight D q = 0 → (P q).2 = S.curve (P q).1) ∧
      ∀ q ∈ V, 0 < T'.offWeight D q → ∃ p ∈ logDomain, S.logTube p = q ∧
        P q = S.shift (logPolar p) ∧
        ∀ (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ), HasFDerivAt (fun x => S.shift (logPolar x)) L p →
          ∀ v : ℝ × ℝ × ℝ, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P q
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p v) : ℝ × ℂ) = L v := by
  obtain ⟨Φ, hΦ₀, hΦ⟩ := S.tube_localDiffeomorph (t₀, S.curve t₀)
  have htgt : S.tube (t₀, S.curve t₀) ∈ Φ.target := by
    rw [hΦ hΦ₀]
    exact Φ.map_source hΦ₀
  have hP₀ : Φ.symm (S.tube (t₀, S.curve t₀)) = (t₀, S.curve t₀) := by
    rw [hΦ hΦ₀]
    exact Φ.left_inv hΦ₀
  have hinv : ∀ q ∈ Φ.target, S.tube (Φ.symm q) = q := fun q hq =>
    (hΦ (Φ.symm.map_source hq)).trans (Φ.right_inv hq)
  set G := {x : ℝ × ℂ | ‖x.2‖ < 1 ∧ ‖(S.shiftInv x).2‖ < 1 / 4}
  have hG : IsOpen G := (isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_lt ((continuous_snd.comp S.continuous_shiftInv).norm) continuous_const)
  have hG₀ : (t₀, S.curve t₀) ∈ G := by
    refine ⟨(S.norm_curve_le t₀).trans_lt (by norm_num), ?_⟩
    have : S.shiftInv (t₀, S.curve t₀) = (t₀, 0) := by
      conv_lhs => rw [show ((t₀, S.curve t₀) : ℝ × ℂ) = S.shiftFun (t₀, 0) by
        simp [shiftFun, S.family_zero]]
      exact S.shiftInv_shiftFun _
    rw [this]
    norm_num
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' G, Φ.symm,
    Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hG,
    ⟨htgt, show Φ.symm (S.tube (t₀, S.curve t₀)) ∈ G from hP₀.symm ▸ hG₀⟩,
    (Φ.contMDiffOn_invFun.of_le (by simp)).mono inter_subset_left, ?_, hP₀, fun q hq h0 => ?_,
    fun q hq h0 => ?_⟩
  · exact ((show IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ.symm (S.tube (t₀, S.curve t₀)) from
      ⟨Φ.symm, htgt, fun _ _ => rfl⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  · exact (hK _ hq.2.1).1 (by rwa [hinv q hq.1])
  set x := S.shiftInv (Φ.symm q) with hx
  have hxq : S.shift x = Φ.symm q := S.shiftFun_shiftInv _
  have hx0 : x.2 ≠ 0 := fun h => by
    refine h0.ne' ?_
    rw [← hinv q hq.1]
    refine (hK _ hq.2.1).2 ?_
    rw [← hxq, shift_apply, h, norm_zero, S.family_zero, zero_add]
  set p : ℝ × ℝ × ℝ := (x.1, Complex.arg x.2, Real.log ‖x.2‖)
  have hexp : Real.exp p.2.2 = ‖x.2‖ := Real.exp_log (norm_pos_iff.2 hx0)
  have hp : logPolar p = x := Prod.ext rfl (by
    simp only [logPolar, hexp]
    exact Complex.norm_mul_exp_arg_mul_I x.2)
  have hpq : S.logTube p = q := by
    rw [logTube, hp, hxq, hinv q hq.1]
  refine ⟨p, show Real.exp p.2.2 < 1 / 4 from hexp ▸ hq.2.2, hpq, by rw [hp, hxq],
    fun L hL v => ?_⟩
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.symm (S.logTube p)
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.symm (S.logTube p)) :=
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (hpq.symm ▸ hq.1))
      ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := (hd.comp p ((S.isLocalDiffeomorphAt_logTube p).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt).mfderiv
  have hev : Φ.symm ∘ S.logTube =ᶠ[𝓝 p] fun y => S.shift (logPolar y) := by
    filter_upwards [hL.continuousAt.eventually (Φ.open_source.mem_nhds
      (show S.shift (logPolar p) ∈ Φ.source by rw [hp, hxq]; exact Φ.symm.map_source hq.1))]
      with y hy
    show Φ.symm (S.tube (S.shift (logPolar y))) = _
    rw [hΦ hy]
    exact Φ.left_inv hy
  rw [hev.mfderiv_eq, hL.hasMFDerivAt.mfderiv, hpq] at hcomp
  exact (DFunLike.congr_fun hcomp v).symm

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- The derivative of the shifted polar coordinates along the first one is the slope of the
shifts. -/
theorem fderiv_shift_logPolar_along {p : ℝ × ℝ × ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ}
    (hL : HasFDerivAt (fun x => S.shift (logPolar x)) L p) :
    L (1, 0, 0) = (1, deriv (fun t => S.family (Real.exp p.2.2, t)) p.1) := by
  have hline : HasDerivAt (fun t : ℝ => ((t, p.2.1, p.2.2) : ℝ × ℝ × ℝ)) (1, 0, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, p.2.1, p.2.2) : ℝ × ℝ × ℝ)) p.1
    (by exact hL) hline
  have hρ : 0 < Real.exp p.2.2 := Real.exp_pos _
  have hd : HasDerivAt (fun t => S.family (Real.exp p.2.2, t))
      (deriv (fun t => S.family (Real.exp p.2.2, t)) p.1) p.1 :=
    (((S.contDiffOn_family.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show ((Real.exp p.2.2, p.1) : ℝ × ℝ) ∈ {x : ℝ × ℝ | 0 < x.1} from hρ))).differentiableAt
        (by simp)).comp p.1 ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
  refine h1.unique (((hasDerivAt_id p.1).prodMk (hd.const_add
    ((Real.exp p.2.2 : ℂ) * Complex.exp (p.2.1 * Complex.I)))).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun t => by
    simp only [shift_apply, norm_logPolar]
    rfl

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- The image of an outward vector grows along the direction of the angle. -/
theorem inner_fderiv_shift_logPolar_out_pos {p : ℝ × ℝ × ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ}
    (hL : HasFDerivAt (fun x => S.shift (logPolar x)) L p) {γ : ℝ} (hγ : 0 < γ) :
    (L (0, 0, γ)).1 = 0 ∧ 0 < ⟪Complex.exp (p.2.1 * Complex.I), (L (0, 0, γ)).2⟫ := by
  obtain ⟨L', hL', h1, h2⟩ := S.hasFDerivAt_shift_logPolar p
  obtain rfl := hL'.unique hL
  refine ⟨h1 _, ?_⟩
  obtain ⟨d, hd, e⟩ := h2 (0, 0, γ) rfl
  set u : ℂ := Complex.exp (p.2.1 * Complex.I)
  have hu : ‖u‖ = 1 := by simp [u]
  rw [e, inner_add_right, show (Real.exp p.2.2 : ℂ) * u *
    ((((0, 0, γ) : ℝ × ℝ × ℝ).2.2 : ℂ) + (((0, 0, γ) : ℝ × ℝ × ℝ).2.1 : ℂ) * Complex.I) =
      (Real.exp p.2.2 * γ) • u by simp [Complex.real_smul]; ring,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  have hin := abs_real_inner_le_norm u d
  rw [hu, one_mul] at hin
  simp only [abs_of_pos hγ] at hd
  nlinarith [(abs_le.1 (hin.trans hd)).1, mul_pos (Real.exp_pos p.2.2) hγ]

/-- Near every point of the curve the scaling field is not opposite to the outward field. -/
theorem eventually_segment_out_scaleOff_ne_zero
    (hK : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → (T'.offWeight D (S.tube p) = 0 ↔ p.2 = S.curve p.1))
    (hR : ∀ p ∈ logDomain, ∃ γ : ℝ, 0 < γ ∧
      R (S.logTube p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p ((0, 0, γ) : ℝ × ℝ × ℝ))
    (t₀ : ℝ) :
    ∀ᶠ q in 𝓝[{q | 0 < T'.offWeight D q}] S.tube (t₀, S.curve t₀), ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0 := by
  obtain ⟨V, P, hV, hq₀, hP, hPinj, -, hgraph, hoff⟩ := S.exists_tube_inverse hK t₀
  obtain ⟨K, hKf⟩ := S.exists_lipschitz
  refine SmoothTriangulation.eventually_segment_radial_scaleOff_ne_zero hV hq₀ hP hPinj hKf hgraph
    ((hK _ ((S.norm_curve_le t₀).trans_lt (by norm_num))).2 rfl)
    (L := 3 / 4) (by norm_num) (by norm_num) fun q hq h0 => ?_
  obtain ⟨p, hp, hpq, hPq, hd⟩ := hoff q hq h0
  obtain ⟨L, hL, -, -⟩ := S.hasFDerivAt_shift_logPolar p
  obtain ⟨γ, hγ, eR⟩ := hR p hp
  obtain ⟨h1, h2⟩ := S.inner_fderiv_shift_logPolar_out_pos hL hγ
  have e : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P q (R q) : ℝ × ℂ) = L (0, 0, γ) := by
    subst hpq
    rw [eR]
    exact hd L hL _
  refine ⟨Complex.exp (p.2.1 * Complex.I), Real.exp p.2.2, by simp, (Real.exp_pos _).le, ?_,
    by rw [e]; exact h1, by rw [e]; exact h2⟩
  rw [hPq]
  exact S.norm_sub_ofPolar_le p

/-- Near a point of an edge at which the shifts have the slope of the curve no convex combination
of the collar fields vanishes. -/
theorem eventually_collar_combination_ne_zero
    (hK : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → (T'.offWeight D (S.tube p) = 0 ↔ p.2 = S.curve p.1))
    (hb : ∀ p ∈ logDomain, ∃ β : ℝ, β ≠ 0 ∧
      b (S.logTube p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p ((β, 0, 0) : ℝ × ℝ × ℝ))
    (hR : ∀ p ∈ logDomain, ∃ γ : ℝ, 0 < γ ∧
      R (S.logTube p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p ((0, 0, γ) : ℝ × ℝ × ℝ))
    {t₀ : ℝ} {σ : ℂ} (hf : HasStrictDerivAt S.curve σ t₀)
    (hslope : Tendsto (fun x : ℝ × ℝ => deriv (fun t => S.family (x.1, t)) x.2)
      (𝓝[{x | 0 < x.1}] (0, t₀)) (𝓝 σ))
    (hedge : ∃ a c, a ≠ c ∧ (T'.homeo.symm (S.tube (t₀, S.curve t₀))).1 a ≠ 0 ∧
      (T'.homeo.symm (S.tube (t₀, S.curve t₀))).1 c ≠ 0) :
    ∀ᶠ q in 𝓝[{q | 0 < T'.offWeight D q}] S.tube (t₀, S.curve t₀), ∀ r ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • ((1 - r) • b q + r • R q) + s • T'.pushField (scaleOff D) q ≠ 0 := by
  obtain ⟨V, P, hV, hq₀, hP, hPinj, hP₀, hgraph, hoff⟩ := S.exists_tube_inverse hK t₀
  have hO₀ := (hK (t₀, S.curve t₀) ((S.norm_curve_le t₀).trans_lt (by norm_num))).2 rfl
  set q₀ := S.tube (t₀, S.curve t₀)
  let τ : M → ℝ × ℝ := fun q => (‖(S.shiftInv (P q)).2‖, (S.shiftInv (P q)).1)
  have hinv₀ : S.shiftInv (P q₀) = (t₀, 0) := by
    rw [hP₀, show ((t₀, S.curve t₀) : ℝ × ℂ) = S.shiftFun (t₀, 0) by
      simp [shiftFun, S.family_zero]]
    exact S.shiftInv_shiftFun _
  have hτ : Tendsto τ (𝓝[{q | 0 < T'.offWeight D q}] q₀) (𝓝[{x | 0 < x.1}] (0, t₀)) := by
    have hc : ContinuousAt (fun q => S.shiftInv (P q)) q₀ := S.continuous_shiftInv.continuousAt.comp
      (hP.continuousOn.continuousAt (hV.mem_nhds hq₀))
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt τ q₀ :=
        ((continuous_snd.norm.prodMk continuous_fst).continuousAt).comp hc
      simpa [τ, hinv₀] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hq₀)]
        with q h0 hq
      obtain ⟨p, -, -, hPq, -⟩ := hoff q hq h0
      show 0 < ‖(S.shiftInv (P q)).2‖
      rw [hPq, show S.shiftInv (S.shift (logPolar p)) = logPolar p from S.shiftInv_shiftFun _,
        norm_logPolar]
      exact Real.exp_pos _
  have key := SmoothTriangulation.eventually_collar_combination_ne_zero (T' := T') (D := D) hV hq₀
    hP hPinj (by rw [hP₀]; exact hf) hgraph hO₀ hedge (L := 3 / 4) (by norm_num) (by norm_num)
    (b := b) (R := R) (A := univ) (m := fun q => deriv (fun t => S.family ((τ q).1, t)) (τ q).2)
    (by rw [univ_inter]; exact hslope.comp hτ) fun q hq h0 => ?_
  · simpa only [univ_inter] using key
  obtain ⟨p, hp, hpq, hPq, hd⟩ := hoff q hq.2 h0
  obtain ⟨L, hL, -, -⟩ := S.hasFDerivAt_shift_logPolar p
  obtain ⟨β, hβ, eb⟩ := hb p hp
  obtain ⟨γ, hγ, eR⟩ := hR p hp
  obtain ⟨h1, h2⟩ := S.inner_fderiv_shift_logPolar_out_pos hL hγ
  have hτq : τ q = (Real.exp p.2.2, p.1) := by
    simp only [τ]
    rw [hPq, show S.shiftInv (S.shift (logPolar p)) = logPolar p from S.shiftInv_shiftFun _,
      norm_logPolar]
    rfl
  subst hpq
  have eLb : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P (S.logTube p) (b (S.logTube p)) : ℝ × ℂ) =
      β • (1, deriv (fun t => S.family (Real.exp p.2.2, t)) p.1) := by
    have h : L (β, 0, 0) = β • L (1, 0, 0) := by rw [← map_smul]; simp
    rw [eb, hd L hL, ← S.fderiv_shift_logPolar_along hL]
    exact h
  refine ⟨fun h => ?_, Complex.exp (p.2.1 * Complex.I), Real.exp p.2.2, by simp,
    (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · have e := S.segment_along_out_ne_zero (b := b) (R := R) hb hR hp 0
    simp [h] at e
  · rw [hPq]
    exact S.norm_sub_ofPolar_le p
  · rw [eLb, hτq]
    refine Eq.trans (congrArg _ (sub_eq_zero.2 ?_)) (inner_zero_right _)
    show β • _ = (β * 1) • _
    rw [mul_one]
  · rw [eR, hd L hL, h1, zero_smul, sub_zero]
    exact h2

/-- If finitely many shifted tubes span the subcomplex, then at all small widths the segments of
neighbouring fields of the collar shift avoid zero. -/
theorem exists_width_collar_segments_ne_zero [CompactSpace M] [T2Space M]
    {ι : Type*} (S : ι → ShiftedTube M)
    (hK : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      (T'.offWeight D ((S i).tube p) = 0 ↔ p.2 = (S i).curve p.1))
    (hcover : ∀ q, T'.offWeight D q = 0 → ∃ i t, (S i).tube (t, (S i).curve t) = q)
    (hb : ∀ i, ∀ p ∈ logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ))
    (hR : ∀ i, ∀ p ∈ logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) :
    ∃ δ > 0, ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < δ → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • R q ≠ 0 ∧
        (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0 := by
  suffices hloc : ∀ q₀ ∈ (univ : Set M), T'.offWeight D q₀ = 0 →
      ∀ᶠ q in 𝓝[univ ∩ {q | 0 < T'.offWeight D q}] q₀, ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • b q + s • R q ≠ 0 ∧
          (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0 by
    obtain ⟨δ, hδ, h⟩ :=
      SmoothTriangulation.exists_width_collar_combination_ne_zero isClosed_univ hloc
    exact ⟨δ, hδ, fun q => h q (mem_univ q)⟩
  intro q₀ _ h0
  obtain ⟨i, t, rfl⟩ := hcover q₀ h0
  obtain ⟨V, P, hV, hq₀, -, -, -, -, hoff⟩ := (S i).exists_tube_inverse (hK i) t
  rw [univ_inter]
  filter_upwards [(S i).eventually_segment_out_scaleOff_ne_zero (hK i) (hR i) t,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hq₀)] with q hRS h0q hqV s hs
  obtain ⟨p, hp, rfl, -, -⟩ := hoff q hqV h0q
  exact ⟨(S i).segment_along_out_ne_zero (hb i) (hR i) hp s, hRS s hs⟩

end ShiftedTube

end Canon

end
