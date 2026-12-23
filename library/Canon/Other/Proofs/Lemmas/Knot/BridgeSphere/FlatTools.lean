import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Push
import Canon.Other.Proofs.Lemmas.Manifold.Morse

/-!
# Graphs, regular shells and turns

Where the placed sphere is a graph in the directed coordinates, the critical points of the
function of the graph are those of the height on the sphere, and are as non-degenerate. Between
any two radii there is a shell free of critical levels and punctures, and every direction can be
turned downwards by an isotopy that is linear at its end and keeps the norm.

## Main statements

* `Canon.BridgeSphere.graph_critical`: critical points of a graph of the placed sphere.
* `Canon.BridgeSphere.exists_regular_radii`: a shell without events.
* `Canon.BridgeSphere.exists_turn_down`: a turn of a direction to the downward one.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Real

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point of coordinate space over `x` on the graph of `P`. -/
private abbrev graphPoint (P : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : E := !₂[x.1, x.2, P x]

/-- The graph of a smooth function is a smooth map. -/
private lemma contDiff_graphPoint {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (graphPoint P) :=
  contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp <;> first | exact hP | fun_prop

/-- The critical points of a graph of the placed sphere are the critical points of the height on
the sphere, and they are non-degenerate with them. -/
theorem graph_critical {φ : AmbientIsotopy} {down : Bool}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {P : ℝ × ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hgr : ∀ x ∈ Ω, directedPolar down !₂[x.1, x.2, P x] ∈ φ.toFun 1 '' Metric.sphere 0 1)
    {x : ℝ × ℝ} (hx : x ∈ Ω) :
    (fderiv ℝ P x = 0 ↔
      φ.invFun 1 (directedPolar down !₂[x.1, x.2, P x]) ∈ sphereCritical (radialHeight φ)) ∧
    (IsSphereMorse (radialHeight φ) → fderiv ℝ P x = 0 →
      ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P) x u v = 0) → u = 0) := by
  set Z : ℝ × ℝ → E := fun y => φ.invFun 1 (directedPolar down (graphPoint P y)) with hZ_def
  have hZ : ContDiff ℝ ∞ Z :=
    (φ.smooth_inv_at 1).comp ((contDiff_directedPolar down).comp (contDiff_graphPoint hP))
  have hZn : ∀ y ∈ Ω, ‖Z y‖ = 1 := fun y hy => by
    obtain ⟨z, hz, he⟩ := hgr y hy
    rw [hZ_def]
    simp only [graphPoint]
    rw [← he, φ.left_inv]
    simpa using hz
  obtain ⟨s, hs⟩ := exists_sphereChart_den_pos (Z x)
  set T : ℝ × ℝ → ℝ × ℝ := fun y => sphereChartInv s (Z y) with hT_def
  have hev : ∀ᶠ y in 𝓝 x, sphereChart s (T y) = Z y := by
    have hc : ContinuousAt (fun y => 1 + (if s then -1 else 1) * Z y 2) x :=
      continuousAt_const.add (continuousAt_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hZ.continuous).continuousAt))
    filter_upwards [hc.eventually_ne hs.ne', hΩ.mem_nhds hx] with y hy hyΩ
    exact sphereChart_sphereChartInv s (hZn y hyΩ) hy
  have hT : ContDiffAt ℝ 2 T x := by
    have hp : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun y => Z y j) x := fun j =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hZ).contDiffAt.of_le (by norm_cast)
    have hd : ContDiffAt ℝ 2 (fun y => (1 + (if s then -1 else 1) * Z y 2)⁻¹) x :=
      (contDiffAt_const.add (contDiffAt_const.mul (hp 2))).inv hs.ne'
    exact (hd.mul (hp 0)).prodMk (hd.mul (hp 1))
  -- the differential of the change of coordinates is bijective
  have hbij : Bijective (fderiv ℝ T x) := by
    set B : ℝ × ℝ → E := fun q => directedPolarInv down (φ.toFun 1 (sphereChart s q))
    set L : E →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
    have hTx : φ.toFun 1 (sphereChart s (T x)) = directedPolar down (graphPoint P x) := by
      rw [hev.self_of_nhds, hZ_def, φ.right_inv]
    have hB : DifferentiableAt ℝ (fun q => L (B q)) (T x) := by
      refine L.differentiableAt.comp (T x) (f := B) ?_
      refine DifferentiableAt.comp (g := directedPolarInv down) (T x) ?_
        (((φ.smooth_at 1).comp (contDiff_sphereChart s)).differentiable (by simp) _)
      rw [hTx]
      exact (contDiffAt_directedPolarInv down (norm_add_polar_two_pos _)).differentiableAt
        (by simp)
    have hid : (fun q => L (B q)) ∘ T =ᶠ[𝓝 x] id := by
      filter_upwards [hev] with y hy
      simp only [comp_apply, B, hy, hZ_def, φ.right_inv, directedPolarInv_directedPolar]
      simp [L, graphPoint]
    have hd : fderiv ℝ ((fun q => L (B q)) ∘ T) x = fderiv ℝ id x := hid.fderiv_eq
    rw [fderiv_comp x hB (hT.differentiableAt (by simp)), fderiv_id] at hd
    have hinj : Injective (fderiv ℝ T x) := fun u v e => by
      have hu := DFunLike.congr_fun hd u
      have hv := DFunLike.congr_fun hd v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [← hu, ← hv, e]
    exact ⟨hinj,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ T x).toLinearMap)).1 hinj⟩
  -- the height on the graph
  set G := radialHeight φ ∘ sphereChart s
  have hG : ContDiff ℝ ∞ G := (contDiff_radialHeight φ).comp (contDiff_sphereChart s)
  set k : ℝ × ℝ → ℝ := fun y => exp (2 * sign down * P y) * (2 * sign down)
  have hk : ∀ y, k y ≠ 0 := fun y => by
    cases down <;> simp [k, sign, exp_ne_zero]
  have hPd : Differentiable ℝ P := hP.differentiable (by simp)
  have heq : G ∘ T =ᶠ[𝓝 x] fun y => exp (2 * sign down * P y) := by
    filter_upwards [hev, hΩ.mem_nhds hx] with y hy hyΩ
    show radialHeight φ (sphereChart s (T y)) = _
    rw [hy, radialHeight_eq_exp (down := down) (p := graphPoint P y) (φ.right_inv 1 _)]
    simp
  have hfd : ∀ y, fderiv ℝ (fun z => exp (2 * sign down * P z)) y = k y • fderiv ℝ P y := fun y => by
    rw [((hPd y).hasFDerivAt.const_mul (2 * sign down)).exp.fderiv]
    simp [k, smul_smul]
  have h1 : (fderiv ℝ G (T x)).comp (fderiv ℝ T x) = k x • fderiv ℝ P x := by
    rw [← fderiv_comp x (hG.differentiable (by simp) _) (hT.differentiableAt (by simp)),
      heq.fderiv_eq, hfd]
  have hiff : fderiv ℝ P x = 0 ↔ fderiv ℝ G (T x) = 0 := by
    constructor
    · intro h0
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨u, rfl⟩ := hbij.surjective w
      simpa [h0] using DFunLike.congr_fun h1 u
    · intro h0
      rw [h0, ContinuousLinearMap.zero_comp, eq_comm, smul_eq_zero] at h1
      exact h1.resolve_left (hk x)
  refine ⟨?_, fun hS h0 u hu => ?_⟩
  · rw [hiff, fderiv_comp_sphereChart_eq_zero_iff_mem
      ((contDiff_radialHeight φ).differentiable (by simp)), hev.self_of_nhds]
  · have hz := hiff.1 h0
    refine hbij.injective (Eq.trans ?_ (map_zero _).symm)
    refine hS s (T x) hz _ fun w => ?_
    obtain ⟨v, rfl⟩ := hbij.surjective w
    have hkd : DifferentiableAt ℝ k x :=
      ((hPd x).const_mul _).exp.mul_const _
    have hPd2 : DifferentiableAt ℝ (fderiv ℝ P) x :=
      (hP.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero x
    have h2 := fderiv_fderiv_comp_apply (hG.of_le (by norm_cast)).contDiffAt hT hz u v
    rw [heq.fderiv.fderiv_eq, funext hfd, (hkd.hasFDerivAt.fun_smul hPd2.hasFDerivAt).fderiv] at h2
    simpa [h0, hu v] using h2.symm

/-- Between any two radii there is a shell in which no level is critical on the sphere or along
the knot and no puncture lies. -/
theorem exists_regular_radii {M : Knot} {φ : AmbientIsotopy} (h : IsPosition M φ)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
    ∃ a b, l < a ∧ a < b ∧ b < u ∧
      (∀ y : E, ‖y‖ ∈ Icc a b → insideFun φ y = 0 →
        ∃ v, ⟪y, v⟫ = 0 ∧ fderiv ℝ (insideFun φ) y v ≠ 0) ∧
      ∀ t, ‖(M.move φ).curve t‖ ∈ Icc a b →
        ⟪(M.move φ).curve t, deriv (M.move φ).curve t⟫ ≠ 0 ∧
          insideFun φ ((M.move φ).curve t) ≠ 0 := by
  set N := M.move φ
  set f : ℝ → ℝ := fun t => ‖N.curve t‖ ^ 2 with hf_def
  have hf : ContDiff ℝ ∞ f := N.contDiff_curve.norm_sq ℝ
  have hfp : Periodic f 1 := fun t => by simp [f, N.periodic_curve t]
  have hpun : {t ∈ Icc (0 : ℝ) 1 | ‖M.curve t‖ = 1}.Finite := by
    refine (isCompact_Icc.inter_right
      (isClosed_eq M.contDiff_curve.continuous.norm continuous_const)).finite ?_
    rw [isDiscrete_iff_nhdsNE]
    intro t hts
    have hd : HasDerivAt (fun u => ‖M.curve u‖ ^ 2) (2 * ⟪M.curve t, deriv M.curve t⟫) t :=
      (M.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq
    have hev : ∀ᶠ z in 𝓝[≠] t, ‖M.curve z‖ ^ 2 ≠ 1 := by
      have e : ‖M.curve t‖ ^ 2 = 1 := by rw [show ‖M.curve t‖ = 1 from hts.2, one_pow]
      simpa [e] using hd.eventually_ne (c := 1) (mul_ne_zero two_ne_zero (ht t hts.2))
    refine Filter.empty_mem_iff_bot.1 (Filter.mem_inf_iff.2
      ⟨_, hev, _, Filter.mem_principal_self _, ?_⟩)
    exact (eq_empty_of_forall_notMem fun z hz => hz.1 (by
      rw [show ‖M.curve z‖ = 1 from hz.2.2, one_pow])).symm
  set V : Set ℝ := radialHeight φ '' sphereCritical (radialHeight φ) ∪
    f '' ({t ∈ Icc (0 : ℝ) 1 | deriv f t = 0} ∪ {t ∈ Icc (0 : ℝ) 1 | ‖M.curve t‖ = 1})
  have hV : V.Finite :=
    ((h.morse.finite_sphereCritical (contDiff_radialHeight φ)).image _).union
      (((h.knot.simple.finite_critical hf 0 1).union hpun).image _)
  have hlu2 : l ^ 2 < u ^ 2 := pow_lt_pow_left₀ hlu hl.le two_ne_zero
  obtain ⟨c, hc⟩ := ((Ioo_infinite hlu2).sdiff hV).nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hV.isClosed) c hc
  rw [Real.ball_eq_Ioo] at hball
  have hsub : Icc c (c + δ / 2) ⊆ Ioo (l ^ 2) (u ^ 2) \ V := fun z hz =>
    hball ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hc0 : l ^ 2 < c := hc.1.1
  have hcb : c + δ / 2 < u ^ 2 := (hsub ⟨by linarith, le_rfl⟩).1.2
  have hnot : ∀ w : ℝ, 0 ≤ w → w ∈ Icc (√c) (√(c + δ / 2)) → w ^ 2 ∉ V := fun w hw0 hw => by
    refine (hsub ⟨?_, ?_⟩).2
    · exact (Real.sqrt_le_left hw0).1 hw.1
    · exact (Real.le_sqrt hw0 (by nlinarith)).1 hw.2
  refine ⟨√c, √(c + δ / 2), (Real.lt_sqrt hl.le).2 hc0,
    Real.sqrt_lt_sqrt (by nlinarith) (by linarith),
    (Real.sqrt_lt' (hl.trans hlu)).2 hcb, fun y hy h0 => ?_, fun t hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (insideFun_eq_zero_iff φ).1 h0
    refine exists_fderiv_insideFun_ne_zero (by simpa using hz) fun hzc => ?_
    exact hnot _ (norm_nonneg _) hy (Or.inl ⟨z, hzc, rfl⟩)
  · have hmem := hnot _ (norm_nonneg _) hy
    have key : ∀ t' ∈ Icc (0 : ℝ) 1, f t' = f t →
        ¬ (deriv f t' = 0 ∨ ‖M.curve t'‖ = 1) := fun t' ht' he hor =>
      hmem (Or.inr ⟨t', hor.imp (⟨ht', ·⟩) (⟨ht', ·⟩), he⟩)
    have hred : f (Int.fract t) = f t ∧ deriv f (Int.fract t) = deriv f t ∧
        M.curve (Int.fract t) = M.curve t := by
      have e : ∀ {X : Type} {g : ℝ → X}, Periodic g 1 → g (Int.fract t) = g t := fun {X g} hg => by
        have := hg.int_mul ⌊t⌋ (Int.fract t)
        rw [mul_one, Int.fract_add_floor] at this
        exact this.symm
      refine ⟨e hfp, e fun z => ?_, e M.periodic_curve⟩
      rw [← deriv_comp_add_const, show (fun w => f (w + 1)) = f from funext hfp]
    have hd : deriv f t = 2 * ⟪N.curve t, deriv N.curve t⟫ :=
      ((N.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq).deriv
    have hk := key (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hred.1
    refine ⟨fun h0 => hk (Or.inl ?_), fun h0 => hk (Or.inr ?_)⟩
    · rw [hred.2.1, hd, h0, mul_zero]
    · obtain ⟨z, hz, he⟩ := (insideFun_eq_zero_iff φ).1 h0
      rw [hred.2.2]
      rw [show N.curve t = φ.toFun 1 (M.curve t) from rfl] at he
      rw [← φ.injective_at 1 he]
      simpa using hz

/-- Every unit vector is turned to the downward one by an isotopy through norm preserving maps
that ends at a linear map. -/
theorem exists_turn_down {v : E} (hv : ‖v‖ = 1) :
    ∃ R : AmbientIsotopy, (∀ t x, ‖R.toFun t x‖ = ‖x‖) ∧
      (∀ (r : ℝ) x, R.toFun 1 (r • x) = r • R.toFun 1 x) ∧
      R.toFun 1 v = -(EuclideanSpace.single 2 1) := by
  set w : ℂ := ⟨v 2, v 1⟩ with hw
  obtain ⟨a, ha⟩ : ∃ a, cos a * v 1 - sin a * v 2 = 0 := by
    rcases eq_or_ne w 0 with h0 | h0
    · exact ⟨0, by simpa [hw] using congrArg Complex.im h0⟩
    · exact ⟨w.arg, by rw [Complex.cos_arg h0, Complex.sin_arg, hw]; ring⟩
  set c := sin a * v 1 + cos a * v 2 with hc
  set z : ℂ := ⟨-c, v 0⟩ with hz
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← Tie.norm_sq_coords, hv, one_pow]
  have hzn : ‖z‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply, hz, one_pow, hc]
    linear_combination hsum + (v 1 ^ 2 + v 2 ^ 2) * sin_sq_add_cos_sq a
      - (cos a * v 1 - sin a * v 2) * ha
  refine ⟨(CapMoves.rotate a).trans (Knot.rollY z.arg), fun t p => ?_, fun r p => ?_, ?_⟩
  · refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Tie.norm_sq_coords, Tie.norm_sq_coords]
    simp [AmbientIsotopy.trans, CapMoves.rotate, Knot.rollY, AmbientIsotopy.ofFlow]
    linear_combination ((p 0) ^ 2 + (sin (a * t) * p 1 + cos (a * t) * p 2) ^ 2) *
        sin_sq_add_cos_sq (z.arg * t) +
      ((p 1) ^ 2 + (p 2) ^ 2) * sin_sq_add_cos_sq (a * t)
  · show (Knot.rollY z.arg).toFun 1 ((CapMoves.rotate a).toFun 1 (r • p)) =
      r • (Knot.rollY z.arg).toFun 1 ((CapMoves.rotate a).toFun 1 p)
    ext i
    fin_cases i <;> simp [Knot.rollY_apply, CapMoves.rotate_apply] <;> ring
  · show (Knot.rollY z.arg).toFun 1 ((CapMoves.rotate a).toFun 1 v) = _
    have hz0 : z ≠ 0 := fun e => by simp [e] at hzn
    have hC : cos z.arg = -c := by rw [Complex.cos_arg hz0, hzn, div_one]
    have hS : sin z.arg = v 0 := by rw [Complex.sin_arg, hzn, div_one]
    rw [Knot.rollY_apply, CapMoves.rotate_apply]
    ext i
    fin_cases i <;> simp [ha, ← hc, hC, hS]
    · ring
    · linear_combination -hsum + (cos a * v 1 - sin a * v 2) * ha
        - (v 1 ^ 2 + v 2 ^ 2) * sin_sq_add_cos_sq a + c * hc - c * hc

end Canon.BridgeSphere

end
