/-
A tube re-parametrised by a move of the collar of its boundary torus.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Manifold3.TunnelFilling.CollarMove
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.LeftInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Moving the collar of a tube

The coordinates `q` of a collar of the boundary torus of a solid torus `ℝ × ℂ` give the point
`(q₀, exp (-q₂ + i q₁))`.  A collar move, read in them, is a diffeomorphism of the solid torus
which is the identity near its core, and a tube composed with it is a tube of the same knot with
the same closed solid torus.

## Main results

* `Manifold3.TunnelFilling.collarPoint`: the point with given collar coordinates.
* `Manifold3.TunnelFilling.exists_tube_move`: the moved tube.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold3.TunnelFilling

/-- The point of the solid torus with collar coordinates `q`. -/
def collarPoint (q : E3) : ℝ × ℂ :=
  (q 0, Complex.exp ((-q 2 : ℝ) + (q 1 : ℝ) * Complex.I))

/-- The collar coordinates of a point off the core, with angle in `(-π, π]`. -/
def collarLift (p : ℝ × ℂ) : E3 := WithLp.toLp 2 ![p.1, Complex.arg p.2, -Real.log ‖p.2‖]

/-- Points with collar coordinates are off the core. -/
theorem collarPoint_snd_ne_zero (q : E3) : (collarPoint q).2 ≠ 0 := Complex.exp_ne_zero _

/-- The distance from the core of a point with given collar coordinates. -/
theorem norm_collarPoint_snd (q : E3) : ‖(collarPoint q).2‖ = Real.exp (-q 2) := by
  simp [collarPoint, Complex.norm_exp]

/-- A point lies in the closed solid torus exactly when its third collar coordinate is
nonnegative. -/
theorem norm_collarPoint_snd_le_one_iff (q : E3) : ‖(collarPoint q).2‖ ≤ 1 ↔ 0 ≤ q 2 := by
  rw [norm_collarPoint_snd, Real.exp_le_one_iff, neg_nonpos]

/-- The collar coordinates of a point off the core give the point back. -/
theorem collarPoint_collarLift {p : ℝ × ℂ} (hp : p.2 ≠ 0) : collarPoint (collarLift p) = p := by
  refine Prod.ext (by simp [collarPoint, collarLift]) ?_
  simp only [collarPoint, collarLift, Matrix.cons_val_one, Matrix.cons_val_two, neg_neg,
    Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hp)]
  exact Complex.norm_mul_exp_arg_mul_I _

/-- Translations of the collar coordinates translate the point along the core. -/
theorem collarPoint_add_latticeVec (q : E3) (m n : ℤ) :
    collarPoint (q + latticeVec m n) = collarPoint q + (2 * Real.pi * m, 0) := by
  refine Prod.ext (by simp [collarPoint]) ?_
  simp only [collarPoint, PiLp.add_apply, latticeVec_one, latticeVec_two, add_zero, Prod.snd_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- Collar coordinates are unique up to a translation along the meridian. -/
theorem eq_add_latticeVec_of_collarPoint_eq {q q' : E3} (h : collarPoint q = collarPoint q') :
    ∃ n : ℤ, q = q' + latticeVec 0 n := by
  obtain ⟨h0, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp at hre him
  refine ⟨n, ?_⟩
  ext i
  fin_cases i
  · simpa [collarPoint] using h0
  · simp
    linarith
  · simp
    linarith

/-- The point with given collar coordinates depends smoothly on them. -/
theorem contDiff_collarPoint : ContDiff ℝ ∞ collarPoint := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (hc 0).prodMk ((((Complex.ofRealCLM.contDiff.comp (hc 2).neg).add
    ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul contDiff_const))).cexp)

/-- Off the core, collar coordinates are given by a smooth map near each point. -/
theorem exists_contDiffAt_collarPoint_eq {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ∃ L : ℝ × ℂ → E3, ContDiffAt ℝ ∞ L p ∧ L p = collarLift p ∧
      ∀ᶠ x in 𝓝 p, collarPoint (L x) = x := by
  -- a branch of the logarithm at `p.2`
  refine ⟨fun x => WithLp.toLp 2 ![x.1, (Complex.log (x.2 / p.2)).im + Complex.arg p.2,
    -((Complex.log (x.2 / p.2)).re + Real.log ‖p.2‖)], ?_, ?_, ?_⟩
  · have hlog : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => Complex.log (x.2 / p.2)) p :=
      ((Complex.contDiffAt_log (n := ∞) (by simp [div_self hp])).restrict_scalars ℝ).comp p
        (contDiffAt_snd.div_const _)
    rw [contDiffAt_piLp]
    intro i
    fin_cases i
    · exact contDiffAt_fst
    · exact (Complex.imCLM.contDiff.contDiffAt.comp p hlog).add contDiffAt_const
    · exact ((Complex.reCLM.contDiff.contDiffAt.comp p hlog).add contDiffAt_const).neg
  · simp [collarLift, div_self hp]
  · filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with x hx
    refine Prod.ext rfl ?_
    show Complex.exp _ = x.2
    have h1 := Complex.exp_log (div_ne_zero hx hp)
    have h2 : Complex.exp ((Real.log ‖p.2‖ : ℝ) + (Complex.arg p.2 : ℝ) * Complex.I) = p.2 := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hp)]
      exact Complex.norm_mul_exp_arg_mul_I _
    calc Complex.exp _ = Complex.exp (Complex.log (x.2 / p.2) +
          ((Real.log ‖p.2‖ : ℝ) + (Complex.arg p.2 : ℝ) * Complex.I)) := by
          congr 1
          simp [Complex.ext_iff]
      _ = x.2 := by rw [Complex.exp_add, h1, h2, div_mul_cancel₀ _ hp]

/-- The differential of the collar coordinates is bijective. -/
theorem bijective_fderiv_collarPoint (q : E3) : Bijective (fderiv ℝ collarPoint q) := by
  obtain ⟨L, hL, hLp, hLe⟩ := exists_contDiffAt_collarPoint_eq (collarPoint_snd_ne_zero q)
  have hLq : collarPoint (L (collarPoint q)) = collarPoint q := hLe.self_of_nhds
  obtain ⟨n, hn⟩ := eq_add_latticeVec_of_collarPoint_eq hLq
  have hd : HasFDerivAt (collarPoint ∘ L) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (collarPoint q) :=
    (hasFDerivAt_id _).congr_of_eventuallyEq hLe
  have hdc : Differentiable ℝ collarPoint := contDiff_collarPoint.differentiable (by simp)
  have hcomp : (fderiv ℝ collarPoint (L (collarPoint q))).comp (fderiv ℝ L (collarPoint q)) =
      ContinuousLinearMap.id ℝ (ℝ × ℂ) :=
    ((hdc _).hasFDerivAt.comp _ (hL.differentiableAt (by simp)).hasFDerivAt).unique hd
  have hsurj : Surjective (fderiv ℝ collarPoint (L (collarPoint q))) := fun v =>
    ⟨fderiv ℝ L (collarPoint q) v, by
      rw [← ContinuousLinearMap.comp_apply, hcomp]; rfl⟩
  have hshift : fderiv ℝ collarPoint (q + latticeVec 0 n) = fderiv ℝ collarPoint q := by
    rw [← fderiv_comp_add_right (latticeVec 0 n)]
    congr 1
    funext x
    simp [collarPoint_add_latticeVec]
  rw [hn, hshift] at hsurj
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ collarPoint q).toLinearMap)
    (by rw [finrank_real_prod_complex, finrank_euclideanSpace_fin])).2 hsurj, hsurj⟩

/-- A collar move, read as a self-map of the solid torus. -/
def discMove (D : E3 → E3) (p : ℝ × ℂ) : ℝ × ℂ :=
  open Classical in if p.2 = 0 then p else collarPoint (D (collarLift p))

variable {D : E3 → E3}

/-- A moved point has the moved collar coordinates. -/
theorem discMove_collarPoint (hD : IsCollarMove D) (q : E3) :
    discMove D (collarPoint q) = collarPoint (D q) := by
  rw [discMove, if_neg (collarPoint_snd_ne_zero q)]
  obtain ⟨n, hn⟩ := eq_add_latticeVec_of_collarPoint_eq
    (collarPoint_collarLift (collarPoint_snd_ne_zero q))
  rw [hn, hD.map_add, collarPoint_add_latticeVec]
  simp

/-- Near the core the moved map is the identity. -/
theorem discMove_eq_self (hD : IsCollarMove D) {p : ℝ × ℂ}
    (hp : ‖p.2‖ ≤ Real.exp (-(1 / 2))) : discMove D p = p := by
  by_cases h : p.2 = 0
  · rw [discMove, if_pos h]
  · conv_lhs => rw [← collarPoint_collarLift h]
    rw [discMove_collarPoint hD, hD.eq_self, collarPoint_collarLift h]
    refine le_trans ?_ (le_abs_self _)
    have := Real.log_le_log (norm_pos_iff.2 h) hp
    rw [Real.log_exp] at this
    simp [collarLift]
    linarith

/-- The moved map is smooth. -/
theorem contDiff_discMove (hD : IsCollarMove D) : ContDiff ℝ ∞ (discMove D) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_ge ‖p.2‖ (Real.exp (-(1 / 2))) with hp | hp
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_snd.norm) continuous_const).mem_nhds hp] with x hx
    exact discMove_eq_self hD (le_of_lt hx)
  · have hp0 : p.2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hp)
    obtain ⟨L, hL, -, hLe⟩ := exists_contDiffAt_collarPoint_eq hp0
    refine (contDiff_collarPoint.contDiffAt.comp p
      (hD.contDiff.contDiffAt.comp p hL)).congr_of_eventuallyEq ?_
    filter_upwards [hLe] with x hx
    conv_lhs => rw [← hx]
    exact discMove_collarPoint hD _

/-- Inverse moves give inverse maps. -/
theorem discMove_discMove {K : E3 → E3} (hD : IsCollarMove D) (hK : IsCollarMove K)
    (h : LeftInverse K D) (p : ℝ × ℂ) : discMove K (discMove D p) = p := by
  by_cases h0 : p.2 = 0
  · simp [discMove, h0]
  · conv_lhs => rw [← collarPoint_collarLift h0]
    rw [discMove_collarPoint hD, discMove_collarPoint hK, h, collarPoint_collarLift h0]

/-- The moved map commutes with the translations along the core. -/
theorem discMove_add (hD : IsCollarMove D) (t : ℝ) (w : ℂ) (k : ℤ) :
    discMove D (t + k * (2 * Real.pi), w) =
      discMove D (t, w) + (k * (2 * Real.pi), 0) := by
  by_cases h : w = 0
  · simp [discMove, h]
  · have h1 := collarPoint_collarLift (p := (t, w)) h
    have h2 : (t + k * (2 * Real.pi), w) = collarPoint (collarLift (t, w) + latticeVec k 0) := by
      rw [collarPoint_add_latticeVec, h1]
      simp [mul_comm]
    rw [h2, discMove_collarPoint hD, hD.map_add, collarPoint_add_latticeVec,
      ← discMove_collarPoint hD, h1]
    simp [mul_comm]

/-- The moved map preserves the closed solid torus. -/
theorem norm_discMove_snd_le_one_iff (hD : IsCollarMove D) (p : ℝ × ℂ) :
    ‖(discMove D p).2‖ ≤ 1 ↔ ‖p.2‖ ≤ 1 := by
  by_cases h : p.2 = 0
  · simp [discMove, h]
  · rw [← collarPoint_collarLift h, discMove_collarPoint hD, norm_collarPoint_snd_le_one_iff,
      norm_collarPoint_snd_le_one_iff, hD.nonneg_iff]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {K : Knot.Link (𝓡 3) M 1}

/-- **The moved tube.**  A tube of a knot composed with a collar move is a tube of the same knot
with the same closed solid torus. -/
theorem exists_tube_move (T : Knot.Tube K) (hD : IsCollarMove D) :
    ∃ T' : Knot.Tube K, T'.closedTube = T.closedTube ∧
      (∀ p, T' 0 p = T 0 (discMove D p)) ∧
      ∀ q, T' 0 (collarPoint q) = T 0 (collarPoint (D q)) := by
  obtain ⟨E, hE, l, r⟩ := hD.exists_symm
  have hΔ := contDiff_discMove hD
  have hΔ' := contDiff_discMove hE
  have hinv := discMove_discMove hD hE l
  have hinv' := discMove_discMove hE hD r
  refine ⟨{
    toFun := fun i p => T i (discMove D p)
    contMDiff' := fun i => ?_
    periodic' := fun i t w => ?_
    mfderiv_injective' := fun i p => ?_
    injective' := fun i j s t w w' h => ?_
    core' := fun i t => ?_ }, ?_, fun p => rfl, fun q => ?_⟩
  · have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => T i (discMove D p) :=
      ContMDiff.comp (g := T i) (f := discMove D) (T.contMDiff_self i) hΔ.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · have h := discMove_add hD t w 1
    simp only [Int.cast_one, one_mul] at h
    rw [h, show discMove D (t, w) + (2 * Real.pi, 0) =
      ((discMove D (t, w)).1 + 2 * Real.pi, (discMove D (t, w)).2) by simp [Prod.ext_iff]]
    exact T.periodic i _ _
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (discMove D) p) :=
      Manifold.bijective_mfderiv_of_leftInverse ((hΔ.contMDiff.mdifferentiable (by simp)) p)
        ((hΔ'.contMDiff.mdifferentiable (by simp)) _) (Eventually.of_forall hinv) rfl
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ discMove D) p)
    rw [mfderiv_comp p (((T.contMDiff_self i).mdifferentiable (by simp)) _)
      ((hΔ.contMDiff.mdifferentiable (by simp)) p)]
    exact (T.mfderiv_self_injective i _).comp hb.injective
  · obtain ⟨hij, hw, k, hk⟩ := T.injective (s := (discMove D (s, w)).1)
      (w := (discMove D (s, w)).2) (t := (discMove D (t, w')).1) (w' := (discMove D (t, w')).2) h
    have he : discMove D (s, w) = discMove D (t + k * (2 * Real.pi), w') := by
      rw [discMove_add hD]
      refine Prod.ext ?_ ?_
      · simp
        linarith
      · simp [hw]
    have h1 := congrArg (discMove E) he
    rw [hinv, hinv, Prod.mk.injEq] at h1
    exact ⟨hij, h1.2, k, by linarith⟩
  · rw [discMove, if_pos rfl]
    exact T.core i t
  · simp only [Knot.Tube.closedTube]
    refine iUnion_congr fun i => ?_
    ext x
    simp only [mem_image, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨discMove D p, (norm_discMove_snd_le_one_iff hD p).2 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨discMove E p, (norm_discMove_snd_le_one_iff hE p).2 hp, by
        show T i (discMove D (discMove E p)) = T i p
        rw [hinv']⟩
  · show T 0 (discMove D (collarPoint q)) = _
    rw [discMove_collarPoint hD]

end Manifold3.TunnelFilling
