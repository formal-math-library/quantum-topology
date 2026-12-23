/-
Curves of solutions of semilinear flows, in every order of a scale.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Convergence
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.Diagram.RegularHomotopy
import Canon.Lemmas.RefinedNotions.StableManifolds.LinePrimitive
import Canon.Lemmas.RefinedNotions.StableManifolds.SolutionCurve
import Canon.Lemmas.RefinedNotions.StableManifolds.SolutionOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity

/-!
# Curves of paths of smooth vectors

Let `v` be a flow line of a semilinear flow with an action of the circle, between two hyperbolic
points.  If the linearised equation along `v` is onto, then every bounded solution of it, whose
right side `f` has compact support, is the velocity of a curve of paths, up to a motion along the
circles.  The paths are solutions where `f` is zero, and they converge exponentially in every order
of the scale.

The norm of `J x` is a radius.  If the flow preserves the points with the radius `1` and `f` is
tangent to them, then a part of the right side along the radius can be removed, so that the curve
consists of such points.

## Main definitions

* `RefinedNotions.removeRadius J i δ x z`: the vector `x` without `δ` times its part along the radius.
* `RefinedNotions.curveTerm J i j δ N`: the term of order zero of the equation of the curve.

## Main results

* `RefinedNotions.exists_turnedCurve`: the curve, where the equation is made stable along the circles.
* `RefinedNotions.exists_sectionCurve`: **curves of solutions**.
-/

open Filter Function Set Topology
open FarTopology.InstantonClosed.Cylinder
open SemilinearFlow
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace RefinedNotions

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- The vector `x` without `δ` times its part along the radius at `z`, which is the norm of
`J (j z)`. -/
def removeRadius (J j : H →L[ℝ] H) (δ : ℝ) (x z : H) : H :=
  x + (δ * ⟪J (j x), J (j z)⟫ / ‖J (j z)‖ ^ 2) • J (J z)

/-- The term of order zero of an equation with an action of the circle, made stable along the
circles by the vector `p.1.1.1`, with the right side `p.1.2` times `p.1.1.2`. -/
def curveTerm (J i j : H →L[ℝ] H) (δ : ℝ) (N : H → H) (p : ((H × H) × ℝ) × H) : H :=
  N p.2 + ⟪p.1.1.1, i p.2⟫ • J p.2 - p.1.2 • removeRadius J j δ p.1.1.2 p.2

section Term

variable {J i j : H →L[ℝ] H} {δ : ℝ} {N : H → H} {U : Set H} (hN : ContDiffOn ℝ ∞ N U)
  (hU : ∀ x ∈ U, J (j x) ≠ 0)

include hU in
private theorem contDiffOn_removeRadius :
    ContDiffOn ℝ ∞ (fun p : H × H => removeRadius J j δ p.1 p.2) (univ ×ˢ U) := by
  have h1 : ContDiff ℝ ∞ fun p : H × H => J (j p.2) := (J ∘L j).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : H × H => J (j p.1) := (J ∘L j).contDiff.comp contDiff_fst
  refine contDiff_fst.contDiffOn.add (((contDiff_const.mul (h2.inner ℝ h1)).contDiffOn.div
    (h1.norm_sq ℝ).contDiffOn fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.2 (hU _ hp.2))).smul
      ((J ∘L J).contDiff.comp contDiff_snd).contDiffOn)

include hN hU in
/-- The term is smooth where the radius is not zero. -/
private theorem contDiffOn_curveTerm : ContDiffOn ℝ ∞ (curveTerm J i j δ N) (univ ×ˢ U) := by
  refine ((hN.comp contDiffOn_snd fun p hp => hp.2).add
    (ContDiff.contDiffOn (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).inner ℝ
      (i.contDiff.comp contDiff_snd)).smul (J.contDiff.comp contDiff_snd)))).sub
        ((contDiff_snd.comp contDiff_fst).contDiffOn.smul ((contDiffOn_removeRadius hU).comp
          (f := fun p : ((H × H) × ℝ) × H => (p.1.1.2, p.2)) ?_ fun p hp => ⟨mem_univ _, hp.2⟩))
  exact ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn

include hN hU in
/-- The linearised term. -/
private theorem fderiv_curveTerm (hUo : IsOpen U) {z : H} (hz : z ∈ U) (g : H) (σ : ℝ) (v : H)
    (hJ : IsCircleAction b lam J) :
    fderiv ℝ (curveTerm J (.id ℝ H) j δ N) (((J z, g), 0), z) ((0, σ), v) =
      linearTerm J N z v - σ • removeRadius J j δ g z := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 : HasDerivAt (fun t : ℝ => t * σ) σ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const σ
  have h0 : z + (0 : ℝ) • v = z := by simp
  have h3 : DifferentiableAt ℝ N (z + (0 : ℝ) • v) := by
    rw [h0]
    exact (hN.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hz)
  have hUo' {E : Type _} [TopologicalSpace E] (g : E) : univ ×ˢ U ∈ 𝓝 (g, z + (0 : ℝ) • v) :=
    (isOpen_univ.prod hUo).mem_nhds ⟨mem_univ _, by rwa [h0]⟩
  have h4 := ((contDiffOn_removeRadius (δ := δ) hU).differentiableOn (by simp)).differentiableAt
    (hUo' g)
  have h5 := ((contDiffOn_curveTerm (i := .id ℝ H) (δ := δ) hN hU).differentiableOn
    (by simp)).differentiableAt (hUo' ((J z, g), (0 : ℝ) * σ))
  have h6 := h5.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_const (0 : ℝ) (J z, g)).prodMk h2).prodMk h1)
  have h7 := ((h3.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).add
    (((innerSL ℝ (J z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).smul
      (J.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1))).sub (h2.smul
        (h4.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) g).prodMk h1)))
  have h8 := h6.unique h7
  simp only [zero_mul, zero_smul, add_zero, comp_apply, innerSL_apply_apply, hJ.inner_self]
    at h8
  rw [h8]
  simp [linearTerm]

end Term

section Scale

open UniformSpace
open FurtherProofs.InstantonKnot (HasSmoothCore norm_embed_sq_le)
open SpectralFlow (SolvableOperator)

variable {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}
  {J : Completion S →L[ℝ] Completion S} {N : ℕ → Completion S → Completion S}

/-- The order `n` of a decaying path which is bounded in the order `2 n`. -/
private theorem norm_embed_le_exp {n : ℕ} {u : S} {A B μ t : ℝ} (hA : ‖u‖ ≤ A * Real.exp (-μ * |t|))
    (hB : ‖hT.embed (2 * n) u‖ ≤ B) : ‖hT.embed n u‖ ≤ √(A * B) * Real.exp (-(μ / 2) * |t|) := by
  have h1 := (norm_embed_sq_le (hT := hT) n u).trans
    (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))
  have h2 : A * Real.exp (-μ * |t|) * B = A * B * Real.exp (-(μ / 2) * |t|) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h2] at h1
  refine (Real.le_sqrt_of_sq_le h1).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- **Curves of solutions** with the velocity `w`, where the equation is made stable along the
circles.  The right side of the solution `V r` is `κ r` times that of `w`. -/
theorem exists_turnedCurve (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hc : HasSmoothCore hT) (h : IsScaleField hT b lam {x | J x ≠ 0} N)
    (hJ : IsCircleAction b lam J) (hJR : ∀ x, J (hT.inclusion x) = hT.inclusion (J x))
    {v : ℝ → S} {x x' : Completion S}
    (hy : IsFlowLine b lam (N 0) x x' fun t => hT.embed 2 (v t))
    (hyU : ∀ t, J (hT.embed 2 (v t)) ≠ 0)
    (hx : IsHyperbolicAt b lam J (N 0) x) (hx' : IsHyperbolicAt b lam J (N 0) x')
    (hs : ∀ g : ℝ →ᵇ Completion S, ∃ w : ℝ →ᵇ Completion S,
      IsLinearSolution b lam J (N 0) (fun t => hT.embed 2 (v t)) g w)
    {f : ℝ → S} (hf : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t)) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → f t = 0) {δ : ℝ}
    (hδ : δ = 0 ∨ ∀ t, ⟪J (f t), J (v t)⟫ = 0) {w : ℝ →ᵇ Completion S}
    (hw : IsLinearSolution b lam J (N 0) (fun t => hT.embed 2 (v t)) (fun t => hT.embed 2 (f t))
      w) :
    ∃ (κ : ℝ → ℝ) (V : ℝ → ℝ → S), V 0 = v ∧
      (∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (V p.1 p.2)) ∧
      (∀ t, HasDerivAt (fun r => hT.embed 2 (V r t)) (w t) 0) ∧
      (∀ r t, J (hT.embed 2 (V r t)) ≠ 0) ∧
      (∀ r, IsSolution b lam (fun t => -curveTerm J (.id ℝ _) (hT.inclusion ^ 2) δ (N 0)
        (((J (hT.embed 2 (v t)), hT.embed 2 (f t)), κ r), hT.embed 2 (V r t)))
          fun t => hT.embed 2 (V r t)) ∧
      ∃ μ > 0, ∀ r n, ∃ C, ∀ t, ‖hT.embed n (V r t - v t)‖ ≤ C * Real.exp (-μ * |t|) := by
  have hUR (n : ℕ) (x : Completion S) (hx : J x ≠ 0) : J ((hT.inclusion ^ n) x) ≠ 0 := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (h.inclusion_mem_iff _).2 ih
  have hJn (n : ℕ) (x : Completion S) : J ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (J x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hJR, ih]
  have hvb := h.isBddFieldPath hy hyU hx.2.1 hx'.2.1
  have hfb (n j : ℕ) : IsBddSmooth j fun t => hT.embed n (f t) :=
    isBddSmooth_of_hasCompactSupport (hf n) (.intro (isCompact_Icc (a := -R) (b := R))
      fun t ht => by
        rw [hR t (not_lt.1 fun h => ht ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩), map_zero]) j
  have hfl (n : ℕ) {l : Filter ℝ} (hl : ∀ᶠ t in l, R ≤ |t|) :
      Tendsto (fun t => hT.embed n (f t)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hl.mono fun t ht => by simp [hR t ht])
  have hl₀ : ∀ᶠ t : ℝ in atBot, R ≤ |t| := tendsto_abs_atBot_atTop.eventually_ge_atTop R
  have hl₁ : ∀ᶠ t : ℝ in atTop, R ≤ |t| := tendsto_abs_atTop_atTop.eventually_ge_atTop R
  have he (n j : ℕ) : IsBddSmooth j fun t => (J (hT.embed 2 (v t)), hT.embed (2 + n) (f t)) := by
    simpa using ((hvb 2 j).map (.inl ℝ _ (Completion S) ∘L J)).add
      ((hfb (2 + n) j).map (.inr ℝ (Completion S) _))
  choose C hC using fun n => (he n 0).exists_bound
  let e (n : ℕ) : ℝ →ᵇ Completion S × Completion S :=
    .ofNormedAddCommGroup _ (he n 0).continuous (C n) (hC n)
  obtain ⟨C', hC'⟩ := (hvb 2 0).exists_bound
  let z₀ : ℝ →ᵇ Completion S := .ofNormedAddCommGroup _ hy.continuous C' hC'
  have hN := h.contDiffOn 0
  have hcongr {f g v : ℝ → Completion S} (h : IsSolution b lam f v) (hfg : ∀ t, f t = g t) :
      IsSolution b lam g v := funext hfg ▸ h
  have hd {x : Completion S} (hx : J x ≠ 0) (g : Completion S) (σ : ℝ) (u : Completion S) :
      fderiv ℝ (curveTerm J (.id ℝ _) (hT.inclusion ^ 2) δ (N 0)) (((J x, g), 0), x) ((0, σ), u) =
        linearTerm J (N 0) x u - σ • removeRadius J (hT.inclusion ^ 2) δ g x :=
    fderiv_curveTerm hN (hUR 2) h.isOpen hx g σ u hJ
  have hB {x : Completion S} (hx : J x ≠ 0) :
      fderiv ℝ (curveTerm J (.id ℝ _) (hT.inclusion ^ 2) δ (N 0)) (((J x, 0), 0), x) ∘L
        .inr ℝ ((Completion S × Completion S) × ℝ) (Completion S) = linearTerm J (N 0) x :=
    ContinuousLinearMap.ext fun u => (hd hx 0 0 u).trans (by simp)
  obtain ⟨κ, Z, hκ, hκ0, hZ0, hZw, μ, hμ, hZ⟩ := exists_solutionCurve (b := b) hfin
    (O := univ ×ˢ {x | J x ≠ 0}) (isOpen_univ.prod h.isOpen)
    (contDiffOn_curveTerm (i := .id ℝ _) (j := hT.inclusion ^ 2) (δ := δ) hN (hUR 2))
    (e := e 0) (he 0) (e₀ := (J x, 0)) (e₁ := (J x', 0))
    (((J.continuous.tendsto _).comp hy.tendsto_atBot).prodMk_nhds (hfl 2 hl₀))
    (((J.continuous.tendsto _).comp hy.tendsto_atTop).prodMk_nhds (hfl 2 hl₁)) (R := R)
    (fun t ht s z => by
      have h1 : e 0 t = (J (hT.embed 2 (v t)), 0) := by
        simp [e, hR t ht]
      simp [h1, curveTerm, removeRadius]) (z₀ := z₀)
    (hcongr hy.isSolution fun t => by simp [curveTerm, e, z₀, hJ.inner_self])
    (fun t => ⟨mem_univ _, hyU t⟩) hy.tendsto_atBot hy.tendsto_atTop ⟨mem_univ _, hx.2.1⟩
    ⟨mem_univ _, hx'.2.1⟩ (by
      rw [hB hx.2.1]
      exact hx.2.2) (by
      rw [hB hx'.2.1]
      exact hx'.2.2) (fun g => by
      obtain ⟨w, hw⟩ := hs g
      exact ⟨w, hcongr hw fun t =>
        congrArg (g t - ·) ((hd (hyU t) _ 0 (w t)).trans (by simp)).symm⟩) (w := w)
    (hcongr hw fun t => by
      refine Eq.trans ?_ (congrArg Neg.neg (hd (hyU t) _ 1 (w t))).symm
      have h1 : removeRadius J (hT.inclusion ^ 2) δ (hT.embed 2 (f t)) (hT.embed 2 (v t)) =
          hT.embed 2 (f t) := by
        rcases hδ with rfl | hδ
        · simp [removeRadius]
        · rw [removeRadius, inclusion_pow_embed_self, inclusion_pow_embed_self, hδ]
          simp
      rw [h1, one_smul, neg_sub])
  obtain ⟨ρ, c, hc0, hρR, hρ⟩ := exists_inner_inclusion_basis (hT := hT) h.exists_eigenvector
  have hz₀ : Tendsto z₀ atBot (𝓝 x) := hy.tendsto_atBot
  have hz₁ : Tendsto z₀ atTop (𝓝 x') := hy.tendsto_atTop
  have hlim (r : ℝ) := tendsto_of_isBigO_exp (z := fun t => Z r t - z₀ t) hμ (x := 0) (x' := 0)
    (by simpa using (hZ r).2.2.2.1) (by simpa using (hZ r).2.2.2.2)
  choose Z' hZ' hZs using exists_solutionCurve_order hρR hc0 hρ h.isOpen h.inclusion_mem_iff
    (f := fun n => curveTerm J (hT.inclusion ^ n) (hT.inclusion ^ (n + 2)) δ (N n))
    (fun n => contDiffOn_curveTerm (h.contDiffOn n) (hUR (n + 2))) (e := e) he
    (fun n => ⟨_, ((J.continuous.tendsto _).comp hy.tendsto_atBot).prodMk_nhds (hfl (2 + n) hl₀)⟩)
    (fun n => ⟨_, ((J.continuous.tendsto _).comp hy.tendsto_atTop).prodMk_nhds (hfl (2 + n) hl₁)⟩)
    (fun n t s x hx => by
      have h1 : e (n + 1) t = (J (hT.embed 2 (v t)), hT.embed (2 + n + 1) (f t)) := rfl
      have h2 : e n t = (J (hT.embed 2 (v t)), hT.embed (2 + n) (f t)) := rfl
      have h3 (x : Completion S) :
          (hT.inclusion ^ (n + 1 + 2)) x = (hT.inclusion ^ (n + 2)) (hT.inclusion x) := by
        rw [← mul_apply_eq_comp, ← pow_succ, add_right_comm]
      rw [h1, h2]
      simp only [curveTerm, removeRadius, map_sub, map_add, map_smul, h3, hT.inclusion_embed,
        h.inclusion_apply n hx, hJR, pow_succ _ n, mul_apply_eq_comp]) hκ (fun s => (hZ s).2.2.1)
    (fun s t => ((hZ s).2.1 t).2) (fun s => (hZ s).1)
    (fun s => ⟨x, hx.2.1, by simpa using (hlim s).1.add hz₀⟩)
    (fun s => ⟨x', hx'.2.1, by simpa using (hlim s).2.add hz₁⟩)
  -- the values are smooth vectors
  have hV (r t : ℝ) : ∃ V : S, hT.embed 2 V = Z r t := by
    obtain ⟨s, hs⟩ := hc (Z r t) fun n => ⟨Z' n r t, hZ' n r t⟩
    obtain ⟨V, hV⟩ := (hT.shiftEquiv ^ 2).surjective s
    exact ⟨V, (congrArg Completion.coe' hV).trans hs⟩
  choose V hV using hV
  have hVn (n : ℕ) (r t : ℝ) : hT.embed (2 + n) (V r t) = Z' n r t :=
    hT.injective_inclusion_pow n
      ((hT.inclusion_pow_embed 2 n (V r t)).trans ((hV r t).trans (hZ' n r t).symm))
  have hVn' (n : ℕ) (r t : ℝ) : hT.embed n (V r t) = (hT.inclusion ^ 2) (Z' n r t) := by
    rw [← hVn, add_comm, hT.inclusion_pow_embed]
  refine ⟨κ, V, funext fun t => hT.embed_injective 2 ?_, fun n => ?_, fun t => ?_, fun r t => ?_,
    fun r => ?_, μ / 2, half_pos hμ, fun r n => ?_⟩
  · rw [hV, hZ0]
    rfl
  · simp only [hVn']
    refine (hT.inclusion ^ 2).contDiff.comp (contDiff_iff_contDiffAt.2 fun p => ?_)
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => SemilinearFlow.translate (Z' n q.1) q.2)
        (p.1, p.2 - p.2) := by
      rw [sub_self]
      exact hZs n p.1
    have h2 := (BoundedContinuousFunction.evalCLM ℝ p.2).contDiff.contDiffAt.comp p
      (h1.comp (f := fun q : ℝ × ℝ => (q.1, q.2 - p.2)) p (by fun_prop))
    refine h2.congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp
  · simp only [hV]
    exact (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt 0 hZw
  · rw [hV]
    exact ((hZ r).2.1 t).2
  · simp only [hV]
    exact (hZ r).1
  · -- the order `n` lies between the orders `0` and `2 n`
    obtain ⟨C₁, h1⟩ : ∃ C, ∀ t, ‖V r t - v t‖ ≤ C * Real.exp (-μ * |t|) := by
      obtain ⟨A, hA⟩ := exists_forall_norm_le (Z r - z₀).continuous (hZ r).2.2.2.1 le_rfl
      obtain ⟨B, hB⟩ := exists_forall_norm_le (g := fun t => (Z r - z₀) (-t)) (δ := μ) (by fun_prop)
        (by simpa [comp_def] using (hZ r).2.2.2.2.comp_tendsto tendsto_neg_atTop_atBot) le_rfl
      refine ⟨‖hT.inclusion ^ 2‖ * max A B, fun t => ?_⟩
      rw [← Completion.norm_coe, ← inclusion_pow_embed_self hT 2, map_sub, hV, mul_assoc]
      refine (hT.inclusion ^ 2).le_opNorm_of_le ?_
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        exact (hA t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · rw [abs_of_nonpos ht]
        have h1 := hB (-t) (neg_nonneg.2 ht)
        rw [neg_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    obtain ⟨C₂, h2⟩ : ∃ C, ∀ t, ‖hT.embed (2 * n) (V r t - v t)‖ ≤ C := by
      obtain ⟨C₃, h3⟩ := (hvb (2 * n) 0).exists_bound
      refine ⟨‖hT.inclusion ^ 2‖ * ‖Z' (2 * n) r‖ + C₃, fun t => ?_⟩
      rw [map_sub, hVn']
      exact (norm_sub_le _ _).trans (add_le_add ((hT.inclusion ^ 2).le_opNorm_of_le
        ((Z' (2 * n) r).norm_coe_le_norm t)) (h3 t))
    exact ⟨√(C₁ * C₂), fun t => norm_embed_le_exp (h1 t) (h2 t)⟩

/-- **Curves of solutions** with the velocity `w`, up to a motion along the circles.  The path `V r`
has the right side `p`, which does not change the radius if `δ = 1`. -/
theorem exists_sectionCurve (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hc : HasSmoothCore hT) (h : IsScaleField hT b lam {x | J x ≠ 0} N)
    (hJ : IsCircleAction b lam J)
    (hJT : ∀ v : S, ∃ w : S, ∀ n, J (hT.embed n v) = hT.embed n w)
    (hNJ : ∀ θ, ∀ x, J x ≠ 0 → N 0 (rotate J θ x) = rotate J θ (N 0 x)) {v : ℝ → S} {x x' : S}
    (hy : IsFlowLine b lam (N 0) (hT.embed 2 x) (hT.embed 2 x') fun t => hT.embed 2 (v t))
    (hyU : ∀ t, J (hT.embed 2 (v t)) ≠ 0) (hx : IsHyperbolicAt b lam J (N 0) (hT.embed 2 x))
    (hx' : IsHyperbolicAt b lam J (N 0) (hT.embed 2 x'))
    (hs : ∀ g : ℝ →ᵇ Completion S, ∃ w : ℝ →ᵇ Completion S,
      IsLinearSolution b lam J (N 0) (fun t => hT.embed 2 (v t)) g w)
    {f : ℝ → S} (hf : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t)) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → f t = 0) {δ : ℝ}
    (hδ : δ = 0 ∨ ∀ t, ⟪J (f t), J (v t)⟫ = 0) {w : ℝ →ᵇ Completion S}
    (hw : IsLinearSolution b lam J (N 0) (fun t => hT.embed 2 (v t)) (fun t => hT.embed 2 (f t))
      w) :
    ∃ V : ℝ → ℝ → S, V 0 = v ∧ (∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (V p.1 p.2)) ∧
      (∀ t, HasDerivAt (fun r => hT.embed 2 (V r t)) (w t +
        (∫ τ in 0..t, ⟪J (hT.embed 2 (v τ)), w τ⟫) • J (hT.embed 2 (v t))) 0) ∧
      (∀ r t, J (hT.embed 2 (V r t)) ≠ 0) ∧
      (∀ r, ∃ p : ℝ → Completion S, IsSolution b lam (fun t => p t - N 0 (hT.embed 2 (V r t)))
        (fun t => hT.embed 2 (V r t)) ∧ (∀ t, f t = 0 → p t = 0) ∧
          (δ = 1 → ∀ t, ⟪J (V r t), J ((hT.inclusion ^ 2) (p t))⟫ = 0)) ∧
      ∃ μ > 0, ∀ r, ∃ α β : ℝ, ∀ n, ∃ C, ∀ t,
        (t ≤ 0 → ‖hT.embed n (V r t) - rotate J α (hT.embed n x)‖ ≤ C * Real.exp (μ * t)) ∧
        (0 ≤ t → ‖hT.embed n (V r t) - rotate J β (hT.embed n x')‖ ≤ C * Real.exp (-μ * t)) := by
  have hJR (x : Completion S) : J (hT.inclusion x) = hT.inclusion (J x) := by
    choose Q hQ using hJT
    exact congrArg (· x) (SolvableOperator.ext_embed (hT := hT) (m := 1)
      (f := J.comp hT.inclusion) (f' := hT.inclusion.comp J) fun v => by
        simp only [ContinuousLinearMap.comp_apply, hQ, hT.inclusion_embed])
  obtain ⟨κ, Z, hZ0, hZs, hZw, hZU, hZ, μ, hμ, hZv⟩ :=
    exists_turnedCurve hfin hc h hJ hJR hy hyU hx hx' hs hf hR hδ hw
  choose Q hQ using hJT
  -- turn the solutions back
  set a : ℝ × ℝ → ℝ := fun p => ⟪J (hT.embed 2 (v p.2)), hT.embed 2 (Z p.1 p.2)⟫
  have hvs (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (v t) := by
    simpa only [hZ0, comp_def, id_eq] using (hZs n).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk (contDiff_id (E := ℝ)))
  have ha : ContDiff ℝ ∞ a := (J.contDiff.comp ((hvs 2).comp contDiff_snd)).inner ℝ (hZs 2)
  set φ : ℝ → ℝ → ℝ := fun r t => ∫ τ in 0..t, a (r, τ)
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 p.2 :=
    Diagram.RegularHomotopy.contDiff_primitive (f := fun r τ => a (r, τ)) ha 0
  have hφd (r t : ℝ) : HasDerivAt (φ r) (a (r, t)) t :=
    ((ha.continuous.comp (by fun_prop : Continuous fun τ : ℝ => (r, τ))).integral_hasStrictDerivAt
      0 t).hasDerivAt
  set V : ℝ → ℝ → S := fun r t => Z r t + Real.sin (φ r t) • Q (Z r t) +
    (1 - Real.cos (φ r t)) • Q (Q (Z r t))
  have hV (n : ℕ) (r t : ℝ) : hT.embed n (V r t) = rotate J (φ r t) (hT.embed n (Z r t)) := by
    simp [V, rotate_apply, hQ]
  have hφ0 (t : ℝ) : φ 0 t = 0 := by
    simp [φ, a, hZ0, hJ.inner_self]
  have hJθ (θ : ℝ) {x : Completion S} (hx : J x ≠ 0) : J (rotate J θ x) ≠ 0 := by
    rwa [← hJ.rotate_comm, ← norm_ne_zero_iff, hJ.norm_rotate, norm_ne_zero_iff]
  refine ⟨V, funext fun t => hT.embed_injective 2 ?_, fun n => ?_, fun t => ?_, fun r t => ?_,
    fun r => ?_, ?_⟩
  · rw [hV, hφ0, hZ0, rotate_zero, ContinuousLinearMap.id_apply]
  · simp only [hV, rotate_apply]
    exact ((hZs n).add (hφ.sin.smul (J.contDiff.comp (hZs n)))).add
      ((contDiff_const.sub hφ.cos).smul ((J ∘L J).contDiff.comp (hZs n)))
  · have h1 : HasDerivAt (fun r => φ r t) (∫ τ in 0..t, ⟪J (hT.embed 2 (v τ)), w τ⟫) 0 :=
      hasDerivAt_primitive ha (fun τ =>
        (innerSL ℝ (J (hT.embed 2 (v τ)))).hasFDerivAt.comp_hasDerivAt 0 (hZw τ)) t
    simp only [hV, rotate_apply]
    refine (((hZw t).add (h1.sin.smul (J.hasFDerivAt.comp_hasDerivAt 0 (hZw t)))).add
      ((h1.cos.const_sub 1).smul ((J ∘L J).hasFDerivAt.comp_hasDerivAt 0 (hZw t)))).congr_deriv ?_
    simp [hφ0, hZ0]
  · rw [hV]
    exact hJθ _ (hZU r t)
  · refine ⟨fun t => κ r • rotate J (φ r t)
      (removeRadius J (hT.inclusion ^ 2) δ (hT.embed 2 (f t)) (hT.embed 2 (Z r t))), ?_,
        fun t ht => by simp [ht, removeRadius], fun h1 t => ?_⟩
    · simp only [hV]
      convert hJ.isSolution_rotate hfin (hZ r) (hφd r) using 2 with t
      rw [hNJ _ _ (hZU r t)]
      simp only [curveTerm, map_neg, map_sub, map_add, map_smul, hJ.rotate_comm,
        ContinuousLinearMap.id_apply, a]
      abel
    · have h2 (x : Completion S) : J ((hT.inclusion ^ 2) x) = (hT.inclusion ^ 2) (J x) := by
        simp only [pow_two, mul_apply_eq_comp, hJR]
      have h3 (x : Completion S) : (hT.inclusion ^ 2) (rotate J (φ r t) x) =
          rotate J (φ r t) ((hT.inclusion ^ 2) x) := by
        simp only [rotate_apply, map_add, map_smul, h2]
      have h4 := hV 0 r t
      rw [hT.embed_zero, hT.embed_zero] at h4
      rw [h4, map_smul, h3, map_smul, ← hJ.rotate_comm, ← hJ.rotate_comm, real_inner_smul_right,
        hJ.inner_rotate, removeRadius, map_add, map_smul, ← h2, ← h2, inclusion_pow_embed_self,
        inclusion_pow_embed_self]
      rcases eq_or_ne (J (Z r t)) 0 with h5 | h5
      · rw [h5, inner_zero_left, mul_zero]
      · rw [map_add, map_smul, hJ.apply_apply_apply, inner_add_right, real_inner_smul_right,
          inner_neg_right, real_inner_self_eq_norm_sq, h1, one_mul, mul_neg,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h5)), real_inner_comm,
          add_neg_cancel, mul_zero]
  · obtain ⟨A, δ', hδ', hA₀, hA₁⟩ := hy.exists_norm_sub_le hfin hJ h.isOpen (h.contDiffOn 0)
      (fun θ x hx => ⟨hJθ θ hx, hNJ θ x hx⟩) hyU hx.2.1 hx'.2.1 hx hx'
    have hvb := h.isBddFieldPath hy hyU hx.2.1 hx'.2.1
    set ν := min μ (δ' / 2)
    have hexp (c t : ℝ) {m : ℝ} (hm : ν ≤ m) :
        c * Real.exp (-m * |t|) ≤ |c| * Real.exp (-ν * |t|) := by
      refine mul_le_mul (le_abs_self c) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg c)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hm) (abs_nonneg t)
    have key (r : ℝ) (n : ℕ) {X : S} {I : Set ℝ} {B α : ℝ}
        (h1 : ∀ t ∈ I, ‖hT.embed 2 (v t) - hT.embed 2 X‖ ≤ A * Real.exp (-δ' * |t|))
        (h2 : ∀ t ∈ I, |φ r t - α| ≤ B * Real.exp (-μ * |t|)) : ∃ C, ∀ t ∈ I,
          ‖hT.embed n (V r t) - rotate J α (hT.embed n X)‖ ≤ C * Real.exp (-ν * |t|) := by
      obtain ⟨C₁, hC₁⟩ := hZv r n
      obtain ⟨C₂, hC₂⟩ := (hvb (2 * n) 0).exists_bound
      set C₃ := √(‖hT.inclusion ^ 2‖ * A * (C₂ + ‖hT.embed (2 * n) X‖))
      refine ⟨|C₁| + |C₃| + |‖J‖ * ‖hT.embed n X‖ * B|, fun t ht => ?_⟩
      have h3 : ‖hT.embed n (v t - X)‖ ≤ C₃ * Real.exp (-(δ' / 2) * |t|) := by
        refine norm_embed_le_exp ?_ ?_
        · rw [← Completion.norm_coe, ← inclusion_pow_embed_self hT 2, map_sub, mul_assoc]
          exact (hT.inclusion ^ 2).le_opNorm_of_le (h1 t ht)
        · rw [map_sub]
          exact (norm_sub_le _ _).trans (add_le_add_left (hC₂ t) _)
      have h4 : hT.embed n (V r t) - rotate J α (hT.embed n X) =
          rotate J (φ r t) (hT.embed n (Z r t - v t)) + rotate J (φ r t) (hT.embed n (v t - X)) +
            (rotate J (φ r t - α) (rotate J α (hT.embed n X)) - rotate J α (hT.embed n X)) := by
        rw [hV, hJ.rotate_rotate, sub_add_cancel]
        simp only [map_sub]
        abel
      rw [h4]
      refine (norm_add₃_le).trans ?_
      rw [hJ.norm_rotate, hJ.norm_rotate, add_mul, add_mul]
      refine add_le_add (add_le_add ((hC₁ t).trans (hexp C₁ t (min_le_left _ _)))
        (h3.trans (hexp C₃ t (min_le_right _ _)))) ((hJ.norm_rotate_sub_le _ _).trans ?_)
      rw [hJ.norm_rotate]
      refine (mul_le_mul_of_nonneg_left (h2 t ht) (by positivity)).trans ?_
      rw [← mul_assoc]
      exact hexp _ t (min_le_left _ _)
    refine ⟨ν, lt_min hμ (half_pos hδ'), fun r => ?_⟩
    obtain ⟨C₁, hC₁⟩ := hZv r 2
    obtain ⟨C₂, hC₂⟩ := (hvb 2 0).exists_bound
    have h0 (t : ℝ) : |a (r, t)| ≤ ‖J‖ * C₂ * C₁ * Real.exp (-μ * |t|) := by
      have h1 : a (r, t) = ⟪J (hT.embed 2 (v t)), hT.embed 2 (Z r t - v t)⟫ := by
        rw [map_sub, inner_sub_right, hJ.inner_self, sub_zero]
      rw [h1, mul_assoc]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (J.le_opNorm_of_le (hC₂ t)) (hC₁ t)
        (norm_nonneg _) ((norm_nonneg _).trans (J.le_opNorm_of_le (hC₂ t))))
    obtain ⟨α, β, h1⟩ := exists_primitive_limits (a := fun t => a (r, t))
      (ha.continuous.comp (by fun_prop : Continuous fun τ : ℝ => (r, τ))) hμ h0
    refine ⟨α, β, fun n => ?_⟩
    obtain ⟨D₀, hD₀⟩ := key r n (I := Iic 0) hA₀ fun t ht => by
      rw [abs_of_nonpos (a := t) ht, neg_mul_neg]
      exact (h1 t).1 ht
    obtain ⟨D₁, hD₁⟩ := key r n (I := Ici 0) hA₁ fun t ht => by
      rw [abs_of_nonneg (a := t) ht]
      exact (h1 t).2 ht
    refine ⟨max D₀ D₁, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have h2 := hD₀ t ht
      rw [abs_of_nonpos ht, neg_mul_neg] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have h2 := hD₁ t ht
      rw [abs_of_nonneg ht] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end Scale

end RefinedNotions
