/-
All shifted conormals of a knot in the resolved conifold.
-/
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.Supplements.KnotLagrangian.LineOfCovector

/-!
# The family of the shifted conormals

The conormal of a knot, shifted by `ν² s`, is a solid torus in the resolved conifold.  Together with
the parameter `ν` these tori form a cone.

## Main definitions

* `Supplements.conormalFamily`: the tori.

## Main results

* `Supplements.conormalFamily_scale`: the family is a cone.
* `Supplements.conormalFamily_totallyReal`: the tangent spaces of a torus are totally real.
* `Supplements.eventually_conormalFamily`: the family is properly embedded up to the period.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Filter Matrix Real Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Supplements

/-- The conormal of a knot, shifted by `ν² s`, in the resolved conifold. -/
def conormalFamily (γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)) (s : ℝ) (x : (ℝ × ℂ) × ℝ) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  conifoldMap (displacedTorus γ T N N' (x.2 ^ 2 * s) x.1)

/-- The points of the family that are not on the three-sphere. -/
def familyDomain : Set ((ℝ × ℂ) × ℝ) := {x | x.1.2 ≠ 0 ∨ x.2 ≠ 0}

theorem isOpen_familyDomain : IsOpen familyDomain :=
  (isOpen_ne.preimage continuous_fst.snd).union (isOpen_ne.preimage continuous_snd)

/-- A tangent vector of the resolved conifold off the zero section with matrix zero is zero. -/
theorem eq_zero_of_snd_eq_zero {x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hv : v ∈ resolvedConifoldTangent x) (hx : x.2 ≠ 0) (h : v.2 = 0) : v = 0 := by
  have h1 : lineProjectionDeriv v.1 * Matrix.of x.2 = 0 := by simpa [h] using hv.2.2
  have h2 : lineProjectionDeriv v.1 * lineProjectionDeriv v.1 =
      ((v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 : ℝ) / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lineProjectionDeriv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have h3 := congrArg (lineProjectionDeriv v.1 * ·) h1
  simp only [← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero] at h3
  have h4 : v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 0 := by
    have := (smul_eq_zero.1 h3).resolve_right fun h => hx (Matrix.of.injective h)
    exact_mod_cast (div_eq_zero_iff.1 this).resolve_right (by norm_num)
  refine Prod.ext (funext fun i => ?_) h
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1), sq_nonneg (v.1 2)]

variable {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T N N') {s : ℝ}
  {x : (ℝ × ℂ) × ℝ}
include hF

/-- The covectors of the family are covectors of the sphere, and not zero. -/
theorem displacedTorus_mem (hs : 0 < s) (hx : x ∈ familyDomain) :
    displacedTorus γ T N N' (x.2 ^ 2 * s) x.1 ∈ cotangentSphere ∧
      (displacedTorus γ T N N' (x.2 ^ 2 * s) x.1).2 ≠ 0 := by
  refine ⟨⟨(hF.inner_table x.1.1).1, (hF.inner_combination x.1.1 _ _ _).1⟩, fun h0 => ?_⟩
  have h := hF.norm_sq_displacedTorus_snd (x.2 ^ 2 * s) x.1
  rw [h0, norm_zero, zero_pow two_ne_zero] at h
  rcases hx with hx | hx
  · nlinarith [norm_pos_iff.2 hx, sq_nonneg (x.2 ^ 2 * s)]
  · have : 0 < x.2 ^ 2 * s := by positivity
    nlinarith [sq_nonneg ‖x.1.2‖]

/-- The covectors of the family depend smoothly on all parameters. -/
theorem contDiff_displacedTorus_family :
    ContDiff ℝ ∞ fun x : (ℝ × ℂ) × ℝ => displacedTorus γ T N N' (x.2 ^ 2 * s) x.1 := by
  have h (f : ℝ → EuclideanSpace ℝ (Fin 4)) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun x : (ℝ × ℂ) × ℝ => f x.1.1 := hf.comp contDiff_fst.fst
  exact (h _ hF.contDiff_curve).prodMk (((((contDiff_snd.pow 2).mul contDiff_const).smul
    (h _ hF.contDiff_tangent)).add ((Complex.reCLM.contDiff.comp contDiff_fst.snd).smul
      (h _ hF.contDiff_normal₁))).add ((Complex.imCLM.contDiff.comp contDiff_fst.snd).smul
        (h _ hF.contDiff_normal₂)))

/-- The family is smooth off the sphere. -/
theorem contDiffOn_conormalFamily (hs : 0 < s) :
    ContDiffOn ℝ ∞ (conormalFamily γ T N N' s) familyDomain := fun x hx =>
  ((contDiffAt_conifoldMap (displacedTorus_mem hF hs hx).1 (displacedTorus_mem hF hs hx).2).comp x
    (contDiff_displacedTorus_family hF).contDiffAt).contDiffWithinAt

/-- The family lies in the resolved conifold off the zero section. -/
theorem conormalFamily_mem (hs : 0 < s) (hx : x ∈ familyDomain) :
    conormalFamily γ T N N' s x ∈ resolvedConifold ∧ (conormalFamily γ T N N' s x).2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs hx
  have h3 := conifoldMap_mem h1 h2
  exact ⟨h3.1, fun h => h3.2 ⟨h3.1, h⟩⟩

omit hF in
/-- The family is a cone. -/
theorem conormalFamily_scale {r : ℝ} (hr : 0 < r) (x : (ℝ × ℂ) × ℝ) :
    conormalFamily γ T N N' s ((x.1.1, (r ^ 2 : ℝ) • x.1.2), r * x.2) =
      ((conormalFamily γ T N N' s x).1, r • (conormalFamily γ T N N' s x).2) := by
  have h1 : exp (2 * log r) = r ^ 2 := by rw [mul_comm, exp_mul, exp_log hr]; norm_cast
  have h : displacedTorus γ T N N' ((r * x.2) ^ 2 * s) (x.1.1, (r ^ 2 : ℝ) • x.1.2) =
      liouvilleFlow (2 * log r) (displacedTorus γ T N N' (x.2 ^ 2 * s) x.1) := by
    refine Prod.ext rfl ?_
    simp [displacedTorus, liouvilleFlow, h1, smul_smul, mul_pow, mul_assoc, -Complex.ofReal_pow]
  rw [conormalFamily, h, conifoldMap_liouvilleFlow, conifoldFlow,
    mul_div_cancel_left₀ _ two_ne_zero, exp_log hr]
  rfl

/-- The derivative of a torus of the family. -/
theorem fderiv_conormalFamily (hs : 0 < s) (hx : x ∈ familyDomain) (a : ℝ × ℂ) :
    fderiv ℝ (conormalFamily γ T N N' s) x (a, 0) =
      fderiv ℝ conifoldMap (displacedTorus γ T N N' (x.2 ^ 2 * s) x.1)
        (fderiv ℝ (displacedTorus γ T N N' (x.2 ^ 2 * s)) x.1 a) := by
  obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs hx
  have h3 : HasFDerivAt (fun y : ℝ × ℂ => (y, x.2)) (ContinuousLinearMap.inl ℝ (ℝ × ℂ) ℝ) x.1 :=
    hasFDerivAt_prodMk_left x.1 x.2
  have h4 := (((contDiffOn_conormalFamily hF hs).contDiffAt
    (isOpen_familyDomain.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x.1 h3
  have h5 := ((contDiffAt_conifoldMap h1 h2).differentiableAt (by simp)).hasFDerivAt.comp x.1
    ((hF.contDiff_displacedTorus (x.2 ^ 2 * s)).differentiable (by simp) x.1).hasFDerivAt
  exact DFunLike.congr_fun (h4.unique h5) a

/-- **The tori are totally real**: the matrix part of a tangent vector is not the multiple by `i` of
that of another one. -/
theorem conormalFamily_totallyReal (hs : 0 < s) (hx : x ∈ familyDomain) {a b : ℝ × ℂ}
    (h : (fderiv ℝ (conormalFamily γ T N N' s) x (b, 0)).2 +
      Complex.I • (fderiv ℝ (conormalFamily γ T N N' s) x (a, 0)).2 = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs hx
  have hL := hF.displacedTorus_isLagrangianImmersion (x.2 ^ 2 * s)
  have hT : ∀ a, fderiv ℝ (displacedTorus γ T N N' (x.2 ^ 2 * s)) x.1 a ∈
      cotangentSphereTangent (displacedTorus γ T N N' (x.2 ^ 2 * s) x.1) := fun a =>
    (((hL.2 x.1).2 _).2 ⟨a, rfl⟩).1
  have hi : ∀ a, (fderiv ℝ (conormalFamily γ T N N' s) x (a, 0)).2 = 0 → a = 0 := fun a ha => by
    have h3 := fderiv_conifoldMap_mem h1 h2 (hT a)
    rw [← fderiv_conormalFamily hF hs hx] at h3
    have h4 := eq_zero_of_snd_eq_zero h3 (conormalFamily_mem hF hs hx).2 ha
    rw [fderiv_conormalFamily hF hs hx] at h4
    refine (hL.2 x.1).1 ((injOn_fderiv_conifoldMap h1 h2 (hT a) (hT 0) ?_).trans rfl)
    rw [h4, map_zero, map_zero]
  have h3 := hL.isotropic x.1 a b
  rw [← coneForm_conifoldMap _ _ _ h1 h2 (hT a) (hT b), ← fderiv_conormalFamily hF hs hx,
    ← fderiv_conormalFamily hF hs hx] at h3
  have h4 : (fderiv ℝ (conormalFamily γ T N N' s) x (a, 0)).2 = 0 := by
    generalize fderiv ℝ (conormalFamily γ T N N' s) x (a, 0) = u at h h3
    have h5 : (1 / 2 : ℝ) * ∑ i, ∑ j, Complex.normSq (u.2 i j) = 0 := by
      rw [← neg_eq_zero, ← h3, coneForm_apply, eq_neg_of_add_eq_zero_left h]
      simp [Fin.sum_univ_two, Complex.normSq_apply]
      ring
    have h6 := (mul_eq_zero.1 h5).resolve_left (by norm_num)
    funext i j
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Complex.normSq_nonneg _).1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).1 h6 i (Finset.mem_univ i)) j
          (Finset.mem_univ j))
  rw [h4, smul_zero, add_zero] at h
  exact ⟨hi a h4, hi b h⟩

/-- The family does not come near the zero section at a positive shift. -/
theorem le_sum_normSq_conormalFamily (hs : 0 < s) (hx : x ∈ familyDomain) :
    4 * (x.2 ^ 2 * s) ≤ ∑ i, ∑ j, Complex.normSq ((conormalFamily γ T N N' s x).2 i j) := by
  obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs hx
  have h := hF.norm_sq_displacedTorus_snd (x.2 ^ 2 * s) x.1
  rw [conormalFamily, sum_normSq_conifoldMap h1 h2]
  exact mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' (h ▸ le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)).2 (by norm_num)

/-- Moving the parameter of the knot by a period does not change the point. -/
theorem conormalFamily_periodic (x : (ℝ × ℂ) × ℝ) (k : ℤ) : conormalFamily γ T N N' s
      ((x.1.1 + k * (2 * π), x.1.2), x.2) = conormalFamily γ T N N' s x := by
  have h : Function.Periodic (fun t => displacedTorus γ T N N' (x.2 ^ 2 * s) (t, x.1.2)) (2 * π) :=
    fun t => hF.displacedTorus_periodic _ t _
  exact congrArg conifoldMap (h.int_mul k x.1.1)

/-- A point of the family and its shift determine the parameters up to a period. -/
theorem exists_eq_of_conormalFamily_eq (hs : 0 < s) {y : (ℝ × ℂ) × ℝ} (hx : x ∈ familyDomain)
    (hy : y ∈ familyDomain)
    (h : (conormalFamily γ T N N' s x).2 = (conormalFamily γ T N N' s y).2) (h' : x.2 = y.2) :
    ∃ k : ℤ, ((x.1.1 + k * (2 * π), x.1.2), x.2) = y := by
  obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs hx
  obtain ⟨h3, h4⟩ := displacedTorus_mem hF hs hy
  have h5 : conifoldInverse (conormalFamily γ T N N' s x) =
      conifoldInverse (conormalFamily γ T N N' s y) := by
    simp only [conifoldInverse, h]
  rw [conormalFamily, conormalFamily, conifoldInverse_conifoldMap h1 h2,
    conifoldInverse_conifoldMap h3 h4] at h5
  obtain ⟨-, h6, k, hk⟩ := hF.displacedTorus_eq h5
  exact ⟨-k, Prod.ext (Prod.ext (by push_cast; linarith) h6) h'⟩

/-- If points of the family converge to a point with a matrix that is not zero, then their
parameters, moved by periods, have a convergent subsequence, and the limit is a point of the family.
-/
theorem exists_tendsto_conormalFamily (hs : 0 < s) {y : ℕ → (ℝ × ℂ) × ℝ}
    (hy : ∀ n, y n ∈ familyDomain) {ν : ℝ} {W : Fin 2 → Fin 2 → ℂ} (hW : W ≠ 0)
    (h : Tendsto (fun n => ((y n).2, (conormalFamily γ T N N' s (y n)).2)) atTop (𝓝 (ν, W))) :
    ∃ (x : (ℝ × ℂ) × ℝ) (φ : ℕ → ℕ) (k : ℕ → ℤ), x ∈ familyDomain ∧ StrictMono φ ∧
      Tendsto (fun n => (((y (φ n)).1.1 + k n * (2 * π), (y (φ n)).1.2), (y (φ n)).2)) atTop
        (𝓝 x) ∧ x.2 = ν ∧ (conormalFamily γ T N N' s x).2 = W := by
  have hν : Tendsto (fun n => (y n).2) atTop (𝓝 ν) := h.fst_nhds
  have hWn : Tendsto (fun n => (conormalFamily γ T N N' s (y n)).2) atTop (𝓝 W) := h.snd_nhds
  -- the covectors converge
  have hp : Tendsto (fun n => displacedTorus γ T N N' ((y n).2 ^ 2 * s) (y n).1) atTop
      (𝓝 (conifoldInverse (0, W))) := by
    refine ((contDiffAt_conifoldInverse (x := (0, W)) hW).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hWn)).congr fun n => ?_
    obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs (hy n)
    exact conifoldInverse_conifoldMap h1 h2
  have hp0 : (conifoldInverse (0, W)).2 ≠ 0 := fun h0 => by
    have h1 : Tendsto (fun n => 4 * ‖(displacedTorus γ T N N' ((y n).2 ^ 2 * s) (y n).1).2‖) atTop
        (𝓝 (∑ i, ∑ j, Complex.normSq (W i j))) := by
      have hc : Continuous fun W : Fin 2 → Fin 2 → ℂ => ∑ i, ∑ j, Complex.normSq (W i j) := by
        have := Complex.continuous_normSq
        fun_prop
      refine ((hc.tendsto W).comp hWn).congr fun n => ?_
      obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs (hy n)
      exact sum_normSq_conifoldMap h1 h2
    have h2 := tendsto_nhds_unique h1 ((hp.snd_nhds.norm).const_mul 4)
    rw [h0, norm_zero, mul_zero] at h2
    refine hW (funext fun i => funext fun j => Complex.normSq_eq_zero.1 ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Complex.normSq_nonneg _).1 h2 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  -- the parameters of the knot, moved into one period, have a convergent subsequence
  let k : ℕ → ℤ := fun n => -toIcoDiv two_pi_pos 0 (y n).1.1
  have hk : ∀ n, (y n).1.1 + k n * (2 * π) ∈ Icc 0 (2 * π) := fun n => by
    have h1 := toIcoMod_mem_Ico two_pi_pos 0 (y n).1.1
    rw [toIcoMod, zero_add, zsmul_eq_mul] at h1
    simpa [k, sub_eq_add_neg] using Ico_subset_Icc_self h1
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hk
  have hpφ := hp.comp hφ.tendsto_atTop
  let p := (conifoldInverse (0, W)).2
  have hN (f : ℝ → EuclideanSpace ℝ (Fin 4)) (hf : ContDiff ℝ ∞ f)
      (hf' : Function.Periodic f (2 * π)) :
      Tendsto (fun n => ⟪f (y (φ n)).1.1, (displacedTorus γ T N N' ((y (φ n)).2 ^ 2 * s)
        (y (φ n)).1).2⟫) atTop (𝓝 ⟪f t, p⟫) :=
    Tendsto.inner (((hf.continuous.tendsto t).comp ht).congr fun n => hf'.int_mul _ _)
      hpφ.snd_nhds
  have hv : Tendsto (fun n => (y (φ n)).1.2) atTop (𝓝 ⟨⟪N t, p⟫, ⟪N' t, p⟫⟩) := by
    refine ((Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
      ((hN N hF.contDiff_normal₁ hF.periodic_normal₁).prodMk_nhds
        (hN N' hF.contDiff_normal₂ hF.periodic_normal₂))).congr fun n => ?_
    obtain ⟨-, -, -, h1, h2⟩ := hF.inner_combination (y (φ n)).1.1 ((y (φ n)).2 ^ 2 * s)
      (y (φ n)).1.2.re (y (φ n)).1.2.im
    exact Complex.ext h1 h2
  have hlim := (ht.prodMk_nhds hv).prodMk_nhds (hν.comp hφ.tendsto_atTop)
  have hx : ((t, (⟨⟪N t, p⟫, ⟪N' t, p⟫⟩ : ℂ)), ν) ∈ familyDomain := by
    have h1 : displacedTorus γ T N N' (ν ^ 2 * s) (t, ⟨⟪N t, p⟫, ⟪N' t, p⟫⟩) =
        conifoldInverse (0, W) := by
      refine tendsto_nhds_unique (((contDiff_displacedTorus_family hF
        (s := s)).continuous.tendsto _).comp hlim) (hpφ.congr fun n => ?_)
      have h2 : Function.Periodic (fun t => displacedTorus γ T N N' ((y (φ n)).2 ^ 2 * s)
        (t, (y (φ n)).1.2)) (2 * π) := fun t => hF.displacedTorus_periodic _ t _
      exact (h2.int_mul (k (φ n)) (y (φ n)).1.1).symm
    by_contra h2
    obtain ⟨h3, h4⟩ : (⟨⟪N t, p⟫, ⟪N' t, p⟫⟩ : ℂ) = 0 ∧ ν = 0 := by
      simpa [familyDomain, not_or] using h2
    rw [h3, h4] at h1
    exact hp0 (by simp [← h1, displacedTorus])
  refine ⟨_, φ, k ∘ φ, hx, hφ, hlim, rfl, tendsto_nhds_unique
    ((((contDiffOn_conormalFamily hF hs).contDiffAt (isOpen_familyDomain.mem_nhds
      hx)).continuousAt.tendsto.comp hlim).snd_nhds)
    ((hWn.comp hφ.tendsto_atTop).congr fun n => ?_)⟩
  exact congrArg Prod.snd (conormalFamily_periodic hF (y (φ n)) (k (φ n))).symm

/-- **The family is properly embedded** up to the period: what holds near all parameters of a point
of the family holds for the parameters of the points nearby, moved by periods. -/
theorem eventually_conormalFamily (hs : 0 < s) {z : ℝ × (Fin 2 → Fin 2 → ℂ)} (hz : z ≠ 0)
    {P : (ℝ × ℂ) × ℝ → Prop} (hP : ∀ x ∈ familyDomain,
      (x.2, (conormalFamily γ T N N' s x).2) = z → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ w in 𝓝 z, ∀ x ∈ familyDomain, (x.2, (conormalFamily γ T N N' s x).2) = w →
      ∃ k : ℤ, P ((x.1.1 + k * (2 * π), x.1.2), x.2) := by
  by_contra h
  obtain ⟨w, hw, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  push Not at h
  choose y hy hyw hyP using h
  have hlim := hw.congr fun n => (hyw n).symm
  by_cases hW : z.2 = 0
  · have hc : Continuous fun W : Fin 2 → Fin 2 → ℂ => ∑ i, ∑ j, Complex.normSq (W i j) := by
      have := Complex.continuous_normSq
      fun_prop
    have h1 := le_of_tendsto_of_tendsto' (((hlim.fst_nhds.pow 2).mul_const s).const_mul 4)
      ((hc.tendsto _).comp hlim.snd_nhds) fun n => le_sum_normSq_conormalFamily hF hs (hy n)
    have h2 : z.1 ≠ 0 := fun h => hz (Prod.ext h hW)
    have h3 : 0 < 4 * (z.1 ^ 2 * s) := by positivity
    simp [hW] at h1
    linarith
  · obtain ⟨x, φ, k, hx, -, hlim', h1, h2⟩ := exists_tendsto_conormalFamily hF hs hy hW hlim
    obtain ⟨n, hn⟩ := (hlim'.eventually (hP x hx (Prod.ext h1 h2))).exists
    exact hyP _ _ hn

end Supplements
