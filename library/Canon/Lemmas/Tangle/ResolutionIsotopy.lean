/-
Complete resolutions of a singular string link are unique up to isotopy.

The members of an unfolding at two parameters in the same open orthant are isotopic with fixed
end points, along the segment between the parameters. For two unfoldings `F` and `F'` of one
singular string link and a direction `e` without vanishing coordinate, the straight-line family
between the members `F (τ • e)` and `F' (τ • e)` consists of string links once `τ > 0` is small:
near a double point both unfoldings move the first branch off the second one to the same side of
their common normal, and elsewhere the family stays close to the singular string link.

Stretching the box in height carries string links, fixed-end isotopies, singular string links,
their unfoldings and their complete resolutions to the same objects in the stretched box.

Dropping strings of a string link is compatible with fixed-end isotopy. For a complete resolution
of a singular string link, dropping strings that carry no double point gives a complete
resolution of the singular string link formed by the other strings, and if a string through a
double point is dropped, the two resolutions of that double point become fixed-end isotopic.
-/
import Canon.Lemmas.Tangle.Unfolding
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.Isotopy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.TangentCone.Real

open Set Filter Topology
open scoped ContDiff

namespace TangleB

/-! ### The mean derivative along a segment -/

section MeanDerivative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The mean of the derivative of `g` in the direction `v` along the segment from `q.1` to
`q.2`. -/
noncomputable def meanDeriv (g : E → G) (v : E) (q : E × E) : G :=
  ∫ θ in (0 : ℝ)..1, fderiv ℝ g (q.1 + θ • (q.2 - q.1)) v

/-- The mean derivative of a continuously differentiable function depends continuously on the
segment. -/
theorem continuous_meanDeriv {g : E → G} (hg : ContDiff ℝ 1 g) (v : E) :
    Continuous (meanDeriv g v) := by
  unfold meanDeriv
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop)

/-- The mean derivative is homogeneous in the direction. -/
theorem meanDeriv_smul (g : E → G) (a : ℝ) (v : E) (q : E × E) :
    meanDeriv g (a • v) q = a • meanDeriv g v q := by
  simp only [meanDeriv, map_smul]
  rw [intervalIntegral.integral_smul]

/-- The mean derivative is additive in the direction. -/
theorem meanDeriv_add {g : E → G} (hg : ContDiff ℝ 1 g) (v w : E) (q : E × E) :
    meanDeriv g (v + w) q = meanDeriv g v q + meanDeriv g w q := by
  have hc : ∀ v : E, Continuous fun θ : ℝ => fderiv ℝ g (q.1 + θ • (q.2 - q.1)) v := fun v =>
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop)
  simp only [meanDeriv, map_add]
  rw [intervalIntegral.integral_add ((hc v).intervalIntegrable _ _)
    ((hc w).intervalIntegrable _ _)]

variable [CompleteSpace G]

/-- Over a segment reduced to a point the mean derivative is the derivative. -/
theorem meanDeriv_self (g : E → G) (v z : E) : meanDeriv g v (z, z) = fderiv ℝ g z v := by
  simp [meanDeriv]

/-- The increment of a continuously differentiable function between two points is its mean
derivative along the segment, in the direction of the segment. -/
theorem sub_eq_meanDeriv {g : E → G} (hg : ContDiff ℝ 1 g) (z₀ z₁ : E) :
    g z₁ - g z₀ = meanDeriv g (z₁ - z₀) (z₀, z₁) := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => g (z₀ + θ • (z₁ - z₀)))
      (fderiv ℝ g (z₀ + θ • (z₁ - z₀)) (z₁ - z₀)) θ := by
    intro θ _
    have hc : HasDerivAt (fun θ : ℝ => z₀ + θ • (z₁ - z₀)) (z₁ - z₀) θ := by
      simpa using ((hasDerivAt_id θ).smul_const (z₁ - z₀)).const_add z₀
    exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt θ hc
  have hcont : Continuous fun θ : ℝ => fderiv ℝ g (z₀ + θ • (z₁ - z₀)) (z₁ - z₀) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  exact h.symm

end MeanDerivative

/-! ### Convexity of the box and continuity of the triple product -/

/-- A convex combination of two numbers above a bound is above the bound. -/
private theorem lt_convex {lo a b s : ℝ} (ha : lo < a) (hb : lo < b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    lo < (1 - s) * a + s * b := by
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h)]

/-- A convex combination of two numbers below a bound is below the bound. -/
private theorem convex_lt {hi a b s : ℝ} (ha : a < hi) (hb : b < hi) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * a + s * b < hi := by
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h)]

/-- The open box is convex. -/
theorem openBox_convex {w h s : ℝ} {x y : ℝ × ℝ × ℝ} (hx : x ∈ openBox w h)
    (hy : y ∈ openBox w h) (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • x + s • y ∈ openBox w h := by
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
  simp only [openBox, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  exact ⟨lt_convex hx1 hy1 hs.1 hs.2, convex_lt hx2 hy2 hs.1 hs.2, lt_convex hx3 hy3 hs.1 hs.2,
    convex_lt hx4 hy4 hs.1 hs.2, lt_convex hx5 hy5 hs.1 hs.2, convex_lt hx6 hy6 hs.1 hs.2⟩

/-- The triple product of three continuous maps is continuous. -/
theorem continuous_dotL_cross {X : Type*} [TopologicalSpace X] {f g h : X → ℝ × ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => dotL (cross (f x) (g x)) (h x) := by
  simp only [dotL_apply, cross]
  fun_prop

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ} {K : SingularStringLink p k}
  {F F' : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ}

/-! ### The members of an unfolding in one open orthant -/

/-- The members of an unfolding at two parameters in the same open orthant are fixed-end
isotopic: along the segment between the parameters no coordinate vanishes. -/
theorem IsUnfolding.fixedEndIsotopic (hF : K.IsUnfolding F) {u u' : Fin k → ℝ}
    (huu' : ∀ j, 0 < u j * u' j) {T T' : TangleB n 0} (hw : T.width = 1)
    (hh : T.height = K.height) (hT : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = F u i t)
    (hw' : T'.width = 1) (hh' : T'.height = K.height)
    (hT' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = F u' i t) : T.FixedEndIsotopic T' := by
  obtain ⟨hsm, h0, hder, hends, hbox, hinj, hsign⟩ := hF
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ((1 - s) • u + s • u') j ≠ 0 := by
    intro s hs j
    have h := huu' j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy (u j) 0 with hu | hu | hu
    · have hu' : u' j < 0 := by nlinarith
      exact (convex_lt hu hu' hs.1 hs.2).ne
    · rw [hu, zero_mul] at h
      exact absurd h (lt_irrefl 0)
    · have hu' : 0 < u' j := by nlinarith
      exact (lt_convex hu hu' hs.1 hs.2).ne'
  refine fixedEndIsotopic_of_path (fun s => F ((1 - s) • u + s • u')) (hw.trans hw'.symm)
    (hh.trans hh'.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact (hsm i).comp ((((contDiff_const.sub contDiff_fst).smul contDiff_const).add
      (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  · intro s _ i t ht
    exact hder _ i t ht
  · intro s hs i i' t ht t' ht' heq
    rcases (hinj _ (i, t) (i', t') ht ht').mp heq with h | ⟨j, b, hu, -⟩
    · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact absurd hu (hne s hs j)
  · intro s _ i t ht
    rw [hw, hh]
    exact hbox _ i t ht
  · intro s _ i
    rw [hT i 0 (by simp), (hends _ i).1, (hends u i).1]
  · intro s _ i
    rw [hT i 1 (by simp), (hends _ i).2, (hends u i).2]
  · intro i t ht
    simp [hT i t ht]
  · intro i t ht
    simp [hT' i t ht]

/-! ### The separation of the branches of a double point -/

/-- The vector from the second to the first branch of the `j`-th double point in the member `u`
of a family of curves. -/
def branchGap (K : SingularStringLink p k) (F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ) (j : Fin k)
    (u : Fin k → ℝ) : ℝ × ℝ × ℝ :=
  F u (K.branch j true).1 (K.branch j true).2 - F u (K.branch j false).1 (K.branch j false).2

/-- The curves of an unfolding depend differentiably on a parameter running along a
differentiable path. -/
theorem IsUnfolding.differentiable_comp (hF : K.IsUnfolding F) (i : Fin n) (t : ℝ)
    {c : ℝ → Fin k → ℝ} (hc : Differentiable ℝ c) : Differentiable ℝ fun τ => F (c τ) i t :=
  ((hF.1 i).differentiable (by simp)).comp (hc.prodMk (differentiable_const t))

/-- The vector between the branches of a double point depends differentiably on the
parameter. -/
theorem IsUnfolding.differentiable_branchGap (hF : K.IsUnfolding F) (j : Fin k) :
    Differentiable ℝ (K.branchGap F j) :=
  (((hF.1 _).differentiable (by simp)).comp
    (differentiable_id.prodMk (differentiable_const _))).sub
    (((hF.1 _).differentiable (by simp)).comp
      (differentiable_id.prodMk (differentiable_const _)))

/-- The branches of the `j`-th double point meet in every member of an unfolding whose `j`-th
coordinate vanishes. -/
theorem IsUnfolding.branchGap_eq_zero (hF : K.IsUnfolding F) (j : Fin k) {u : Fin k → ℝ}
    (hu : u j = 0) : K.branchGap F j u = 0 :=
  sub_eq_zero.mpr ((hF.2.2.2.2.2.1 u (K.branch j true) (K.branch j false)
    (Ioo_subset_Icc_self (K.branch_mem j true))
    (Ioo_subset_Icc_self (K.branch_mem j false))).mpr (Or.inr ⟨j, true, hu, rfl, rfl⟩))

/-- The derivative of the vector between the branches along a ray of parameters. -/
theorem IsUnfolding.hasDerivAt_branchGap_ray (hF : K.IsUnfolding F) (j : Fin k)
    (v : Fin k → ℝ) :
    HasDerivAt (fun τ : ℝ => K.branchGap F j (τ • v)) (fderiv ℝ (K.branchGap F j) 0 v) 0 := by
  have hv : HasDerivAt (fun τ : ℝ => τ • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hL : HasFDerivAt (K.branchGap F j) (fderiv ℝ (K.branchGap F j) 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (hF.differentiable_branchGap j 0).hasFDerivAt
  exact hL.comp_hasDerivAt (0 : ℝ) hv

/-- Only the `j`-th coordinate of the parameter separates the branches of the `j`-th double
point: in the direction `e` they separate at `e j` times the rate in the direction of the `j`-th
coordinate axis. -/
theorem IsUnfolding.fderiv_branchGap (hF : K.IsUnfolding F) (j : Fin k) (e : Fin k → ℝ) :
    fderiv ℝ (K.branchGap F j) 0 e = e j • fderiv ℝ (K.branchGap F j) 0 (Pi.single j 1) := by
  have hdec : e = e j • (Pi.single j (1 : ℝ) : Fin k → ℝ) + Function.update e j 0 := by
    funext m
    by_cases hm : m = j
    · subst hm
      simp
    · simp [Function.update_of_ne hm, Pi.single_eq_of_ne hm]
  have hrest : fderiv ℝ (K.branchGap F j) 0 (Function.update e j 0) = 0 := by
    have h1 := hF.hasDerivAt_branchGap_ray j (Function.update e j 0)
    have h2 : (fun τ : ℝ => K.branchGap F j (τ • Function.update e j 0)) = fun _ => 0 := by
      funext τ
      exact hF.branchGap_eq_zero j (by simp)
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ × ℝ))
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, hrest, add_zero]

/-- The velocities of the member `0` of an unfolding at the branches of a double point are those
of the singular string link. -/
theorem IsUnfolding.deriv_zero_branch (hF : K.IsUnfolding F) (j : Fin k) (b : Bool) :
    deriv (F 0 (K.branch j b).1) (K.branch j b).2 = K.vel j b := by
  have hd : Differentiable ℝ (F 0 (K.branch j b).1) :=
    ((hF.1 _).differentiable (by simp)).comp ((differentiable_const 0).prodMk differentiable_id)
  exact deriv_eq_of_eqOn_Icc (Ioo_subset_Icc_self (K.branch_mem j b)) (hd _)
    ((K.strand_contDiff _).differentiable (by simp) _) fun t ht => hF.2.1 _ t ht

/-- In an unfolding the first branch of a double point leaves the second one towards the side of
the common normal of the two branches. -/
theorem IsUnfolding.dotL_normal_pos (hF : K.IsUnfolding F) (j : Fin k) :
    0 < dotL (K.normal j) (fderiv ℝ (K.branchGap F j) 0 (Pi.single j 1)) := by
  have h := hF.2.2.2.2.2.2 0 j rfl
  rw [hF.deriv_zero_branch j true, hF.deriv_zero_branch j false, tripleProduct_eq_dotL_cross]
    at h
  have hupd : (fun s : ℝ => (Function.update (0 : Fin k → ℝ) j s)) =
      fun s : ℝ => s • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
    funext s m
    by_cases hm : m = j
    · subst hm
      simp
    · simp [Function.update_of_ne hm, Pi.single_eq_of_ne hm]
  have hc : Differentiable ℝ fun s : ℝ => (Function.update (0 : Fin k → ℝ) j s) := by
    rw [hupd]
    exact differentiable_id.smul_const _
  have hd : ∀ (i : Fin n) (t : ℝ),
      DifferentiableAt ℝ (fun s : ℝ => F (Function.update 0 j s) i t) 0 :=
    fun i t => hF.differentiable_comp i t hc 0
  rw [← deriv_fun_sub (hd _ _) (hd _ _)] at h
  have h3 : (fun s : ℝ => F (Function.update 0 j s) (K.branch j true).1 (K.branch j true).2 -
      F (Function.update 0 j s) (K.branch j false).1 (K.branch j false).2) =
      fun s : ℝ => K.branchGap F j (s • Pi.single j 1) := by
    funext s
    rw [← congrFun hupd s]
    rfl
  rw [h3, (hF.hasDerivAt_branchGap_ray j _).deriv] at h
  exact h

/-! ### The straight-line family between two unfoldings -/

/-- The straight-line family between the members at the parameter `τ • e` of two families of
curves: the value at `z = (τ, s, t)` is the point of parameter `t` of the `i`-th curve, at the
stage `s` of the segment from the member of `F` to the member of `F'`. -/
noncomputable def blend (F F' : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ) (e : Fin k → ℝ) (i : Fin n)
    (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - z.2.1) • F (z.1 • e) i z.2.2 + z.2.1 • F' (z.1 • e) i z.2.2

/-- Along a ray of parameters, the curves of an unfolding depend smoothly on the position on the
ray and the parameter of the curve. -/
theorem IsUnfolding.contDiff_ray (hF : K.IsUnfolding F) (e : Fin k → ℝ) (i : Fin n) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => F (z.1 • e) i z.2.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (z.1 • e, z.2.2) :=
    (contDiff_fst.smul contDiff_const).prodMk (contDiff_snd.comp contDiff_snd)
  exact (hF.1 i).comp h1

/-- The straight-line family between two unfoldings is smooth. -/
theorem contDiff_blend (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (i : Fin n) : ContDiff ℝ ∞ (blend F F' e i) := by
  unfold blend
  exact ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).smul (hF.contDiff_ray e i)).add
    ((contDiff_fst.comp contDiff_snd).smul (hF'.contDiff_ray e i))

/-- The straight-line family between two unfoldings is continuously differentiable. -/
theorem contDiff_one_blend (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (i : Fin n) : ContDiff ℝ 1 (blend F F' e i) :=
  (contDiff_blend hF hF' e i).of_le (by simp)

/-- At the parameter `0` the straight-line family between two unfoldings is the singular string
link. -/
theorem blend_zero (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ) (i : Fin n)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : blend F F' e i (0, s, t) = K.strand i t := by
  simp only [blend, zero_smul]
  rw [hF.2.1 i t ht, hF'.2.1 i t ht, ← add_smul]
  simp

/-- The derivative of the straight-line family along a curve of parameters. -/
theorem hasDerivAt_blend_comp (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (i : Fin n) {c : ℝ → ℝ × ℝ × ℝ} {c' : ℝ × ℝ × ℝ} {σ : ℝ} (hc : HasDerivAt c c' σ) :
    HasDerivAt (fun σ => blend F F' e i (c σ)) (fderiv ℝ (blend F F' e i) (c σ) c') σ :=
  (((contDiff_blend hF hF' e i).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt σ hc

/-- The velocity of a curve of the straight-line family. -/
theorem hasDerivAt_blend_right (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (i : Fin n) (τ s t : ℝ) :
    HasDerivAt (fun t' => blend F F' e i (τ, s, t'))
      (fderiv ℝ (blend F F' e i) (τ, s, t) (0, 0, 1)) t :=
  hasDerivAt_blend_comp hF hF' e i (c := fun t' => (τ, s, t'))
    ((hasDerivAt_const t τ).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))

/-- At the parameter `0` the velocities of the straight-line family are those of the singular
string link. -/
theorem fderiv_blend_right_zero (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (i : Fin n) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (blend F F' e i) (0, s, t) (0, 0, 1) = deriv (K.strand i) t := by
  have h1 := hasDerivAt_blend_right hF hF' e i 0 s t
  rw [← h1.deriv]
  exact deriv_eq_of_eqOn_Icc ht h1.differentiableAt
    ((K.strand_contDiff i).differentiable (by simp) t) fun t' ht' => blend_zero hF hF' e i s ht'

/-- At the parameter `0`, the rate at which the straight-line family separates the branches of
the `j`-th double point is `e j` times a convex combination of the rates of the two unfoldings
in the direction of the `j`-th coordinate axis. -/
theorem fderiv_blend_left_zero_sub (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F')
    (e : Fin k → ℝ) (j : Fin k) (s : ℝ) :
    fderiv ℝ (blend F F' e (K.branch j true).1) (0, s, (K.branch j true).2) (1, 0, 0) -
        fderiv ℝ (blend F F' e (K.branch j false).1) (0, s, (K.branch j false).2) (1, 0, 0) =
      e j • ((1 - s) • fderiv ℝ (K.branchGap F j) 0 (Pi.single j 1) +
        s • fderiv ℝ (K.branchGap F' j) 0 (Pi.single j 1)) := by
  have h1 : ∀ (i : Fin n) (t : ℝ), HasDerivAt (fun τ : ℝ => blend F F' e i (τ, s, t))
      (fderiv ℝ (blend F F' e i) (0, s, t) (1, 0, 0)) 0 := fun i t =>
    hasDerivAt_blend_comp hF hF' e i (c := fun τ => (τ, s, t))
      ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) s).prodMk
        (hasDerivAt_const (0 : ℝ) t)))
  have h2 : HasDerivAt
      (fun τ : ℝ => (1 - s) • K.branchGap F j (τ • e) + s • K.branchGap F' j (τ • e))
      ((1 - s) • fderiv ℝ (K.branchGap F j) 0 e + s • fderiv ℝ (K.branchGap F' j) 0 e) 0 :=
    ((hF.hasDerivAt_branchGap_ray j e).const_smul (1 - s)).add
      ((hF'.hasDerivAt_branchGap_ray j e).const_smul s)
  have h3 : (fun τ : ℝ => (1 - s) • K.branchGap F j (τ • e) + s • K.branchGap F' j (τ • e)) =
      fun τ : ℝ => blend F F' e (K.branch j true).1 (τ, s, (K.branch j true).2) -
        blend F F' e (K.branch j false).1 (τ, s, (K.branch j false).2) := by
    funext τ
    simp only [blend, branchGap]
    module
  rw [h3] at h2
  rw [((h1 _ _).sub (h1 _ _)).unique h2, hF.fderiv_branchGap j e, hF'.fderiv_branchGap j e]
  module

/-- The velocity of the straight-line family depends continuously on all parameters. -/
theorem continuous_fderiv_blend (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (i : Fin n) (v : ℝ × ℝ × ℝ) : Continuous fun z : ℝ × ℝ × ℝ => fderiv ℝ (blend F F' e i) z v :=
  ((contDiff_blend hF hF' e i).continuous_fderiv (by simp)).clm_apply continuous_const

/-- Near the parameter `0` all curves of the straight-line family between two unfoldings are
immersed. -/
theorem eventually_deriv_blend_ne_zero (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F')
    (e : Fin k → ℝ) : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (fun t' => blend F F' e i (τ, s, t')) t ≠ 0 := by
  have key : ∀ i, ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      fderiv ℝ (blend F F' e i) (τ, y) (0, 0, 1) ≠ 0 := by
    intro i
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro y hy
    refine (continuous_fderiv_blend hF hF' e i (0, 0, 1)).continuousAt.eventually_ne ?_
    rw [fderiv_blend_right_zero hF hF' e i y.1 hy.2]
    exact K.strand_deriv_ne_zero i y.2 hy.2
  filter_upwards [Filter.eventually_all.mpr key] with τ hτ s hs i t ht
  rw [(hasDerivAt_blend_right hF hF' e i τ s t).deriv]
  exact hτ i (s, t) ⟨hs, ht⟩

/-! ### Injectivity near the diagonal -/

/-- Near the parameter `0`, no curve of the straight-line family between two unfoldings meets
itself at two nearby parameters. -/
theorem eventually_blend_injOn_near (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F')
    (e : Fin k → ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, |τ| < δ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |t - t'| < δ →
        blend F F' e i (τ, s, t) = blend F F' e i (τ, s, t') → t = t' := by
  set C : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    (fun y : ℝ × ℝ => (((0 : ℝ), y.1, y.2), ((0 : ℝ), y.1, y.2))) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hC
  have hCc : IsCompact C := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have key : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Metric.thickening δ C ⊆ {q | meanDeriv (blend F F' e i) (0, 0, 1) q ≠ 0} := by
    intro i
    have hopen : IsOpen {q | meanDeriv (blend F F' e i) (0, 0, 1) q ≠ 0} :=
      isOpen_ne_fun (continuous_meanDeriv (contDiff_one_blend hF hF' e i) _) continuous_const
    have hsub : C ⊆ {q | meanDeriv (blend F F' e i) (0, 0, 1) q ≠ 0} := by
      rintro q ⟨y, hy, rfl⟩
      show meanDeriv (blend F F' e i) (0, 0, 1) ((0, y.1, y.2), (0, y.1, y.2)) ≠ 0
      rw [meanDeriv_self, fderiv_blend_right_zero hF hF' e i y.1 hy.2]
      exact K.strand_deriv_ne_zero i y.2 hy.2
    obtain ⟨r, hr, hthick⟩ := hCc.exists_thickening_subset_open hopen hsub
    filter_upwards [Ioc_mem_nhdsGT hr] with δ hδ
    exact (Metric.thickening_mono hδ.2 C).trans hthick
  filter_upwards [Filter.eventually_all.mpr key, eventually_mem_nhdsWithin] with δ hδ hδ0 τ hτ s
    hs i t ht t' ht' htt heq
  have hδ0' : (0 : ℝ) < δ := hδ0
  have hmem : ((τ, s, t'), (τ, s, t)) ∈ Metric.thickening δ C := by
    rw [Metric.mem_thickening_iff]
    refine ⟨((0, s, t'), (0, s, t')), ⟨(s, t'), ⟨hs, ht'⟩, rfl⟩, ?_⟩
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨⟨hτ, hδ0'⟩, hτ, hδ0', htt⟩
  have hne : meanDeriv (blend F F' e i) (0, 0, 1) ((τ, s, t'), (τ, s, t)) ≠ 0 := hδ i hmem
  have h0 := sub_eq_meanDeriv (contDiff_one_blend hF hF' e i) (τ, s, t') (τ, s, t)
  have hv : ((τ, s, t) : ℝ × ℝ × ℝ) - (τ, s, t') = (t - t') • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  rw [hv, meanDeriv_smul, heq, sub_self] at h0
  rcases smul_eq_zero.mp h0.symm with h | h
  · linarith
  · exact absurd h hne

/-! ### Injectivity far from the diagonal and from the double points -/

/-- Near the parameter `0`, two points of the curves of the straight-line family between two
unfoldings are distinct when their parameters are neither close to each other nor close to the
two parameters of a double point. -/
theorem eventually_blend_ne_far (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i',
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ¬ (i = i' ∧ |t - t'| < δ) →
      (∀ j b, ¬ (i = (K.branch j b).1 ∧ |t - (K.branch j b).2| < δ ∧
        i' = (K.branch j !b).1 ∧ |t' - (K.branch j !b).2| < δ)) →
      blend F F' e i (τ, s, t) ≠ blend F F' e i' (τ, s, t') := by
  have key : ∀ i i', ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      ({y : ℝ × ℝ × ℝ | i = i' ∧ |y.2.1 - y.2.2| < δ}ᶜ ∩
        ⋂ j, ⋂ b, {y : ℝ × ℝ × ℝ | i = (K.branch j b).1 ∧ |y.2.1 - (K.branch j b).2| < δ ∧
          i' = (K.branch j !b).1 ∧ |y.2.2 - (K.branch j !b).2| < δ}ᶜ),
      blend F F' e i (τ, y.1, y.2.1) - blend F F' e i' (τ, y.1, y.2.2) ≠ 0 := by
    intro i i'
    have hclosed : IsClosed ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        ({y : ℝ × ℝ × ℝ | i = i' ∧ |y.2.1 - y.2.2| < δ}ᶜ ∩
        ⋂ j, ⋂ b, {y : ℝ × ℝ × ℝ | i = (K.branch j b).1 ∧ |y.2.1 - (K.branch j b).2| < δ ∧
          i' = (K.branch j !b).1 ∧ |y.2.2 - (K.branch j !b).2| < δ}ᶜ)) := by
      refine (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).inter (IsClosed.inter ?_ ?_)
      · exact (isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
      · refine isClosed_iInter fun j => isClosed_iInter fun b => ?_
        exact (isOpen_const.and ((isOpen_lt (by fun_prop) continuous_const).and
          (isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)))).isClosed_compl
    have hcompact := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      hclosed inter_subset_left
    apply hcompact.eventually_forall_of_forall_eventually
    rintro y ⟨hy, hy1, hy2⟩
    have hcont : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
        blend F F' e i (z.1, z.2.1, z.2.2.1) - blend F F' e i' (z.1, z.2.1, z.2.2.2) :=
      ((contDiff_blend hF hF' e i).continuous.comp (by fun_prop)).sub
        ((contDiff_blend hF hF' e i').continuous.comp (by fun_prop))
    refine hcont.continuousAt.eventually_ne ?_
    show blend F F' e i (0, y.1, y.2.1) - blend F F' e i' (0, y.1, y.2.2) ≠ 0
    rw [blend_zero hF hF' e i y.1 hy.2.1, blend_zero hF hF' e i' y.1 hy.2.2, sub_ne_zero]
    intro heq
    rcases (K.strand_eq_iff (i, y.2.1) (i', y.2.2) hy.2.1 hy.2.2).mp heq with h | ⟨j, b, h1, h2⟩
    · apply hy1
      have e2 : y.2.1 = y.2.2 := congrArg Prod.snd h
      exact ⟨congrArg Prod.fst h, by rw [e2]; simpa using hδ⟩
    · simp only [mem_iInter, mem_compl_iff] at hy2
      apply hy2 j b
      have e1 : y.2.1 = (K.branch j b).2 := congrArg Prod.snd h1
      have e2 : y.2.2 = (K.branch j !b).2 := congrArg Prod.snd h2
      exact ⟨congrArg Prod.fst h1, by rw [e1]; simpa using hδ,
        congrArg Prod.fst h2, by rw [e2]; simpa using hδ⟩
  have key' := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (key i)
  filter_upwards [key'] with τ hτ s hs i i' t ht t' ht' h1 h2
  have := hτ i i' (s, t, t') ⟨⟨hs, ht, ht'⟩, h1, by
    simp only [mem_iInter, mem_compl_iff]
    exact h2⟩
  exact sub_ne_zero.mp this

/-! ### Injectivity near a double point -/

/-- In a direction `e` with `e j ≠ 0`, near the parameter `0` but not at it, the two branches of
the `j`-th double point are disjoint in every member of the straight-line family between two
unfoldings: a common point would give a linear relation between the mean velocities of the two
branches and their mean rate of separation, whose triple product does not vanish. -/
theorem eventually_blend_ne_cross (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (j : Fin k) (hej : e j ≠ 0) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, τ ≠ 0 → |τ| < δ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, |t - (K.branch j true).2| < δ →
        |t' - (K.branch j false).2| < δ →
        blend F F' e (K.branch j true).1 (τ, s, t) ≠
          blend F F' e (K.branch j false).1 (τ, s, t') := by
  have hc₁ := contDiff_one_blend hF hF' e (K.branch j true).1
  have hc₂ := contDiff_one_blend hF hF' e (K.branch j false).1
  -- the triple product, as a function of `w = (τ, s, t, t')`
  set D : ℝ × ℝ × ℝ × ℝ → ℝ := fun w =>
    dotL (cross
        (meanDeriv (blend F F' e (K.branch j true).1) (0, 0, 1)
          ((0, w.2.1, (K.branch j true).2), (w.1, w.2.1, w.2.2.1)))
        (meanDeriv (blend F F' e (K.branch j false).1) (0, 0, 1)
          ((0, w.2.1, (K.branch j false).2), (w.1, w.2.1, w.2.2.2))))
      (meanDeriv (blend F F' e (K.branch j true).1) (1, 0, 0)
          ((0, w.2.1, (K.branch j true).2), (w.1, w.2.1, w.2.2.1)) -
        meanDeriv (blend F F' e (K.branch j false).1) (1, 0, 0)
          ((0, w.2.1, (K.branch j false).2), (w.1, w.2.1, w.2.2.2))) with hD
  have hDc : Continuous D :=
    continuous_dotL_cross ((continuous_meanDeriv hc₁ _).comp (by fun_prop))
      ((continuous_meanDeriv hc₂ _).comp (by fun_prop))
      (((continuous_meanDeriv hc₁ _).comp (by fun_prop)).sub
        ((continuous_meanDeriv hc₂ _).comp (by fun_prop)))
  set C : Set (ℝ × ℝ × ℝ × ℝ) :=
    (fun s : ℝ => ((0 : ℝ), s, (K.branch j true).2, (K.branch j false).2)) '' Icc (0 : ℝ) 1
    with hC
  have hCc : IsCompact C := isCompact_Icc.image (by fun_prop)
  have hopen : IsOpen {w | D w ≠ 0} := isOpen_ne_fun hDc continuous_const
  have hsub : C ⊆ {w | D w ≠ 0} := by
    rintro w ⟨s, hs, rfl⟩
    show D (0, s, (K.branch j true).2, (K.branch j false).2) ≠ 0
    have hval : D (0, s, (K.branch j true).2, (K.branch j false).2) =
        e j * ((1 - s) * dotL (K.normal j) (fderiv ℝ (K.branchGap F j) 0 (Pi.single j 1)) +
          s * dotL (K.normal j) (fderiv ℝ (K.branchGap F' j) 0 (Pi.single j 1))) := by
      simp only [hD]
      rw [meanDeriv_self, meanDeriv_self, meanDeriv_self, meanDeriv_self,
        fderiv_blend_right_zero hF hF' e _ s (Ioo_subset_Icc_self (K.branch_mem j true)),
        fderiv_blend_right_zero hF hF' e _ s (Ioo_subset_Icc_self (K.branch_mem j false)),
        fderiv_blend_left_zero_sub hF hF' e j s]
      show dotL (K.normal j) _ = _
      rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [hval]
    exact mul_ne_zero hej
      (lt_convex (hF.dotL_normal_pos j) (hF'.dotL_normal_pos j) hs.1 hs.2).ne'
  obtain ⟨r, hr, hthick⟩ := hCc.exists_thickening_subset_open hopen hsub
  filter_upwards [Ioc_mem_nhdsGT hr] with δ hδ τ hτ0 hτ s hs t t' ht ht' heq
  have hmem : (τ, s, t, t') ∈ Metric.thickening r C := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(0, s, (K.branch j true).2, (K.branch j false).2), ⟨s, hs, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, sub_zero]
    simp only [max_lt_iff]
    exact ⟨lt_of_lt_of_le hτ hδ.2, hr, lt_of_lt_of_le ht hδ.2, lt_of_lt_of_le ht' hδ.2⟩
  have hne : D (τ, s, t, t') ≠ 0 := hthick hmem
  apply hne
  have hv : ∀ x x₀ : ℝ, ((τ, s, x) : ℝ × ℝ × ℝ) - (0, s, x₀) =
      τ • ((1, 0, 0) : ℝ × ℝ × ℝ) + (x - x₀) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    intro x x₀
    ext <;> simp
  have e1 := sub_eq_meanDeriv hc₁ (0, s, (K.branch j true).2) (τ, s, t)
  have e2 := sub_eq_meanDeriv hc₂ (0, s, (K.branch j false).2) (τ, s, t')
  rw [hv, meanDeriv_add hc₁, meanDeriv_smul, meanDeriv_smul] at e1
  rw [hv, meanDeriv_add hc₂, meanDeriv_smul, meanDeriv_smul] at e2
  have e0 : blend F F' e (K.branch j true).1 (0, s, (K.branch j true).2) =
      blend F F' e (K.branch j false).1 (0, s, (K.branch j false).2) := by
    rw [blend_zero hF hF' e _ s (Ioo_subset_Icc_self (K.branch_mem j true)),
      blend_zero hF hF' e _ s (Ioo_subset_Icc_self (K.branch_mem j false))]
    exact K.strand_branch_eq j
  rw [heq, e0] at e1
  have key : τ • (meanDeriv (blend F F' e (K.branch j true).1) (1, 0, 0)
        ((0, s, (K.branch j true).2), (τ, s, t)) -
      meanDeriv (blend F F' e (K.branch j false).1) (1, 0, 0)
        ((0, s, (K.branch j false).2), (τ, s, t'))) +
      (t - (K.branch j true).2) • meanDeriv (blend F F' e (K.branch j true).1) (0, 0, 1)
        ((0, s, (K.branch j true).2), (τ, s, t)) -
      (t' - (K.branch j false).2) • meanDeriv (blend F F' e (K.branch j false).1) (0, 0, 1)
        ((0, s, (K.branch j false).2), (τ, s, t')) = 0 := by
    have h3 := e1.symm.trans e2
    rw [← sub_eq_zero] at h3
    rw [← h3]
    module
  have h4 := congrArg (dotL (cross
    (meanDeriv (blend F F' e (K.branch j true).1) (0, 0, 1)
      ((0, s, (K.branch j true).2), (τ, s, t)))
    (meanDeriv (blend F F' e (K.branch j false).1) (0, 0, 1)
      ((0, s, (K.branch j false).2), (τ, s, t'))))) key
  rw [map_sub, map_add, map_smul, map_smul, map_smul, dotL_cross_left, dotL_cross_right,
    map_zero, smul_zero, smul_zero, add_zero, sub_zero, smul_eq_mul] at h4
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hτ0
  · exact h

/-! ### Uniqueness of the complete resolution up to isotopy -/

/-- For a direction `e` without vanishing coordinate there is a parameter `0 < τ ≤ 1` at which
every member of the straight-line family between the curves at `τ • e` of two unfoldings is an
injective immersion. -/
theorem exists_blend_injective (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F') (e : Fin k → ℝ)
    (he : ∀ j, e j ≠ 0) : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        deriv (fun t' => blend F F' e i (τ, s, t')) t ≠ 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        blend F F' e i (τ, s, t) = blend F F' e i' (τ, s, t') → i = i' ∧ t = t' := by
  obtain ⟨δ, hδ0, hnear, hcross⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
    (s := Ioi 0)).and ((eventually_blend_injOn_near hF hF' e).and
      (Filter.eventually_all.mpr fun j => eventually_blend_ne_cross hF hF' e j (he j)))).exists
  have hδ0' : (0 : ℝ) < δ := hδ0
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0'] with τ hτ
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
  have hle : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ≤ 1 := Iic_mem_nhds (by norm_num)
  obtain ⟨τ, hτ0, hτ1, hτi, hτf, hτδ⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
    (s := Ioi 0)).and ((hle.and ((eventually_deriv_blend_ne_zero hF hF' e).and
      ((eventually_blend_ne_far hF hF' e hδ0').and hsmall))).filter_mono
        nhdsWithin_le_nhds)).exists
  have hτ0' : (0 : ℝ) < τ := hτ0
  refine ⟨τ, hτ0', hτ1, hτi, ?_⟩
  intro s hs i i' t ht t' ht' heq
  by_cases h1 : i = i' ∧ |t - t'| < δ
  · obtain ⟨rfl, h1⟩ := h1
    exact ⟨rfl, hnear τ hτδ s hs i t ht t' ht' h1 heq⟩
  exfalso
  by_cases h2 : ∃ j b, i = (K.branch j b).1 ∧ |t - (K.branch j b).2| < δ ∧
      i' = (K.branch j !b).1 ∧ |t' - (K.branch j !b).2| < δ
  · obtain ⟨j, b, hi, hb, hi', hb'⟩ := h2
    subst hi hi'
    cases b
    · exact hcross j τ hτ0'.ne' hτδ s hs t' t hb' hb heq.symm
    · exact hcross j τ hτ0'.ne' hτδ s hs t t' hb hb' heq
  · exact hτf s hs i i' t ht t' ht' h1 (fun j b h => h2 ⟨j, b, h⟩) heq

/-- Any two complete resolutions of a singular string link consist of fixed-end isotopic string
links: up to isotopy, the result of replacing each double point by a crossing of a prescribed
sign does not depend on the choices made. -/
theorem IsResolution.fixedEndIsotopic {T T' : (Fin k → Bool) → TangleB n 0}
    (hT : K.IsResolution T) (hT' : K.IsResolution T') (ε : Fin k → Bool) :
    (T ε).FixedEndIsotopic (T' ε) := by
  obtain ⟨F, hF, hTF⟩ := hT
  obtain ⟨F', hF', hTF'⟩ := hT'
  set e : Fin k → ℝ := fun j => if ε j then 1 else -1 with he
  have he0 : ∀ j, e j ≠ 0 := fun j => by
    simp only [he]
    split_ifs <;> norm_num
  obtain ⟨τ, hτ0, hτ1, himm, hinj⟩ := exists_blend_injective hF hF' e he0
  have hτe : ∀ j, (τ • e) j ≠ 0 := fun j => by
    simpa using mul_ne_zero hτ0.ne' (he0 j)
  have hpos : ∀ j, 0 < e j * (τ • e) j := fun j => by
    have := he0 j
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_pos hτ0 (mul_self_pos.2 this)]
  obtain ⟨S, hS, hSh, hSa⟩ := hF.exists_stringLink hτe
  obtain ⟨S', hS', hS'h, hS'a⟩ := hF'.exists_stringLink hτe
  have h1 : (T ε).FixedEndIsotopic S :=
    hF.fixedEndIsotopic hpos (hTF ε).1.1 (hTF ε).2.1 (hTF ε).2.2 hS.1 hSh
      (fun i t _ => by rw [hSa])
  have h3 : (T' ε).FixedEndIsotopic S' :=
    hF'.fixedEndIsotopic hpos (hTF' ε).1.1 (hTF' ε).2.1 (hTF' ε).2.2 hS'.1 hS'h
      (fun i t _ => by rw [hS'a])
  have h2 : S.FixedEndIsotopic S' := by
    refine fixedEndIsotopic_of_path (fun s i t => blend F F' e i (τ, s, t))
      (hS.1.trans hS'.1.symm) (hSh.trans hS'h.symm) ?_ himm hinj ?_ ?_ ?_ ?_ ?_
    · intro i
      exact (contDiff_blend hF hF' e i).comp
        (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
    · intro s hs i t ht
      rw [hS.1, hSh]
      exact openBox_convex (hF.2.2.2.2.1 _ i t ht) (hF'.2.2.2.2.1 _ i t ht) hs
    · intro s _ i
      rw [hSa]
      simp only [blend]
      rw [(hF.2.2.2.1 _ i).1, (hF'.2.2.2.1 _ i).1, ← add_smul]
      simp
    · intro s _ i
      rw [hSa]
      simp only [blend]
      rw [(hF.2.2.2.1 _ i).2, (hF'.2.2.2.1 _ i).2, ← add_smul]
      simp
    · intro i t _
      rw [hSa]
      simp [blend]
    · intro i t _
      rw [hS'a]
      simp [blend]
  exact h1.trans (h2.trans h3.symm)

end SingularStringLink

/-! ### Stretching the box -/

/-- Multiplication by a positive number is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_stretch {c : ℝ} (hc : 0 < c) : IsIncrDiffeo fun z : ℝ => c * z :=
  ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hc, fun y => ⟨y / c, by field_simp⟩⟩

/-- The tangle stretched in height by the factor `c > 0`: its image under
`(x, y, z) ↦ (x, y, c z)`. -/
noncomputable def stretch {a b : ℕ} (T : TangleB a b) (c : ℝ) (hc : 0 < c) : TangleB a b :=
  T.rescale (fun x => x) (fun z => c * z) isIncrDiffeo_id (isIncrDiffeo_stretch hc) rfl
    (mul_zero c)

/-- The height of a stretched tangle. -/
@[simp] theorem stretch_height {a b : ℕ} (T : TangleB a b) (c : ℝ) (hc : 0 < c) :
    (T.stretch c hc).height = c * T.height := rfl

/-- The width of a stretched tangle. -/
@[simp] theorem stretch_width {a b : ℕ} (T : TangleB a b) (c : ℝ) (hc : 0 < c) :
    (T.stretch c hc).width = T.width := rfl

/-- The arcs of a stretched tangle. -/
theorem stretch_arc {a b : ℕ} (T : TangleB a b) (c : ℝ) (hc : 0 < c) (i : Fin a) (t : ℝ) :
    (T.stretch c hc).arc i t = ((T.arc i t).1, (T.arc i t).2.1, c * (T.arc i t).2.2) := rfl

/-- A stretched string link is a string link over the same points. -/
theorem IsStringLink.stretch {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} (hL : L.IsStringLink p)
    {c : ℝ} (hc : 0 < c) : (L.stretch c hc).IsStringLink p := by
  refine ⟨hL.1, fun i => ⟨?_, ?_⟩⟩
  · rw [stretch_arc, (hL.2 i).1]
    rfl
  · rw [stretch_arc, (hL.2 i).2]
    simp

/-- Stretching two fixed-end isotopic tangles by the same factor gives fixed-end isotopic
tangles. -/
theorem FixedEndIsotopic.stretch {a b : ℕ} {T T' : TangleB a b} (h : T.FixedEndIsotopic T')
    {c : ℝ} (hc : 0 < c) : (T.stretch c hc).FixedEndIsotopic (T'.stretch c hc) :=
  h.rescale isIncrDiffeo_id (isIncrDiffeo_stretch hc) rfl (mul_zero c)

/-- The triple product of three vectors stretched by the factor `c` in the third coordinate. -/
theorem tripleProduct_stretch (c : ℝ) (u v w : ℝ × ℝ × ℝ) :
    tripleProduct (u.1, u.2.1, c * u.2.2) (v.1, v.2.1, c * v.2.2) (w.1, w.2.1, c * w.2.2) =
      c * tripleProduct u v w := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const]
  ring

/-- The velocity of a curve stretched by the factor `c` in the third coordinate. -/
theorem deriv_stretch {c : ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun t => ((γ t).1, (γ t).2.1, c * (γ t).2.2)) t =
      ((deriv γ t).1, (deriv γ t).2.1, c * (deriv γ t).2.2) := by
  have h := hasDerivAt_scale (f := fun x => x) (g := fun z => c * z) (γ := γ) (t := t)
    (hasDerivAt_id _) (by simpa using (hasDerivAt_id ((γ t).2.2)).const_mul c) hγ.hasDerivAt
  rw [h.deriv, one_mul]

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ}

/-- The singular string link stretched in height by the factor `c > 0`: its image under
`(x, y, z) ↦ (x, y, c z)`, with the same parameter points of the double points. -/
noncomputable def stretch (K : SingularStringLink p k) (c : ℝ) (hc : 0 < c) :
    SingularStringLink p k where
  height := c * K.height
  strand i t := ((K.strand i t).1, (K.strand i t).2.1, c * (K.strand i t).2.2)
  branch := K.branch
  height_pos := mul_pos hc K.height_pos
  strand_zero i := by rw [K.strand_zero]
  strand_one i := by
    rw [K.strand_one]
    simp
  point_mem := K.point_mem
  strand_contDiff i :=
    contDiff_scale isIncrDiffeo_id (isIncrDiffeo_stretch hc) (K.strand_contDiff i)
  strand_deriv_ne_zero i t ht :=
    deriv_scale_ne_zero isIncrDiffeo_id (isIncrDiffeo_stretch hc) (K.strand_contDiff i)
      (K.strand_deriv_ne_zero i t ht)
  strand_mem_openBox i t ht :=
    scale_mem_openBox isIncrDiffeo_id (isIncrDiffeo_stretch hc) rfl (mul_zero c)
      (K.strand_mem_openBox i t ht)
  branch_mem := K.branch_mem
  strand_eq_iff q q' hq hq' := by
    rw [← K.strand_eq_iff q q' hq hq']
    exact ⟨fun h => scale_injective isIncrDiffeo_id (isIncrDiffeo_stretch hc) h,
      fun h => by rw [h]⟩
  branch_injective := K.branch_injective
  transversal j := by
    have hd : ∀ (i : Fin n) (t : ℝ), DifferentiableAt ℝ (K.strand i) t := fun i t =>
      ((K.strand_contDiff i).differentiable (by simp)) t
    rw [deriv_stretch (hd _ _), deriv_stretch (hd _ _), LinearIndependent.pair_iff]
    intro x y hxy
    refine LinearIndependent.pair_iff.1 (K.transversal j) x y ?_
    have e1 := congrArg Prod.fst hxy
    have e2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hxy
    have e3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hxy
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa using e1
    · simpa using e2
    · have : c * (x * (deriv (K.strand (K.branch j true).1) (K.branch j true).2).2.2 +
          y * (deriv (K.strand (K.branch j false).1) (K.branch j false).2).2.2) = 0 := by
        linarith
      simpa using (mul_eq_zero.1 this).resolve_left hc.ne'

/-- The height of a stretched singular string link. -/
@[simp] theorem stretch_height (K : SingularStringLink p k) (c : ℝ) (hc : 0 < c) :
    (K.stretch c hc).height = c * K.height := rfl

/-- Stretching an unfolding of a singular string link gives an unfolding of the stretched
singular string link. -/
theorem IsUnfolding.stretch {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) {c : ℝ} (hc : 0 < c) :
    (K.stretch c hc).IsUnfolding
      fun u i t => ((F u i t).1, (F u i t).2.1, c * (F u i t).2.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF
  have hsm : ∀ (u : Fin k → ℝ) (i : Fin n), ContDiff ℝ ∞ (F u i) := fun u i =>
    (h1 i).comp (contDiff_const.prodMk contDiff_id)
  have hdt : ∀ (u : Fin k → ℝ) (i : Fin n) (t : ℝ), DifferentiableAt ℝ (F u i) t := fun u i t =>
    ((hsm u i).differentiable (by simp)) t
  have hds : ∀ (u : Fin k → ℝ) (j : Fin k) (i : Fin n) (t : ℝ),
      DifferentiableAt ℝ (fun s => F (Function.update u j s) i t) 0 := by
    intro u j i t
    have hc1 : ContDiff ℝ ∞ fun s : ℝ => (Function.update u j s, t) :=
      (_root_.contDiff_update ∞ u j).prodMk contDiff_const
    exact (((h1 i).comp hc1).differentiable (by simp)) 0
  refine ⟨fun i => contDiff_scale isIncrDiffeo_id (isIncrDiffeo_stretch hc) (h1 i),
    fun i t ht => ?_, fun u i t ht => deriv_scale_ne_zero isIncrDiffeo_id
      (isIncrDiffeo_stretch hc) (hsm u i) (h3 u i t ht), fun u i => ⟨?_, ?_⟩,
    fun u i t ht => scale_mem_openBox isIncrDiffeo_id (isIncrDiffeo_stretch hc) rfl (mul_zero c)
      (h5 u i t ht), fun u q q' hq hq' => ?_, fun u j hj => ?_⟩
  · show ((F 0 i t).1, (F 0 i t).2.1, c * (F 0 i t).2.2) = _
    rw [h2 i t ht]
    rfl
  · show ((F u i 0).1, (F u i 0).2.1, c * (F u i 0).2.2) = _
    rw [(h4 u i).1]
    rfl
  · show ((F u i 1).1, (F u i 1).2.1, c * (F u i 1).2.2) = _
    rw [(h4 u i).2]
    simp
  · refine Iff.trans ⟨fun h => scale_injective isIncrDiffeo_id (isIncrDiffeo_stretch hc) h,
      fun h => ?_⟩ (h6 u q q' hq hq')
    show ((F u q.1 q.2).1, (F u q.1 q.2).2.1, c * (F u q.1 q.2).2.2) = _
    rw [h]
  · show 0 < tripleProduct
      (deriv (fun t => ((F u (K.branch j true).1 t).1, (F u (K.branch j true).1 t).2.1,
        c * (F u (K.branch j true).1 t).2.2)) (K.branch j true).2)
      (deriv (fun t => ((F u (K.branch j false).1 t).1, (F u (K.branch j false).1 t).2.1,
        c * (F u (K.branch j false).1 t).2.2)) (K.branch j false).2)
      (deriv (fun s => ((F (Function.update u j s) (K.branch j true).1 (K.branch j true).2).1,
          (F (Function.update u j s) (K.branch j true).1 (K.branch j true).2).2.1,
          c * (F (Function.update u j s) (K.branch j true).1 (K.branch j true).2).2.2)) 0 -
        deriv (fun s => ((F (Function.update u j s) (K.branch j false).1 (K.branch j false).2).1,
          (F (Function.update u j s) (K.branch j false).1 (K.branch j false).2).2.1,
          c * (F (Function.update u j s) (K.branch j false).1 (K.branch j false).2).2.2)) 0)
    rw [deriv_stretch (hdt _ _ _), deriv_stretch (hdt _ _ _), deriv_stretch (hds _ _ _ _),
      deriv_stretch (hds _ _ _ _)]
    have key := tripleProduct_stretch c (deriv (F u (K.branch j true).1) (K.branch j true).2)
      (deriv (F u (K.branch j false).1) (K.branch j false).2)
      (deriv (fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
        deriv (fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) 0)
    simp only [Prod.fst_sub, Prod.snd_sub, mul_sub] at key
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, key]
    exact mul_pos hc (h7 u j hj)

/-- Stretching a complete resolution of a singular string link gives a complete resolution of
the stretched singular string link. -/
theorem IsResolution.stretch {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0}
    (hT : K.IsResolution T) {c : ℝ} (hc : 0 < c) :
    (K.stretch c hc).IsResolution fun ε => (T ε).stretch c hc := by
  obtain ⟨F, hF, hTF⟩ := hT
  refine ⟨_, hF.stretch hc, fun ε => ⟨(hTF ε).1.stretch hc, ?_, fun i t ht => ?_⟩⟩
  · show c * (T ε).height = c * K.height
    rw [(hTF ε).2.1]
  · rw [TangleB.stretch_arc, (hTF ε).2.2 i t ht]

end SingularStringLink

/-! ### Dropping strings -/

/-- The tangle without closed components formed by the arcs `T.arc (f i)` of the tangle `T`, for
an injective map `f` of indices: the tangle `T` with the arcs outside the range of `f` dropped. -/
def dropArcs {n n' : ℕ} (T : TangleB n 0) (f : Fin n' → Fin n) (hf : Function.Injective f) :
    TangleB n' 0 :=
  ofStrands T.width T.height T.width_pos T.height_pos (fun i => T.arc (f i))
    (fun i => T.arc_contDiff (f i)) (fun i => T.arc_deriv_ne_zero (f i))
    (fun i i' t ht t' ht' e =>
      ⟨hf (T.arc_injective (f i) (f i') t ht t' ht' e).1,
        (T.arc_injective (f i) (f i') t ht t' ht' e).2⟩)
    (fun i => T.arc_mem_openBox (f i)) (fun i => T.arc_zero_mem (f i))
    (fun i => T.arc_one_mem (f i))

/-- Dropping strings of a string link gives a string link over the remaining points. -/
theorem IsStringLink.dropArcs {n n' : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} (hL : L.IsStringLink p)
    (f : Fin n' → Fin n) (hf : Function.Injective f) :
    (L.dropArcs f hf).IsStringLink fun i => p (f i) :=
  ⟨hL.1, fun i => hL.2 (f i)⟩

/-- Dropping the same strings of two string links that are isotopic with fixed end points gives
string links that are isotopic with fixed end points. -/
theorem IsStringLink.fixedEndIsotopic_dropArcs {n n' : ℕ} {p : Fin n → ℝ} {L L' : TangleB n 0}
    (hL : L.IsStringLink p) (hL' : L'.IsStringLink p) (h : L.FixedEndIsotopic L')
    (f : Fin n' → Fin n) (hf : Function.Injective f) :
    (L.dropArcs f hf).FixedEndIsotopic (L'.dropArcs f hf) := by
  obtain ⟨F, hF, hends, ⟨σ, τ, φ, ψ, h0⟩, ⟨σ', τ', φ', ψ', h1⟩⟩ := h
  have hp : Function.Injective p := by
    intro k l hkl
    refine (L.arc_injective k l 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
      ?_).1
    rw [(hL.2 k).1, (hL.2 l).1, hkl]
  -- the renumbering of the arcs along the isotopy is trivial, as the end points are fixed
  have hσ' : ∀ k, σ' (σ k) = k := by
    intro k
    apply hp
    have e : L'.arc (σ' (σ k)) 0 = L.arc k 0 := by
      rw [h1.arc_eq (σ k) (left_mem_Icc.2 zero_le_one), h1.arc_zero, (hends 1 (σ k)).1,
        h0.arc_eq k (left_mem_Icc.2 zero_le_one), h0.arc_zero]
    have e3 := (hL'.2 (σ' (σ k))).1
    rw [e, (hL.2 k).1] at e3
    exact (congrArg Prod.fst e3).symm
  have hσf : Function.Injective fun i => σ (f i) := σ.injective.comp hf
  refine ⟨fun s => (F s).dropArcs (fun i => σ (f i)) hσf, ⟨fun s => hF.1 s, fun s => hF.2.1 s,
    fun i => hF.2.2.1 (σ (f i)), fun j => j.elim0⟩, fun s i => hends s (σ (f i)), ?_, ?_⟩
  · exact ⟨1, 1, fun i => φ (f i), fun j => j.elim0, h0.1, h0.2.1,
      fun i => ⟨(h0.2.2.1 (f i)).1, (h0.2.2.1 (f i)).2.1, (h0.2.2.1 (f i)).2.2.1,
        fun t ht => (h0.2.2.1 (f i)).2.2.2 t ht⟩, fun j => j.elim0⟩
  · refine ⟨1, 1, fun i => φ' (σ (f i)), fun j => j.elim0, h1.1, h1.2.1,
      fun i => ⟨(h1.2.2.1 (σ (f i))).1, (h1.2.2.1 (σ (f i))).2.1, (h1.2.2.1 (σ (f i))).2.2.1,
        fun t ht => ?_⟩, fun j => j.elim0⟩
    have e := (h1.2.2.1 (σ (f i))).2.2.2 t ht
    rw [hσ' (f i)] at e
    exact e

namespace SingularStringLink

variable {n n' k : ℕ} {p : Fin n → ℝ}

/-- A parameter point `q` on the strings kept is carried by the injective map `f` of indices to
the parameter point `x` exactly when `q` is the point with the parameter of `x` on the string
`i`, if `f i` is the string of `x`. -/
theorem map_fst_eq_iff {f : Fin n' → Fin n} (hf : Function.Injective f) (q : Fin n' × ℝ)
    (x : Fin n × ℝ) (i : Fin n') (hi : f i = x.1) : (f q.1, q.2) = x ↔ q = (i, x.2) := by
  obtain ⟨a, t⟩ := q
  obtain ⟨b, s⟩ := x
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨hf (h.1.trans hi.symm), h.2⟩, fun h => ⟨by rw [h.1]; exact hi, h.2⟩⟩

/-- The singular string link formed by the strings `K.strand (f i)` of the singular string link
`K`, for an injective map `f` of indices such that both branches of every double point of `K` lie
on such strings: the string of index `g j b` is the one through the branch `b` of the `j`-th
double point. -/
def dropStrands (K : SingularStringLink p k) (f : Fin n' → Fin n) (hf : Function.Injective f)
    (g : Fin k → Bool → Fin n') (hg : ∀ j b, f (g j b) = (K.branch j b).1) :
    SingularStringLink (fun i => p (f i)) k where
  height := K.height
  strand i := K.strand (f i)
  branch j b := (g j b, (K.branch j b).2)
  height_pos := K.height_pos
  strand_zero i := K.strand_zero (f i)
  strand_one i := K.strand_one (f i)
  point_mem i := K.point_mem (f i)
  strand_contDiff i := K.strand_contDiff (f i)
  strand_deriv_ne_zero i := K.strand_deriv_ne_zero (f i)
  strand_mem_openBox i := K.strand_mem_openBox (f i)
  branch_mem j b := K.branch_mem j b
  strand_eq_iff q q' hq hq' := by
    rw [K.strand_eq_iff (f q.1, q.2) (f q'.1, q'.2) hq hq']
    exact or_congr (map_fst_eq_iff hf q (f q'.1, q'.2) q'.1 rfl)
      (exists_congr fun j => exists_congr fun b =>
        and_congr (map_fst_eq_iff hf q _ _ (hg j b)) (map_fst_eq_iff hf q' _ _ (hg j (!b))))
  branch_injective j b j' b' h := by
    refine K.branch_injective j b j' b' (Prod.ext ?_ (Prod.mk.inj h).2)
    rw [← hg j b, ← hg j' b', (Prod.mk.inj h).1]
  transversal j := by
    show LinearIndependent ℝ ![deriv (K.strand (f (g j true))) (K.branch j true).2,
      deriv (K.strand (f (g j false))) (K.branch j false).2]
    rw [hg, hg]
    exact K.transversal j

/-- An unfolding of a singular string link restricts to an unfolding of the singular string link
formed by some of its strings, when these carry all the double points. -/
theorem IsUnfolding.dropStrands {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) (f : Fin n' → Fin n)
    (hf : Function.Injective f) (g : Fin k → Bool → Fin n')
    (hg : ∀ j b, f (g j b) = (K.branch j b).1) :
    (K.dropStrands f hf g hg).IsUnfolding fun u i => F u (f i) := by
  obtain ⟨hsm, h0, hder, hends, hbox, hinj, hsign⟩ := hF
  refine ⟨fun i => hsm (f i), fun i => h0 (f i), fun u i => hder u (f i),
    fun u i => hends u (f i), fun u i => hbox u (f i), fun u q q' hq hq' => ?_,
    fun u j hu => ?_⟩
  · rw [hinj u (f q.1, q.2) (f q'.1, q'.2) hq hq']
    exact or_congr (map_fst_eq_iff hf q (f q'.1, q'.2) q'.1 rfl)
      (exists_congr fun j => exists_congr fun b => and_congr Iff.rfl
        (and_congr (map_fst_eq_iff hf q _ _ (hg j b)) (map_fst_eq_iff hf q' _ _ (hg j (!b)))))
  · show 0 < tripleProduct (deriv (F u (f (g j true))) (K.branch j true).2)
      (deriv (F u (f (g j false))) (K.branch j false).2)
      (deriv (fun s => F (Function.update u j s) (f (g j true)) (K.branch j true).2) 0 -
        deriv (fun s => F (Function.update u j s) (f (g j false)) (K.branch j false).2) 0)
    rw [hg, hg]
    exact hsign u j hu

/-- Dropping strings that carry no double point from a complete resolution of a singular string
link gives a complete resolution of the singular string link formed by the other strings. -/
theorem IsResolution.dropArcs {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0}
    (hT : K.IsResolution T) (f : Fin n' → Fin n) (hf : Function.Injective f)
    (g : Fin k → Bool → Fin n') (hg : ∀ j b, f (g j b) = (K.branch j b).1) :
    (K.dropStrands f hf g hg).IsResolution fun ε => (T ε).dropArcs f hf := by
  obtain ⟨F, hF, hTF⟩ := hT
  exact ⟨_, hF.dropStrands f hf g hg, fun ε =>
    ⟨(hTF ε).1.dropArcs f hf, (hTF ε).2.1, fun i t ht => (hTF ε).2.2 (f i) t ht⟩⟩

/-- If a branch of the `j`-th double point of a singular string link lies on a string that is
dropped, the members of a complete resolution that differ only in the resolution of the `j`-th
double point become fixed-end isotopic when the strings are dropped. -/
theorem IsResolution.fixedEndIsotopic_dropArcs_update {K : SingularStringLink p k}
    {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T) (f : Fin n' → Fin n)
    (hf : Function.Injective f) {j : Fin k} (hj : ∃ b, (K.branch j b).1 ∉ Set.range f)
    (ε : Fin k → Bool) (c : Bool) :
    ((T ε).dropArcs f hf).FixedEndIsotopic ((T (Function.update ε j c)).dropArcs f hf) := by
  obtain ⟨F, ⟨hsm, h0, hder, hends, hbox, hinj, hsign⟩, hTF⟩ := hT
  set u : Fin k → ℝ := fun i => if ε i then 1 else -1 with hu
  set u' : Fin k → ℝ := fun i => if Function.update ε j c i then 1 else -1 with hu'
  have hne : ∀ s : ℝ, ∀ i, i ≠ j → ((1 - s) • u + s • u') i ≠ 0 := by
    intro s i hi
    have e : u' i = u i := by simp [hu, hu', Function.update_of_ne hi]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    have : (1 - s) * u i + s * u i = u i := by ring
    rw [this]
    simp only [hu]
    split_ifs <;> norm_num
  refine fixedEndIsotopic_of_path (fun s i => F ((1 - s) • u + s • u') (f i))
    ((hTF ε).1.1.trans (hTF _).1.1.symm) ((hTF ε).2.1.trans (hTF _).2.1.symm) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · intro i
    exact (hsm (f i)).comp ((((contDiff_const.sub contDiff_fst).smul contDiff_const).add
      (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  · intro s _ i t ht
    exact hder _ (f i) t ht
  · intro s _ i i' t ht t' ht' heq
    rcases (hinj _ (f i, t) (f i', t') ht ht').mp heq with h | ⟨j', b', hz, h1, h2⟩
    · exact ⟨hf (congrArg Prod.fst h), congrArg Prod.snd h⟩
    · exfalso
      by_cases hj' : j' = j
      · subst hj'
        obtain ⟨b, hb⟩ := hj
        rcases Bool.eq_or_eq_not b b' with rfl | rfl
        · exact hb ⟨i, congrArg Prod.fst h1⟩
        · exact hb ⟨i', congrArg Prod.fst h2⟩
      · exact hne s j' hj' hz
  · intro s _ i t ht
    show F _ (f i) t ∈ openBox (T ε).width (T ε).height
    rw [(hTF ε).1.1, (hTF ε).2.1]
    exact hbox _ (f i) t ht
  · intro s _ i
    show F _ (f i) 0 = (T ε).arc (f i) 0
    rw [(hTF ε).2.2 (f i) 0 (left_mem_Icc.2 zero_le_one), (hends _ (f i)).1, (hends _ (f i)).1]
  · intro s _ i
    show F _ (f i) 1 = (T ε).arc (f i) 1
    rw [(hTF ε).2.2 (f i) 1 (right_mem_Icc.2 zero_le_one), (hends _ (f i)).2, (hends _ (f i)).2]
  · intro i t ht
    show F _ (f i) t = (T ε).arc (f i) t
    rw [(hTF ε).2.2 (f i) t ht, sub_zero, one_smul, zero_smul, add_zero]
  · intro i t ht
    show F _ (f i) t = (T (Function.update ε j c)).arc (f i) t
    rw [(hTF _).2.2 (f i) t ht, sub_self, zero_smul, one_smul, zero_add]

end SingularStringLink

/-- Changing one entry of a sequence of truth values changes the sign `(-1) ^ m`, where `m` is
the number of entries false. -/
theorem neg_one_pow_card_filter_update_not {k : ℕ} (ε : Fin k → Bool) (j : Fin k) :
    (-1 : ℤ) ^ (Finset.univ.filter fun i => Function.update ε j (!ε j) i = false).card =
      -(-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card := by
  classical
  rcases hε : ε j with _ | _
  · have e : (Finset.univ.filter fun i => ε i = false) =
        insert j (Finset.univ.filter fun i => Function.update ε j (!false) i = false) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [hε]
      · simp [hi]
    rw [e, Finset.card_insert_of_notMem (by simp), pow_succ]
    ring
  · have e : (Finset.univ.filter fun i => Function.update ε j (!true) i = false) =
        insert j (Finset.univ.filter fun i => ε i = false) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]
    rw [e, Finset.card_insert_of_notMem (by simp [hε]), pow_succ]
    ring

/-- The alternating sum over the sequences of `k` truth values of a function that does not depend
on the `j`-th entry vanishes. -/
theorem sum_neg_one_pow_smul_eq_zero_of_update {A : Type*} [AddCommGroup A] {k : ℕ} (j : Fin k)
    (w : (Fin k → Bool) → A) (hw : ∀ ε, w (Function.update ε j (!ε j)) = w ε) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = false).card • w ε = 0 := by
  classical
  refine Finset.sum_involution (fun ε _ => Function.update ε j (!ε j)) (fun ε _ => ?_)
    (fun ε _ _ he => ?_) (fun ε _ => Finset.mem_univ _) (fun ε _ => ?_)
  · rw [neg_one_pow_card_filter_update_not, hw, neg_smul, add_neg_cancel]
  · have := congrFun he j
    simp at this
  · simp

end TangleB
