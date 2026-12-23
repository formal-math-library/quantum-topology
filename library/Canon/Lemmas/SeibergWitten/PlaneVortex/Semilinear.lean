/-
Semilinear equations between a subsolution and a supersolution.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Subsolution

/-!
# Semilinear equations

Let `a` be a subsolution of the equation `Δ g = F (x, g)` on a Euclidean space and `b` a
supersolution above it.  Between them there is a solution.  On a ball it is the limit of an
increasing sequence, each member of which solves a linear equation with the previous one on the
right.  The solutions on larger and larger balls have a convergent subsequence.

## Main results

* `SeibergWitten.PlaneVortex.exists_limit_of_laplacian_eq`: limits of solutions on growing balls.
* `SeibergWitten.PlaneVortex.exists_laplacian_eq_between`: the solution.
-/

open Filter FloerAnalysis InnerProductSpace Laplacian Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Limits of solutions** of a semilinear equation on growing balls. -/
theorem exists_limit_of_laplacian_eq {Ψ : E × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {w : ℕ → E → ℝ}
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hb : ∀ r, ∃ M, ∀ n, ∀ z ∈ ball (0 : E) r, |w n z| ≤ M)
    (h : ∀ r, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : E) r, Δ (w n) z = Ψ (z, w n z)) :
    ∃ (φ : ℕ → ℕ) (g : E → ℝ), StrictMono φ ∧ ContDiff ℝ ∞ g ∧
      (∀ z, Tendsto (fun n => w (φ n) z) atTop (𝓝 (g z))) ∧ ∀ z, Δ g z = Ψ (z, g z) := by
  have h1 (k : ℕ) (r : ℝ) : ∃ N, HasUniformDerivBounds k (fun i => w (N + i)) (ball 0 r) := by
    induction k generalizing r with
    | zero =>
      obtain ⟨M, hM⟩ := hb r
      refine ⟨0, fun i => ((hw _).of_le (by simp)).contDiffOn, fun j hj => ⟨M, fun i z hz => ?_⟩⟩
      obtain rfl : j = 0 := by simpa using hj
      exact norm_iteratedFDerivWithin_zero.trans_le (hM _ z hz)
    | succ k ih =>
      obtain ⟨N₁, hN₁⟩ := ih (r + 2)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (h (r + 2))
      obtain ⟨M, hM⟩ := hb (r + 2)
      have h2 : HasUniformDerivBounds k (fun i => w (max N₁ N₂ + i)) (ball 0 (r + 2)) := by
        refine (hN₁.comp_index fun i => max N₁ N₂ - N₁ + i).congr fun i z _ => ?_
        simp only [← add_assoc, Nat.add_sub_cancel' (le_max_left N₁ N₂)]
      refine ⟨max N₁ N₂, mod_cast hasUniformDerivBounds_succ (fun i => hw _) le_rfl h2 ?_⟩
      have hs : UniqueDiffOn ℝ (ball (0 : E) (r + 2)) := isOpen_ball.uniqueDiffOn
      have h3 : HasUniformDerivBounds k (fun _ : ℕ => Ψ) (ball 0 (max (r + 2) (M + 1))) :=
        .of_contDiffOn_isCompact (hΨ.of_le (mod_cast le_top)).contDiffOn uniqueDiffOn_univ
          (isCompact_closedBall 0 _) (subset_univ _) ball_subset_closedBall isOpen_ball.uniqueDiffOn
      refine (h3.comp ((HasUniformDerivBounds.of_clm (.id ℝ E) isBounded_ball hs).prodMk h2 hs)
        isOpen_ball.uniqueDiffOn hs fun i z hz => ?_).congr fun i z hz =>
          hN₂ _ ((le_max_right _ _).trans (Nat.le_add_right _ _)) z hz
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (lt_max_of_lt_left (mem_ball_zero_iff.1 hz))
        (lt_max_of_lt_right ((hM _ z hz).trans_lt (lt_add_one M)))
  obtain ⟨φ, g, hφ, hg, hg0, hgk⟩ := exists_subseq_contDiffOn_tendsto convex_univ uniqueDiffOn_univ
    (f := w) fun x _ => ⟨1, one_pos, Eventually.of_forall fun n => (hw n).contDiffOn, fun k => by
      obtain ⟨N, hN⟩ := h1 k (‖x‖ + 1)
      obtain ⟨C, hC⟩ := hN.2 k le_rfl
      refine ⟨C, (eventually_ge_atTop N).mono fun n hn y hy => ?_⟩
      have h2 : y ∈ ball (0 : E) (‖x‖ + 1) :=
        ball_subset_ball' (by rw [dist_zero_right, add_comm]) hy.2
      have h3 : ‖iteratedFDerivWithin ℝ k (w (N + (n - N))) (ball 0 (‖x‖ + 1)) y‖ ≤ C :=
        hC (n - N) y h2
      rwa [iteratedFDerivWithin_of_isOpen k isOpen_ball h2, Nat.add_sub_cancel' hn,
        ← iteratedFDerivWithin_univ] at h3⟩
  have h2 (z : E) : Tendsto (fun n => w (φ n) z) atTop (𝓝 (g z)) := hg0.tendsto_at (mem_univ z)
  refine ⟨φ, g, hφ, contDiffOn_univ.1 hg, h2, fun z => ?_⟩
  have h3 (m : Fin 2 → E) : Tendsto (fun n => iteratedFDeriv ℝ 2 (w (φ n)) z m) atTop
      (𝓝 (iteratedFDeriv ℝ 2 g z m)) := by
    have h4 := (hgk 2).tendsto_at (mem_univ z)
    simp only [iteratedFDerivWithin_univ] at h4
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ m).continuous.tendsto _).comp h4
  have h4 : Tendsto (fun n => Δ (w (φ n)) z) atTop (𝓝 (Δ g z)) := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact tendsto_finsetSum _ fun i _ => h3 _
  refine tendsto_nhds_unique h4 (((hΨ.continuous.tendsto (z, g z)).comp
    (tendsto_const_nhds.prodMk_nhds (h2 z))).congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (h (‖z‖ + 1))] with n hn
  exact (hn z (mem_ball_zero_iff.2 (lt_add_one _))).symm

/-- **Maximum principle** for functions that are at most zero at infinity. -/
private theorem nonpos_of_le_tendsto_zero {c : ℝ} (hc : 0 < c) {u v : E → ℝ} (hu : ContDiff ℝ 2 u)
    (huv : ∀ z, u z ≤ v z) (hv : Tendsto v (cocompact E) (𝓝 0)) (h : ∀ z, c * u z ≤ Δ u z) (z : E) :
    u z ≤ 0 := by
  by_contra! hz
  obtain ⟨x, hx⟩ := hu.continuous.exists_forall_ge' z
    ((hv.eventually_lt_const hz).mono fun w hw => (huv w).trans hw.le)
  have h1 : IsLocalMax u x := Eventually.of_forall hx
  replace h1 := h1.laplacian_nonpos hu.contDiffAt
  nlinarith [h x, hx z]

variable {F : E × ℝ → ℝ} {a b : E → ℝ} {C : ℝ}

/-- The solution on a ball. -/
private theorem exists_laplacian_eq_on_ball (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hab : ∀ z, a z ≤ b z) (hC : ∀ z, Δ b z - Δ a z ≤ C * (b z - a z))
    (hsub : ∀ z, F (z, a z) ≤ Δ a z) (hsup : ∀ z, Δ b z ≤ F (z, b z)) (r : ℝ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, g z ∈ Icc (a z) (b z)) ∧
      ∀ z ∈ ball (0 : E) r, Δ g z = F (z, g z) := by
  let χ : ContDiffBump (0 : E) := ⟨max r 1, max r 1 + 1, by positivity, by linarith⟩
  let G (p : E × ℝ) : ℝ := F (p.1, a p.1 + p.2) - Δ a p.1
  have hG : ContDiff ℝ ∞ G := (hF.comp (contDiff_fst.prodMk
    ((ha.comp contDiff_fst).add contDiff_snd))).sub ((contDiff_laplacian ha).comp contDiff_fst)
  have hd : ContDiff ℝ ∞ fun z => b z - a z := hb.sub ha
  -- the constant of the linear equations
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) χ.rOut).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : E) χ.rOut).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := M))).exists_bound_of_continuousOn
      (hG.continuous_fderiv (by simp)).continuousOn
  set c := |L| + |C| + 1
  have hc : 0 < c := by positivity
  let Φ (z : E) (t : ℝ) : ℝ := χ z * (c * t - G (z, t))
  have hΦ : ContDiff ℝ ∞ fun p : E × ℝ => Φ p.1 p.2 :=
    (χ.contDiff.comp contDiff_fst).mul ((contDiff_const.mul contDiff_snd).sub hG)
  have hΦm (z : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b z - a z) : Φ z s ≤ Φ z t := by
    by_cases hz : z ∈ closedBall (0 : E) χ.rOut
    · refine mul_le_mul_of_nonneg_left ?_ χ.nonneg
      have ht' : t ≤ M := ht.trans ((le_abs_self _).trans (hM z hz))
      have h1 := ((convex_closedBall (0 : E) χ.rOut).prod
        (convex_Icc (0 : ℝ) M)).norm_image_sub_le_of_norm_fderiv_le
          (fun p _ => hG.differentiable (by simp) p) (fun p hp => (hL p hp).trans (le_abs_self L))
          (mk_mem_prod hz ⟨hs, hst.trans ht'⟩) (mk_mem_prod hz ⟨hs.trans hst, ht'⟩)
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
        Real.norm_of_nonneg (sub_nonneg.2 hst)] at h1
      have h2 := (le_abs_self _).trans h1
      simp only [c]
      nlinarith [abs_nonneg C]
    · simp only [Φ, χ.zero_of_le_dist (not_le.1 hz).le, zero_mul, le_refl]
  have hΦ0 (z : E) : 0 ≤ Φ z 0 := by
    refine mul_nonneg χ.nonneg ?_
    simp only [G, mul_zero, add_zero]
    linarith [hsub z]
  have hΦb (z : E) : Φ z (b z - a z) ≤ c * (b z - a z) - (Δ b z - Δ a z) := by
    have h1 : Δ b z - Δ a z ≤ G (z, b z - a z) := by
      simp only [G, add_sub_cancel]
      linarith [hsup z]
    have h2 : 0 ≤ c * (b z - a z) - (Δ b z - Δ a z) := by
      simp only [c]
      nlinarith [hC z, le_abs_self C, abs_nonneg L, hab z]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h1 _) χ.nonneg).trans
      (mul_le_of_le_one_left h2 χ.le_one)
  -- the iteration
  have step (w : E → ℝ) (hw : ContDiff ℝ ∞ w) : ∃ w' : E → ℝ, ContDiff ℝ ∞ w' ∧
      Tendsto w' (cocompact E) (𝓝 0) ∧ ∀ z, c * w' z - Δ w' z = Φ z (w z) :=
    exists_sub_laplacian_eq hc (hΦ.comp (contDiff_id.prodMk hw)) χ.hasCompactSupport.mul_right
  choose! S hS1 hS2 hS3 using step
  let w (n : ℕ) : E → ℝ := Nat.rec 0 (fun _ w => S w) n
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := by
    induction n with
    | zero => exact contDiff_const
    | succ n ih => exact hS1 _ ih
  have hw0 (n : ℕ) : Tendsto (w n) (cocompact E) (𝓝 0) := by
    cases n with
    | zero => exact tendsto_const_nhds
    | succ n => exact hS2 _ (hw n)
  have hwS (n : ℕ) (z : E) : c * w (n + 1) z - Δ (w (n + 1)) z = Φ z (w n z) := hS3 _ (hw n) z
  have hw2 (n : ℕ) : ContDiff ℝ 2 (w n) := contDiff_infty.1 (hw n) 2
  have hsubΔ {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : E) :
      Δ (fun z => u z - v z) x = Δ u x - Δ v x := hu.contDiffAt.laplacian_sub hv.contDiffAt
  have hcomp (n : ℕ) (h : ∀ z, c * w n z - Δ (w n) z ≤ c * w (n + 1) z - Δ (w (n + 1)) z) (z : E) :
      w n z ≤ w (n + 1) z := by
    refine sub_nonpos.1 (nonpos_of_le_tendsto_zero hc ((hw2 n).sub (hw2 (n + 1))) (fun _ => le_rfl)
      (by simpa using (hw0 n).sub (hw0 (n + 1))) (fun x => ?_) z)
    rw [hsubΔ (hw2 n) (hw2 (n + 1))]
    linarith [h x]
  have key (n : ℕ) : ∀ z, 0 ≤ w n z ∧ w n z ≤ b z - a z ∧ w n z ≤ w (n + 1) z := by
    induction n with
    | zero =>
      refine fun z => ⟨le_rfl, sub_nonneg.2 (hab z), hcomp 0 (fun x => ?_) z⟩
      have h1 : Δ (w 0) x = 0 := congrFun laplacian_const x
      have h2 : w 0 x = 0 := rfl
      rw [h1, h2, mul_zero, sub_zero]
      exact (hΦ0 x).trans_eq (hwS 0 x).symm
    | succ n ih =>
      have h1 (z : E) : w (n + 1) z ≤ b z - a z := by
        have hd2 := contDiff_infty.1 hd 2
        refine sub_nonpos.1 (nonpos_of_le_tendsto_zero hc ((hw2 (n + 1)).sub hd2)
          (fun x => sub_le_self _ (sub_nonneg.2 (hab x))) (hw0 (n + 1)) (fun x => ?_) z)
        rw [hsubΔ (hw2 (n + 1)) hd2, hsubΔ (contDiff_infty.1 hb 2) (contDiff_infty.1 ha 2)]
        linarith [hwS n x, hΦm x (ih x).1 (ih x).2.1 le_rfl, hΦb x]
      refine fun z => ⟨(ih z).1.trans (ih z).2.2, h1 z, hcomp (n + 1) (fun x => ?_) z⟩
      exact (hwS n x).trans_le ((hΦm x (ih x).1 (ih x).2.2 (h1 x)).trans_eq (hwS (n + 1) x).symm)
  obtain ⟨g, hg, hlim, heq⟩ := exists_tendsto_of_laplacian_eq
    (Ψ := fun p => c * p.2.2 - Φ p.1 p.2.1)
    ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub
      (hΦ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))) hw
    (fun z => monotone_nat_of_le_succ fun n => (key n z).2.2)
    (fun r => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
        hd.continuous.continuousOn
      refine ⟨M, fun n z hz => ?_⟩
      rw [abs_of_nonneg (key n z).1]
      exact (key n z).2.1.trans ((le_abs_self _).trans (hM z (ball_subset_closedBall hz))))
    fun r => .of_forall fun n z _ => by linarith [hwS n z]
  refine ⟨fun z => a z + g z, ha.add hg, fun z => ⟨le_add_of_nonneg_right
    (ge_of_tendsto' (hlim z) fun n => (key n z).1), le_sub_iff_add_le'.1
      (le_of_tendsto' (hlim z) fun n => (key n z).2.1)⟩, fun z hz => ?_⟩
  have h1 : Δ (fun z => a z + g z) z = Δ a z + Δ g z :=
    (contDiff_infty.1 ha 2).contDiffAt.laplacian_add (contDiff_infty.1 hg 2).contDiffAt
  have h2 : z ∈ closedBall (0 : E) χ.rIn :=
    ball_subset_closedBall (ball_subset_ball (le_max_left r 1) hz)
  rw [h1, heq]
  simp only [Φ, G, χ.one_of_mem_closedBall h2]
  ring

/-- **Existence between a subsolution and a supersolution** of a semilinear equation. -/
theorem exists_laplacian_eq_between (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hab : ∀ z, a z ≤ b z) (hC : ∀ z, Δ b z - Δ a z ≤ C * (b z - a z))
    (hsub : ∀ z, F (z, a z) ≤ Δ a z) (hsup : ∀ z, Δ b z ≤ F (z, b z)) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, g z ∈ Icc (a z) (b z)) ∧ ∀ z, Δ g z = F (z, g z) := by
  choose w hw hwI hwF using fun n : ℕ => exists_laplacian_eq_on_ball hF ha hb hab hC hsub hsup n
  obtain ⟨φ, g, hφ, hg, hlim, heq⟩ := exists_limit_of_laplacian_eq hF hw (fun r => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
      ha.continuous.continuousOn
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
      hb.continuous.continuousOn
    exact ⟨max M M', fun n z hz => (abs_le_max_abs_abs (hwI n z).1 (hwI n z).2).trans (max_le_max
      (hM z (ball_subset_closedBall hz)) (hM' z (ball_subset_closedBall hz)))⟩) fun r => by
      filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn z hz
      exact hwF n z (ball_subset_ball (Nat.ceil_le.1 hn) hz)
  exact ⟨g, hg, fun z => isClosed_Icc.mem_of_tendsto (hlim z) (.of_forall fun n => hwI _ z), heq⟩

end SeibergWitten.PlaneVortex
