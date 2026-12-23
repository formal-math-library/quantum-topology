/-
The DeTurck operator under changes of coordinates.
-/
import Canon.Lemmas.RicciFlow.DeTurck.Operator
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# Naturality of the DeTurck operator

Let `τ` pull the metrics `G'`, `B'` back to `G`, `B` near `y`. Then the DeTurck field of `G`, `B`
is carried by `τ` to that of `G'`, `B'`, Lie derivatives correspond, and so do the operators.
-/

open scoped ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

namespace Riemannian.DeTurck

open Coord

variable {n : ℕ} {G G' B B' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
  {U U' : Set (Space n)} {τ : Space n → Space n} {y : Space n}

/-- The Christoffel difference tensor of two metrics as a bilinear form, component `k`. -/
noncomputable def differenceLM (G B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n)
    (k : Fin n) : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (christoffelCLM G y - christoffelCLM B y) u v k)
    (fun a b c => by rw [map_add]; rfl)
    (fun s a c => by rw [map_smul]; rfl)
    (fun a b c => by rw [map_add]; rfl)
    (fun s a c => by rw [map_smul]; rfl)

/-- **The DeTurck field is natural.** -/
theorem field_pullback (hG : IsMetricOn G U) (hG' : IsMetricOn G' U') (hB : IsMetricOn B U)
    (hB' : IsMetricOn B' U') (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y)
    (hp : PullsBackNear G G' τ y) (hq : PullsBackNear B B' τ y) :
    fderiv ℝ τ y (field G B y) = field G' B' (τ y) := by
  set A := fderiv ℝ τ y with hA
  have hd : ∀ u v, A (christoffel G y u v - christoffel B y u v) =
      christoffel G' (τ y) (A u) (A v) - christoffel B' (τ y) (A u) (A v) := fun u v => by
    rw [map_sub, hA, fderiv_christoffel hG hG' hy hy' hτ hp,
      fderiv_christoffel hB hB' hy hy' hτ hq]
    abel
  have h0 : ∀ u v, bilinLM (G y) u v = bilinLM (G' (τ y)) (A.toLinearMap u) (A.toLinearMap v) :=
    hp.self_of_nhds
  ext k
  have key := sum_inv_mul_pullback (bilinLM (G y)) (bilinLM (G' (τ y)))
    (differenceLM G' B' (τ y) k) (injective_fderiv_of_pullsBack hG hy hp) h0
  simp only [← gram_inv_eq, stdBasis_apply] at key
  simp only [field, map_sum, map_smul, hd]
  simpa [differenceLM, ginv, gram, gamma, hA] using key

/-- **Lie derivatives are natural.** -/
theorem lieDeriv_pullback (hG : IsMetricOn G U) (hG' : IsMetricOn G' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear G G' τ y)
    {W W' : Space n → Space n} (hW : DifferentiableAt ℝ W y)
    (hW' : DifferentiableAt ℝ W' (τ y))
    (hWW : ∀ᶠ z in 𝓝 y, W' (τ z) = fderiv ℝ τ z (W z)) (u v : Space n) :
    lieDeriv W' G' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v) = lieDeriv W G y u v := by
  set A := fderiv ℝ τ y with hA
  set B₂ := fderiv ℝ (fderiv ℝ τ) y with hB₂
  have hBs : ∀ a b, B₂ a b = B₂ b a := fun a b => (hτ.isSymmSndFDerivAt (by simp)).eq a b
  have hτd : HasFDerivAt τ A y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ τ) B₂ y :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hm : DifferentiableAt ℝ G y := (hG.contDiffAt hy).differentiableAt (by simp)
  have hm' : HasFDerivAt G' (fderiv ℝ G' (τ y)) (τ y) :=
    ((hG'.contDiffAt hy').differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ w a b, fderiv ℝ G y w a b = fderiv ℝ G' (τ y) (A w) (A a) (A b) +
      G' (τ y) (B₂ w a) (A b) + G' (τ y) (A a) (B₂ w b) := fun w a b => by
    have h := ((hm'.comp y hτd).clm_apply (hAd.clm_apply (hasFDerivAt_const a y))).clm_apply
      (hAd.clm_apply (hasFDerivAt_const b y))
    have e : fderiv ℝ (fun z => G z a b) y w = _ :=
      congrArg (fun L : Space n →L[ℝ] ℝ => L w)
        (h.congr_of_eventuallyEq (hp.mono fun z hz => hz a b)).fderiv
    rw [fderiv_bilin_apply hm] at e
    simp [← hA] at e
    linarith
  have hdW : ∀ a, fderiv ℝ W' (τ y) (A a) = B₂ a (W y) + A (fderiv ℝ W y a) := fun a => by
    have h1 := hW'.hasFDerivAt.comp y hτd
    have h2 := (hAd.clm_apply hW.hasFDerivAt).congr_of_eventuallyEq hWW
    have e := congrArg (fun L : Space n →L[ℝ] Space n => L a) (h1.unique h2)
    simp [← hA] at e
    rw [e, add_comm]
  rw [lieDeriv, lieDeriv, hWW.self_of_nhds, hd, hp.self_of_nhds, hp.self_of_nhds, hdW, hdW,
    hBs u (W y), hBs v (W y)]
  simp only [map_add, add_apply, ← hA]
  ring

/-- The field of a pullback near the point. -/
theorem eventually_field_pullback (hG : IsMetricOn G U) (hG' : IsMetricOn G' U')
    (hB : IsMetricOn B U) (hB' : IsMetricOn B' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear G G' τ y) (hq : PullsBackNear B B' τ y) :
    ∀ᶠ z in 𝓝 y, field G' B' (τ z) = fderiv ℝ τ z (field G B z) := by
  filter_upwards [hG.isOpen.mem_nhds hy,
    hτ.continuousAt.preimage_mem_nhds (hG'.isOpen.mem_nhds hy'), hp.eventually_nhds,
    hq.eventually_nhds, hτ.eventually (by simp)] with z hz hz' hpz hqz hτz
  exact (field_pullback hG hG' hB hB' hz hz' hτz hpz hqz).symm

/-- **The DeTurck operator is natural.** -/
theorem operator_pullback (hG : IsMetricOn G U) (hG' : IsMetricOn G' U') (hB : IsMetricOn B U)
    (hB' : IsMetricOn B' U') (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y)
    (hp : PullsBackNear G G' τ y) (hq : PullsBackNear B B' τ y) (u v : Space n) :
    operator G' B' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v) = operator G B y u v := by
  have h2 : ContDiffAt ℝ 2 τ y := hτ.of_le (by norm_num)
  rw [operator, operator, ricci_pullback hG hG' hy hy' hτ hp,
    lieDeriv_pullback hG hG' hy hy' h2 hp
      (((contDiffOn_field hG hB).contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp))
      (((contDiffOn_field hG' hB').contDiffAt (hG'.isOpen.mem_nhds hy')).differentiableAt
        (by simp))
      (eventually_field_pullback hG hG' hB hB' hy hy' h2 hp hq)]

end Riemannian.DeTurck
