/-
Charts of holomorphic curves that are graphs in coordinates along lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStructure
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphChart

/-!
# Curves along lines

A holomorphic curve in the product of a three-manifold and the line of times is often the graph of a
function in coordinates along the lines of a field. We give such a graph coordinates together with a
frame of its normal planes, and compute the linearised equation in them.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_isSurfaceChart_line`: coordinates of a graph.
-/

open Complex Set SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Curves along lines**: a graph over the lines has coordinates with a normal frame. The
coefficients of the linearised equation in them are those of the graph in the coordinates of the
lines, for a frame `E` that keeps lengths up to a constant. -/
theorem ExactField.exists_isSurfaceChart_line (N : ExactField o) {σ c : ℝ} (hσ : |σ| = 1)
    (hc : c ∈ Icc (1 / 2) 1) {n : ℂ × ℝ → M} {ν : ℂ × ℝ → ℂ} {W : Set (ℝ × ℂ × ℝ)}
    (hn : ∀ x ∈ W, N.IsLineMap (-σ) (ν x.2) n x.2) {v : ℝ → M → Fin 3 → ℝ}
    {f : ℂ × ℂ → ℝ × ℂ × ℝ} (hf : ∀ x, f x = (c * x.1.im, x.2, -c * x.1.re))
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hJ : IsComplexChart N.isFrame v (f ⁻¹' W) (fun x => ((f x).1, n (f x).2)) J)
    {O : Set ℂ} (hO : IsOpen O) {ξ : ℂ → ℂ} (hξ : ContDiffOn ℝ ∞ ξ O)
    (hξW : ∀ z ∈ O, f (z, ξ z) ∈ W) (hi : InjOn (fun z => ((f (z, ξ z)).1, n (f (z, ξ z)).2)) O)
    {K : ℝ} (hK : 0 ≤ K) {E A A' Q : ℂ → ℂ →L[ℝ] ℂ} (hE : ContDiffOn ℝ ∞ E O)
    (h : ∀ z ∈ O, ∀ a b : ℂ,
      let x := (z, ξ z)
      let T : ℂ × ℂ := (1, fderiv ℝ ξ z 1)
      let π (y : ℂ × ℂ) : ℂ := y.2 - fderiv ℝ ξ z y.1
      let l := ‖a‖ ^ 2 + turnSq (ν (f x).2) (fderiv ℝ ξ z a + E z b, 0)
      ‖(a, b)‖ ^ 2 ≤ K * l ∧ l ≤ K * ‖(a, b)‖ ^ 2 ∧
        E z (A z b) = π (J x (0, E z b)) - (J x T).1.re • E z b ∧
        A' z b = -(J x T).1.im • b ∧
        E z (Q z b) = π (fderiv ℝ J x (0, E z b) T + J x (0, fderiv ℝ E z 1 b)) -
          fderiv ℝ E z (J x T).1 b) :
    ∃ E' : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart N.isFrame v (4 * K + 1) O
        (fun z => ((f (z, ξ z)).1, n (f (z, ξ z)).2)) E' A A' Q ∧
      ∀ z ∈ O, ∀ b : ℂ, tangentVector N.frame ((f (z, ξ z)).1, n (f (z, ξ z)).2) (E' z b) =
        ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (f (z, ξ z)).2 (E z b, (0 : ℝ))) :
          ℝ × EuclideanSpace ℝ (Fin 3)) := by
  have hEi (z) (hz : z ∈ O) : Function.Injective (E z) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h1 := (h z hz 0 b).1
    simp [hb, turnSq, quarterTurn] at h1
    simpa using h1
  obtain ⟨J', hJ', hJ''⟩ := hJ.exists_graph hO hξ hE hEi
  have hσ' : -σ = 1 ∨ -σ = -1 := by
    rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;> norm_num
  have hfd (x : ℂ × ℂ) : HasFDerivAt f ((c • imCLM.comp (.fst ℝ ℂ ℂ)).prod
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-c • reCLM.comp (.fst ℝ ℂ ℂ)))) x :=
    (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (.of_forall fun x => hf x)
  -- tangent vectors
  have h1 (x) (hx : x ∈ f ⁻¹' W) (a : ℂ × ℂ) :
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => ((f x).1, n (f x).2)) x a :
        ℝ × EuclideanSpace ℝ (Fin 3)) =
          (c * a.1.im, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (f x).2 (a.2, -c * a.1.re)) := by
    have h2 := ((hfd x).fst.hasMFDerivAt).prodMk
      (((hn _ hx).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        (hfd x).snd.hasMFDerivAt)
    exact congrArg (fun A : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => A a) h2.mfderiv
  have hS (z) (hz : z ∈ O) : HasFDerivAt (fun x : ℂ × ℂ => (x.1, ξ x.1 + E x.1 x.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((fderiv ℝ ξ z).comp (.fst ℝ ℂ ℂ) +
        (E z).comp (.snd ℝ ℂ ℂ))) (z, 0) := by
    have h2 : HasFDerivAt ξ (fderiv ℝ ξ z) ((z, 0) : ℂ × ℂ).1 :=
      ((hξ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt E (fderiv ℝ E z) ((z, 0) : ℂ × ℂ).1 :=
      ((hE.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    refine (hasFDerivAt_fst.prodMk ((h2.comp (z, 0) hasFDerivAt_fst).add
      ((h3.comp (z, 0) hasFDerivAt_fst).clm_apply hasFDerivAt_snd))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun a => Prod.ext (by simp) (by simp)
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℝ × M, G = fun x => ((f (x.1, ξ x.1 + E x.1 x.2)).1,
    n (f (x.1, ξ x.1 + E x.1 x.2)).2) := ⟨_, rfl⟩
  rw [← hG] at hJ'
  have hG0 (z : ℂ) : G (z, 0) = ((f (z, ξ z)).1, n (f (z, ξ z)).2) := by simp [hG]
  have h2 (z) (hz : z ∈ O) (a b : ℂ) :
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) (a, b) :
        ℝ × EuclideanSpace ℝ (Fin 3)) = (c * a.im,
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (f (z, ξ z)).2 (fderiv ℝ ξ z a + E z b, -c * a.re)) := by
    have hz0 : (z, ξ z + E z 0) ∈ f ⁻¹' W := by simpa using hξW z hz
    have h3 := hJ.mfderiv_comp (H := fun x : ℂ × ℂ => (x.1, ξ x.1 + E x.1 x.2)) hz0
      (hS z hz).differentiableAt (a, b)
    rw [(hS z hz).fderiv] at h3
    rw [hG]
    exact h3.trans ((h1 _ hz0 _).trans (congrArg (fun y : ℂ => ((c * a.im,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (f (z, y)).2 (fderiv ℝ ξ z a + E z b, -c * a.re)) :
        ℝ × EuclideanSpace ℝ (Fin 3))) (by simp)))
  have h0 (z) (hz : z ∈ O) (u : ℂ) : 0 ≤ turnSq (ν (f (z, ξ z)).2) (u, 0) := by
    rw [← (hn _ (hξW z hz)).dotProduct_coord hσ' (hn _ (hξW z hz)).im_pos]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 (z) (hz : z ∈ O) (a : ℂ × ℂ) (r : ℝ) (u : Fin 3 → ℝ)
      (hu : (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) a :
        ℝ × EuclideanSpace ℝ (Fin 3)) = (r, N.vector u (G (z, 0)).2)) :
      ‖a‖ ^ 2 ≤ (4 * K + 1) ^ 2 * (r ^ 2 + u ⬝ᵥ u) ∧
        r ^ 2 + u ⬝ᵥ u ≤ (4 * K + 1) ^ 2 * ‖a‖ ^ 2 := by
    obtain ⟨h4, h5, -⟩ := h z hz a.1 a.2
    have h6 := hu.symm.trans (h2 z hz a.1 a.2)
    have h7 : r = c * a.1.im := congrArg Prod.fst h6
    have h8 : u ⬝ᵥ u = turnSq (ν (f (z, ξ z)).2) (fderiv ℝ ξ z a.1 + E z a.2, 0) +
        (c * a.1.re) ^ 2 := by
      have h8 := (hn _ (hξW z hz)).dotProduct_coord hσ' (hn _ (hξW z hz)).im_pos
        (fderiv ℝ ξ z a.1 + E z a.2, -c * a.1.re)
      have h9 : N.coord (n (f (z, ξ z)).2) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (f (z, ξ z)).2
          (fderiv ℝ ξ z a.1 + E z a.2, -c * a.1.re)) = u := by
        refine (congrArg _ (congrArg Prod.snd h6).symm).trans ?_
        rw [hG0]
        exact N.coord_vector _ _
      rw [h9] at h8
      rw [h8]
      simp [turnSq]
    have h9 : r ^ 2 + u ⬝ᵥ u = c ^ 2 * ‖a.1‖ ^ 2 +
        turnSq (ν (f (z, ξ z)).2) (fderiv ℝ ξ z a.1 + E z a.2, 0) := by
      rw [h7, h8, ← normSq_eq_norm_sq, normSq_apply]
      ring
    have h10 := h0 z hz (fderiv ℝ ξ z a.1 + E z a.2)
    have hc1 : 1 / 4 ≤ c ^ 2 := by nlinarith [hc.1]
    have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hc.1]) hc.2
    rw [h9]
    constructor
    · refine h4.trans ?_
      have h11 : ‖a.1‖ ^ 2 + turnSq (ν (f (z, ξ z)).2) (fderiv ℝ ξ z a.1 + E z a.2, 0) ≤
          4 * (c ^ 2 * ‖a.1‖ ^ 2 +
            turnSq (ν (f (z, ξ z)).2) (fderiv ℝ ξ z a.1 + E z a.2, 0)) := by
        nlinarith [sq_nonneg ‖a.1‖]
      refine (mul_le_mul_of_nonneg_left h11 hK).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    · refine le_trans ?_ (h5.trans ?_)
      · nlinarith [sq_nonneg ‖a.1‖]
      · exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  obtain ⟨E', hE', hE''⟩ := N.exists_isSurfaceChart hJ' (K := 4 * K + 1) (by positivity) hO
    (fun z hz => ⟨hz, by simpa using hξW z hz⟩) (hi.congr fun z _ => (hG0 z).symm) h3
  refine ⟨E', hE'.congr fun z hz => ⟨(hG0 z).symm, rfl, ContinuousLinearMap.ext fun b => ?_,
    ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_⟩, fun z hz b => ?_⟩
  · exact hEi z hz ((h z hz 0 b).2.2.1.trans (hJ'' z hz (hξW z hz) b).1.symm)
  · exact (h z hz 0 b).2.2.2.1.trans (hJ'' z hz (hξW z hz) b).2.1.symm
  · exact hEi z hz ((h z hz 0 b).2.2.2.2.trans (hJ'' z hz (hξW z hz) b).2.2.symm)
  · rw [← hG0]
    refine (hE'' z hz b).symm.trans ((h2 z hz 0 b).trans ?_)
    exact congrArg₂ (fun (r : ℝ) (y : ℂ × ℝ) => ((r, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n
      (f (z, ξ z)).2 y) : ℝ × EuclideanSpace ℝ (Fin 3))) (by simp) (by simp)

end SeibergWitten.HeegaardPlug
