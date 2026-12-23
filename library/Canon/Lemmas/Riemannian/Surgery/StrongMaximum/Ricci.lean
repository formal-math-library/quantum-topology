/-
The strong minimum principle for the Ricci tensor in dimension three.
-/
import Canon.Lemmas.Riemannian.Coordinate.TensorMinimum
import Canon.Lemmas.Riemannian.PositiveRicci.RicciPinching
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Scalar
import Canon.Lemmas.Riemannian.ThreeDim.Components
import Mathlib.Analysis.Matrix.Order

/-!
# The strong minimum principle for the Ricci tensor in dimension three

For a Ricci flow of a three-manifold with `Ric ≥ 0`, positive definiteness of `Ric` at one point
spreads to every point at every later time.  Equivalently a null vector at one space-time point
forces null vectors everywhere before.  The proof is for any symmetric two-tensor with a favourable
reaction at its eigenvectors: it compares the least eigenvalue with the moving subsolution, and at
a first contact the second derivative test for tensors applies.  For the Ricci tensor the reaction
term of the least eigenvalue `a` is `a (b + c) + (b - c)² ≥ 0`.

## Main results

* `Riemannian.ThreeDim.least_eigen_reaction`: the reaction at an eigenvector.
* `Riemannian.Coord.posDef_of_reaction`, `Riemannian.Coord.posDef_ricMatrix_of_posDef`: the
  principle in coordinates, for tensors and for `Ric`.
* `Riemannian.IsRicciFlowOn.ricciTensor_pos_of_pos`: the principle on a connected manifold.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function Metric Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace ThreeDim

/-- The eigenvalue of an eigenvector is one of the entries in a frame that diagonalises both
forms. -/
theorem exists_eq_of_eigen {n : Type*} [Fintype n] [DecidableEq n] {G S P : Matrix n n ℝ}
    {d : n → ℝ} (hP : Pᵀ * G * P = 1) (hd : Pᵀ * S * P = diagonal d) {a : ℝ} {v : n → ℝ}
    (hv : v ≠ 0) (hev : S *ᵥ v = a • G *ᵥ v) : ∃ i, d i = a := by
  obtain ⟨w, rfl⟩ : ∃ w, v = P *ᵥ w :=
    ⟨(Pᵀ * G) *ᵥ v, by rw [mulVec_mulVec, mul_eq_one_comm.1 hP, one_mulVec]⟩
  by_contra! h
  refine hv ?_
  rw [show w = 0 from funext fun i => ?_, mulVec_zero]
  have := congrArg (fun u => (Pᵀ *ᵥ u) i) hev
  have hdw : d i * w i = a * w i := by
    simpa [mulVec_mulVec, smul_mulVec, mulVec_smul, ← mul_assoc, hP, hd, mulVec_diagonal]
      using this
  exact (mul_eq_mul_right_iff.1 hdw).resolve_left (h i)

/-- **The reaction of the least eigenvalue.**  If `S ≥ 0` and `S v = a G v` with `v ≠ 0`, then the
reaction of `Ric(v, v) / g(v, v)` is not negative: it is `a (b + c) + (b - c)²` times `g(v, v)`. -/
theorem least_eigen_reaction {G S : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (hS : S.PosSemidef)
    {a : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) (hev : S *ᵥ v = a • G *ᵥ v) :
    let R := (G⁻¹ * S).trace
    let N := ((G⁻¹ * S) ^ 2).trace
    0 ≤ v ⬝ᵥ (((2 * N - R ^ 2) • G + (3 * R) • S - (4 : ℝ) • (S * G⁻¹ * S)) *ᵥ v) := by
  intro R N
  have hS' : S.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian
  obtain ⟨P, d, hP, hd⟩ := exists_congr_one_diagonal hG hS'
  have hd0 : ∀ i, 0 ≤ d i := fun i => le_of_posSemidef_sub hP hd (c := 0) (by simpa using hS) i
  have hR : R = d 0 + d 1 + d 2 := by
    simpa [R, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 1
  have hN : N = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    simpa [N, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 2
  obtain ⟨i, hi⟩ := exists_eq_of_eigen hP hd hv hev
  obtain ⟨w, rfl⟩ : ∃ w, v = P *ᵥ w :=
    ⟨(Pᵀ * G) *ᵥ v, by rw [mulVec_mulVec, mul_eq_one_comm.1 hP, one_mulVec]⟩
  have hq : ∀ u : Fin 3 → ℝ, (P *ᵥ w) ⬝ᵥ (G *ᵥ (P *ᵥ u)) = w ⬝ᵥ u := fun u => by
    rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose P w, vecMul_vecMul,
      ← dotProduct_mulVec, ← mul_assoc, hP, one_mulVec]
  have h1 : (P *ᵥ w) ⬝ᵥ (S *ᵥ (P *ᵥ w)) = a * ((P *ᵥ w) ⬝ᵥ (G *ᵥ (P *ᵥ w))) := by
    rw [hev, dotProduct_smul, smul_eq_mul]
  have h2 : (P *ᵥ w) ⬝ᵥ ((S * G⁻¹ * S) *ᵥ (P *ᵥ w)) =
      a ^ 2 * ((P *ᵥ w) ⬝ᵥ (G *ᵥ (P *ᵥ w))) := by
    rw [← mulVec_mulVec (P *ᵥ w) (S * G⁻¹) S, hev, mulVec_smul, mulVec_mulVec,
      Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG.det_pos.ne'), mul_one, hev,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, h1, h2]
  have hpos : 0 ≤ (P *ᵥ w) ⬝ᵥ (G *ᵥ (P *ᵥ w)) := by
    rw [hq]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have key : 0 ≤ 2 * N - R ^ 2 + 3 * R * a - 4 * a ^ 2 := by
    rw [hR, hN, ← hi]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · nlinarith [mul_nonneg (hd0 0) (add_nonneg (hd0 1) (hd0 2)), sq_nonneg (d 1 - d 2)]
    · nlinarith [mul_nonneg (hd0 1) (add_nonneg (hd0 0) (hd0 2)), sq_nonneg (d 0 - d 2)]
    · nlinarith [mul_nonneg (hd0 2) (add_nonneg (hd0 0) (hd0 1)), sq_nonneg (d 0 - d 1)]
  nlinarith [mul_nonneg key hpos]

end ThreeDim

namespace Coord

/-- A quadratic form as a double sum. -/
theorem dotProduct_mulVec_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ u) = ∑ j, ∑ k, u j * u k * A j k := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The time derivative of the Ricci tensor in dimension three, as a matrix. -/
theorem ricRate_matrix {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)}
    {y : Space 3} (hg : IsMetricOn g U) (hy : y ∈ U) :
    let R := ((gram g y)⁻¹ * ricMatrix g y).trace
    let N := (((gram g y)⁻¹ * ricMatrix g y) ^ 2).trace
    (Matrix.of fun j k => ricRate g j k y) = (Matrix.of fun j k => lap2 g (ric g) j k y) +
      ((2 * N - R ^ 2) • gram g y + (3 * R) • ricMatrix g y
        - (6 : ℝ) • (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y)) := by
  intro R N
  ext j k
  have hs : ∀ i l, ricMatrix g y i l = ricMatrix g y l i := fun i l => ric_symm hg hy i l
  simp only [ricRate, ThreeDim.riemRic_eq hg hy, ricSq_eq, R, N, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gram_symm hg y k j, hs k j,
    show (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) k j =
      (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) j k from by
    rw [← ricSq_eq, ← ricSq_eq, ricSq, ricSq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [ginv_symm hg y i l, ric_symm hg hy k l, ric_symm hg hy i j]
      ring]
  ring

/-- The right side of the evolution of the Ricci tensor on a vector, in dimension three: the
Laplacian and the reaction by traces. -/
theorem dotProduct_ricRate {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)}
    {y : Space 3} (hg : IsMetricOn g U) (hy : y ∈ U) (u : Fin 3 → ℝ) :
    let R := ((gram g y)⁻¹ * ricMatrix g y).trace
    let N := (((gram g y)⁻¹ * ricMatrix g y) ^ 2).trace
    u ⬝ᵥ ((Matrix.of fun j k => ricRate g j k y) *ᵥ u) =
      u ⬝ᵥ ((Matrix.of fun j k => lap2 g (ric g) j k y) *ᵥ u) +
      u ⬝ᵥ (((2 * N - R ^ 2) • gram g y + (3 * R) • ricMatrix g y
        - (6 : ℝ) • (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y)) *ᵥ u) := by
  intro R N
  rw [← dotProduct_add, ← add_mulVec, ricRate_matrix hg hy]

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I : Set ℝ} {U : Set (Space 3)}

/-- **The strong minimum principle for symmetric two-tensors along a flow in coordinates.**  Let
`S ≥ 0` evolve by `∂S = A`, where at an eigenvector `S u = c g u` the Laplacian is at most
`A(u, u) + 2 c Ric(u, u)`.  Then positive definiteness at one point spreads to every point at every
later time. -/
theorem posDef_of_reaction (hG : IsFlowOn G I U) (hIc : I.OrdConnected)
    (hIn : I.Nontrivial) (hUo : IsOpen U) (hUc : Convex ℝ U)
    {S₀ A₀ : ℝ → Fin 3 → Fin 3 → Space 3 → ℝ}
    (hSs : ∀ t ∈ I, ∀ i j, ContDiffOn ℝ ∞ (S₀ t i j) U)
    (hSc' : ∀ i j, ContinuousOn (fun z : ℝ × Space 3 => S₀ z.1 i j z.2) (I ×ˢ U))
    (hder₀ : ∀ t ∈ I, ∀ y ∈ U, ∀ i j,
      HasDerivWithinAt (fun s => S₀ s i j y) (A₀ t i j y) I t)
    (hreact₀ : ∀ t ∈ I, ∀ y ∈ U, ∀ (u : Fin 3 → ℝ) (c : ℝ), u ≠ 0 →
      (Matrix.of fun i j => S₀ t i j y) *ᵥ u = c • gram (G t) y *ᵥ u →
      u ⬝ᵥ ((Matrix.of fun j k => lap2 (G t) (S₀ t) j k y) *ᵥ u) ≤
        u ⬝ᵥ ((Matrix.of fun j k => A₀ t j k y) *ᵥ u) + 2 * c * (u ⬝ᵥ (ricMatrix (G t) y *ᵥ u)))
    (h0 : ∀ t ∈ I, ∀ y ∈ U, (Matrix.of fun i j => S₀ t i j y).PosSemidef) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hab : a < b) {p q : Space 3} (hp : p ∈ U) (hq : q ∈ U)
    (hpos : (Matrix.of fun i j => S₀ a i j p).PosDef) :
    (Matrix.of fun i j => S₀ b i j q).PosDef := by
  have hF := hG.isMetricFamilyOn hIc hIn
  have hI : Icc a b ⊆ I := hIc.out ha hb
  let S : ℝ → Space 3 → Space 3 → ℝ := fun t y u =>
    (u : Fin 3 → ℝ) ⬝ᵥ ((Matrix.of fun i j => S₀ t i j y) *ᵥ (u : Fin 3 → ℝ))
  let g : ℝ → Space 3 → Space 3 → ℝ := fun t y u =>
    (u : Fin 3 → ℝ) ⬝ᵥ (gram (G t) y *ᵥ (u : Fin 3 → ℝ))
  have hgpos : ∀ t ∈ I, ∀ y ∈ U, ∀ u : Space 3, u ≠ 0 → 0 < g t y u := fun t _ y hy u hu => by
    simpa [g] using (posDef_gram (hG.isMetricOn t) hy).dotProduct_mulVec_pos
      (x := (u : Fin 3 → ℝ)) fun h => hu (WithLp.ofLp_injective 2 h)
  have hSc : ContinuousOn (fun z : (ℝ × Space 3) × Space 3 => S z.1.1 z.1.2 z.2)
      ((I ×ˢ U) ×ˢ univ) := by
    simp only [S, dotProduct_mulVec_eq_sum, Matrix.of_apply]
    exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
      (Continuous.continuousOn (by fun_prop)).mul
        ((hSc' j k).comp continuousOn_fst fun z hz => hz.1)
  have hgc : ContinuousOn (fun z : (ℝ × Space 3) × Space 3 => g z.1.1 z.1.2 z.2)
      ((I ×ˢ U) ×ˢ univ) := by
    simp only [g, dotProduct_mulVec_eq_sum]
    exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
      (Continuous.continuousOn (by fun_prop)).mul
        ((hF.contDiffOn_gram j k).continuousOn.comp continuousOn_fst fun z hz => hz.1)
  -- the quotient is invariant under scaling
  have hscale : ∀ t y (u : Space 3) (r : ℝ), S t y (r • u) = r ^ 2 * S t y u ∧
      g t y (r • u) = r ^ 2 * g t y u := fun t y u r => by
    constructor <;>
      · simp only [S, g, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]
        ring
  set w := (b - a)⁻¹ • (q - p) with hw
  obtain ⟨δ, hδ, htube⟩ := exists_tube_subset hUo hUc hp hq hab
  -- positivity on a small closed ball at the initial time
  obtain ⟨η, hη, hnear⟩ : ∃ η > 0, ∀ᶠ y in 𝓝 p, ∀ u ∈ sphere (0 : Space 3) 1,
      η * g a y u < S a y u := by
    have hne : ∀ u ∈ sphere (0 : Space 3) 1, u ≠ 0 := fun u hu h => by simp [h] at hu
    have hsub : ∀ u : Space 3, ((a, p), u) ∈ (I ×ˢ U) ×ˢ (univ : Set (Space 3)) :=
      fun u => ⟨⟨ha, hp⟩, trivial⟩
    have hcu : ∀ F : ℝ → Space 3 → Space 3 → ℝ,
        ContinuousOn (fun z : (ℝ × Space 3) × Space 3 => F z.1.1 z.1.2 z.2) ((I ×ˢ U) ×ˢ univ) →
        ∀ u, ContinuousAt (fun z : Space 3 × Space 3 => F a z.1 z.2) (p, u) := fun F hc u => by
      have hmem : ∀ᶠ z : Space 3 × Space 3 in 𝓝 (p, u),
          ((a, z.1), z.2) ∈ (I ×ˢ U) ×ˢ (univ : Set (Space 3)) := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hUo.mem_nhds hp)]
          with z hz using ⟨⟨ha, hz⟩, trivial⟩
      exact (hc _ (hsub u)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(((continuous_const (y := a)).prodMk continuous_fst).prodMk continuous_snd).tendsto
          (p, u), hmem⟩)
    have hratio : ContinuousOn (fun u => S a p u / g a p u) (sphere (0 : Space 3) 1) :=
      ((hSc.comp (Continuous.continuousOn (by fun_prop)) fun u _ => hsub u).div
        (hgc.comp (Continuous.continuousOn (by fun_prop)) fun u _ => hsub u))
        fun u hu => (hgpos a ha p hp u (hne u hu)).ne'
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Space 3) 1).exists_isMinOn
      ⟨EuclideanSpace.single 0 1, by simp⟩ hratio
    have h0' : 0 < S a p u₀ / g a p u₀ := div_pos (by
      simpa [S] using hpos.dotProduct_mulVec_pos (x := (u₀ : Fin 3 → ℝ))
        fun h => hne u₀ hu₀ (WithLp.ofLp_injective 2 h)) (hgpos a ha p hp u₀ (hne u₀ hu₀))
    refine ⟨S a p u₀ / g a p u₀ / 2, by positivity,
      (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun u hu => ?_⟩
    have hgp := hgpos a ha p hp u (hne u hu)
    have hlt : S a p u₀ / g a p u₀ / 2 * g a p u < S a p u := by
      have := (le_div_iff₀ hgp).1 (hmin hu)
      nlinarith
    exact ((hcu g hgc u).const_mul _).eventually_lt (hcu S hSc u) hlt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set ρ := min δ (r / 2)
  have hρ : 0 < ρ := lt_min hδ (by linarith)
  obtain ⟨hend, hU⟩ := htube ρ (min_le_left _ _)
  rw [← hw] at hend hU
  obtain ⟨K, hK⟩ := exists_barrier_isSubsolution hF hI hρ hU
    (d := fun _ _ _ => 0) (f := fun _ _ => 0) (fun _ => continuousOn_const) continuousOn_const
  set ε := η / ρ ^ 4
  have hε : 0 < ε := by positivity
  set v := barrier ε K ρ a p w
  -- the damped quotient has no negative minimum
  set Q := tube ρ a b p w ×ˢ sphere (0 : Space 3) 1
  let W : (ℝ × Space 3) × Space 3 → ℝ := fun z =>
    Real.exp (-z.1.1) * (S z.1.1 z.1.2 z.2 / g z.1.1 z.1.2 z.2 - v z.1.1 z.1.2)
  have hQsub : Q ⊆ (I ×ˢ U) ×ˢ univ := fun z hz => ⟨⟨hI hz.1.1, hU _ hz.1⟩, trivial⟩
  have hQne : ∀ z ∈ Q, z.2 ≠ 0 := fun z hz h => by simpa [h] using hz.2
  have hWc : ContinuousOn W Q :=
    (Continuous.continuousOn (by fun_prop)).mul (((hSc.mono hQsub).div (hgc.mono hQsub)
      fun z hz => (hgpos _ (hI hz.1.1) _ (hU _ hz.1) _ (hQne z hz)).ne').sub
        (continuous_barrier.comp continuous_fst).continuousOn)
  have hbq : (b, q) ∈ tube ρ a b p w :=
    ⟨right_mem_Icc.2 hab.le, by rw [hend]; simpa using hρ.le⟩
  obtain ⟨⟨⟨t, y⟩, u⟩, hz, hmin⟩ := (isCompact_tube.prod (isCompact_sphere 0 1)).exists_isMinOn
    ⟨((b, q), EuclideanSpace.single 0 1), hbq, by simp⟩ hWc
  obtain ⟨hty, hu⟩ := hz
  have hu0 : u ≠ 0 := hQne ((t, y), u) ⟨hty, hu⟩
  suffices hW : 0 ≤ W ((t, y), u) by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (h0 b hb q hq).isHermitian fun x hx => ?_
    set x' : Space 3 := WithLp.toLp 2 x
    have hx' : x' ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
    have hn : 0 < ‖x'‖ := norm_pos_iff.2 hx'
    have hmem : ((b, q), ‖x'‖⁻¹ • x') ∈ Q := ⟨hbq, by simp [norm_smul, hn.ne']⟩
    have h1 := nonneg_of_mul_nonneg_right (hW.trans (hmin hmem)) (Real.exp_pos _)
    simp only [(hscale _ _ _ _).1, (hscale _ _ _ _).2] at h1
    rw [mul_div_mul_left _ _ (by positivity)] at h1
    have h2 : 0 < v b q := hend ▸ barrier_centre_pos hε hρ.ne'
    have h3 : 0 < S b q x' / g b q x' := by linarith
    simpa [S, x'] using (div_pos_iff_of_pos_right (hgpos b hb q hq x' hx')).1 h3
  by_contra hneg
  rw [not_le] at hneg
  have hm : S t y u / g t y u - v t y < 0 := by
    by_contra h
    exact hneg.not_ge (mul_nonneg (Real.exp_pos _).le (not_lt.1 h))
  have htI := hI hty.1
  have hyU : y ∈ U := hU _ hty
  have hgu := hgpos t htI y hyU u hu0
  have hS0 : 0 ≤ S t y u := by
    simpa [S] using (h0 t htI y hyU).dotProduct_mulVec_nonneg (u : Fin 3 → ℝ)
  have hta : a < t := lt_of_le_of_ne hty.1.1 fun h => by
    subst h
    have hy : ‖y - p‖ ≤ ρ := by simpa using hty.2
    have h1 : v a y ≤ η := (barrier_initial_le hε.le hy).trans_eq (by simp only [ε]; field_simp)
    have h2 := hball (show dist y p < r by
      rw [dist_eq_norm]
      linarith [min_le_right δ (r / 2)]) u hu
    have h3 : η < S a y u / g a y u := (lt_div_iff₀ hgu).2 h2
    linarith
  have hint : ‖y - movingCentre a p w t‖ < ρ := lt_of_le_of_ne hty.2 fun h => by
    have : v t y = 0 := barrier_eq_zero h
    linarith [div_nonneg hS0 hgu.le]
  -- the tensor `Ric - φ g` touches zero from above at `u`
  set μ := S t y u / g t y u - v t y with hμ
  let φ : Space 3 → ℝ := fun z => v t z + μ
  have hφs : ContDiffOn ℝ ∞ φ U := (contDiff_barrier.add contDiff_const).contDiffOn
  let T : Fin 3 → Fin 3 → Space 3 → ℝ := fun i j z => S₀ t i j z - φ z * gram (G t) z i j
  have hTs : ∀ i j, ContDiffOn ℝ ∞ (T i j) U := fun i j =>
    (hSs t htI i j).sub (hφs.mul (contDiffOn_gram (hG.isMetricOn t) i j))
  have hTform : ∀ z (x : Fin 3 → ℝ), ∑ i, ∑ j, x i * x j * T i j z =
      S t z (WithLp.toLp 2 x) - φ z * g t z (WithLp.toLp 2 x) := fun z x => by
    simp only [S, g, dotProduct_mulVec_eq_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      show x i * x j * (S₀ t i j z - φ z * gram (G t) z i j) =
        x i * x j * S₀ t i j z - φ z * (x i * x j * gram (G t) z i j)
      ring
  have hTu : ∑ i, ∑ j, (u : Fin 3 → ℝ) i * (u : Fin 3 → ℝ) j * T i j y = 0 := by
    rw [hTform]
    simp only [φ, hμ]
    field_simp
    ring
  have hTnn : ∀ᶠ z in 𝓝 y, ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, x i * x j * T i j z := by
    filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt
      (x := y)).eventually_lt_const hint] with z hz x
    rw [hTform]
    set x' : Space 3 := WithLp.toLp 2 x
    rcases eq_or_ne x' 0 with h | h
    · simp [h, S, g]
    have hn : 0 < ‖x'‖ := norm_pos_iff.2 h
    have hzt : (t, z) ∈ tube ρ a b p w := ⟨hty.1, hz.le⟩
    have hmem : ((t, z), ‖x'‖⁻¹ • x') ∈ Q := ⟨hzt, by simp [norm_smul, hn.ne']⟩
    have h1 := le_of_mul_le_mul_left (hmin hmem) (Real.exp_pos _)
    simp only [(hscale _ _ _ _).1, (hscale _ _ _ _).2] at h1
    rw [mul_div_mul_left _ _ (by positivity)] at h1
    have h2 : φ z ≤ S t z x' / g t z x' := by
      simp only [φ, hμ]
      linarith
    linarith [(le_div_iff₀ (hgpos t htI z (hU _ hzt) x' h)).1 h2]
  have hTsymm : ∀ z ∈ U, ∀ i j, T i j z = T j i z := fun z hz i j => by
    simp only [T, gram_symm (hG.isMetricOn t) z i j,
      show S₀ t i j z = S₀ t j i z by simpa using (h0 t htI z hz).isHermitian.apply j i]
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => T i j y
  have hMpsd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact Matrix.ext fun i j => by simpa [M] using hTsymm y hyU j i
    · simpa [M, dotProduct_mulVec_eq_sum] using hTnn.self_of_nhds x
  have hMu : M *ᵥ (u : Fin 3 → ℝ) = 0 := by
    refine (hMpsd.dotProduct_mulVec_zero_iff _).1 ?_
    simpa [M, dotProduct_mulVec_eq_sum] using hTu
  have hnull : ∀ i, ∑ j, T i j y * (u : Fin 3 → ℝ) j = 0 := fun i => congrFun hMu i
  have hev : (Matrix.of fun i j => S₀ t i j y) *ᵥ (u : Fin 3 → ℝ) =
      (S t y u / g t y u) • gram (G t) y *ᵥ (u : Fin 3 → ℝ) := by
    funext i
    have h := hnull i
    simp only [T, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [h]
    simp only [φ, hμ, add_sub_cancel, Finset.mul_sum, mul_assoc]
  -- the second derivative test and the reaction
  obtain ⟨v', hv', hv'le⟩ := hK ε hε.le t y hty
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at hv'le
  have hlap : lap (G t) (v t) y * g t y u ≤
      (u : Fin 3 → ℝ) ⬝ᵥ ((Matrix.of fun j k => lap2 (G t) (S₀ t) j k y) *ᵥ
        (u : Fin 3 → ℝ)) := by
    have h := sum_lap2_nonneg_of_null (hG.isMetricOn t) hyU hTs hTsymm hTnn hTu hnull
    have hφlap : lap (G t) φ y = lap (G t) (v t) y := by
      rw [show φ = v t + fun _ => μ from rfl, lap_add hUo contDiff_barrier.contDiffOn
        contDiffOn_const hyU, lap_const, add_zero]
    simp only [← show ∀ j k, lap2 (G t) T j k y =
      ∑ i, ∑ l, ginv (G t) i l y * cov3 (G t) (cov2 (G t) T) i l j k y from fun j k => rfl, T,
      lap2_sub_mul_gram (hG.isMetricOn t) hyU (hSs t htI)
        hφs, hφlap, mul_sub, Finset.sum_sub_distrib] at h
    simp only [g, dotProduct_mulVec_eq_sum, Matrix.of_apply]
    refine sub_nonneg.1 (h.trans_eq ?_)
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hreact := hreact₀ t htI y hyU (u : Fin 3 → ℝ) _
    (fun h => hu0 (WithLp.ofLp_injective 2 h)) hev
  -- the derivative in time of the quotient
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k => A₀ t j k y
  set Ru := (u : Fin 3 → ℝ) ⬝ᵥ (ricMatrix (G t) y *ᵥ (u : Fin 3 → ℝ))
  have hS' : HasDerivWithinAt (fun s => S s y u)
      ((u : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ (u : Fin 3 → ℝ))) I t := by
    simp only [S, A, dotProduct_mulVec_eq_sum, Matrix.of_apply]
    exact HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ =>
      (hder₀ t htI y hyU j k).const_mul _
  have hg' : HasDerivWithinAt (fun s => g s y u) (-2 * Ru) I t := by
    simp only [g, Ru, dotProduct_mulVec_eq_sum, ricMatrix, Matrix.of_apply, Finset.mul_sum]
    refine HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ => ?_
    exact ((hG.hasDerivWithinAt t htI y hyU j k).const_mul _).congr_deriv (by ring)
  have hder : HasDerivWithinAt (fun s => W ((s, y), u))
      (Real.exp (-t) * (-1) * μ + Real.exp (-t) *
        (((u : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ (u : Fin 3 → ℝ)) * g t y u - S t y u * (-2 * Ru)) /
          g t y u ^ 2 - v')) I t :=
    ((hasDerivAt_neg t).exp.hasDerivWithinAt).mul
      ((hS'.div hg' hgu.ne').sub hv'.hasDerivWithinAt)
  have hpast : ∀ᶠ s in 𝓝[<] t, ((s, y), u) ∈ Q := by
    filter_upwards [Ioo_mem_nhdsLT hta, ((((continuous_const.sub
      continuous_movingCentre).norm).continuousAt (x := t)).eventually_lt_const
      hint).filter_mono nhdsWithin_le_nhds] with s hs hs'
    exact ⟨⟨⟨hs.1.le, hs.2.le.trans hty.1.2⟩, hs'.le⟩, hu⟩
  have hle := pos_of_supersolution.le_zero_of_hasDerivWithinAt_of_eventually_le (hder.mono
    (s := Icc a t) fun s hs => hI ⟨hs.1, hs.2.trans hty.1.2⟩) hta
    (hpast.mono fun s hs => hmin hs)
  set X := ((u : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ (u : Fin 3 → ℝ)) * g t y u - S t y u * (-2 * Ru)) /
    g t y u ^ 2 with hX
  have hXv : v' ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hv'le hgu.le).trans (hlap.trans hreact)) hgu.le
    refine le_of_eq_of_le (by ring) (h1.trans_eq ?_)
    field_simp
    ring
  nlinarith [Real.exp_pos (-t), mul_le_mul_of_nonneg_left (sub_nonneg.2 hXv) (Real.exp_pos (-t)).le]

/-- **The strong minimum principle for the Ricci tensor in coordinates.** -/
theorem posDef_ricMatrix_of_posDef (hG : IsFlowOn G I U) (hIc : I.OrdConnected)
    (hIn : I.Nontrivial) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (h0 : ∀ t ∈ I, ∀ y ∈ U, (ricMatrix (G t) y).PosSemidef) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a < b) {p q : Space 3} (hp : p ∈ U) (hq : q ∈ U)
    (hpos : (ricMatrix (G a) p).PosDef) : (ricMatrix (G b) q).PosDef := by
  refine posDef_of_reaction hG hIc hIn hUo hUc (S₀ := fun t => ric (G t))
    (A₀ := fun t => ricRate (G t)) (fun t _ => contDiffOn_ric (hG.isMetricOn t))
    (fun i j => ((hG.isMetricFamilyOn hIc hIn).contDiffOn_ric i j).continuousOn)
    (fun t ht y hy => hG.hasDerivWithinAt_ric hIc hIn ht hy) (fun t ht y hy u c hu hev => ?_)
    h0 ha hb hab hp hq hpos
  change ricMatrix (G t) y *ᵥ u = c • gram (G t) y *ᵥ u at hev
  have hm := hG.isMetricOn t
  have hreact := ThreeDim.least_eigen_reaction (posDef_gram hm hy) (h0 t ht y hy) hu hev
  have h2 : u ⬝ᵥ ((ricMatrix (G t) y * (gram (G t) y)⁻¹ * ricMatrix (G t) y) *ᵥ u) =
      c * (u ⬝ᵥ (ricMatrix (G t) y *ᵥ u)) := by
    rw [← mulVec_mulVec u (ricMatrix (G t) y * _) (ricMatrix (G t) y), hev, mulVec_smul,
      mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_gram_pos hm hy).ne'), mul_one, dotProduct_smul,
      smul_eq_mul, hev, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_ricRate hm hy]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, h2] at hreact ⊢
  linarith

end Coord

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {I : Set ℝ}

/-- In a chart of the atlas the matrix of the Ricci tensor gives the values of the tensor. -/
theorem ricciTensor_eq_dotProduct (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {y : M} (hy : y ∈ e.source)
    (v : TangentSpace (𝓡 3) y) :
    ricciTensor g y v v =
      (mfderiv (𝓡 3) (𝓡 3) e y v : EuclideanSpace ℝ (Fin 3)).ofLp ⬝ᵥ
        (Coord.ricMatrix (chartMetric g.inner e) (e y) *ᵥ
          (mfderiv (𝓡 3) (𝓡 3) e y v : EuclideanSpace ℝ (Fin 3)).ofLp) := by
  rw [ricciTensor_eq_ricci g he hy]
  refine (Coord.ricci_eq_sum_ric (isMetricOn_chartMetric g he) (e.map_source hy) _ _).trans ?_
  exact (Coord.dotProduct_mulVec_eq_sum _ _).symm

/-- Positive definiteness of the Ricci tensor at a point, in a chart around it. -/
theorem ricciTensor_pos_iff_posDef (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {y : M} (hy : y ∈ e.source) :
    (∀ v : TangentSpace (𝓡 3) y, v ≠ 0 → 0 < ricciTensor g y v v) ↔
      (Coord.ricMatrix (chartMetric g.inner e) (e y)).PosDef := by
  have hb := ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv_bijective hy)
  have hsym : (Coord.ricMatrix (chartMetric g.inner e) (e y)).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      Coord.isSymm_ricMatrix (isMetricOn_chartMetric g he) (e.map_source hy)
  constructor
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx => ?_
    obtain ⟨v, hv⟩ := hb.surjective (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
    have hv0 : v ≠ 0 := fun h0 => hx (by
      rw [h0, map_zero] at hv
      exact (congrArg WithLp.ofLp hv).symm)
    have := h v hv0
    rw [ricciTensor_eq_dotProduct g he hy, hv] at this
    simpa using this
  · intro h v hv
    rw [ricciTensor_eq_dotProduct g he hy]
    refine (h.dotProduct_mulVec_pos
      (x := (mfderiv (𝓡 3) (𝓡 3) e y v : EuclideanSpace ℝ (Fin 3)).ofLp) ?_).trans_eq
      (by rw [star_trivial])
    exact fun h0 => hv (hb.injective ((WithLp.ofLp_injective 2 h0).trans (map_zero _).symm))

/-- **The strong minimum principle for the Ricci tensor in dimension three.**  On a connected
three-manifold a flow with `Ric ≥ 0` has `Ric > 0` everywhere after any time at which it is
positive definite at some point. -/
theorem IsRicciFlowOn.ricciTensor_pos_of_pos [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {s : ℝ} {x : M} (hs : s ∈ I)
    (hx : ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → 0 < ricciTensor (g s) x v v)
    {t : ℝ} (ht : t ∈ I) (hst : s < t) (z : M) (v : TangentSpace (𝓡 3) z) (hv : v ≠ 0) :
    0 < ricciTensor (g t) z v v := by
  refine forall_of_local_propagation h.ordConnected
    (P := fun t x => ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → 0 < ricciTensor (g t) x v v)
    (fun x₀ => ?_) hs hx ht hst z v hv
  obtain ⟨W, hW, V, hVo, hVc, hVsub, hWsub, hmaps⟩ := exists_convex_chart_nhds (n := 3) x₀
  refine ⟨W, hW, fun y hy z hz a ha b hb hab hpos => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ _
  have hflow := h.isFlowOn_chart he
  rw [ricciTensor_pos_iff_posDef _ he (hWsub hz)]
  rw [ricciTensor_pos_iff_posDef _ he (hWsub hy)] at hpos
  refine Coord.posDef_ricMatrix_of_posDef (G := fun t => chartMetric (g t).inner e)
    ⟨fun t => ⟨hVo, (hflow.isMetricOn t).contDiffOn.mono hVsub, (hflow.isMetricOn t).symm,
        fun z hz => (hflow.isMetricOn t).pos z (hVsub hz)⟩,
      hflow.contDiffOn.mono (prod_mono subset_rfl hVsub),
      fun t ht y hy => hflow.hasDerivWithinAt t ht y (hVsub hy)⟩
    h.ordConnected h.nontrivial hVo hVc (fun t ht y hy => ?_) ha hb hab (hmaps hy) (hmaps hz) hpos
  have hm := e.map_target (hVsub hy)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      Coord.isSymm_ricMatrix (hflow.isMetricOn t) (hVsub hy)
  · obtain ⟨v, hv⟩ := ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv_bijective hm).surjective
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
    have := h0 t ht (e.symm y) v
    rw [ricciTensor_eq_dotProduct _ he hm, hv, e.right_inv (hVsub hy)] at this
    simpa using this

end Riemannian
