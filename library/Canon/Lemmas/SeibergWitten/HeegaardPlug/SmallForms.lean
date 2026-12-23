/-
One-forms that are small compared with the growth of a function along an aligned field.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame

/-!
# Small one-forms

A function grows along an aligned field. A one-form is small compared with it if its value on the
field, and the squares of its values on the frame, are bounded by a multiple of this growth.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_form_le_line`: one-forms near the lines of a
  curve.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {f : M → ℝ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The frame of a field moves the lines of a strip by a bounded amount near a point. -/
private theorem ExactField.IsLineStrip.eventually_re_sq_le {N : ExactField o} {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) {D : Set (ℂ × ℝ)} {n : ℂ × ℝ → M} (h : N.IsLineStrip τ w D n)
    {p : ℂ × ℝ} (hp : p ∈ D) : ∃ K > 0, ∀ᶠ q in 𝓝 p, ∀ k, ∃ v : ℂ × ℝ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q v = N.frame k (n q) ∧ v.1.re ^ 2 ≤ K := by
  obtain ⟨hU, ℓ, hℓ, h1⟩ := h.exists_isLineFrame hτ (ν := fun _ => I) contDiffOn_const
    (fun _ _ => by simp) (fun _ _ _ => rfl)
  let K (x : M) : ℝ := (N.field x ⬝ᵥ N.field x) * (N.coord x (ℓ 2 x) ⬝ᵥ N.coord x (ℓ 2 x))
  have h0 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h2 : ContinuousAt K (n p) := by
    have h2 := (contMDiff_frame_coeff_totalSpace N.isFrame).continuous.continuousAt.comp
      (hℓ.contMDiffAt hU ⟨p, hp, rfl⟩ 2).continuousAt
    have h3 : (fun x => N.coord x (ℓ 2 x)) = fun x k => N.isFrame.coeff k x (ℓ 2 x) :=
      funext fun x => funext fun k => (N.isFrame.coeff_apply_of_mem (mem_univ x) (ℓ 2) k).symm
    have h4 : Continuous fun u : Fin 3 → ℝ => u ⬝ᵥ u := continuous_id.dotProduct continuous_id
    exact (h4.comp N.contMDiff.continuous).continuousAt.mul (h4.continuousAt.comp (h3 ▸ h2))
  refine ⟨K (n p) + 1, add_pos_of_nonneg_of_pos (mul_nonneg (h0 _) (h0 _)) one_pos, ?_⟩
  filter_upwards [(h.contMDiffAt p hp).continuousAt (h2.eventually_le_const (lt_add_one _)),
    h.isOpen.mem_nhds hp] with q hq hqD k
  obtain ⟨v, hv⟩ := ((h.isLocalDiffeomorphAt (by rcases hτ with rfl | rfl <;> simp)
    hqD).mfderivToContinuousLinearEquiv (by simp)).surjective (N.frame k (n q))
  refine ⟨v, hv, le_trans ?_ hq⟩
  obtain ⟨a, b, c, -, h3, h4⟩ := h.exists_coord_mfderiv hqD
  let e : Fin 3 → ℝ := Pi.single k 1
  have h5 : N.vector e (n q) = N.frame k (n q) := by
    simp [ExactField.vector, e, Pi.single_apply]
  have h6 : e = v.1.re • a + v.1.im • b + (v.2 * (τ * c)) • N.field (n q) := by
    rw [← h4 v, ← N.coord_vector (n q) e, h5]
    exact congrArg _ hv.symm
  have h7 : N.coord (n q) (ℓ 2 (n q)) = b := by
    have h7 := (h1 q hqD).1.2.2
    rw [I_im, Real.sqrt_one, inv_one, one_smul] at h7
    simp [h7, h4]
  have h8 : v.1.re = N.field (n q) ⬝ᵥ (e ⨯₃ b) := by simp [h6, h3]
  have h9 : e ⬝ᵥ e = 1 := by simp [e]
  have h10 : v.1.re ^ 2 ≤ (N.field (n q) ⬝ᵥ N.field (n q)) * ((e ⨯₃ b) ⬝ᵥ (e ⨯₃ b)) := by
    rw [h8]
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N.field (n q)) (e ⨯₃ b)
  refine h10.trans ?_
  simp only [K, h7]
  gcongr
  · exact h0 _
  · rw [cross_dot_cross, h9, dotProduct_comm b e, one_mul]
    exact sub_le_self _ (mul_self_nonneg _)

/-- **A small one-form near the lines of a curve**, for a function that grows like the square of the
distance from the lines of the curve. -/
theorem AlignedField.exists_form_le_line (N : AlignedField F A H P ν ε δ μ B)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j))
    (hpN : ∀ᶠ q in 𝓝 p, N.IsLineMap (-zeroSign j) (N.turn j q) (N.line j) q)
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hmp : 0 < deriv m p.2)
    (hfm : ∀ᶠ q in 𝓝 p, f (N.line j q) = -zeroSign j * (m q.2 * q.1.im ^ 2))
    (hα : ∀ᶠ q in 𝓝 p, ∀ v : ℂ × ℝ,
      α (N.line j q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) q v) = -q.1.im * v.1.re) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 (N.line j p),
      |α y fun _ => N.vector (N.field y) y| ≤ C * (N.gradient f y ⬝ᵥ N.field y) ∧
        ∀ k, (α y fun _ => N.frame k y) ^ 2 ≤ C * (N.gradient f y ⬝ᵥ N.field y) := by
  have hσ : -zeroSign j = 1 ∨ -zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have hσσ : -zeroSign j * -zeroSign j = 1 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨K, hK0, hK⟩ := (N.isLineStrip j).eventually_re_sq_le hσ hp
  have hm' : ∀ᶠ q : ℂ × ℝ in 𝓝 p, deriv m p.2 / 2 < deriv m q.2 :=
    ((hm.continuous_deriv (by simp)).comp continuous_snd).continuousAt.eventually_const_lt
      (half_lt_self hmp)
  refine ⟨2 * K / deriv m p.2, ?_⟩
  rw [← ((N.isLineStrip j).isLocalDiffeomorphAt (left_ne_zero_of_mul_eq_one hσσ) hp).map_nhds_eq',
    eventually_map]
  filter_upwards [hK, hm', hpN, hα, hfm.eventually_nhds] with q hKq hmq hq hαq hfq
  have hmq0 : 0 < deriv m q.2 := (half_pos hmp).trans hmq
  have h1 : N.gradient f (N.line j q) ⬝ᵥ N.field (N.line j q) = deriv m q.2 * q.1.im ^ 2 := by
    have hν := hq.im_pos
    refine (N.isPositiveAt_line hf hq (hm.differentiable (by simp) _) hfq
      (K := (N.turn j q).im * m q.2 ^ 2 / deriv m q.2 + 1) (by positivity) ?_).1
    rw [add_mul, div_mul_cancel₀ _ hmq0.ne', one_mul]
    exact le_add_of_nonneg_right hmq0.le
  have h2 : K * q.1.im ^ 2 ≤ 2 * K / deriv m p.2 * (deriv m q.2 * q.1.im ^ 2) := by
    rw [← mul_assoc]
    gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ hmp]
    nlinarith
  rw [h1]
  refine ⟨?_, fun k => ?_⟩
  · have h3 : N.vector (N.field (N.line j q)) (N.line j q) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) q (-zeroSign j • ((0 : ℂ), (1 : ℝ))) := by
      refine Eq.trans ?_ ((map_smul _ _ _).trans (congrArg (_ • ·) hq.mfderiv_apply)).symm
      rw [smul_smul, hσσ, one_smul]
    rw [h3, hαq, Prod.smul_mk, smul_zero, zero_re, mul_zero, abs_zero]
    positivity
  · obtain ⟨v, hv, hvK⟩ := hKq k
    rw [← hv, hαq, mul_pow, neg_sq, mul_comm]
    exact (mul_le_mul_of_nonneg_right hvK (sq_nonneg _)).trans h2

end SeibergWitten.HeegaardPlug
