import Canon.Lemmas.VonNeumann.RelativeDixmier
import Canon.Lemmas.VonNeumann.UnitBall
import Canon.Lemmas.VonNeumann.TracialGNS

/-!
# Vectors that are central over a subalgebra with trivial relative commutant

Let `R` be a von Neumann algebra with a trace vector `Ω` and `N ≤ R` with scalars as relative
commutant. A vector `η` with `⟪η, a b Ω⟫ = ⟪η, b a Ω⟫` for `a` in `N` and `b` in `R` pairs with
`b Ω` as a multiple of `Ω` does: `⟪η, b Ω⟫ = ⟪η, Ω⟫ ⟪Ω, b Ω⟫`.

## Main results

* `SmallIndexSubfactors.exists_commutant_mem_closure_conjugates`: the point of least two-norm of
  the closed convex hull of the unitary conjugates commutes with the subalgebra.
* `SmallIndexSubfactors.inner_apply_eq_mul_of_central`: the vectors above.
-/

open scoped InnerProductSpace ComplexOrder
open VonNeumannAlgebra

namespace SmallIndexSubfactors

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N R : VonNeumannAlgebra K}

/-- **Averaging a contraction over the unitaries of a subalgebra.** In the norm of
`a ↦ (a Ξ_i)_i` the closed convex hull of the conjugates of a contraction `x` of `R` by the
unitaries of `N` holds an element of `R` commuting with `N`. -/
theorem exists_commutant_mem_closure_conjugates {ι : Type*} (Ξ : lp (fun _ : ι => K) 2)
    (htr : ∀ x ∈ R, ∀ y ∈ R, vecSum Ξ (x * y) = vecSum Ξ (y * x))
    (hf : ∀ a ∈ R, ampApply Ξ a = 0 → a = 0) (hNR : N ≤ R) {x : K →L[ℂ] K} (hx : x ∈ R)
    (hx1 : ‖x‖ ≤ 1) :
    ∃ z ∈ R, (∀ a ∈ N, z * a = a * z) ∧ ∀ δ : ℝ, 0 < δ →
      ∃ w ∈ convexHull ℝ (conjugates N id x), ‖ampApply Ξ (w - z)‖ < δ := by
  set X := conjugates N id x with hX
  set S : Set (K →L[ℂ] K) := {h | h ∈ R ∧ ‖h‖ ≤ 1} with hS
  have hnorm : ∀ u : K →L[ℂ] K, star u * u = 1 → ‖u‖ ≤ 1 := fun u hu => by
    have h := CStarRing.norm_star_mul_self (x := u)
    rw [hu] at h
    have h1 : ‖(1 : K →L[ℂ] K)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg u]
  have hXS : X ⊆ S := by
    rintro y ⟨u, hu, hu1, -, rfl⟩
    refine ⟨mul_mem (mul_mem (hNR hu) hx) (star_mem (hNR hu)), ?_⟩
    calc ‖id u * x * star (id u)‖ ≤ ‖u‖ * ‖x‖ * ‖star u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by
          rw [norm_star]
          gcongr <;> exact hnorm u hu1
      _ = 1 := by norm_num
  have hSconv : Convex ℝ S := by
    intro a ha b hb s t hs ht hst
    refine ⟨?_, ?_⟩
    · rw [show s • a = (s : ℂ) • a from (Complex.coe_smul s a).symm,
        show t • b = (t : ℂ) • b from (Complex.coe_smul t b).symm]
      exact add_mem (R.smul_mem _ ha.1) (R.smul_mem _ hb.1)
    · have := convex_closedBall (0 : K →L[ℂ] K) 1 (mem_closedBall_zero_iff.2 ha.2)
        (mem_closedBall_zero_iff.2 hb.2) hs ht hst
      exact mem_closedBall_zero_iff.1 this
  have hΦ : IsLinearMap ℝ (ampApply Ξ) := ⟨ampApply_add Ξ, fun c a => by ext i; simp⟩
  set 𝒦 := closure (ampApply Ξ '' convexHull ℝ X) with h𝒦
  have h𝒦conv : Convex ℝ 𝒦 := ((convex_convexHull ℝ X).is_linear_image hΦ).closure
  have hxX : x ∈ X := ⟨1, one_mem N, by simp, by simp, by simp⟩
  obtain ⟨v, hv, hmin⟩ := exists_forall_norm_le_of_convex
    (⟨_, subset_closure ⟨x, subset_convexHull ℝ X hxX, rfl⟩⟩ : 𝒦.Nonempty)
    isClosed_closure.isComplete h𝒦conv
  obtain ⟨z, ⟨hzR, hz1⟩, rfl⟩ := closure_minimal (Set.image_mono (convexHull_min hXS hSconv))
    (isClosed_image_ampApply_ball R Ξ hf) hv
  have happ : ∀ δ : ℝ, 0 < δ →
      ∃ w ∈ convexHull ℝ X, ‖ampApply Ξ (w - z)‖ < δ := fun δ hδ => by
    obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hv δ hδ
    exact ⟨w, hw, by rwa [ampApply_sub, ← dist_eq_norm, dist_comm]⟩
  have hcontr : ∀ u ∈ N, star u * u = 1 → ∀ y ∈ R,
      ‖ampApply Ξ (u * y * star u)‖ ≤ ‖ampApply Ξ y‖ := fun u hu hu1 y hy => by
    refine (norm_ampApply_mul_le htr (mul_mem (hNR hu) hy) (star_mem (hNR hu))).trans ?_
    rw [norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hnorm u hu1)).trans ?_
    exact (norm_ampApply_mul_left_le Ξ u y).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hnorm u hu1))
  have hinv : ∀ u ∈ N, star u * u = 1 → u * star u = 1 → u * z * star u = z := by
    intro u hu hu1 hu2
    have hzu : u * z * star u ∈ R := mul_mem (mul_mem (hNR hu) hzR) (star_mem (hNR hu))
    have hconj : ∀ w ∈ convexHull ℝ X, u * w * star u ∈ convexHull ℝ X := by
      intro w hw
      have hlin : IsLinearMap ℝ (fun w : K →L[ℂ] K => u * w * star u) :=
        ⟨fun a b => by simp only [mul_add, add_mul],
          fun c a => by simp only [mul_smul_comm, smul_mul_assoc]⟩
      have hw' := Set.mem_image_of_mem (fun w => u * w * star u) hw
      rw [hlin.image_convexHull] at hw'
      refine convexHull_mono ?_ hw'
      rintro _ ⟨_, ⟨v, hv, hv1, hv2, rfl⟩, rfl⟩
      refine ⟨u * v, mul_mem hu hv, ?_, ?_, by simp [mul_assoc]⟩
      · rw [star_mul, mul_assoc, ← mul_assoc (star u), hu1, one_mul, hv1]
      · rw [star_mul, mul_assoc, ← mul_assoc v, hv2, one_mul, hu2]
    have hmem : ampApply Ξ (u * z * star u) ∈ 𝒦 := by
      rw [h𝒦, Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨w, hw, hd⟩ := happ δ hδ
      refine ⟨_, ⟨_, hconj w hw, rfl⟩, ?_⟩
      have hwR : w ∈ R := (convexHull_min hXS hSconv hw).1
      rw [dist_eq_norm, ← ampApply_sub, ← sub_mul, ← mul_sub]
      refine (hcontr u hu hu1 _ (sub_mem hzR hwR)).trans_lt ?_
      rwa [ampApply_sub, norm_sub_rev, ← ampApply_sub]
    have heq := eq_of_forall_norm_le_of_convex h𝒦conv hv hmem hmin (hcontr u hu hu1 z hzR)
    exact sub_eq_zero.1 (hf _ (sub_mem hzu hzR) (by rw [ampApply_sub, heq, sub_self]))
  refine ⟨z, hzR, fun a ha => ?_, happ⟩
  refine mul_map_comm_of_forall_unitary (θ := id) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun u hu hu1 hu2 => ?_) ha
  calc z * id u = u * z * star u * u := by rw [hinv u hu hu1 hu2]; rfl
    _ = u * z := by rw [mul_assoc, hu1, mul_one]

/-- **Vectors central over an irreducible subalgebra.** If `Ω` is a unit trace vector, faithful
on `R`, only the scalars of `R` commute with `N ≤ R`, and `η` does not distinguish `a b Ω` from
`b a Ω` for `a` in `N` and `b` in `R`, then `⟪η, b Ω⟫ = ⟪η, Ω⟫ ⟪Ω, b Ω⟫` on `R`. -/
theorem inner_apply_eq_mul_of_central {Ω : K} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ R, ∀ y ∈ R, ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ)
    (hf : ∀ a ∈ R, a Ω = 0 → a = 0) (hNR : N ≤ R)
    (hirr : ∀ z ∈ R, (∀ a ∈ N, z * a = a * z) → ∃ s : ℂ, z = s • 1) {η : K}
    (hη : ∀ a ∈ N, ∀ b ∈ R, ⟪η, (a * b) Ω⟫_ℂ = ⟪η, (b * a) Ω⟫_ℂ) {b : K →L[ℂ] K}
    (hb : b ∈ R) : ⟪η, b Ω⟫_ℂ = ⟪η, Ω⟫_ℂ * ⟪Ω, b Ω⟫_ℂ := by
  set Ξ : lp (fun _ : Unit => K) 2 := lp.single 2 () Ω with hΞ
  have hΞ0 : Ξ () = Ω := lp.single_apply_self ..
  have hvec : ∀ a : K →L[ℂ] K, vecSum Ξ a = ⟪Ω, a Ω⟫_ℂ := fun a => by
    rw [vecSum_eq_tsum, tsum_eq_single () (fun i hi => (hi rfl).elim), hΞ0]
  have htr' : ∀ x ∈ R, ∀ y ∈ R, vecSum Ξ (x * y) = vecSum Ξ (y * x) := fun x hx y hy => by
    rw [hvec, hvec, htr x hx y hy]
  have hf' : ∀ a ∈ R, ampApply Ξ a = 0 → a = 0 := fun a ha h => hf a ha <| by
    rw [← hΞ0, ← ampApply_apply, h]; rfl
  suffices hcontraction : ∀ x ∈ R, ‖x‖ ≤ 1 → ⟪η, x Ω⟫_ℂ = ⟪η, Ω⟫_ℂ * ⟪Ω, x Ω⟫_ℂ by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    have hn : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb0)
    have h := hcontraction ((‖b‖ : ℂ)⁻¹ • b) (R.smul_mem _ hb) (by simp [norm_smul, hb0])
    simp only [smul_apply, inner_smul_right] at h
    refine mul_left_cancel₀ (inv_ne_zero hn) ?_
    rw [h]; ring
  intro x hx hx1
  obtain ⟨z, hzR, hzc, happ⟩ := exists_commutant_mem_closure_conjugates Ξ htr' hf' hNR hx hx1
  obtain ⟨s, rfl⟩ := hirr z hzR hzc
  have key : ∀ ξ : K, (∀ a ∈ N, ∀ c ∈ R, ⟪ξ, (a * c) Ω⟫_ℂ = ⟪ξ, (c * a) Ω⟫_ℂ) →
      ⟪ξ, x Ω⟫_ℂ = s * ⟪ξ, Ω⟫_ℂ := by
    intro ξ hξ
    have hconst : ∀ w ∈ convexHull ℝ (conjugates N id x), ⟪ξ, w Ω⟫_ℂ = ⟪ξ, x Ω⟫_ℂ := by
      have hconv : Convex ℝ {w : K →L[ℂ] K | ⟪ξ, w Ω⟫_ℂ = ⟪ξ, x Ω⟫_ℂ} := by
        intro v hv w hw a c _ _ hac
        rw [Set.mem_ofPred_eq] at hv hw ⊢
        rw [add_apply, smul_apply, smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
          inner_add_right, inner_smul_right, inner_smul_right, hv, hw, ← add_mul,
          ← Complex.ofReal_add, hac, Complex.ofReal_one, one_mul]
      refine convexHull_min ?_ hconv
      rintro _ ⟨u, hu, hu1, -, rfl⟩
      show ⟪ξ, (u * x * star u) Ω⟫_ℂ = ⟪ξ, x Ω⟫_ℂ
      rw [mul_assoc u, hξ u hu _ (mul_mem hx (star_mem (hNR hu))), mul_assoc, hu1, mul_one]
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨w, hw, hd⟩ := happ (ε / (‖ξ‖ + 1)) (by positivity)
    have hd' : ‖w Ω - s • Ω‖ ≤ ‖ampApply Ξ (w - s • 1)‖ := by
      refine le_trans (le_of_eq ?_) (lp.norm_apply_le_norm two_ne_zero _ ())
      simp [hΞ0]
    rw [← hconst w hw, ← inner_smul_right, dist_eq_norm, ← inner_sub_right]
    calc ‖⟪ξ, w Ω - s • Ω⟫_ℂ‖ ≤ ‖ξ‖ * ‖w Ω - s • Ω‖ := norm_inner_le_norm _ _
      _ ≤ (‖ξ‖ + 1) * (ε / (‖ξ‖ + 1)) :=
          mul_le_mul (by linarith) (hd'.trans hd.le) (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  rw [key η hη, key Ω fun a ha c hc => htr a (hNR ha) c hc, hΩΩ, mul_one, mul_comm]

end SmallIndexSubfactors
