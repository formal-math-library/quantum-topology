import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner

/-!
# The improved Kato inequality for the velocity of a flow line

The velocity `v` of a flow line solves the first order elliptic system `∂v = * d_A v + w`,
`d_A* v = 0` on the cylinder.  Hence the squared differential of `|v|` is at most two thirds of
the squared covariant derivative of `v`, up to a term without derivatives: the pointwise algebra
is that the projection of `c ⊗ v` on the solutions of the homogeneous system has squared norm
`2/3 |c|² |v|²`.

## Main results

* `FarTopology.InstantonClosed.sq_inner_le_of_firstOrder`: the pointwise algebra.
* `FarTopology.InstantonClosed.improved_kato_le_of_firstOrder`: the inequality for a first order
  system; `FarTopology.InstantonClosed.exists_improved_kato_le`: where the flow equation holds.
* `FarTopology.InstantonClosed.sq_deriv_velocityDensity_le`: the Kato inequality.
* `FarTopology.InstantonClosed.sq_fluxTime_add_le`: the size of the flux.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Twice an inner product against weighted squares. -/
theorem two_mul_inner_le {l : ℝ} (hl : 0 < l) (p q : V) :
    2 * ⟪p, q⟫ ≤ l * ⟪p, p⟫ + l⁻¹ * ⟪q, q⟫ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := real_inner_le_norm p q
  rw [← mul_le_mul_iff_of_pos_left hl]
  field_simp
  nlinarith [sq_nonneg (l * ‖p‖ - ‖q‖)]

/-- The two components of `c ⊗ v` along and across the homogeneous system, against a derivative
`(T, D)` and its residual. -/
theorem two_mul_sum_le_of_firstOrder {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (c₀ : ℝ)
    (c : Fin 3 → ℝ) (v T : Fin 3 → V) (D : Fin 3 → Fin 3 → V) :
    2 * (c₀ * ∑ a, ⟪v a, T a⟫ + ∑ b, c b * ∑ a, ⟪v a, D b a⟫) ≤
      (c₀ ^ 2 + ∑ b, c b ^ 2) * (∑ a, ⟪v a, v a⟫) * (2 / 3 * l + 1 / 9 * m) +
        l⁻¹ * (∑ a, ⟪T a, T a⟫ + ∑ b, ∑ a, ⟪D b a, D b a⟫) +
        m⁻¹ * (∑ a, ⟪T a - (D (a + 1) (a + 2) - D (a + 2) (a + 1)),
            T a - (D (a + 1) (a + 2) - D (a + 2) (a + 1))⟫ + ⟪∑ a, D a a, ∑ a, D a a⟫) := by
  set k : Fin 3 → V := fun a =>
    (1 / 3 : ℝ) • (c₀ • v a - c (a + 1) • v (a + 2) + c (a + 2) • v (a + 1)) with hk
  set n : V := (1 / 3 : ℝ) • ∑ a, c a • v a with hn
  set r : Fin 3 → V := fun a => T a - (D (a + 1) (a + 2) - D (a + 2) (a + 1)) with hr
  have hT := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    two_mul_inner_le hl (c₀ • v a - k a) (T a)
  have hd := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    two_mul_inner_le hl (c a • v a - n) (D a a)
  have h₁ := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    two_mul_inner_le hl (c (a + 1) • v (a + 2) + k a) (D (a + 1) (a + 2))
  have h₂ := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    two_mul_inner_le hl (c (a + 2) • v (a + 1) - k a) (D (a + 2) (a + 1))
  have hkr := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    two_mul_inner_le hm (k a) (r a)
  have hnr := two_mul_inner_le hm n (∑ a, D a a)
  simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, hk, hn, hr, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hT hd h₁ h₂ hkr hnr ⊢
  rw [real_inner_comm (v 0) (v 1), real_inner_comm (v 0) (v 2), real_inner_comm (v 1) (v 2)]
    at hT hd h₁ h₂ hkr hnr
  linarith

/-- **The algebra of the improved Kato inequality.** If `T a` and `D b a` are the derivatives in
time and along the frame of `v a`, the squared differential of half of `|v|²` is at most two
thirds, up to `δ`, of `|v|²` times their squares, up to the residual of the first order system. -/
theorem sq_inner_le_of_firstOrder {δ : ℝ} (hδ : 0 < δ) (v T : Fin 3 → V)
    (D : Fin 3 → Fin 3 → V) :
    (∑ a, ⟪v a, T a⟫) ^ 2 + ∑ b, (∑ a, ⟪v a, D b a⟫) ^ 2 ≤
      (∑ a, ‖v a‖ ^ 2) * (2 / 3 * (1 + δ) * (∑ a, ‖T a‖ ^ 2 + ∑ b, ∑ a, ‖D b a‖ ^ 2) +
        (1 + δ) / (9 * δ) * (∑ a, ‖T a - (D (a + 1) (a + 2) - D (a + 2) (a + 1))‖ ^ 2 +
          ‖∑ a, D a a‖ ^ 2)) := by
  simp only [← real_inner_self_eq_norm_sq]
  set P := ∑ a, ⟪v a, T a⟫ with hP
  set Q : Fin 3 → ℝ := fun b => ∑ a, ⟪v a, D b a⟫ with hQ
  set u := ∑ a, ⟪v a, v a⟫ with hu
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  rcases hu0.eq_or_lt with h0 | h0
  · have hv : ∀ a, v a = 0 := fun a => inner_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg).1 (hu ▸ h0.symm) a
        (Finset.mem_univ a))
    simp [hP, hv, ← h0]
  have h := two_mul_sum_le_of_firstOrder (l := 3 / (2 * (1 + δ) * u))
    (m := 9 * δ / ((1 + δ) * u)) (by positivity) (by positivity) P Q v T D
  rw [← hP, ← hu] at h
  have h1 : u * (2 / 3 * (3 / (2 * (1 + δ) * u)) + 1 / 9 * (9 * δ / ((1 + δ) * u))) = 1 := by
    field_simp
  rw [mul_assoc, h1, mul_one, inv_div, inv_div] at h
  simp only [hQ, ← sq] at h ⊢
  ring_nf at h ⊢
  linarith

end Algebra

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time of the squared norm of a moving form. -/
theorem deriv_velocityDensity {v : ℝ → Form M} (hv : IsSmoothPath v) (t : ℝ) (x : M) :
    deriv (fun s => velocityDensity (v s) x) t =
      2 * ∑ a, ⟪v t a x, formVelocity v t a x⟫ := by
  rw [Finset.mul_sum]
  exact (HasDerivAt.fun_sum fun a _ => (hasDerivAt_formVelocity hv t a x).norm_sq).deriv

/-- The derivative along the frame of the squared norm of a form. -/
theorem frameDeriv_velocityDensity {A v : Form M} (hA : IsConnection A) (hv : IsConnection v)
    (b : Fin 3) (x : M) :
    Manifold.frameDeriv e.toFun b (velocityDensity v) x =
      2 * ∑ a, ⟪v a x, covDeriv e A (v a) b x⟫ := by
  have hvd : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (v k) x :=
    fun k => ((hv k).1 x).mdifferentiableAt (by simp)
  have hg : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => ⟪v k y, v k y⟫) x := fun k =>
    ((Manifold.contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) (hv k).1 (hv k).1)
      x).mdifferentiableAt (by simp)
  have h0 : velocityDensity v = fun y =>
      ⟪v 0 y, v 0 y⟫ + ⟪v 1 y, v 1 y⟫ + ⟪v 2 y, v 2 y⟫ := funext fun y => by
    simp only [velocityDensity, Fin.sum_univ_three, real_inner_self_eq_norm_sq]
  have h01 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => ⟪v 0 y, v 0 y⟫ + ⟪v 1 y, v 1 y⟫) x :=
    (hg 0).add (hg 1)
  rw [h0, Manifold.frameDeriv_fun_add e.toFun b h01 (hg 2),
    Manifold.frameDeriv_fun_add e.toFun b (hg 0) (hg 1)]
  simp only [frameDeriv_inner e b ((hA b).2 x) (hvd _) (hvd _), Fin.sum_univ_three,
    real_inner_comm (v _ x) (covDeriv e A (v _) b x)]
  ring

/-- **The Kato inequality.** The squared differential of `|v|²` is at most four times `|v|²` times
the squared covariant derivative. -/
theorem sq_deriv_velocityDensity_le {A : Form M} {v : ℝ → Form M} (hA : IsConnection A)
    (hv : IsSmoothPath v) {t : ℝ} (hvt : IsConnection (v t)) (x : M) :
    deriv (fun s => velocityDensity (v s) x) t ^ 2 +
        ∑ b, Manifold.frameDeriv e.toFun b (velocityDensity (v t)) x ^ 2 ≤
      4 * (velocityDensity (v t) x * gradientDensity e A (v t) (formVelocity v t) x) := by
  have hcs : ∀ f : Fin 3 → ℍ[ℝ], (∑ a, ⟪v t a x, f a⟫) ^ 2 ≤
      velocityDensity (v t) x * ∑ a, ‖f a‖ ^ 2 := fun f => by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖v t a x‖)
      fun a => ‖f a‖)
    refine sq_le_sq.2 (le_trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => abs_real_inner_le_norm _ _)) (le_abs_self _))
  have h0 := hcs fun a => formVelocity v t a x
  have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    hcs fun a => covDeriv e A (v t a) b x
  rw [← Finset.mul_sum, Finset.sum_comm (f := fun b a => ‖covDeriv e A (v t a) b x‖ ^ 2)] at h1
  rw [deriv_velocityDensity hv]
  simp only [frameDeriv_velocityDensity hA hvt, gradientDensity,
    velocityDensity, mul_pow, ← Finset.mul_sum, mul_add] at h0 h1 ⊢
  linarith

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The squared flux is at most a multiple of the squared norms of its two arguments. -/
theorem sq_fluxTime_add_le (v w : Form M) (x : M) :
    fluxTime v w x ^ 2 + ∑ b, fluxSpace v w b x ^ 2 ≤
      13 * (velocityDensity v x * velocityDensity w x) := by
  have hle : ∀ a b, ⟪v a x, w b x⟫ ^ 2 ≤ velocityDensity v x * velocityDensity w x := fun a b => by
    refine ((sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (le_abs_self _))).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul ?_ ?_ (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact Finset.single_le_sum (f := fun a => ‖v a x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
    · exact Finset.single_le_sum (f := fun a => ‖w a x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ b)
  have hp : fluxTime v w x ^ 2 ≤ velocityDensity v x * velocityDensity w x := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖v a x‖)
      fun a => ‖w a x‖)
    exact sq_le_sq.2 (le_trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => abs_real_inner_le_norm _ _)) (le_abs_self _))
  have hq : ∀ b, fluxSpace v w b x ^ 2 ≤ 4 * (velocityDensity v x * velocityDensity w x) :=
    fun b => by
      rw [fluxSpace]
      nlinarith [hle (b + 2) (b + 1), hle (b + 1) (b + 2),
        sq_nonneg (⟪v (b + 2) x, w (b + 1) x⟫ + ⟪v (b + 1) x, w (b + 2) x⟫)]
  rw [Fin.sum_univ_three]
  linarith [hq 0, hq 1, hq 2]

/-- **The improved Kato inequality for a first order system**, at a time at which `v` is
coclosed and its derivative in time is its rotation plus `w`. -/
theorem improved_kato_le_of_firstOrder {δ : ℝ} (hδ : 0 < δ) {C₀ : ℝ} (hC : IsFrameBounded e C₀)
    {A : Form M} (hA : IsConnection A) {v : ℝ → Form M} (hv : IsSmoothPath v) {t : ℝ}
    (hvc : IsConnection (v t)) (hdiv : covAdjoint e A (v t) = 0) {w : Form M}
    (hw : formVelocity v t = starCovCurl e A (v t) + w) (x : M) :
    3 / 8 * (deriv (fun s => velocityDensity (v s) x) t ^ 2 +
        ∑ b, Manifold.frameDeriv e.toFun b (velocityDensity (v t)) x ^ 2) ≤
      (1 + δ) * (velocityDensity (v t) x * gradientDensity e A (v t) (formVelocity v t) x) +
        (1 + δ) / (6 * δ) * (2 + 63 * C₀ ^ 2) *
          (velocityDensity (v t) x * (velocityDensity (v t) x + velocityDensity w x)) := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 0 0 0 x).1
  have halg := sq_inner_le_of_firstOrder hδ (fun a => v t a x) (fun a => formVelocity v t a x)
    fun b a => covDeriv e A (v t a) b x
  -- the residual of the first order system
  set N := ∑ k, ‖v t k x‖
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN2 : N ^ 2 ≤ 3 * velocityDensity (v t) x := by
    simpa [N, velocityDensity] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun k => ‖v t k x‖)
  have hsum : ∀ c : Fin 3 → ℝ, (∀ k, |c k| ≤ C₀) → ‖∑ k, c k • v t k x‖ ≤ C₀ * N := fun c hc => by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
  have hr : ∀ a, ‖formVelocity v t a x - (covDeriv e A (v t (a + 2)) (a + 1) x -
      covDeriv e A (v t (a + 1)) (a + 2) x)‖ ^ 2 ≤ 2 * ‖w a x‖ ^ 2 + 2 * (C₀ * N) ^ 2 :=
    fun a => by
      have he : formVelocity v t a x - (covDeriv e A (v t (a + 2)) (a + 1) x -
          covDeriv e A (v t (a + 1)) (a + 2) x) = w a x -
          ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • v t k x := by
        rw [hw]
        simp only [Pi.add_apply, starCovCurl_eq_covDeriv]
        abel
      rw [he]
      have hb := (norm_sub_le (w a x) _).trans
        (add_le_add_right (hsum _ fun k => (hC (a + 1) (a + 2) k 0 x).1) _)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2, sq_nonneg (‖w a x‖ - C₀ * N)]
  have hs : ‖∑ a, covDeriv e A (v t a) a x‖ ^ 2 ≤ (C₀ * N) ^ 2 := by
    have h0 := sum_covDeriv_eq_zero e hdiv x
    rw [Finset.sum_add_distrib] at h0
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsum _ fun k => (hC k 0 0 0 x).2.2.1) 2
  set u := velocityDensity (v t) x with hu
  set W := velocityDensity w x with hW
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hres : ∑ a, ‖formVelocity v t a x - (covDeriv e A (v t (a + 2)) (a + 1) x -
      covDeriv e A (v t (a + 1)) (a + 2) x)‖ ^ 2 + ‖∑ a, covDeriv e A (v t a) a x‖ ^ 2 ≤
      (2 + 63 * C₀ ^ 2) * (u + W) := by
    refine (add_le_add (Finset.sum_le_sum fun a _ => hr a) hs).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ a, ‖w a x‖ ^ 2 = W from rfl]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hN2 (sq_nonneg C₀), mul_nonneg (sq_nonneg C₀) hu0,
      mul_nonneg (sq_nonneg C₀) hW0]
  have hg : ∑ b, (∑ a, ‖covDeriv e A (v t a) b x‖ ^ 2) =
      ∑ a, ∑ b, ‖covDeriv e A (v t a) b x‖ ^ 2 := Finset.sum_comm
  rw [deriv_velocityDensity hv]
  simp only [frameDeriv_velocityDensity hA hvc, mul_pow, ← Finset.mul_sum, gradientDensity]
  have he : (1 + δ) / (6 * δ) = 3 / 2 * ((1 + δ) / (9 * δ)) := by field_simp; ring
  have hk : 0 ≤ (1 + δ) / (9 * δ) := by positivity
  rw [hg] at halg
  change _ ≤ u * (_ * (velocityDensity (formVelocity v t) x + _) + _) at halg
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres hk) hu0]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element)

/-- **The improved Kato inequality where the flow equation holds.** -/
theorem exists_improved_kato_le {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A : ℝ → Form M}, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      let v := formVelocity A
      let w := velocityResidual e A
      ∀ t, v t = vectorField P π (A t) → ∀ x,
        3 / 8 * (deriv (fun s => velocityDensity (v s) x) t ^ 2 +
          ∑ b, Manifold.frameDeriv e.toFun b (velocityDensity (v t)) x ^ 2) ≤
        (1 + δ) * (velocityDensity (v t) x *
            gradientDensity e (A t) (v t) (formVelocity v t) x) +
          C * (velocityDensity (v t) x * (velocityDensity (v t) x + velocityDensity (w t) x)) := by
  obtain ⟨C₀, -, hC⟩ := exists_frame_bound e
  refine ⟨(1 + δ) / (6 * δ) * (2 + 63 * C₀ ^ 2), by positivity, fun {A} hA hA' => ?_⟩
  intro v w t hf
  exact improved_kato_le_of_firstOrder hδ hC (hA' t) (isSmoothPath_formVelocity hA)
    (isConnection_formVelocity hA hA' t)
    (show covAdjoint e (A t) (v t) = 0 by rw [hf]; exact covAdjoint_vectorField P π (hA' t))
    (formVelocity_formVelocity_eq_add_residual hA t)

end FarTopology.InstantonClosed
