/-
The strips of lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedPlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFrame

/-!
# Strips of lines that do not move

A field that does not move leads a line from the pages through the neck of a handle. The line and
the real direction form a strip. It is holomorphic, and in the neck we compare its coordinates with
those of the neck.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.mfderiv_neck`: the coordinates of a neck.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.leftMul_still`: the strips are holomorphic.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The coordinates of a neck and those of the lines through it. -/
theorem AlignedField.mfderiv_neck (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hδ : 0 < δ)
    (hB : H.radius d < B) (j : Fin g ⊕ Fin g) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 d) :
    N.neck j ((x : ℂ), t) = N.line j ((x : ℂ), N.delay j - μ * t) ∧ ∀ b : ℂ,
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) ((x : ℂ), t)
        ((b.re / μ + zeroSign j * b.im / μ * I : ℂ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) ((x : ℂ), N.delay j - μ * t)
            ((b.re / μ + μ * b.im * I : ℂ), (0 : ℝ)) := by
  let Λ : ℂ × ℝ →L[ℝ] ℂ × ℝ := ((reCLM.smulRight (1 : ℂ) + imCLM.smulRight
    ((zeroSign j * μ ^ 2 : ℝ) * I)) ∘L .fst ℝ ℂ ℝ).prod (-μ • .snd ℝ ℂ ℝ)
  have hΛ (p : ℂ × ℝ) : Λ p = ((⟨p.1.re, zeroSign j * μ ^ 2 * p.1.im⟩ : ℂ), -μ * p.2) := by
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp [Λ, -ofReal_pow]
    · simp [Λ, -ofReal_pow]
      ring
  let f (p : ℂ × ℝ) : ℂ × ℝ := Λ p + (0, N.delay j)
  have hf : HasFDerivAt f Λ ((x : ℂ), t) := Λ.hasFDerivAt.add_const _
  have hfx : f ((x : ℂ), t) = ((x : ℂ), N.delay j - μ * t) := by
    rw [show f ((x : ℂ), t) = _ + _ from congrArg (· + _) (hΛ _)]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp
    · simp
      ring
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have h1 : N.neck j =ᶠ[𝓝 ((x : ℂ), t)] N.line j ∘ f := by
    have h3 : ∀ᶠ p : ℂ × ℝ in 𝓝 ((x : ℂ), t), |p.1.im| < H.stretch p.2 ^ 2 := by
      have h4 := H.contDiff_stretch.continuous
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      simpa using pow_pos (H.stretch_pos t) 2
    have h4 : ∀ᶠ p : ℂ × ℝ in 𝓝 ((x : ℂ), t), neckPoint w H.radius p ∈ ball 0 B := by
      refine (contDiffAt_neckPoint w H.contDiff_radius
        (H.radius_pos ht.1.le).ne').continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
      have h5 : ‖neckPoint w H.radius ((x : ℂ), t)‖ ^ 2 = H.radius t ^ 2 := by
        have h2 : (2 * Real.pi * x / w * I : ℂ) = (2 * Real.pi * x / w : ℝ) * I := by
          push_cast
          ring
        rw [neckPoint, norm_spacePoint_sq, ofReal_re, ofReal_im, h2, norm_mul,
          norm_exp_ofReal_mul_I, mul_one, norm_real]
        simp
      rw [mem_ball_zero_iff, (pow_left_inj₀ (norm_nonneg _) (H.radius_pos ht.1.le).le two_ne_zero).1
        h5]
      exact (H.strictMono_radius ht.2).trans hB
    filter_upwards [h3, h4, continuousAt_const.eventually_lt continuousAt_snd ht.1] with p h3 h4 h5
    refine (N.line_eq_handle j p.1 p.2 h5 h3 h4).symm.trans (congrArg (N.line j) ?_)
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [f, hΛ, ← ofReal_pow]
    · simp [f, hΛ, ← ofReal_pow]
    · simp [f, hΛ]
      ring
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (f ((x : ℂ), t)) := by
    rw [hfx]
    refine ((N.isLineStrip j).contMDiffAt _ ⟨⟨?_, ?_⟩, ?_⟩).mdifferentiableAt (by simp)
    · change -δ < N.delay j - μ * t
      nlinarith [N.lt_delay j, ht.2]
    · change N.delay j - μ * t < N.delay j
      linarith [mul_pos hμ ht.1]
    · simpa using by positivity
  refine ⟨h1.self_of_nhds.trans (congrArg (N.line j) hfx), fun b => ?_⟩
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j ∘ f) ((x : ℂ), t) _ :=
    h2.hasMFDerivAt.comp _ hf.hasMFDerivAt
  have h4 := h1.mfderiv_eq.trans h3.mfderiv
  have h5 : Λ ((b.re / μ + zeroSign j * b.im / μ * I : ℂ), (0 : ℝ)) =
      ((b.re / μ + μ * b.im * I : ℂ), (0 : ℝ)) := by
    rw [hΛ]
    refine Prod.ext (Complex.ext ?_ ?_) (mul_zero _)
    · simp
    · simp
      field_simp
      linear_combination b.im * hσ
  rw [h4, ← hfx, ← h5]
  rfl

private theorem leftMul_congr {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (h : e = e')
    {v v' : M → Fin 3 → ℝ} {y : M} (hv : v y = v' y) : leftMul he v y = leftMul he' v' y := by
  subst h
  simp only [leftMul, hv]

/-- **The strips of lines that do not move are holomorphic**. Here `v` is the normalised field. -/
theorem AlignedField.IsGuided.leftMul_still {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q (fun _ => G) ξ V) (hμ : 0 < μ)
    (hℓ : 0 < ℓ) {j : Fin g ⊕ Fin g} {c₁ : ℝ} {v : M → Fin 3 → ℝ} (hv : ∀ y, v y ⬝ᵥ v y = 1) {z : ℂ}
    (hz : (edgeTime c₁ (edgeCoord (zeroSign j) z)).2 ∈ Ioo 0 (N.delay j)) :
    let F₁ (z : ℂ) : ℝ × M := let q := edgeTime c₁ (edgeCoord (zeroSign j) z)
      (q.1, N.line j (ξ j q, q.2))
    (∃ k : ℝ, 0 < k ∧ G.field (F₁ z).2 = k • v (F₁ z).2) →
      ∃ a : ℂ, leftMul N.isFrame v (F₁ z).2
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ)) =
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z a := by
  intro F₁ hk
  set σ := zeroSign j
  let Q (z : ℂ) : ℝ × ℝ := edgeTime c₁ (edgeCoord σ z)
  let Q' : ℂ →L[ℝ] ℝ × ℝ := (c₁ • imCLM).prod ((c₁ * σ) • reCLM)
  have hQ : HasFDerivAt Q Q' z := by
    have h1 : HasFDerivAt (fun x : ℂ => Q' x + (0, -c₁ * (1 / 2 + σ / 2))) Q' z :=
      Q'.hasFDerivAt.add_const _
    refine h1.congr_of_eventuallyEq (.of_forall fun x => Prod.ext ?_ ?_)
    · simp [Q, Q', edgeTime, edgeCoord]
    · simp [Q, Q', edgeTime, edgeCoord]
      ring
  have hm := h.mem_strip hμ j (Q z).1 hz
  have hξ : HasFDerivAt (ξ j) (fderiv ℝ (ξ j) (Q z)) (Q z) := by
    have h1 : univ ×ˢ Ioo (-ℓ) (N.delay j) ∈ 𝓝 (Q z) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith [hz.1], hz.2⟩
    exact (((h.isGuide j).contDiffOn_curve.contDiffAt h1).differentiableAt (by simp)).hasFDerivAt
  have hL := ((h.isLineMap j _ hm).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt (fun x => (ξ j (Q x), (Q x).2)) _ z := (hξ.comp z hQ).prodMk hQ.snd
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z _ :=
    hQ.fst.hasMFDerivAt.prodMk (hL.comp z h1.hasMFDerivAt)
  obtain ⟨hG, X, Y, hXY⟩ := h.exists_leftMul_eq hμ j (Q z).1 (Q z).2 hz
  let ξ' := fderiv ℝ (ξ j) (Q z)
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (ξ j (Q z), (Q z).2)
  let u₀ : ℝ × EuclideanSpace ℝ (Fin 3) := (1, D (ξ' (1, 0), 0))
  let v₀ : ℝ × EuclideanSpace ℝ (Fin 3) := (0, D (ξ' (0, 1), 1))
  have hF (a : ℂ) : (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z a : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (c₁ * a.im) • u₀ + (c₁ * σ * a.re) • v₀ := by
    have h3 : (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z a : ℝ × EuclideanSpace ℝ (Fin 3)) =
        ((Q' a).1, D (ξ' (Q' a), (Q' a).2)) := congrArg (· a) h2.mfderiv
    have h4 : Q' a = (c₁ * a.im) • ((1, 0) : ℝ × ℝ) + (c₁ * σ * a.re) • ((0, 1) : ℝ × ℝ) := by
      simp [Q']
    have h5 : (ξ' (Q' a), (Q' a).2) = (c₁ * a.im) • (ξ' (1, 0), (0 : ℝ)) +
        (c₁ * σ * a.re) • (ξ' (0, 1), (1 : ℝ)) := by
      rw [h4, map_add, map_smul, map_smul]
      simp
    rw [h3, h5, map_add, map_smul, map_smul, h4]
    simp [u₀, v₀]
    rfl
  have hGv : G.field (F₁ z).2 = v (F₁ z).2 := by
    obtain ⟨k, hk0, hk⟩ := hk
    have h3 : k * k = 1 := by
      have h4 : G.field (F₁ z).2 ⬝ᵥ G.field (F₁ z).2 = 1 := hG
      rw [hk] at h4
      simpa [hv] using h4
    rw [hk, show k = 1 by nlinarith, one_smul]
  have hM (w : ℝ × EuclideanSpace ℝ (Fin 3)) : leftMul N.isFrame v (F₁ z).2 w =
      leftMul G.isFrame G.field (F₁ z).2 w := by
    rw [leftMul_congr N.isFrame G.isFrame (h.frame_eq 0).symm hGv.symm]
  refine ⟨⟨Y, σ * X⟩, ?_⟩
  have h3 := (congrArg (leftMul N.isFrame v (F₁ z).2) (hF 1)).trans (map_add _ _ _)
  rw [map_smul, map_smul, hM v₀] at h3
  refine h3.trans (Eq.trans ?_ (hF _).symm)
  have h4 : leftMul G.isFrame G.field (F₁ z).2 v₀ = X • u₀ + Y • v₀ := hXY
  rw [h4]
  simp only [one_re, one_im]
  module

end SeibergWitten.HeegaardPlug
