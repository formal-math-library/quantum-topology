/-
The marked corners of a shadow diagram at a crossing of two graphs.
-/
import Canon.Lemmas.Skein.Fibred.ShadowDiagram

/-!
# The marked corners at a crossing of two graphs

At a crossing of the shadows of two branches of a core system, the marked pair of opposite
corners of a shadow diagram is the pair swept counterclockwise from the upper to the lower branch
(`Skein.Fibred.IsShadowDiagram`, `Skein.Fibred.cornerSet`).  When the two branches are graphs
`y = f₁ x`, `y = f₂ x` in the base chart of a fibre chart, this pair is the set where the product
`(y - f₁ x) * (y - f₂ x)` has a fixed sign: the corners above and below both graphs if the upper
branch is the steeper one, and the corners between the graphs otherwise.  The directions in which
the branches are run through play no role.

## Main results

* `Skein.Fibred.exists_forall_sign_eq_of_fderiv`: a continuously differentiable function near the
  origin of the plane which vanishes on a coordinate axis and has nonzero derivative across it has,
  on a small square, the sign of that coordinate times the sign of the derivative.
* `Skein.Fibred.eventuallyEq_cornerSet_of_graphs`: the pair of corners of two plane curves which
  run along two graphs, read in any chart, as a sign condition on the product of the two height
  differences.
* `Skein.Fibred.IsShadowDiagram.mark_eq_of_graphs`: the mark of a shadow diagram at a crossing of
  two graphs, in terms of the heights of the two branches and the slopes of the two graphs.
* `Skein.Fibred.ite_height_lt_eq_or`: the signs of the three crossings of three strands at three
  different heights.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

/-- Two real numbers with positive product have the same sign. -/
theorem sign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) : SignType.sign b = SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : b < 0 := by
      by_contra hb
      push Not at hb
      nlinarith
    rw [sign_neg ha, sign_neg hb]
  · rw [ha, zero_mul] at h
    exact absurd h (lt_irrefl _)
  · have hb : 0 < b := by
      by_contra hb
      push Not at hb
      nlinarith
    rw [sign_pos ha, sign_pos hb]

/-- **The sign of a function which vanishes on an axis.**  Let `h` be a continuously
differentiable function near the origin of the plane which vanishes on the axis `x k = 0` and
whose derivative across this axis at the origin is `c ≠ 0`.  Then on a small square the sign of
`h` is the sign of the coordinate `x k` times the sign of `c`. -/
theorem exists_forall_sign_eq_of_fderiv {h : EuclideanSpace ℝ (Fin 2) → ℝ} {k : Fin 2} {c : ℝ}
    (hh : ContDiffAt ℝ 1 h 0)
    (hzero : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), x k = 0 → h x = 0)
    (hc : fderiv ℝ h 0 (EuclideanSpace.single k 1) = c) (hc0 : c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r → |x 1| < r →
      SignType.sign (h x) = SignType.sign (x k) * SignType.sign c := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k 1 with hv
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => fderiv ℝ h x v with hg
  have hgc : ContinuousAt g 0 :=
    ((hh.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hpos : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), 0 < c * g x := by
    have h0 : 0 < c * g 0 := by
      rw [hg]
      simp only
      rw [hc]
      exact mul_self_pos.2 hc0
    exact (continuousAt_const.mul hgc).eventually (lt_mem_nhds h0)
  have hdiff : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ h x :=
    (hh.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  obtain ⟨r, hr, hbox⟩ := exists_plane_box_subset (hpos.and (hdiff.and hzero))
  refine ⟨r, hr, fun x hx0 hx1 => ?_⟩
  -- the segment from the axis to the point
  set P : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => x + (t - x k) • v with hP
  have hPk : ∀ t, P t k = t := by
    intro t
    simp [hP, hv]
  have hPj : ∀ t, ∀ j : Fin 2, j ≠ k → P t j = x j := by
    intro t j hj
    simp [hP, hv, hj]
  have hxk : |x k| < r := by
    fin_cases k
    · exact hx0
    · exact hx1
  have hPbox : ∀ t, |t| ≤ |x k| → |P t 0| < r ∧ |P t 1| < r := by
    intro t ht
    have key : ∀ j : Fin 2, |P t j| < r := by
      intro j
      by_cases hj : j = k
      · rw [hj, hPk]
        exact ht.trans_lt hxk
      · rw [hPj t j hj]
        fin_cases j
        · exact hx0
        · exact hx1
    exact ⟨key 0, key 1⟩
  have hPx : P (x k) = x := by simp [hP]
  have hderiv : ∀ t, |t| ≤ |x k| → HasDerivAt (fun t => h (P t)) (g (P t)) t := by
    intro t ht
    obtain ⟨-, hd, -⟩ := hbox (P t) (hPbox t ht).1 (hPbox t ht).2
    have hPd : HasDerivAt P v t := by
      have h1 : HasDerivAt (fun t : ℝ => t - x k) 1 t := (hasDerivAt_id t).sub_const _
      have h2 : HasDerivAt (fun t : ℝ => (t - x k) • v) ((1 : ℝ) • v) t := h1.smul_const v
      simpa [hP] using h2.const_add x
    exact hd.hasFDerivAt.comp_hasDerivAt t hPd
  have h0 : h (P 0) = 0 := by
    obtain ⟨-, -, hz⟩ := hbox (P 0) (hPbox 0 (by simp)).1 (hPbox 0 (by simp)).2
    exact hz (hPk 0)
  rcases lt_trichotomy (x k) 0 with hk | hk | hk
  · -- below the axis
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun t => h (P t)) (fun t => g (P t)) hk
      (fun t ht => ((hderiv t (by
        rw [abs_of_neg hk, abs_of_nonpos ht.2]
        linarith [ht.1])).continuousAt).continuousWithinAt)
      (fun t ht => hderiv t (by
        rw [abs_of_neg hk, abs_of_neg ht.2]
        linarith [ht.1]))
    have hξbox := hPbox ξ (by
      rw [abs_of_neg hk, abs_of_neg hξ.2]
      linarith [hξ.1])
    obtain ⟨hgpos, -, -⟩ := hbox (P ξ) hξbox.1 hξbox.2
    simp only [hPx, h0, zero_sub, neg_div_neg_eq] at hξe
    have hval : h x = g (P ξ) * x k := by rw [hξe, div_mul_cancel₀ _ hk.ne]
    rw [hval, sign_mul, sign_eq_of_mul_pos hgpos, mul_comm]
  · obtain ⟨-, -, hz⟩ := hbox x hx0 hx1
    rw [hz hk, hk]
    simp
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun t => h (P t)) (fun t => g (P t)) hk
      (fun t ht => ((hderiv t (by
        rw [abs_of_pos hk, abs_of_nonneg ht.1]
        exact ht.2)).continuousAt).continuousWithinAt)
      (fun t ht => hderiv t (by
        rw [abs_of_pos hk, abs_of_pos ht.1]
        exact ht.2.le))
    have hξbox := hPbox ξ (by
      rw [abs_of_pos hk, abs_of_pos hξ.1]
      exact hξ.2.le)
    obtain ⟨hgpos, -, -⟩ := hbox (P ξ) hξbox.1 hξbox.2
    simp only [hPx, h0, sub_zero] at hξe
    have hval : h x = g (P ξ) * x k := by rw [hξe, div_mul_cancel₀ _ hk.ne']
    rw [hval, sign_mul, sign_eq_of_mul_pos hgpos, mul_comm]

/-- The velocity of a plane curve which runs along the graph of a function: its second
coordinate is the slope of the graph times its first coordinate. -/
theorem deriv_apply_one_eq_of_graph {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {f : ℝ → ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hf : DifferentiableAt ℝ f (γ s 0))
    (hg : ∀ᶠ t in 𝓝 s, γ t 1 = f (γ t 0)) :
    deriv γ s 1 = deriv f (γ s 0) * deriv γ s 0 := by
  have h0 : HasDerivAt (fun t => γ t 0) (deriv γ s 0) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt
  have h1 : HasDerivAt (fun t => γ t 1) (deriv γ s 1) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt
  have h2 : HasDerivAt (fun t => f (γ t 0)) (deriv f (γ s 0) * deriv γ s 0) s :=
    hf.hasDerivAt.comp s h0
  exact h1.unique (h2.congr_of_eventuallyEq hg)

/-- The signs in the pair of corners of two graphs. -/
private theorem sign_corner_aux : ∀ u v σ₁ σ₂ σ : SignType, σ₁ ≠ 0 → σ₂ ≠ 0 → σ ≠ 0 →
    (u * (σ₁ * σ₂ * -σ * v) = 1 ↔ σ * (v * (σ₂ * -σ) * (u * (σ₁ * σ))) = 1) := by
  decide

section Graphs

variable {F : Type*} [TopologicalSpace F] {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ} {y : F}

/-- **Corner coordinates exist at a transversal crossing, in any chart.**  Let `e` be a partial
homeomorphism of the surface to the plane and let two plane curves, smooth near the parameters
`s₁` and `s₂`, have linearly independent velocities there, the second passing through the image
of `y`.  Then `y` has corner coordinates. -/
theorem exists_isCrossingChart_of_planeDet_ne_zero (h₁ : ∀ᶠ t in 𝓝 s₁, ContDiffAt ℝ ∞ γ₁ t)
    (h₂ : ∀ᶠ t in 𝓝 s₂, ContDiffAt ℝ ∞ γ₂ t) (hy : y ∈ e.source) (hy₂ : e y = γ₂ s₂)
    (hdet : planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) ≠ 0) :
    ∃ κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsCrossingChart e γ₁ γ₂ s₁ s₂ y κ := by
  obtain ⟨Ψ, h0, hΨ, -, -⟩ := exists_openPartialHomeomorph_cornerMap h₁ h₂ hdet
  have hΨ0 : Ψ 0 = e y := by rw [hΨ 0 h0, cornerMap_zero, hy₂]
  have hsrc : ∀ q, q ∈ (e ≫ₕ Ψ.symm).source ↔ q ∈ e.source ∧ e q ∈ Ψ.target := by
    intro q
    simp
  have hval : ∀ q, (e ≫ₕ Ψ.symm) q = Ψ.symm (e q) := fun q => rfl
  obtain ⟨r, hr, hbox⟩ := exists_plane_box_subset (Ψ.open_source.mem_nhds h0)
  refine ⟨e ≫ₕ Ψ.symm, (hsrc y).2 ⟨hy, hΨ0 ▸ Ψ.map_source h0⟩, ?_,
    fun q hq => ((hsrc q).1 hq).1, fun q hq => ?_, r, hr, fun x hx0 hx1 q hq hqx => ?_⟩
  · rw [hval, ← hΨ0, Ψ.left_inv h0]
  · have hq' := (hsrc q).1 hq
    rw [hval, ← hΨ _ (Ψ.map_target hq'.2), Ψ.right_inv hq'.2]
  · have hx : x ∈ Ψ.source := hbox x hx0 hx1
    rw [hval, hqx, ← hΨ x hx, Ψ.left_inv hx]

/-- **The pair of corners at a crossing of two graphs.**  Let two plane curves, read in a chart
`e` of the surface (any partial homeomorphism to the plane), cross at the image of `y`, with
nonzero velocities, and near the crossing run along the graphs of two functions `f₁`, `f₂` with
different slopes there.  Then for all small sizes the pair of opposite corners swept
counterclockwise from the first curve to the second is, near `y`, the set where
`(y - f₁ x) * (y - f₂ x)` has the sign of the slope of `f₁` minus the slope of `f₂`: the corners
above and below both graphs if the first curve is the steeper one, the corners between the
graphs otherwise. -/
theorem eventuallyEq_cornerSet_of_graphs
    (h₁ : ∀ᶠ t in 𝓝 s₁, ContDiffAt ℝ ∞ γ₁ t) (h₂ : ∀ᶠ t in 𝓝 s₂, ContDiffAt ℝ ∞ γ₂ t)
    (hy : y ∈ e.source) (hy₁ : e y = γ₁ s₁) (hy₂ : e y = γ₂ s₂)
    (hv₁ : deriv γ₁ s₁ ≠ 0) (hv₂ : deriv γ₂ s₂ ≠ 0) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ 1 f₁ (e y 0)) (hf₂ : ContDiffAt ℝ 1 f₂ (e y 0))
    (hg₁ : ∀ᶠ t in 𝓝 s₁, γ₁ t 1 = f₁ (γ₁ t 0)) (hg₂ : ∀ᶠ t in 𝓝 s₂, γ₂ t 1 = f₂ (γ₂ t 0))
    {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ : SignType.sign δ = SignType.sign (deriv f₁ (e y 0) - deriv f₂ (e y 0))) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      (fun q => q ∈ cornerSet e γ₁ γ₂ s₁ s₂ η) =ᶠ[𝓝 y]
        fun q => 0 < δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) := by
  set T₁ : EuclideanSpace ℝ (Fin 2) := deriv γ₁ s₁ with hT₁
  set T₂ : EuclideanSpace ℝ (Fin 2) := deriv γ₂ s₂ with hT₂
  set a₁ : ℝ := deriv f₁ (e y 0) with ha₁
  set a₂ : ℝ := deriv f₂ (e y 0) with ha₂
  have hγ : γ₁ s₁ = γ₂ s₂ := hy₁.symm.trans hy₂
  have hd₁ : HasDerivAt γ₁ T₁ s₁ := (h₁.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hd₂ : HasDerivAt γ₂ T₂ s₂ := (h₂.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hT₁1 : T₁ 1 = a₁ * T₁ 0 := by
    have h := deriv_apply_one_eq_of_graph hd₁.differentiableAt
      (by rw [← hy₁]; exact hf₁.differentiableAt (by simp)) hg₁
    rwa [← hy₁] at h
  have hT₂1 : T₂ 1 = a₂ * T₂ 0 := by
    have h := deriv_apply_one_eq_of_graph hd₂.differentiableAt
      (by rw [← hy₂]; exact hf₂.differentiableAt (by simp)) hg₂
    rwa [← hy₂] at h
  have hδ' : a₁ - a₂ ≠ 0 := by
    intro h0
    rw [h0, sign_zero] at hδ
    exact hδ0 (sign_eq_zero_iff.1 hδ)
  have hT₁0 : T₁ 0 ≠ 0 := by
    intro h0
    apply hv₁
    ext i
    fin_cases i
    · simpa using h0
    · simpa [h0] using hT₁1
  have hT₂0 : T₂ 0 ≠ 0 := by
    intro h0
    apply hv₂
    ext i
    fin_cases i
    · simpa using h0
    · simpa [h0] using hT₂1
  have hdet : planeDet T₁ T₂ = T₁ 0 * T₂ 0 * -(a₁ - a₂) := by
    simp only [planeDet]
    rw [hT₁1, hT₂1]
    ring
  have hdet0 : planeDet T₁ T₂ ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hT₁0 hT₂0) (neg_ne_zero.2 hδ')
  obtain ⟨κ, hκ⟩ := exists_isCrossingChart_of_planeDet_ne_zero h₁ h₂ hy hy₂ hdet0
  obtain ⟨η₀, hη₀, hev⟩ := hκ.exists_eventuallyEq
  -- the two graphs in corner coordinates
  set Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := cornerMap γ₁ γ₂ s₁ s₂ with hΦ
  have hΦ0 : Φ 0 = e y := by rw [hΦ, cornerMap_zero, hy₂]
  have hΦsm : ContDiffAt ℝ 1 Φ 0 :=
    (contDiffAt_cornerMap (by simpa using h₁.self_of_nhds)
      (by simpa using h₂.self_of_nhds)).of_le (by simp)
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight T₁ +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight T₂ with hL
  have hΦd : HasFDerivAt Φ L 0 := hasFDerivAt_cornerMap hd₁ hd₂
  have key : ∀ (f : ℝ → ℝ) (k : Fin 2) (T : EuclideanSpace ℝ (Fin 2)) (a : ℝ),
      ContDiffAt ℝ 1 f (e y 0) → deriv f (e y 0) = a → L (EuclideanSpace.single k 1) = T →
      (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), x k = 0 → Φ x 1 = f (Φ x 0)) →
      T 1 - a * T 0 ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r → |x 1| < r →
        SignType.sign (Φ x 1 - f (Φ x 0)) =
          SignType.sign (x k) * SignType.sign (T 1 - a * T 0) := by
    intro f k T a hf ha hLT hzero hne
    have hf' : ContDiffAt ℝ 1 f (Φ 0 0) := by rwa [hΦ0]
    have e0 : HasFDerivAt (fun x => Φ x 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp L) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp 0 hΦd
    have e1 : HasFDerivAt (fun x => Φ x 1) ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp L) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp 0 hΦd
    have hfd : HasDerivAt f a (Φ 0 0) := by
      rw [← ha, ← hΦ0]
      exact (hf'.differentiableAt (by simp)).hasDerivAt
    have e2 : HasFDerivAt (fun x => f (Φ x 0))
        (a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp L) 0 :=
      HasDerivAt.comp_hasFDerivAt (f := fun x => Φ x 0) 0 hfd e0
    have c0 : ContDiffAt ℝ 1 (fun x => Φ x 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp 0 hΦsm
    have c1 : ContDiffAt ℝ 1 (fun x => Φ x 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp 0 hΦsm
    have hsm : ContDiffAt ℝ 1 (fun x => Φ x 1 - f (Φ x 0)) 0 :=
      c1.sub (ContDiffAt.comp (f := fun x => Φ x 0) 0 hf' c0)
    have e3 : HasFDerivAt (fun x => Φ x 1 - f (Φ x 0))
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp L -
          a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp L) 0 := e1.sub e2
    refine exists_forall_sign_eq_of_fderiv hsm ?_ ?_ hne
    · filter_upwards [hzero] with x hx hxk
      rw [hx hxk, sub_self]
    · rw [e3.fderiv]
      simp [hLT]
  have t₁ : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => s₁ + x 0) (𝓝 0) (𝓝 s₁) := by
    have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => s₁ + x 0) 0 := by fun_prop
    simpa [ContinuousAt] using hc
  have t₂ : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => s₂ + x 1) (𝓝 0) (𝓝 s₂) := by
    have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => s₂ + x 1) 0 := by fun_prop
    simpa [ContinuousAt] using hc
  have hc₁ : T₂ 1 - a₁ * T₂ 0 = T₂ 0 * -(a₁ - a₂) := by
    rw [hT₂1]
    ring
  have hc₂ : T₁ 1 - a₂ * T₁ 0 = T₁ 0 * (a₁ - a₂) := by
    rw [hT₁1]
    ring
  obtain ⟨r₁, hr₁, hs₁⟩ := key f₁ 1 T₂ a₁ hf₁ rfl (by simp [hL]) (by
    filter_upwards [t₁.eventually hg₁] with x hx hx1
    rw [hΦ, cornerMap_of_apply_one_eq_zero hγ hx1]
    exact hx) (by
    rw [hc₁]
    exact mul_ne_zero hT₂0 (neg_ne_zero.2 hδ'))
  obtain ⟨r₂, hr₂, hs₂⟩ := key f₂ 0 T₁ a₂ hf₂ rfl (by simp [hL]) (by
    filter_upwards [t₂.eventually hg₂] with x hx hx0
    rw [hΦ, cornerMap_of_apply_zero_eq_zero hx0]
    exact hx) (by
    rw [hc₂]
    exact mul_ne_zero hT₁0 hδ')
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  have h1 := hev η hη.1 hη.2.le (fun x => 0 < x 0 * (planeDet T₁ T₂ * x 1))
  have h2 : (fun q => q ∈ cornerSet e γ₁ γ₂ s₁ s₂ η) = fun q => q ∈ e.source ∧
      ∃ x : EuclideanSpace ℝ (Fin 2), |x 0| < η ∧ |x 1| < η ∧
        0 < x 0 * (planeDet T₁ T₂ * x 1) ∧ e q = cornerMap γ₁ γ₂ s₁ s₂ x :=
    funext fun q => propext mem_cornerSet_iff
  rw [h2]
  refine h1.trans ?_
  have hbox : κ ⁻¹' {x | |x 0| < min r₁ r₂ ∧ |x 1| < min r₁ r₂} ∈ 𝓝 y :=
    (κ.continuousAt hκ.mem_source).preimage_mem_nhds (by
      rw [hκ.apply_self]
      exact plane_box_mem_nhds (lt_min hr₁ hr₂))
  filter_upwards [κ.open_source.mem_nhds hκ.mem_source, hbox] with q hq hqb
  have heq : e q = Φ (κ q) := hκ.apply_eq q hq
  have q₁ := hs₁ (κ q) (hqb.1.trans_le (min_le_left _ _)) (hqb.2.trans_le (min_le_left _ _))
  have q₂ := hs₂ (κ q) (hqb.1.trans_le (min_le_right _ _)) (hqb.2.trans_le (min_le_right _ _))
  rw [← heq, hc₁] at q₁
  rw [← heq, hc₂] at q₂
  apply propext
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, sign_mul, sign_mul, q₁, q₂, hδ,
    hdet, sign_mul, sign_mul, sign_mul, sign_mul, Left.sign_neg]
  exact sign_corner_aux _ _ _ _ _ (sign_ne_zero.2 hT₁0) (sign_ne_zero.2 hT₂0)
    (sign_ne_zero.2 hδ')

end Graphs

section Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The mark of a shadow diagram at a crossing of two graphs, the upper branch first.**  Let
the shadows of two different parameter points of a core system with regular shadows be the point
`y`, the first being the upper one in a fibre chart over `e`, and let the two branches, read in
`e`, run near these parameters along the graphs of `f₁` and `f₂`.  Then the marked pair of
corners of a shadow diagram at `y` is the set where `(y - f₁ x) * (y - f₂ x)` has the sign of
the slope of `f₁` minus the slope of `f₂` at the crossing. -/
theorem IsShadowDiagram.mark_eq_of_graphs_of_lt [IsManifold (𝓡∂ 2) ∞ F] (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ)
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D) (h : IsFibreChart o p e ψ)
    {i j : Fin n} {s s' : ℝ} {y : F} (hi : p (c i s) = y) (hj : p (c j s') = y)
    (hy : y ∈ e.source) (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k))
    (hup : chartHeight ψ (c j s') < chartHeight ψ (c i s)) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ 1 f₁ (e y 0)) (hf₂ : ContDiffAt ℝ 1 f₂ (e y 0))
    (hg₁ : ∀ᶠ t in 𝓝 s, e (p (c i t)) 1 = f₁ (e (p (c i t)) 0))
    (hg₂ : ∀ᶠ t in 𝓝 s', e (p (c j t)) 1 = f₂ (e (p (c j t)) 0)) {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ : SignType.sign δ = SignType.sign (deriv f₁ (e y 0) - deriv f₂ (e y 0))) :
    D.mark y = ((fun q => 0 < δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
      Filter.Germ (𝓝 y) Prop) := by
  subst hi
  have hs' : p (c j s') ∈ e.source := hj ▸ hy
  obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ h i j s s' hj.symm hy hne hup
  obtain ⟨η₁, hη₁, hev⟩ := eventuallyEq_cornerSet_of_graphs
    (h.eventually_contDiffAt_comp_core hp hc hy)
    (h.eventually_contDiffAt_comp_core hp hc hs') hy rfl (by rw [hj])
    (hreg.1 e ψ h i s (mem_univ _) hy) (hreg.1 e ψ h j s' (mem_univ _) hs') hf₁ hf₂ hg₁ hg₂
    hδ0 hδ
  have h3 : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hη : min η₀ η₁ / 2 ∈ Ioo 0 η₀ ∧ min η₀ η₁ / 2 ∈ Ioo 0 η₁ :=
    ⟨⟨by positivity, by linarith [min_le_left η₀ η₁]⟩,
      ⟨by positivity, by linarith [min_le_right η₀ η₁]⟩⟩
  rw [hm _ hη.1]
  exact Filter.Germ.coe_eq.2 (hev _ hη.2)

/-- **The mark of a shadow diagram at a crossing of two graphs.**  Let the shadows of two
different parameter points of a core system with regular shadows be the point `y`, and let the
two branches, read in the base chart `e` of a fibre chart, run near these parameters along the
graphs of `f₁` and `f₂`.  Then the marked pair of corners of a shadow diagram at `y` is the set
where `(y - f₁ x) * (y - f₂ x)` has the sign of the difference of the heights of the two points
times the difference of the slopes of the two graphs at the crossing: the corners above and below
both graphs if the upper branch is the steeper one, the corners between the graphs otherwise. -/
theorem IsShadowDiagram.mark_eq_of_graphs [IsManifold (𝓡∂ 2) ∞ F]
    (hp : IsFibred o p) (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p c D) (h : IsFibreChart o p e ψ) {i j : Fin n} {s s' : ℝ} {y : F}
    (hi : p (c i s) = y) (hj : p (c j s') = y) (hy : y ∈ e.source)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k)) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ 1 f₁ (e y 0)) (hf₂ : ContDiffAt ℝ 1 f₂ (e y 0))
    (hg₁ : ∀ᶠ t in 𝓝 s, e (p (c i t)) 1 = f₁ (e (p (c i t)) 0))
    (hg₂ : ∀ᶠ t in 𝓝 s', e (p (c j t)) 1 = f₂ (e (p (c j t)) 0)) {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ : SignType.sign δ = SignType.sign ((chartHeight ψ (c i s) - chartHeight ψ (c j s')) *
      (deriv f₁ (e y 0) - deriv f₂ (e y 0)))) :
    D.mark y = ((fun q => 0 < δ * ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
      Filter.Germ (𝓝 y) Prop) := by
  have hprod : (chartHeight ψ (c i s) - chartHeight ψ (c j s')) *
      (deriv f₁ (e y 0) - deriv f₂ (e y 0)) ≠ 0 := by
    intro h0
    rw [h0, sign_zero] at hδ
    exact hδ0 (sign_eq_zero_iff.1 hδ)
  rcases lt_or_gt_of_ne (sub_ne_zero.1 (left_ne_zero_of_mul hprod)) with hlt | hgt
  · -- the second point is the upper one
    have hne' : ¬ (j = i ∧ ∃ k : ℤ, s = s' + k) := by
      rintro ⟨hji, k, hk⟩
      refine hne ⟨hji.symm, -k, ?_⟩
      rw [hk]
      push_cast
      ring
    have hδ' : SignType.sign δ = SignType.sign (deriv f₂ (e y 0) - deriv f₁ (e y 0)) := by
      rw [hδ, sign_mul, sign_neg (sub_neg.2 hlt), ← neg_sub (deriv f₂ (e y 0)), Left.sign_neg]
      simp
    have key := hD.mark_eq_of_graphs_of_lt hp hc hreg h hj hi hy hne' hlt hf₂ hf₁ hg₂ hg₁ hδ0 hδ'
    rw [key]
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun q =>
      congrArg (fun t : ℝ => 0 < δ * t) (mul_comm _ _))
  · have hδ' : SignType.sign δ = SignType.sign (deriv f₁ (e y 0) - deriv f₂ (e y 0)) := by
      rw [hδ, sign_mul, sign_pos (sub_pos.2 hgt), one_mul]
    exact hD.mark_eq_of_graphs_of_lt hp hc hreg h hi hj hy hne hgt hf₁ hf₂ hg₁ hg₂ hδ0 hδ'

end Shadow

/-- **The signs of three strands at three different heights.**  Give each pair of three strands
the sign `1` if the second strand of the pair is the higher one and `-1` otherwise.  Then the
sign of the first and the third strand is the sign of the first two or the sign of the last
two. -/
theorem ite_height_lt_eq_or {h₀ h₁ h₂ : ℝ} (h01 : h₀ ≠ h₁) (h12 : h₁ ≠ h₂) :
    (if h₀ < h₂ then (1 : ℝ) else -1) = (if h₀ < h₁ then (1 : ℝ) else -1) ∨
      (if h₀ < h₂ then (1 : ℝ) else -1) = (if h₁ < h₂ then (1 : ℝ) else -1) := by
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with b | b
  · left
    rw [if_pos (a.trans b), if_pos a]
  · by_cases hc : h₀ < h₂
    · left
      rw [if_pos hc, if_pos a]
    · right
      rw [if_neg hc, if_neg (not_lt.2 b.le)]
  · by_cases hc : h₀ < h₂
    · right
      rw [if_pos hc, if_pos b]
    · left
      rw [if_neg hc, if_neg (not_lt.2 a.le)]
  · left
    rw [if_neg (not_lt.2 (b.trans a).le), if_neg (not_lt.2 a.le)]

end Skein.Fibred
