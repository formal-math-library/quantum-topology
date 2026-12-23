/-
The values of the linearised equation of a curve in terms of the places on a strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualExtension
import Canon.Lemmas.SeibergWitten.VortexSurface.SecondOrder
import Canon.Lemmas.SeibergWitten.VortexSurface.SpreadPlaces
import Canon.Lemmas.SeibergWitten.VortexSurface.UniqueSections

/-!
# The symbol of the linearised equation of a curve

Functions on a strip are normal fields along a holomorphic curve. The coefficients of the linearised
equation at the derivatives of the functions depend only on these fields and on the places of the
points of the curve. So two curves that are equal near a point, with the same fields there up to a
rotation, have the same coefficients.

## Main results

* `SeibergWitten.VortexSurface.IsStripLift.apply_symbol`: **the coefficients at the derivatives.**
* `SeibergWitten.VortexSurface.IsStripLift.apply_symbol_eq_mul`: curves that are equal near a point.
-/

open Complex Filter Manifold SeibergWitten.DiscSurface SeibergWitten.LargeField Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : ℕ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v₁ : ℝ → Y → Fin 3 → ℝ} {Ω Ω₁ : Set (ℝ × Y)}
  {σ P B σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]} {d d₁ : ℝ} {foot foot₁ : ℝ × Y → ℝ × Y}
  {R R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {K K₁ : ℝ} {W : Fin g → Set ℂ} {π π₁ : ℝ × Y → ℂ}
  {L L' L₁ L₁' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C A₁ A₁' C₁ : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {x : ℝ × Y}

/-- **The coefficients of the linearised equation at the derivatives** in terms of the places: the
linear function `ψ` of the place is smooth near a point at which functions have fields. -/
theorem IsStripLift.apply_symbol (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) (h0 : σ x.1 x.2 = 0) {j₀ : Fin g}
    (hj₀ : W j₀ ∈ 𝓝 (π x)) {b₀ : ℂ} (hb₀ : L x (EuclideanSpace.single j₀ b₀) ≠ 0) (ψ : ℂ →L[ℝ] ℝ) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p => ψ (π (foot p) - π x)) x ∧
      ∀ {j : Fin g}, W j ∈ 𝓝 (π x) → ∀ b : ℂ,
        L' x (ψ 1 • A (π x) (EuclideanSpace.single j b) +
            ψ I • A' (π x) (EuclideanSpace.single j b)) =
          star (pathGradient e (fun t y => ψ (π (foot (t, y)) - π x)) x.1 x.2) *
            L x (EuclideanSpace.single j b) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hd := hS.isRetraction
  let f (t : ℝ) (y : Y) : ℝ := ψ (π (foot (t, y)) - π x)
  have hfx : f x.1 x.2 = 0 := by simp only [f, Prod.mk.eta, hd.eq_self x h0, sub_self, map_zero]
  -- a function with the value `b` at the point, and its product with `ψ`
  have key {j : Fin g} (hj : W j ∈ 𝓝 (π x)) (b : ℂ) : ∃ N N₂ : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => N p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => N₂ p.1 p.2) ∧
      N x.1 x.2 = L x (EuclideanSpace.single j b) ∧ (∀ t y, N₂ t y = f t y • N t y) ∧
      L' x (ψ 1 • A (π x) (EuclideanSpace.single j b) +
        ψ I • A' (π x) (EuclideanSpace.single j b)) = curveOperator he u P B σ N₂ x.1 x.2 := by
    obtain ⟨ε, hε, hεW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hj
    let χ : ContDiffBump (π x) := ⟨ε / 2, ε, by positivity, by linarith⟩
    have hχ : tsupport χ ⊆ W j := χ.tsupport_eq.trans_subset hεW
    have hχ1 : χ (π x) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    let θ (z : ℂ) : ℝ := ψ (z - π x) * χ z
    have hθ : ContDiff ℝ ∞ θ := (ψ.contDiff.comp (contDiff_id.sub contDiff_const)).mul χ.contDiff
    obtain ⟨η, _, -, -, h5, h1, h2⟩ := h.exists_field _ (isPlaneTest_smul_single χ.contDiff
      χ.hasCompactSupport hχ b)
    obtain ⟨η₂, w₂, -, -, -, h3, h4⟩ := h.exists_field _ (isPlaneTest_smul_single hθ
      χ.hasCompactSupport.mul_left (tsupport_mul_subset_right.trans hχ) b)
    refine ⟨normalField he u v σ d foot η, normalField he u v σ d foot η₂,
      (isTestField_normalField hn hS.contMDiff (h2 univ fun _ _ _ => mem_univ _)).1,
      (isTestField_normalField hn hS.contMDiff (h4 univ fun _ _ _ => mem_univ _)).1, ?_,
      fun t y => ?_, ?_⟩
    · rw [normalField, spread_of_eq_zero hd h0]
      refine ((isProj_alphaMap (hS.dotProduct_self _ _) (hn1 _)).map_id _ (h5 _ _)).trans ?_
      rw [(h1 _ _ h0).1, Prod.mk.eta, hχ1, one_smul]
    · rcases lt_or_ge ‖σ t y‖ d with h6 | h6
      · have h7 := hd.eq_zero (t, y) h6
        have h8 : η₂ (foot (t, y)).1 (foot (t, y)).2 =
            f t y • η (foot (t, y)).1 (foot (t, y)).2 := by
          rw [(h3 _ _ h7).1, (h1 _ _ h7).1, ← map_smul, smul_smul]
        refine (congrArg (alphaMap _ _) ?_).trans (map_smul (alphaMap (v t y) (direction he u y))
          (f t y) (spread σ d foot η t y))
        rw [spread, spread, h8, smul_comm]
      · rw [normalField, normalField, spread, spread, tubeCutoff_eq_zero hd.pos (by
          linarith [hd.pos]), zero_smul, zero_smul]
        simp [alphaPart]
    · rw [← (h3 _ _ h0).2.2, (h3 _ _ h0).2.1]
      have h6 : HasFDerivAt θ ψ (π x) := by
        have h7 : HasFDerivAt (fun z => ψ (z - π x)) ψ (π x) := by
          simp only [map_sub]
          exact ψ.hasFDerivAt.sub_const _
        refine (h7.mul ((χ.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt).congr_fderiv
          ?_
        ext1 a
        simp [hχ1]
      have h7 := (h6.smul_const (EuclideanSpace.single j b)).fderiv
      rw [Prod.mk.eta, planeOperator, h7]
      simp [θ]
  obtain ⟨N, N₂, h1, h2, h3, h4, -⟩ := key hj₀ b₀
  have hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) x := by
    have h5 : ⟪N x.1 x.2, N x.1 x.2⟫ ≠ 0 := inner_self_ne_zero.2 (h3 ▸ hb₀)
    have h6 : ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] × ℍ[ℝ] => ⟪q.1, q.2⟫ / ⟪q.2, q.2⟫)
        (N₂ x.1 x.2, N x.1 x.2) :=
      (contDiffAt_fst.inner ℝ contDiffAt_snd).div (contDiffAt_snd.inner ℝ contDiffAt_snd) h5
    refine ((h6.comp_contMDiffAt (f := fun p : ℝ × Y => (N₂ p.1 p.2, N p.1 p.2)) (x := x)
      ((h2 x).prodMk_space (h1 x))).mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [h1.continuous.continuousAt.eventually_ne (h3 ▸ hb₀)] with p hp
    change _ = ⟪N₂ p.1 p.2, N p.1 p.2⟫ / ⟪N p.1 p.2, N p.1 p.2⟫
    rw [h4, real_inner_smul_left, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 hp)]
  refine ⟨hf, fun {j} hj b => ?_⟩
  obtain ⟨N, N₂, h1, h2, h3, h4, h5⟩ := key hj b
  obtain rfl : N₂ = fun t y => f t y • N t y := funext₂ h4
  rw [h5, curveOperator, pathDirac_smul hf (h1.mdifferentiable (by simp) _), hfx, zero_smul,
    zero_smul, h3, add_zero]
  simp [normalVector, f]

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A function of the centres of normal discs does not change in the normal directions. -/
private theorem pathDeriv_normalVector_eq_zero (hd : IsRetraction e σ d foot R)
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (h0 : σ x.1 x.2 = 0) {f : ℝ × Y → ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p => f (foot p)) x) (w : ℍ[ℝ]) :
    pathDeriv e (fun t y => f (foot (t, y))) x.1 x.2 (normalVector e σ x.1 x.2 w) = 0 := by
  have hx : ‖σ x.1 x.2‖ < d := by rw [h0, norm_zero]; exact hd.pos
  have h1 : {p : ℝ × Y | ‖σ p.1 p.2‖ < d} ∈ 𝓝 x := (isOpen_lt hσ.norm continuous_const).mem_nhds hx
  have h2 := hd.eq_self x h0
  have h3 := hd.mfderiv_apply x hx (normalVector e σ x.1 x.2 w)
  rw [hd.apply_normalVector _ _ _ h0] at h3
  have h4 : (fun p => f (foot p)) ∘ foot =ᶠ[𝓝 x] fun p => f (foot p) := by
    filter_upwards [h1] with p hp
    exact congrArg f (hd.eq_self _ (hd.eq_zero p hp))
  have h5 := mfderiv_comp x (h2.symm ▸ hf)
    ((hd.contMDiffOn.contMDiffAt h1).mdifferentiableAt (by simp))
  rw [h4.mfderiv_eq] at h5
  refine (pathDeriv_eq_mfderiv_apply (f := fun t y => f (foot (t, y))) hf _).trans ?_
  refine (congrArg (fun A => A (tangentVector e x (normalVector e σ x.1 x.2 w))) h5).trans ?_
  have h6 : tangentVector e (foot x) 0 = 0 := by
    simp [tangentVector]
    rfl
  exact (congrArg _ (h3.trans h6)).trans (map_zero (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
    (fun p => f (foot p)) (foot x)))

/-- **Curves that are equal near a point** have the same coefficients at the derivatives, if their
sections and their fields differ there by the same rotation. -/
theorem IsStripLift.apply_symbol_eq_mul (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hS₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁)
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (h₁ : IsStripLift he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ K₁ W π₁ L₁ L₁' A₁ A₁' C₁) (h0 : σ x.1 x.2 = 0)
    (hσ : ∀ᶠ p : ℝ × Y in 𝓝 x, σ p.1 p.2 = 0 → σ₁ p.1 p.2 = 0 ∧ π₁ p = π p) {w : ℍ[ℝ]}
    (hw : ‖w‖ = 1) (hD : ∀ b, pathDeriv e σ₁ x.1 x.2 b = pathDeriv e σ x.1 x.2 b * w)
    (hL : ∀ b, L₁ x b = L x b * w) {j₀ : Fin g} (hj₀ : W j₀ ∈ 𝓝 (π x)) {b₀ : ℂ}
    (hb₀ : L x (EuclideanSpace.single j₀ b₀) ≠ 0) (ψ : ℂ →L[ℝ] ℝ) {j : Fin g}
    (hj : W j ∈ 𝓝 (π x)) (b : ℂ) :
    L₁' x (ψ 1 • A₁ (π x) (EuclideanSpace.single j b) +
        ψ I • A₁' (π x) (EuclideanSpace.single j b)) =
      L' x (ψ 1 • A (π x) (EuclideanSpace.single j b) +
        ψ I • A' (π x) (EuclideanSpace.single j b)) * w := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  obtain ⟨h0₁, hx⟩ := hσ.self_of_nhds h0
  obtain ⟨h2, h3⟩ := h.apply_symbol hS h0 hj₀ hb₀ ψ
  obtain ⟨h4, h5⟩ := h₁.apply_symbol hS₁ h0₁ (hx ▸ hj₀)
    (by rw [hL]; exact mul_ne_zero hb₀ hw0 : L₁ x (EuclideanSpace.single j₀ b₀) ≠ 0) ψ
  rw [hx] at h4 h5
  rw [h3 hj, h5 hj, hL, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k _ => congrArg (· • unit k) ?_
  have hd := hS.isRetraction
  have hσc := hS.isNormalSection.contMDiff.continuous
  let D := derivMap e σ x
  obtain ⟨_, ⟨c, rfl⟩, a, ha, hk⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := LinearMap.range D.adjoint.toLinearMap) (unit k)
  have ha0 : D a = 0 := ext_inner_left ℝ fun c => by
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_zero_right]
    exact ha _ ⟨c, rfl⟩
  obtain ⟨a, rfl⟩ := hd.exists_apply_eq hS.isNormalSection.contMDiff h0 ha0
  -- along the curve
  have h6 := hd.pathDeriv_eq_zero (g := fun t y =>
    ψ (π₁ (foot₁ (t, y)) - π x) - ψ (π (foot (t, y)) - π x)) (h4.sub h2) hσc h0 (by
      filter_upwards [hσ] with p hp hp0
      obtain ⟨h6, h7⟩ := hp hp0
      rw [Prod.mk.eta, hS₁.isRetraction.eq_self p h6, hd.eq_self p hp0, h7, sub_self]) a
  -- across the curve
  have h7 := pathDeriv_normalVector_eq_zero (f := fun p => ψ (π p - π x)) hd hσc h0 h2 c
  have h8 := pathDeriv_normalVector_eq_zero (f := fun p => ψ (π₁ p - π x)) hS₁.isRetraction
    hS₁.isNormalSection.contMDiff.continuous h0₁ h4 (c * w)
  have h9 : (derivMap e σ₁ x).adjoint (c * w) = D.adjoint c := ext_inner_right ℝ fun b => by
    have h10 (a b : ℍ[ℝ]) : ⟪a * w, b * w⟫ = ⟪a, b⟫ := by
      simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        ← add_mul, norm_mul, hw, mul_one]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      derivMap_apply, derivMap_apply, hD, h10]
  rw [normalVector_eq_adjoint] at h7 h8
  rw [h9] at h8
  have hadd (f : ℝ → Y → ℝ) (a b : ℍ[ℝ]) :
      pathDeriv e f x.1 x.2 (a + b) = pathDeriv e f x.1 x.2 a + pathDeriv e f x.1 x.2 b := by
    simp only [pathDeriv, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, smul_eq_mul]
    ring
  rw [pathDeriv_sub h4 h2, sub_eq_zero] at h6
  rw [hk, hadd, hadd, h6]
  exact congrArg (· + _) (h8.trans h7.symm)

end SeibergWitten.VortexSurface
