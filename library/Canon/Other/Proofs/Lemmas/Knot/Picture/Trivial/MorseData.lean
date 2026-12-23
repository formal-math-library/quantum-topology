import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.CriticalParam

/-!
# Morse coordinates of a cobordism

Morse coordinates about a non-degenerate critical point as one bundle, with the changes of axes
that keep them, and their immediate consequences: the point is the only critical one nearby, and
where the projection keeps the tangent plane it is injective and immersive nearby.

## Main definitions

* `LinkCobordism.MorseData`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Coordinates about a point in which the time is its value there plus two signed squares. -/
structure MorseData (p : SpaceTime) where
  /-- The places in space of the coordinates. -/
  map : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The sign of the first square. -/
  σ : ℝ
  /-- The sign of the second square. -/
  ρ : ℝ
  sign_σ : σ = 1 ∨ σ = -1
  sign_ρ : ρ = 1 ∨ ρ = -1
  smooth : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ map y
  map_apply_zero : map 0 = p.1
  injective : Injective (fderiv ℝ map 0)
  local_spec : ∀ᶠ y in 𝓝 0, (map y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) ∈ T.carrier ∧
    ∀ v, v ∈ tangentSpan T.carrier (map y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) ↔
      ∃ u : ℝ × ℝ, (fderiv ℝ map y u, 2 * σ * y.1 * u.1 + 2 * ρ * y.2 * u.2) = v
  cover : ∀ V ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ q in 𝓝[T.carrier] p, ∃ y ∈ V,
    (map y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) = q

variable {p : SpaceTime}

/-- A non-degenerate critical point has Morse coordinates. -/
theorem nonempty_morseData (hp : T.IsNondegenerateCriticalPoint p) : Nonempty (T.MorseData p) :=
  let ⟨f, σ, ρ, hσ, hρ, hf, hf0, hinj, hloc, hcov⟩ := T.exists_morseParam hp
  ⟨⟨f, σ, ρ, hσ, hρ, hf, hf0, hinj, hloc, hcov⟩⟩

variable {T}

namespace MorseData

/-- The same coordinates after a linear change of axes that carries one pair of signed squares to
another. -/
def changeAxes (D : T.MorseData p) (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {σ' ρ' : ℝ}
    (hσ' : σ' = 1 ∨ σ' = -1) (hρ' : ρ' = 1 ∨ ρ' = -1)
    (h : ∀ y u : ℝ × ℝ, D.σ * (L y).1 * (L u).1 + D.ρ * (L y).2 * (L u).2 =
      σ' * y.1 * u.1 + ρ' * y.2 * u.2) : T.MorseData p where
  map y := D.map (L y)
  σ := σ'
  ρ := ρ'
  sign_σ := hσ'
  sign_ρ := hρ'
  smooth := ((Continuous.tendsto' L.continuous 0 0 (map_zero L)).eventually D.smooth).mono
    fun y hy => hy.comp y L.contDiff.contDiffAt
  map_apply_zero := by simp [D.map_apply_zero]
  injective := by
    have hd : HasFDerivAt D.map (fderiv ℝ D.map 0) (L 0) := by
      rw [map_zero]
      exact (D.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hcomp : fderiv ℝ (fun y => D.map (L y)) 0 = _ := (hd.comp 0 L.hasFDerivAt).fderiv
    rw [hcomp]
    exact D.injective.comp L.injective
  local_spec := by
    have hsq : ∀ y : ℝ × ℝ, p.2 + σ' * y.1 ^ 2 + ρ' * y.2 ^ 2 =
        p.2 + D.σ * (L y).1 ^ 2 + D.ρ * (L y).2 ^ 2 := fun y => by
      linear_combination -h y y
    filter_upwards [(Continuous.tendsto' L.continuous 0 0 (map_zero L)).eventually
      (D.local_spec.and D.smooth)] with y ⟨⟨hy, hspan⟩, hsm⟩
    have hd : fderiv ℝ (fun z => D.map (L z)) y = _ :=
      ((hsm.differentiableAt (by simp)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
    rw [hsq]
    refine ⟨hy, fun v => (hspan v).trans ⟨fun ⟨u, hu⟩ => ⟨L.symm u, ?_⟩, fun ⟨u, hu⟩ => ⟨L u, ?_⟩⟩⟩
    · rw [hd, ← hu]
      have := h y (L.symm u)
      rw [L.apply_symm_apply] at this
      refine Prod.ext (by simp) ?_
      simp only
      linear_combination -2 * this
    · rw [hd] at hu
      rw [← hu]
      refine Prod.ext rfl ?_
      simp only
      linear_combination 2 * h y u
  cover V hV := by
    have hV' : L.symm ⁻¹' V ∈ 𝓝 (0 : ℝ × ℝ) :=
      L.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
    filter_upwards [D.cover _ hV'] with q ⟨y, hy, hq⟩
    refine ⟨L.symm y, hy, ?_⟩
    have := h (L.symm y) (L.symm y)
    simp only [L.apply_symm_apply] at this ⊢
    rw [← hq]
    refine Prod.ext rfl ?_
    simp only
    linear_combination -this

/-- The differential at zero after a change of axes. -/
theorem fderiv_changeAxes (D : T.MorseData p) (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {σ' ρ' : ℝ}
    (hσ' : σ' = 1 ∨ σ' = -1) (hρ' : ρ' = 1 ∨ ρ' = -1)
    (h : ∀ y u : ℝ × ℝ, D.σ * (L y).1 * (L u).1 + D.ρ * (L y).2 * (L u).2 =
      σ' * y.1 * u.1 + ρ' * y.2 * u.2) (w : ℝ × ℝ) :
    fderiv ℝ (D.changeAxes L hσ' hρ' h).map 0 w = fderiv ℝ D.map 0 (L w) := by
  have hd : HasFDerivAt D.map (fderiv ℝ D.map 0) (L 0) := by
    rw [map_zero]
    exact (D.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hcomp : fderiv ℝ (D.changeAxes L hσ' hρ' h).map 0 = _ :=
    (hd.comp 0 L.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hcomp w

/-- Exchanging the axes exchanges the signs. -/
def swap (D : T.MorseData p) : T.MorseData p :=
  D.changeAxes (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) D.sign_ρ D.sign_σ
    fun y u => by simp; ring

/-- The first axis may be turned round. -/
def flip (D : T.MorseData p) : T.MorseData p :=
  D.changeAxes ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    D.sign_σ D.sign_ρ fun y u => by simp

@[simp] lemma fderiv_swap (D : T.MorseData p) (w : ℝ × ℝ) :
    fderiv ℝ D.swap.map 0 w = fderiv ℝ D.map 0 (w.2, w.1) := D.fderiv_changeAxes _ _ _ _ w
@[simp] lemma fderiv_flip (D : T.MorseData p) (w : ℝ × ℝ) :
    fderiv ℝ D.flip.map 0 w = fderiv ℝ D.map 0 (-w.1, w.2) := D.fderiv_changeAxes _ _ _ _ w
@[simp] lemma swap_map (D : T.MorseData p) (y : ℝ × ℝ) : D.swap.map y = D.map (y.2, y.1) := rfl
@[simp] lemma swap_σ (D : T.MorseData p) : D.swap.σ = D.ρ := rfl
@[simp] lemma swap_ρ (D : T.MorseData p) : D.swap.ρ = D.σ := rfl
@[simp] lemma flip_map (D : T.MorseData p) (y : ℝ × ℝ) : D.flip.map y = D.map (-y.1, y.2) := rfl
@[simp] lemma flip_σ (D : T.MorseData p) : D.flip.σ = D.σ := rfl
@[simp] lemma flip_ρ (D : T.MorseData p) : D.flip.ρ = D.ρ := rfl

/-- The point of the surface with the given coordinates. -/
def point (D : T.MorseData p) (y : ℝ × ℝ) : SpaceTime :=
  (D.map y, p.2 + D.σ * y.1 ^ 2 + D.ρ * y.2 ^ 2)

/-- The critical point has coordinates zero. -/
@[simp] lemma point_zero (D : T.MorseData p) : D.point 0 = p := by
  simp [point, D.map_apply_zero]

/-- At a critical point without vertical tangent vector the projection keeps the tangent plane. -/
theorem projection_ne_zero (D : T.MorseData p) (hv : T.HasNoVerticalTangent p) :
    ∀ u, (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = (0 : ℝ × ℝ) → u = 0 := by
  intro u hu
  have hmem : ((fderiv ℝ D.map 0 u, (0 : ℝ)) : SpaceTime) ∈ tangentSpan T.carrier p := by
    have h := (D.local_spec.self_of_nhds.2 (fderiv ℝ D.map 0 u, 0)).2 ⟨u, by simp⟩
    simpa [D.map_apply_zero] using h
  refine D.injective ?_
  rw [map_zero]
  exact congrArg Prod.fst (hv _ hmem rfl hu)

/-- Away from zero the coordinates give regular points. -/
theorem eventually_not_isCriticalPoint (D : T.MorseData p) :
    ∀ᶠ y in 𝓝 0, y ≠ 0 → ¬ T.IsCriticalPoint (D.point y) := by
  filter_upwards [D.local_spec] with y hy' hy hc
  obtain ⟨-, hspan⟩ := hy'
  have h₁ := hc.2 _ ((hspan _).2 ⟨(1, 0), rfl⟩)
  have h₂ := hc.2 _ ((hspan _).2 ⟨(0, 1), rfl⟩)
  simp only [mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  refine hy (Prod.ext ?_ ?_)
  · rcases D.sign_σ with e | e <;> simpa [e] using h₁
  · rcases D.sign_ρ with e | e <;> simpa [e] using h₂

/-- Where the projection keeps the tangent plane of the critical point it is injective near it,
and no nearby horizontal tangent vector is vertical. -/
theorem exists_projection_injective (D : T.MorseData p)
    (hv : ∀ u, (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = (0 : ℝ × ℝ) → u = 0) :
    ∃ V ∈ 𝓝 (0 : ℝ × ℝ), InjOn (fun y => (D.map y 0, D.map y 1)) V ∧
      ∀ y ∈ V, T.HasNoVerticalTangent (D.point y) := by
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hinj : Injective (P.comp (fderiv ℝ D.map 0)) :=
    (injective_iff_map_eq_zero _).2 hv
  have hstrict : HasStrictFDerivAt (fun y => P (D.map y)) (P.comp (fderiv ℝ D.map 0)) 0 :=
    P.hasStrictFDerivAt.comp 0 (D.smooth.self_of_nhds.hasStrictFDerivAt (by simp))
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (P.comp (fderiv ℝ D.map 0)).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have hc : (0 : ℝ) < (2 * ((K : ℝ) + 1))⁻¹ := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hstrict.isLittleO.def hc)
  have hnear : ∀ᶠ y in 𝓝 0, ‖P.comp (fderiv ℝ D.map y) - P.comp (fderiv ℝ D.map 0)‖ <
      (2 * ((K : ℝ) + 1))⁻¹ := by
    have hcont : ContinuousAt (fderiv ℝ D.map) 0 :=
      ((D.smooth.self_of_nhds.of_le (m := 1) (by simp)).fderiv_right (m := 0) le_rfl).continuousAt
    have h : ContinuousAt (fun y => P.comp (fderiv ℝ D.map y)) 0 :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ)
        P).continuous.continuousAt).comp hcont
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ hc)] with y hy
    exact (dist_eq_norm_sub (P.comp (fderiv ℝ D.map y)) (P.comp (fderiv ℝ D.map 0))).symm.trans_lt
      hy
  have hK' : ∀ u, ‖u‖ ≤ K * ‖P.comp (fderiv ℝ D.map 0) u‖ := fun u => by
    have := hK.le_mul_dist u 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at this
  have hhalf : (K : ℝ) * (2 * ((K : ℝ) + 1))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [K.coe_nonneg]
  refine ⟨Metric.ball 0 ρ ∩ {y | _} ∩ {y | _}, inter_mem (inter_mem (Metric.ball_mem_nhds _ hρ)
    hnear) D.local_spec, fun a ha b hb hab => ?_, fun y hy v hvT hv2 hsh => ?_⟩
  · have h := hball (a, b) (by
      rw [show ((0 : ℝ × ℝ), (0 : ℝ × ℝ)) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.1 ha.1.1) (mem_ball_zero_iff.1 hb.1.1))
    rw [show P (D.map a) = P (D.map b) from hab, sub_self, zero_sub, norm_neg] at h
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    have := (hK' (a - b)).trans (mul_le_mul_of_nonneg_left h K.coe_nonneg)
    rw [← mul_assoc] at this
    nlinarith [norm_nonneg (a - b)]
  · obtain ⟨u, hu⟩ := (hy.2.2 v).1 hvT
    have h0 : P.comp (fderiv ℝ D.map y) u = 0 := by
      rw [← hu] at hsh
      exact hsh
    have h := (P.comp (fderiv ℝ D.map y) - P.comp (fderiv ℝ D.map 0)).le_opNorm u
    rw [sub_apply, h0, zero_sub, norm_neg] at h
    have hu0 : u = 0 := norm_le_zero_iff.1 (by
      have h1 := (hK' u).trans (mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_right (le_of_lt hy.1.2) (norm_nonneg u))) K.coe_nonneg)
      rw [← mul_assoc] at h1
      nlinarith [norm_nonneg u])
    rw [← hu, hu0]
    simp

end MorseData

end Canon.LinkCobordism
