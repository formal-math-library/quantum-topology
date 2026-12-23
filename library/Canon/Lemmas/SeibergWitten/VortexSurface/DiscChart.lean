/-
Coordinates on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscLipschitz
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialMap
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitSection
import Canon.Lemmas.StatementNotions.BVBFV.CovectorFunction

/-!
# Coordinates on normal discs

Near every point of a holomorphic curve there are coordinates of the product of the line with the
three-manifold, one along the curve and one on the normal discs. The radius of the discs and the
bounds for the derivatives do not depend on the point.

## Main definition

* `SeibergWitten.VortexSurface.IsDiscChart`: the coordinates.

## Main results

* `SeibergWitten.VortexSurface.norm_sub_foot_le`: functions with bounded derivatives on a disc.
* `SeibergWitten.VortexSurface.exists_isDiscChart`: the coordinates exist.
-/

open Complex Filter Manifold Set SeibergWitten.LargeField
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Every linear map is the derivative of a smooth function at a given point. -/
theorem exists_pathDeriv_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (q : ℝ × Y) (L : ℍ[ℝ] →L[ℝ] ℂ) : ∃ A : ℝ → Y → ℂ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × Y => A p.1 p.2) ∧
        ∀ h, pathDeriv e A q.1 q.2 h = L h := by
  have h1 (L : ℍ[ℝ] →L[ℝ] ℝ) : ∃ f : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) ∧
        ∀ h, pathDeriv e f q.1 q.2 h = L h := by
    let b := (isLocalFrameOn_product he).toBasisAt (mem_univ q)
    let φ : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := b.constr ℝ fun k => L (unit k)
    obtain ⟨f, hf, -, hfφ⟩ := StatementNotions.BVBFV.exists_contMDiff_mfderiv_eq
      (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) q φ.toContinuousLinearMap
    refine ⟨fun t y => f (t, y), hf, fun h => ?_⟩
    have h2 (k : Fin 4) : pathDeriv e (fun t y => f (t, y)) q.1 q.2 (unit k) = L (unit k) := by
      refine (pathDeriv_eq_mfderiv_apply (hf.mdifferentiable (by simp) q) (unit k)).trans ?_
      rw [tangentVector_unit]
      refine (hfφ (cylinderFrame e k q)).trans ?_
      have h3 := b.constr_basis ℝ (fun k => L (unit k)) k
      rwa [IsLocalFrameOn.toBasisAt_coe] at h3
    rw [pathDeriv_eq_sum]
    simp only [h2]
    conv_rhs => rw [← sum_inner_unit_smul h, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul L _ _).symm
  obtain ⟨f, hf, hfL⟩ := h1 (reCLM ∘L L)
  obtain ⟨g, hg, hgL⟩ := h1 (imCLM ∘L L)
  have hfg := hf.prodMk_space hg
  refine ⟨fun t y => equivRealProdCLM.symm (f t y, g t y),
    equivRealProdCLM.symm.contDiff.contMDiff.comp hfg, fun h => ?_⟩
  have h2 := pathDeriv_comp (e := e) (f := fun t y => (f t y, g t y)) (t := q.1) (y := q.2)
    (g := equivRealProdCLM.symm) (hfg.mdifferentiable (by simp) _)
    equivRealProdCLM.symm.differentiableAt h
  rw [h2, ContinuousLinearEquiv.fderiv, pathDeriv_prodMk (hf.mdifferentiable (by simp) _)
    (hg.mdifferentiable (by simp) _), hfL, hgL]
  exact Complex.ext rfl rfl

variable [CompactSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)

include hσ hσm hn hn1 hv hv1 hd hC0 hC

/-- **Functions on a normal disc** with bounded derivatives are near their values at the centre. -/
theorem norm_sub_foot_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ × Y}
    (hp : ‖σ p.1 p.2‖ < d) (hf : foot p ∈ regularSet e σ) {F : ℝ → Y → E} {K : ℝ}
    (hF : ∀ q : ℝ × Y, ‖σ q.1 q.2‖ ≤ ‖σ p.1 p.2‖ → foot q = foot p →
      (∀ᶠ x in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ (fun x : ℝ × Y => F x.1 x.2) x) ∧
        ∀ h, ‖pathDeriv e F q.1 q.2 h‖ ≤ K * ‖h‖) :
    ‖F p.1 p.2 - F (foot p).1 (foot p).2‖ ≤ K * C * ‖σ p.1 p.2‖ := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans ((hF p le_rfl rfl).2 1)
  set x := F p.1 p.2 - F (foot p).1 (foot p).2 with hx
  have h1 := abs_sub_foot_le hσ hσm hn hn1 hv hv1 hd hC0 hC hp hf
    (G := fun t y => innerSL ℝ x (F t y)) (K := ‖x‖ * K) fun q hq hqp => ?_
  · rw [← map_sub, ← hx, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      abs_of_nonneg (by positivity)] at h1
    rcases eq_or_lt_of_le (norm_nonneg x) with h2 | h2
    · rw [← h2]
      positivity
    · refine le_of_mul_le_mul_left ?_ h2
      linarith
  · obtain ⟨h1, h2⟩ := hF q hq hqp
    refine ⟨h1.mono fun y hy => (innerSL ℝ x).contDiff.contMDiff.contMDiffAt.comp y hy, fun h => ?_⟩
    rw [pathDeriv_comp (h1.self_of_nhds.mdifferentiableAt (by simp))
      (innerSL ℝ x).differentiableAt, ContinuousLinearMap.fderiv, innerSL_apply_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 h) (norm_nonneg x)

/-- **The coordinates on normal discs** of a radius that depends only on bounds. -/
theorem exists_norm_le_sectionCoordinate
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ d ∧ 0 ≤ K ∧ ∀ c : ℍ[ℝ], ‖c‖ = 1 → ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < r →
      foot p ∈ regularSet e σ →
      ‖alphaPart (v (foot p).1 (foot p).2) (direction he u (foot p).2) c - c‖ ≤ 1 / 4 →
        ‖cutSection he u v c p.1 p.2‖ = 1 ∧ ∀ h, ‖h‖ ≤ K * (‖R p.1 p.2 h‖ +
          ‖pathDeriv e (sectionCoordinate he u v c σ) p.1 p.2 h‖) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_pathDeriv_cutSection_le (e := e) hn hn1 hv hv1 hvl
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_norm_pathDeriv_sectionCoordinate_sub_le (e := e) hn hn1 hv hv1
    hvl hσ
  have hd0 := hd.pos
  refine ⟨min d (min (1 / (4 * (K₁ * C + 1))) (1 / (2 * (C * K₂ + 1)))), 2 * C, by positivity,
    min_le_left _ _, by positivity, fun c hc p hp hf hcp => ?_⟩
  have hpd : ‖σ p.1 p.2‖ < d := hp.trans_le (min_le_left _ _)
  have h1 : K₁ * C * ‖σ p.1 p.2‖ ≤ 1 / 4 := by
    have h2 := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg (σ p.1 p.2)]
  have h2 : C * K₂ * ‖σ p.1 p.2‖ ≤ 1 / 2 := by
    have h2 := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg (σ p.1 p.2)]
  have h3 := norm_sub_foot_le hσ hσm hn hn1 hv hv1 hd hC0 hC hpd hf
    (F := fun t y => alphaPart (v t y) (direction he u y) c) (K := K₁) fun q _ _ =>
      ⟨.of_forall fun x => (contMDiff_alphaMap (he := he) hn hv x).clm_apply contMDiffAt_const,
        fun h => (hK₁ c hc q.1 q.2 h).1⟩
  have h4 : ‖cutSection he u v c p.1 p.2‖ = 1 := by
    refine norm_cutUnit ?_
    have h5 (a b : ℍ[ℝ]) : ‖c‖ ≤ ‖b - c‖ + ‖a - b‖ + ‖a‖ := by
      have h6 : c = a - (a - b) - (b - c) := by abel
      have h7 := norm_sub_le (a - (a - b)) (b - c)
      have h8 := norm_sub_le a (a - b)
      rw [← h6] at h7
      linarith
    have h6 := h5 (alphaPart (v p.1 p.2) (direction he u p.2) c)
      (alphaPart (v (foot p).1 (foot p).2) (direction he u (foot p).2) c)
    linarith
  refine ⟨h4, fun h => ?_⟩
  have h5 : ‖discMap he u v σ R p h‖ ≤ ‖R p.1 p.2 h‖ +
      ‖alphaPart (v p.1 p.2) (direction he u p.2) (pathDeriv e σ p.1 p.2 h)‖ := by
    have h6 : discMap he u v σ R p h = WithLp.toLp 2 (R p.1 p.2 h, 0) + WithLp.toLp 2
        (0, alphaPart (v p.1 p.2) (direction he u p.2) (pathDeriv e σ p.1 p.2 h)) := by
      rw [discMap_apply, ← WithLp.toLp_add]
      simp
    rw [h6]
    refine (norm_add_le _ _).trans_eq ?_
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  rw [← norm_spinorQuotient_eq (hv1 _ _) (hn1 _) (imQ_mul_cutSection hn1 hv1) h4] at h5
  have h6 := hK₂ c hc p.1 p.2 h
  have h7 := norm_sub_rev (pathDeriv e (sectionCoordinate he u v c σ) p.1 p.2 h)
    (spinorQuotient (direction he u p.2) (cutSection he u v c p.1 p.2) (pathDeriv e σ p.1 p.2 h))
  have h8 := norm_sub_norm_le (spinorQuotient (direction he u p.2) (cutSection he u v c p.1 p.2)
    (pathDeriv e σ p.1 p.2 h)) (pathDeriv e (sectionCoordinate he u v c σ) p.1 p.2 h)
  have h9 := (hC p hpd h).trans (mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right
    (show ‖spinorQuotient (direction he u p.2) (cutSection he u v c p.1 p.2)
      (pathDeriv e σ p.1 p.2 h)‖ ≤ ‖pathDeriv e (sectionCoordinate he u v c σ) p.1 p.2 h‖ +
        K₂ * ‖σ p.1 p.2‖ * ‖h‖ by linarith) _)) hC0)
  have h10 := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
  linarith

/-- Coordinates near a piece of the curve. The first one is the coordinate `A` of the curve, and is
constant on the normal discs. The second one is the section `σ` in terms of a unit section, and in
it the discs have the radius `r`. -/
structure IsDiscChart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ])
    (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (r K : ℝ) (c : ℍ[ℝ]) (A : ℝ → Y → ℂ)
    (V : Set (ℝ × Y)) (S : Set ℂ) (Φ : ℂ × ℂ → ℝ × Y) : Prop where
  norm_eq_one : ‖c‖ = 1
  isOpen : IsOpen V
  isOpen_base : IsOpen S
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => A p.1 p.2
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (S ×ˢ Metric.ball 0 r)
  bijOn : BijOn Φ (S ×ˢ Metric.ball 0 r) {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V}
  base_eq (x : ℂ × ℂ) (hx : x ∈ S ×ˢ Metric.ball 0 r) : A (foot (Φ x)).1 (foot (Φ x)).2 = x.1
  coordinate_eq (x : ℂ × ℂ) (hx : x ∈ S ×ˢ Metric.ball 0 r) :
    sectionCoordinate he u v c σ (Φ x).1 (Φ x).2 = x.2
  norm_cutSection (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < r) (hpV : foot p ∈ V) :
    ‖cutSection he u v c p.1 p.2‖ = 1
  norm_le (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < r) (hpV : foot p ∈ V) (h : ℍ[ℝ]) :
    ‖h‖ ≤ K * (‖pathDeriv e A (foot p).1 (foot p).2 (R p.1 p.2 h)‖ +
      ‖pathDeriv e (sectionCoordinate he u v c σ) p.1 p.2 h‖)
  norm_pathDeriv_le (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < r) (hpV : foot p ∈ V) (h : ℍ[ℝ]) :
    ‖pathDeriv e A (foot p).1 (foot p).2 h‖ ≤ K * ‖h‖

omit hσm hn hn1 hv hv1 hC0 hC [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Functions of the centre of a disc. -/
theorem pathDeriv_comp_foot {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : ℝ → Y → W}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => A p.1 p.2) {p : ℝ × Y}
    (hp : ‖σ p.1 p.2‖ < d) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => A (foot p).1 (foot p).2) p ∧
      ∀ h, pathDeriv e (fun t y => A (foot (t, y)).1 (foot (t, y)).2) p.1 p.2 h =
        pathDeriv e A (foot p).1 (foot p).2 (R p.1 p.2 h) := by
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  have h1 := hd.contMDiffOn.contMDiffAt (hU.mem_nhds hp)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      (fun p : ℝ × Y => A (foot p).1 (foot p).2) p :=
    ContMDiffAt.comp (g := fun p : ℝ × Y => A p.1 p.2) p (hA (foot p)) h1
  refine ⟨h2, fun h => ?_⟩
  have h3 := mfderiv_comp p (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (hA.mdifferentiable (by simp) (foot p))
    (h1.mdifferentiableAt (by simp))
  refine (pathDeriv_eq_mfderiv_apply (f := fun t y => A (foot (t, y)).1 (foot (t, y)).2)
    (t := p.1) (y := p.2) (h2.mdifferentiableAt (by simp)) h).trans ?_
  refine Eq.trans ?_ (pathDeriv_eq_mfderiv_apply (hA.mdifferentiable (by simp) (foot p))
    (R p.1 p.2 h)).symm
  refine (congrArg (fun A => A (tangentVector e p h)) h3).trans ?_
  exact congrArg _ (hd.mfderiv_apply p hp h)

omit hσm hn hn1 hv hv1 hC0 hC [CompactSpace Y] [T2Space Y] in
include he in
/-- The coordinates are a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_coordinates {A ζ : ℝ → Y → ℂ}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => ζ p.1 p.2) {p : ℝ × Y}
    (hp : ‖σ p.1 p.2‖ < d) {K : ℝ} (hK : ∀ h, ‖h‖ ≤ K *
      (‖pathDeriv e A (foot p).1 (foot p).2 (R p.1 p.2 h)‖ + ‖pathDeriv e ζ p.1 p.2 h‖)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : ℝ × Y => (A (foot p).1 (foot p).2, ζ p.1 p.2)) p := by
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  have h1 (q : ℝ × Y) (hq : ‖σ q.1 q.2‖ < d) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : ℝ × Y => (A (foot p).1 (foot p).2, ζ p.1 p.2)) q :=
    (pathDeriv_comp_foot hσ hd hA hq).1.prodMk_space (hζ q)
  have h2 (h : ℍ[ℝ]) : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ)
      (fun p : ℝ × Y => (A (foot p).1 (foot p).2, ζ p.1 p.2)) p (tangentVector e p h) =
        (pathDeriv e A (foot p).1 (foot p).2 (R p.1 p.2 h), pathDeriv e ζ p.1 p.2 h) := by
    obtain ⟨h3, h4⟩ := pathDeriv_comp_foot hσ hd hA hp
    rw [← h4]
    refine Eq.trans ?_ (pathDeriv_prodMk (h3.mdifferentiableAt (by simp))
      (hζ.mdifferentiable (by simp) _) h)
    exact (pathDeriv_eq_mfderiv_apply (f := fun t y => (A (foot (t, y)).1 (foot (t, y)).2, ζ t y))
      ((h1 p hp).mdifferentiableAt (by simp)) h).symm
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (by filter_upwards [hU.mem_nhds hp] with q hq using h1 q hq) ?_
  obtain ⟨D, hD⟩ : ∃ D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ,
    D = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ)
      (fun p : ℝ × Y => (A (foot p).1 (foot p).2, ζ p.1 p.2)) p := ⟨_, rfl⟩
  have h3 : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun w hw => ?_
    obtain ⟨h, rfl⟩ := surjective_tangentVector (he := he) (p := p) w
    rw [hD] at hw
    obtain ⟨h3, h4⟩ := Prod.mk.inj ((h2 h).symm.trans hw)
    have h5 := hK h
    rw [h3, h4, norm_zero, add_zero, mul_zero, norm_le_zero_iff] at h5
    rw [h5, tangentVector_eq_sum]
    simp only [inner_zero_right, zero_smul, Finset.sum_const_zero]
    rfl
  have h4 : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℂ)) (by simp)).1 h3
  rw [← hD]
  exact ⟨h3, h4⟩

omit hσ hσm hn hn1 hv hv1 hd hC0 hC [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Local diffeomorphisms are open and locally injective. -/
private theorem image_mem_nhds_and_injOn {f : ℝ × Y → ℂ × ℂ} {p : ℝ × Y}
    (hf : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ f p) :
    (∀ N ∈ 𝓝 p, f '' N ∈ 𝓝 (f p)) ∧ ∃ N ∈ 𝓝 p, InjOn f N := by
  obtain ⟨Φ, hp, hΦ⟩ := hf
  refine ⟨fun N hN => ?_, Φ.source, Φ.open_source.mem_nhds hp, fun x hx y hy hxy => ?_⟩
  · have h1 := Filter.image_mem_map (m := Φ) (inter_mem hN (Φ.open_source.mem_nhds hp))
    have h2 := Φ.toOpenPartialHomeomorph.map_nhds_eq hp
    have h3 : Φ '' (N ∩ Φ.source) ∈ 𝓝 (Φ p) := h2 ▸ h1
    rw [hΦ hp]
    refine mem_of_superset h3 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, hΦ hy.2⟩
  · rw [hΦ hx, hΦ hy] at hxy
    exact Φ.injOn hx hy hxy

omit hσ hσm hn hn1 hv hv1 hd hC0 hC [CompactSpace Y] [T2Space Y] in
include he in
/-- Derivatives depend continuously on the point. -/
private theorem eventually_norm_pathDeriv_sub_le {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : ℝ → Y → W}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => F p.1 p.2) (q : ℝ × Y) :
    ∀ᶠ p : ℝ × Y in 𝓝 q, ∀ h,
      ‖pathDeriv e F p.1 p.2 h - pathDeriv e F q.1 q.2 h‖ ≤ 1 / 4 * ‖h‖ := by
  have h1 (k : Fin 4) : ∀ᶠ p : ℝ × Y in 𝓝 q,
      ‖pathDeriv e F p.1 p.2 (unit k) - pathDeriv e F q.1 q.2 (unit k)‖ < 1 / 16 := by
    have h2 := (contMDiff_pathDeriv he hF (unit k)).continuous.continuousAt (x := q)
    simpa [dist_eq_norm] using
      h2.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [eventually_all.2 h1] with p hp h
  rw [pathDeriv_eq_sum, pathDeriv_eq_sum (t := q.1), ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => 1 / 16 * ‖h‖) fun k _ => ?_).trans_eq (by simp; ring)
  rw [← smul_sub, norm_smul, mul_comm]
  refine mul_le_mul (hp k).le ?_ (norm_nonneg _) (by norm_num)
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_unit, one_mul])

omit hσ hσm hn hn1 hv hv1 hd hC0 hC [CompactSpace Y] [T2Space Y] in
/-- Unit elements of the line bundle. -/
theorem exists_norm_eq_one_and_imQ_mul_eq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ imQ v * c = c * imQ n := by
  have h1 : 0 < Module.finrank ℝ (lineSpace v n) := by
    rw [finrank_lineSpace hv hn]
    exact two_pos
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h1
  have h2 : (x : ℍ[ℝ]) ≠ 0 := fun h => hx (Subtype.ext h)
  have h3 : imQ v * (x : ℍ[ℝ]) = x * imQ n := x.2
  refine ⟨‖(x : ℍ[ℝ])‖⁻¹ • (x : ℍ[ℝ]), ?_, by rw [mul_smul_comm, smul_mul_assoc, h3]⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h2)]

omit hσ hσm hd hC0 hC [CompactSpace Y] in
/-- Functions near a point of the curve that are coordinates of the curve. -/
private theorem exists_base {Ω : Set (ℝ × Y)} {P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u v Ω σ P B) {q : ℝ × Y} (hq : q ∈ Ω) (h0 : σ q.1 q.2 = 0) :
    ∃ A : ℝ → Y → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × Y => A p.1 p.2) ∧
      ∀ᶠ p : ℝ × Y in 𝓝 q, ∀ x, ‖pathDeriv e A p.1 p.2 x‖ ≤ 2 * ‖x‖ ∧
        (pathDeriv e σ p.1 p.2 x = 0 → ‖x‖ ≤ 2 * ‖pathDeriv e A p.1 p.2 x‖) := by
  obtain ⟨c, hc1, hcv⟩ := exists_norm_eq_one_and_imQ_mul_eq (hv1 q.1 q.2) (hn1 q.2)
  obtain ⟨τ, hτ⟩ := exists_isFlatFrame (hv1 q.1 q.2) (hn1 q.2)
    ((hσ.norm_normalVector h0 hq hcv).trans hc1) hc1 hcv
  set ν := normalVector e σ q.1 q.2 c
  let L : ℍ[ℝ] →L[ℝ] ℂ :=
    ofRealCLM ∘L innerSL ℝ τ + I • (ofRealCLM ∘L innerSL ℝ (imQ (v q.1 q.2) * τ))
  have hL (x : ℍ[ℝ]) : L x = ⟨⟪τ, x⟫, ⟪imQ (v q.1 q.2) * τ, x⟫⟩ := by
    refine Complex.ext ?_ ?_ <;> simp [L]
  obtain ⟨A, hA, hAL⟩ := exists_pathDeriv_eq he q L
  have h1 (x : ℍ[ℝ]) : ‖x‖ ^ 2 = ‖L x‖ ^ 2 + ‖pathDeriv e σ q.1 q.2 x‖ ^ 2 := by
    have h2 := hτ.basis.sum_sq_norm_inner_right x
    rw [hτ.coe_basis, Fin.sum_univ_four] at h2
    have h3 : ⟪c, c * imQ (direction he u q.2)⟫ = 0 := by
      have h4 := inner_mul_imQ (direction he u q.2) c c
      rw [real_inner_comm] at h4
      linarith
    have h4 : ‖L x‖ ^ 2 = ⟪τ, x⟫ ^ 2 + ⟪imQ (v q.1 q.2) * τ, x⟫ ^ 2 := by
      rw [hL, ← normSq_eq_norm_sq, normSq_mk]
      ring
    rw [hσ.pathDeriv_eq_sub hn hn1 hv hv1 h0 hq hcv hc1, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, h3, norm_smul, norm_smul, norm_mul, norm_imQ (hn1 _), hc1, h4, ← h2]
    simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, sub_zero]
    show ⟪τ, x⟫ ^ 2 + ⟪imQ (v q.1 q.2) * τ, x⟫ ^ 2 + ⟪ν, x⟫ ^ 2 + ⟪imQ (v q.1 q.2) * ν, x⟫ ^ 2 = _
    ring
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_norm_pathDeriv_sub_le (he := he) hA q,
    eventually_norm_pathDeriv_sub_le (he := he) hσ.contMDiff q] with p h2 h3 x
  have h4 := h2 x
  have h5 := h3 x
  have h6 : ‖L x‖ ≤ ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [h1 x]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h7 : ‖x‖ ≤ ‖L x‖ + ‖pathDeriv e σ q.1 q.2 x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [h1 x]
    nlinarith [norm_nonneg (pathDeriv e σ q.1 q.2 x), norm_nonneg (L x)]
  rw [hAL] at h4
  have h8 := norm_sub_norm_le (pathDeriv e A p.1 p.2 x) (L x)
  have h9 := norm_sub_norm_le (L x) (pathDeriv e A p.1 p.2 x)
  rw [norm_sub_rev] at h9
  refine ⟨by linarith [norm_nonneg x], fun h10 => ?_⟩
  rw [h10, zero_sub, norm_neg] at h5
  linarith

omit hσ hσm in
/-- **Coordinates near every point of the curve**, on discs of a radius that does not depend on the
point. The unit section may come from any constant `c` that is near the line bundle there. -/
theorem exists_isDiscChart (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    {Ω : Set (ℝ × Y)} {P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ d ∧ 0 ≤ K ∧ ∀ q ∈ Ω, σ q.1 q.2 = 0 → ∀ c : ℍ[ℝ], ‖c‖ = 1 →
      ‖alphaPart (v q.1 q.2) (direction he u q.2) c - c‖ < 1 / 4 → ∀ N ∈ 𝓝 q,
      ∃ (A : ℝ → Y → ℂ) (V : Set (ℝ × Y)) (S : Set ℂ) (Φ : ℂ × ℂ → ℝ × Y),
        q ∈ V ∧ V ⊆ N ∧ IsDiscChart he u v σ foot R r K c A V S Φ := by
  obtain ⟨r, K, hr0, hrd, hK0, hK⟩ := exists_norm_le_sectionCoordinate hσ.contMDiff hσ.imQ_mul hn
    hn1 hv hv1 hd hC0 hC hvl
  refine ⟨r, 2 * K + 2, hr0, hrd, by positivity, fun q hq h0 c hc1 hcq N hN => ?_⟩
  obtain ⟨A, hA, hAq⟩ := exists_base hn hn1 hv hv1 hσ hq h0
  have hζ := contMDiff_sectionCoordinate (he := he) (c := c) hn hv hσ.contMDiff
  set ζ := sectionCoordinate he u v c σ with hζ'
  have hU (r : ℝ) : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < r} :=
    isOpen_lt hσ.contMDiff.continuous.norm continuous_const
  -- the conditions on the centres of the discs
  have h1 : ∀ᶠ p : ℝ × Y in 𝓝 q,
      ‖alphaPart (v p.1 p.2) (direction he u p.2) c - c‖ < 1 / 4 := by
    have h2 : Continuous fun p : ℝ × Y => ‖alphaPart (v p.1 p.2) (direction he u p.2) c - c‖ :=
      ((((contMDiff_alphaMap (he := he) hn hv).clm_apply
        (contMDiff_const (c := c))).continuous).sub continuous_const).norm
    exact h2.continuousAt.eventually_lt continuousAt_const hcq
  have h2 := (isOpen_regularSet (he := he) hσ.contMDiff).mem_nhds (hσ.mem_regularSet hn1 hv1 hq h0)
  obtain ⟨V₁, hV₁, hV₁o, hqV₁⟩ := mem_nhds_iff.1 ((hAq.and (h1.and h2)).and hN)
  -- the bounds
  have h3 (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < r) (hpV : foot p ∈ V₁) :
      ‖cutSection he u v c p.1 p.2‖ = 1 ∧ ∀ h, ‖h‖ ≤ (2 * K + 2) *
        (‖pathDeriv e A (foot p).1 (foot p).2 (R p.1 p.2 h)‖ + ‖pathDeriv e ζ p.1 p.2 h‖) := by
    obtain ⟨⟨h4, h5, h6⟩, -⟩ := hV₁ hpV
    obtain ⟨h7, h8⟩ := hK c hc1 p hp h6 h5.le
    refine ⟨h7, fun h => (h8 h).trans ?_⟩
    have h9 := derivMap_foot_apply hσ.contMDiff hd (hp.trans_le hrd) h
    rw [derivMap_apply] at h9
    have h10 := (h4 (R p.1 p.2 h)).2 h9
    have h11 := norm_nonneg (pathDeriv e A (foot p).1 (foot p).2 (R p.1 p.2 h))
    have h12 := norm_nonneg (pathDeriv e ζ p.1 p.2 h)
    have h13 := mul_le_mul_of_nonneg_left h10 hK0
    have h14 := mul_nonneg hK0 h12
    rw [← hζ']
    linarith
  have h4 (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < r) (hpV : foot p ∈ V₁) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun p : ℝ × Y => (A (foot p).1 (foot p).2, ζ p.1 p.2)) p :=
    isLocalDiffeomorphAt_coordinates (he := he) hσ.contMDiff hd hA hζ (hp.trans_le hrd)
      (h3 p hp hpV).2
  have hσq : ‖σ q.1 q.2‖ < r := by rwa [h0, norm_zero]
  have hfq : foot q = q := hd.eq_self q h0
  obtain ⟨-, N', hN', hinj⟩ := image_mem_nhds_and_injOn (h4 q hσq (by rwa [hfq]))
  obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.1 (inter_mem (hV₁o.mem_nhds hqV₁) hN')
  set W : Set (ℝ × Y) := {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V} with hW
  have hWo : IsOpen W := (hd.contMDiffOn.continuousOn.mono fun p (hp : ‖σ p.1 p.2‖ < r) =>
    hp.trans_le hrd).isOpen_inter_preimage (hU r) hVo
  have hnorm (p : ℝ × Y) (hp : p ∈ W) : ‖ζ p.1 p.2‖ = ‖σ p.1 p.2‖ :=
    norm_sectionCoordinate hn1 hv1 hσ.imQ_mul (h3 p hp.1 (hV hp.2).1).1
  have hzero (p : ℝ × Y) (hp : p ∈ W) (h : ζ p.1 p.2 = 0) : foot p = p := by
    refine hd.eq_self p ?_
    rw [← norm_eq_zero, ← hnorm p hp, h, norm_zero]
  have hfoot (p : ℝ × Y) (hp : p ∈ W) : foot p ∈ W ∧ foot (foot p) = foot p ∧
      ζ (foot p).1 (foot p).2 = 0 := by
    have h5 := hd.eq_zero p (hp.1.trans_le hrd)
    have h6 := hd.eq_self (foot p) h5
    have h7 : foot p ∈ W := ⟨by rwa [h5, norm_zero], by rw [h6]; exact hp.2⟩
    refine ⟨h7, h6, ?_⟩
    rw [← norm_eq_zero, hnorm _ h7, h5, norm_zero]
  have hinjW (p : ℝ × Y) (hp : p ∈ W) : ∃ N ∈ 𝓝 p,
      InjOn (fun p : ℝ × Y => (A (foot p).1 (foot p).2, ζ p.1 p.2)) (N ∩ W) := by
    obtain ⟨N, hN, hNi⟩ := (image_mem_nhds_and_injOn (h4 p hp.1 (hV hp.2).1)).2
    exact ⟨N, hN, hNi.mono inter_subset_left⟩
  have hcompact (p : ℝ × Y) (hp : p ∈ W) (s : ℝ) (hs : s < r) :
      IsCompact {q | q ∈ W ∧ foot q = foot p ∧ ‖ζ q.1 q.2‖ ≤ s} := by
    have h5 := isCompact_disc hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC
      (isCompact_singleton (x := foot p)) (singleton_subset_iff.2 (hV₁ (hV hp.2).1).1.2.2)
      (hs.trans_le hrd)
    convert h5 using 1
    ext x
    refine ⟨fun ⟨h6, h7, h8⟩ => ⟨(hnorm x h6).symm.trans_le h8, h7⟩, fun ⟨h6, h7⟩ => ?_⟩
    have h8 : x ∈ W := ⟨h6.trans_lt hs, by rw [show foot x = foot p from h7]; exact hp.2⟩
    exact ⟨h8, h7, (hnorm x h8).trans_le h6⟩
  have hbij := bijOn_prod_ball (W := W) (b := fun p => A (foot p).1 (foot p).2)
    (ζ := fun p => ζ p.1 p.2) (foot := foot) (r := r) hζ.continuous.continuousOn
    (fun p hp => (hnorm p hp).trans_lt hp.1)
    (fun p hp N hN => (image_mem_nhds_and_injOn (h4 p hp.1 (hV hp.2).1)).1 _
      (inter_mem hN (hWo.mem_nhds hp))) hinjW
    (fun p hp => by
      obtain ⟨h5, h6, h7⟩ := hfoot p hp
      exact ⟨h5, h6, h7, by rw [h6]⟩) hzero
    (fun p hp p' hp' h5 h6 h7 => by
      have h8 := hzero p hp h5
      have h9 := hzero p' hp' h6
      have h10 : p ∈ V := h8 ▸ hp.2
      have h11 : p' ∈ V := h9 ▸ hp'.2
      exact hinj (hV h10).2 (hV h11).2 (Prod.ext h7 (h5.trans h6.symm))) hcompact
  have : Nonempty (ℝ × Y) := ⟨q⟩
  obtain ⟨P, hPs, hPt, hPf⟩ := exists_partialDiffeomorph_of_injOn
    (fun p hp => h4 p hp.1 (hV hp.2).1) hbij.injOn hWo
  rw [hbij.image_eq] at hPt
  set S : Set ℂ := (fun p => A (foot p).1 (foot p).2) '' W
  have hS : IsOpen S := by
    have h5 : S = Prod.fst '' (S ×ˢ Metric.ball (0 : ℂ) r) :=
      (fst_image_prod S ⟨0, Metric.mem_ball_self hr0⟩).symm
    rw [h5, ← hPt]
    exact isOpenMap_fst _ P.open_target
  have hP (x : ℂ × ℂ) (hx : x ∈ S ×ˢ Metric.ball (0 : ℂ) r) :
      (A (foot (P.symm x)).1 (foot (P.symm x)).2, ζ (P.symm x).1 (P.symm x).2) = x := by
    have h5 := P.right_inv (hPt ▸ hx)
    rwa [hPf] at h5
  refine ⟨A, V, S, P.symm, hqV, fun p hp => (hV₁ (hV hp).1).2, hc1, hVo, hS, hA,
    hPt ▸ P.contMDiffOn_invFun, ?_, ?_, ?_, fun p hp hpV => (h3 p hp (hV hpV).1).1,
    fun p hp hpV => (h3 p hp (hV hpV).1).2, fun p hp hpV h => ?_⟩
  · have h5 := P.symm.toPartialEquiv.bijOn
    rwa [show P.symm.source = _ from hPt, show P.symm.target = _ from hPs] at h5
  · exact fun x hx => congrArg Prod.fst (hP x hx)
  · exact fun x hx => congrArg Prod.snd (hP x hx)
  · refine ((hV₁ (hV hpV).1).1.1 h).1.trans ?_
    nlinarith [norm_nonneg h]

end SeibergWitten.VortexSurface
