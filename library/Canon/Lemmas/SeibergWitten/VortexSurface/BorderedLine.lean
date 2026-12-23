/-
The deformed linearised Seiberg-Witten equations with further unknowns and equations.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BetaMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderChange
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedMap
import Canon.Lemmas.SeibergWitten.VortexSurface.CrossTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEstimate

/-!
# Deformed equations at nearby fields

We add unknowns and equations to the deformed linearised Seiberg-Witten equations near vortices
along a curve. Suppose that the formal adjoint of these equations is bounded below. Then they are
onto, with estimates, and this persists when the connection and the spinor change by a variation
that moves the vortices by less than their width.

## Main result

* `SeibergWitten.VortexSurface.exists_isTestField_deformedHessian`: the equations are onto.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The sizes of the powers. -/
private theorem rpow_bounds {ρ τ Λ : ℝ} (hρ : 1 ≤ ρ) (hτ : 0 ≤ τ) (hτ' : 200 * τ ≤ 1)
    (hΛ : 800 ≤ Λ) (h : Λ ≤ ρ ^ τ) : 800 ≤ ρ ^ (3 * τ) ∧ Λ * ρ ^ τ ≤ ρ ^ (3 * τ) ∧
      (ρ ^ (3 * τ)) ^ 8 ≤ ρ ^ (1 / 8 : ℝ) ∧ 3 * (ρ ^ (3 * τ)) ^ 8 ≤ ρ ^ (200 * τ) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h1 : 0 < ρ ^ τ := by positivity
  have h2 : (ρ ^ (3 * τ)) ^ 8 = ρ ^ (24 * τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    congr 1
    push_cast
    ring
  have h3 : Λ * ρ ^ τ ≤ ρ ^ (3 * τ) := by
    refine (mul_le_mul_of_nonneg_right h h1.le).trans ?_
    rw [← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
  refine ⟨?_, h3, ?_, ?_⟩
  · refine (hΛ.trans h).trans (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))
  · rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
  · rw [h2]
    refine (mul_le_mul_of_nonneg_right (by linarith : 3 ≤ ρ ^ τ) (by positivity)).trans ?_
    rw [← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ)

/-- The terms that are subtracted from the linearised equations. -/
private def subtracted (Z : Y → SpinorPair →L[ℝ] SpinorPair) (φ : ℝ → Y → ℍ[ℝ]) (θ : ℝ → ℝ)
    (δ t : ℝ) (y : Y) : SpinorPair →L[ℝ] SpinorPair :=
  -θ t • (Z y + massTerm (betaPart (v y) (direction he u y) (φ t y) * imQ (direction he u y)) +
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ] ∘L (δ • WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]))

variable {he u v} {Z : Y → SpinorPair →L[ℝ] SpinorPair} {φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → ℝ} {δ t : ℝ}
  {y : Y}

private theorem subtracted_apply (V : SpinorPair) : subtracted he u v Z φ θ δ t y V =
    -θ t • (Z y V + massTerm (betaPart (v y) (direction he u y) (φ t y) *
      imQ (direction he u y)) V + WithLp.toLp 2 (0, δ • V.snd)) := rfl

private theorem inner_subtracted (hZ : ∀ y V W, ⟪Z y V, W⟫ = ⟪V, Z y W⟫) (V W : SpinorPair) :
    ⟪subtracted he u v Z φ θ δ t y V, W⟫ = ⟪V, subtracted he u v Z φ θ δ t y W⟫ := by
  rw [subtracted_apply, subtracted_apply, real_inner_smul_left, real_inner_smul_right]
  simp only [inner_add_left, inner_add_right, hZ, inner_massTerm]
  simp [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right]

set_option maxSynthPendingDepth 3 in
private theorem contMDiff_subtracted (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hθ : ContDiff ℝ ∞ θ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : ℝ × Y => subtracted he u v Z φ θ δ p.1 p.2 := by
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      imQ (direction he u p.2) := (imQCLM.contMDiff.comp (contMDiff_direction he u hu hu0)).comp
    contMDiff_snd
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.2) :=
    (imQCLM.contMDiff.comp hv).comp contMDiff_snd
  have h3 {f g : ℝ × Y → ℍ[ℝ]} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
      (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => f y * g y :=
    contMDiff_bilin (.mul ℝ ℍ[ℝ]) hf hg
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      betaPart (v p.2) (direction he u p.2) (φ p.1 p.2) :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hφ.add (h3 (h3 hW hφ) hN))
  exact (hθ.neg.contMDiff.comp contMDiff_fst).smul (((hZ.comp contMDiff_snd).add
    (massTerm.contMDiff.comp (h3 h4 hN))).add contMDiff_const)

private theorem norm_subtracted_sub_le (hu0 : u y ≠ 0) (hθ : θ t ∈ Set.Icc 0 1)
    {φ' : ℝ → Y → ℍ[ℝ]} (V : SpinorPair) :
    ‖subtracted he u v Z φ' θ δ t y V - subtracted he u v Z φ θ δ t y V‖ ≤
      ‖betaPart (v y) (direction he u y) (φ' t y - φ t y)‖ * ‖V‖ := by
  have hn := dotProduct_direction_self he u hu0
  have h1 : betaPart (v y) (direction he u y) (φ' t y - φ t y) =
      betaPart (v y) (direction he u y) (φ' t y) - betaPart (v y) (direction he u y) (φ t y) := by
    simp only [betaPart, mul_sub, sub_mul]
    module
  have h2 : subtracted he u v Z φ' θ δ t y V - subtracted he u v Z φ θ δ t y V = -θ t •
      massTerm (betaPart (v y) (direction he u y) (φ' t y - φ t y) * imQ (direction he u y)) V := by
    rw [subtracted_apply, subtracted_apply, h1, sub_mul, map_sub, sub_apply]
    module
  rw [h2, norm_smul, norm_massTerm, norm_mul, norm_imQ hn, mul_one, norm_neg,
    Real.norm_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (by positivity) hθ.2

private theorem norm_subtracted_le (hu0 : u y ≠ 0) (hθ : θ t ∈ Set.Icc 0 1) {C : ℝ}
    (hC : ‖Z y‖ ≤ C) (V : SpinorPair) : ‖subtracted he u v Z φ θ δ t y V‖ ≤
      (C + ‖betaPart (v y) (direction he u y) (φ t y)‖ + |δ|) * ‖V‖ := by
  have hn := dotProduct_direction_self he u hu0
  rw [subtracted_apply, norm_smul, norm_neg, Real.norm_of_nonneg hθ.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ((norm_add₃_le).trans ?_)
  rw [norm_massTerm, norm_mul, norm_imQ hn, mul_one, WithLp.norm_toLp_snd, norm_smul, add_mul,
    add_mul]
  exact add_le_add (add_le_add_left ((Z y).le_of_opNorm_le hC V) _)
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ _) (abs_nonneg _))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The part of a variation that anticommutes is fast. -/
private theorem norm_betaPart_snd_le {v n : Fin 3 → ℝ} (hv1 : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (m : Fin 3 → ℝ) (c : ℝ) (V : SpinorPair) :
    ‖betaPart v n V.snd‖ ≤ ‖V - c • slowPart v m n V‖ := by
  have h1 : betaPart v n V.snd = betaPart v n (V - c • slowPart v m n V).snd := by
    change _ = betaPart v n (V.snd - c • alphaPart v n V.snd)
    have h2 := imQ_mul_alphaPart (φ := V.snd) hv1 hn
    have h3 : betaPart v n (V.snd - c • alphaPart v n V.snd) =
        betaPart v n V.snd - (c / 2) • (alphaPart v n V.snd +
          imQ v * alphaPart v n V.snd * imQ n) := by
      simp only [betaPart, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      module
    rw [h3, h2, mul_assoc, imQ_mul_self_of_dotProduct_self hn]
    simp
  rw [h1]
  exact (norm_betaPart_le hv1 hn _).trans (WithLp.norm_snd_le _ _)

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

section

variable {τ ρ : ℝ} {k : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {A : ℝ → Y → ℍ[ℝ]}
  {V : ℝ → Y → SpinorPair} (h : IsUniformlyOnto he u (fun _ => v) k τ ρ χ A φ) (hv : Continuous v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hθ : ∀ t, θ t ∈ Set.Icc 0 1) (hρ : 1 ≤ ρ) (hV : Continuous fun p : ℝ × Y => V p.1 p.2)
  (hVs : IsSlowlySmall he u (fun _ => v) k τ ρ χ V)

include h hv hv1 hu hu0 hθ hV hVs

omit [T2Space Y] in
/-- The change of the terms that are subtracted. -/
private theorem pathMean_subtracted_sub_le {W : ℝ → Y → SpinorPair} (hW : IsCompactPath W) :
    pathMean e (fun t y => subtracted he u v Z (fun t y => φ t y + (V t y).snd) θ δ t y (W t y) -
      subtracted he u v Z φ θ δ t y (W t y)) ≤ ρ ^ (τ - 1) * pathFour e W := by
  have h1 : Continuous fun p : ℝ × Y => fastVariation he u (fun _ => v) k χ V p.1 p.2 :=
    continuous_fastMap (v := fun _ => v) (hv.comp continuous_snd) h.continuous_plane
      h.continuous_cutoff (contMDiff_direction he u hu hu0).continuous hV
  refine (hW.pathMean_le_of_windowFour_le he h1 zero_le_one (fun s => (hVs s).2)
    fun t y => ?_).trans_eq (by rw [one_mul])
  refine (norm_subtracted_sub_le (hu0 y) (hθ t) _).trans ?_
  rw [one_mul, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right (norm_betaPart_snd_le (hv1 y)
    (dotProduct_direction_self he u (hu0 y)) _ _ _) (norm_nonneg _)

variable
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
    A p.1 p.2 - 2 * star (V p.1 p.2).fst)
  (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
    φ p.1 p.2 + (V p.1 p.2).snd)
  (hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
    fun p : ℝ × Y => subtracted he u v Z φ θ δ p.1 p.2)
  (hR' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
    fun p : ℝ × Y => subtracted he u v Z (fun t y => φ t y + (V t y).snd) θ δ p.1 p.2)

include hρ

omit [T2Space Y] in
/-- **The change of the deformed equations** under a slowly small variation. -/
private theorem seminorm_sub_le (W : testFields Y) :
    let hn := (contMDiff_direction he u hu hu0).continuous
    let D := (hessianMap he (fun t y => A t y - 2 * star (V t y).fst)
      (fun t y => φ t y + (V t y).snd) hu hu0 hA' hφ' + termMap hR') W -
        (hessianMap he A φ hu hu0 hA hφ + termMap hR) W
    meanSeminorm he (fun _ _ => .id) (fun _ hV => hV) D ≤ 5 * ρ ^ (τ - 1 / 2) * pathFour e W.1 ∧
      meanSeminorm he (slowValueMap he u (fun _ => v) k χ) (fun _ =>
        continuous_slowValueMap (v := fun _ => v) (hv.comp continuous_snd) h.continuous_plane
          h.continuous_cutoff hn) D ≤
            5 * (ρ ^ (τ - 1 / 2) * pathFour e (fastVariation he u (fun _ => v) k χ W.1) +
              ρ ^ (τ - 1) * pathFour e W.1) := by
  intro hn D
  have hv' : Continuous fun p : ℝ × Y => v p.2 := hv.comp continuous_snd
  obtain ⟨h1, h2⟩ := h.pathMean_shiftTerm_le hu hu0 (v := fun _ => v) hv' (fun _ => hv1) hV hVs W
  obtain ⟨E, hE⟩ : ∃ E, E = hessianMap he (fun t y => A t y - 2 * star (V t y).fst)
    (fun t y => φ t y + (V t y).snd) hu hu0 hA' hφ' W - hessianMap he A φ hu hu0 hA hφ W := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = termMap hR' W - termMap hR W := ⟨_, rfl⟩
  have hD : D = E + T := by
    rw [hE, hT]
    exact add_sub_add_comm _ _ _ _
  have h3 (t : ℝ) (y : Y) : shiftTerm (direction he u y) (V t y) (W.1 t y) = E.1 t y := by
    rw [hE]
    exact (hessianMap_sub_apply hu hu0 hA hφ hA' hφ' W t y).symm
  have h4 := pathMean_subtracted_sub_le (Z := Z) (δ := δ) h hv hv1 hu hu0 hθ hV hVs
    (isTestField_coe W).isCompactPath
  have h5 (t : ℝ) (y : Y) : subtracted he u v Z (fun t y => φ t y + (V t y).snd) θ δ t y (W.1 t y) -
      subtracted he u v Z φ θ δ t y (W.1 t y) = T.1 t y := by
    rw [hT]
    rfl
  simp only [h3, h5] at h1 h2 h4
  have h6 : 0 ≤ pathFour e W.1 := Real.sqrt_nonneg _
  rw [hD]
  constructor
  · refine (map_add_le_add _ _ _).trans ((add_le_add h1 h4).trans ?_)
    have h7 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hρ
      (by linarith : τ - 1 ≤ τ - 1 / 2)) h6
    linarith
  · refine (map_add_le_add _ _ _).trans ((add_le_add h2 ((h.pathMean_slowValue_le hu0
      (v := fun _ => v) (fun _ => hv1) (isTestField_coe T).isCompactPath).trans h4)).trans ?_)
    have h7 : 0 ≤ ρ ^ (τ - 1 / 2) * pathFour e (fastVariation he u (fun _ => v) k χ W.1) :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith

include hA hφ hA' hφ' hR hR'

/-- Solutions of the equations with further unknowns and equations after a slowly small
variation. -/
private theorem exists_isTestField_add {m n : ℕ} {β β' : Fin m → testFields Y}
    {η η' : Fin n → testFields Y}
    {X : Matrix (Fin n) (Fin m) ℝ} {C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hCD : C * D ≤ ρ ^ (3 * τ - 1 / 2)) (hτ : 0 ≤ τ) (hz : 800 ≤ ρ ^ (3 * τ))
    (hz' : 10 * C ^ 4 * ρ ^ τ ≤ ρ ^ (3 * τ)) (hw : (ρ ^ (3 * τ)) ^ 8 ≤ ρ ^ (1 / 8 : ℝ))
    (hB : ∃ B, ∀ t y, ‖A t y‖ ≤ B ∧ ‖φ t y‖ ≤ B)
    (hRC : ∀ t y V, ‖subtracted he u v Z φ θ δ t y V‖ ≤ C * ‖V‖)
    (hZ : ∀ y V W, ⟪Z y V, W⟫ = ⟪V, Z y W⟫) (hm : m ≤ C) (hn : n ≤ C)
    (hβ : ∀ i, pathMean e (β i).1 ≤ C) (hη : ∀ k, pathMean e (η k).1 ≤ C)
    (hβ' : ∀ i, pathMean e (β' i - β i).1 ≤ D) (hη' : ∀ k, pathMean e (η' k - η k).1 ≤ D)
    (hU : ∀ U, IsTestField Set.univ U → ∀ r, pathMean e U + ‖r‖ ≤ C * (pathMean e (fun t y =>
      pathHessian he u (-1) A φ U t y + subtracted he u v Z φ θ δ t y (U t y) +
        ∑ k, r k • (η k).1 t y) + ‖(fun i => ∫ p : ℝ × Y, ⟪(β i).1 p.1 p.2, U p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) + r ᵥ* X‖))
    (F : ℝ → Y → SpinorPair) (y : Fin n → ℝ) (ε : ℝ) (hF : IsTestField Set.univ F) (hε : 0 < ε) :
    ∃ (W : ℝ → Y → SpinorPair) (s : Fin m → ℝ), IsTestField Set.univ W ∧
      pathMean e W + ‖s‖ ≤ 3 * (ρ ^ (3 * τ)) ^ 8 * (pathMean e F + ‖y‖) ∧
      pathMean e (fun t y => pathHessian he u 1 (fun t y => A t y - 2 * star (V t y).fst)
        (fun t y => φ t y + (V t y).snd) W t y + subtracted he u v Z
          (fun t y => φ t y + (V t y).snd) θ δ t y (W t y) + ∑ i, s i • (β' i).1 t y - F t y) ≤ ε ∧
      ‖(fun k => ∫ p : ℝ × Y, ⟪(η' k).1 p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        X *ᵥ s - y‖ ≤ ε := by
  let hN := (contMDiff_direction he u hu hu0).continuous
  let a := meanSeminorm he (fun _ _ => .id) fun _ hV => hV
  let S := meanSeminorm he (slowValueMap he u (fun _ => v) k χ) fun _ => continuous_slowValueMap
    (v := fun _ => v) (hv.comp continuous_snd) h.continuous_plane h.continuous_cutoff hN
  let p := fourSeminorm he (fun _ _ => .id) fun _ hV => hV
  let q := fourSeminorm he (fastMap he u (fun _ => v) k χ) fun _ => continuous_fastMap
    (v := fun _ => v) (hv.comp continuous_snd) h.continuous_plane h.continuous_cutoff hN
  have h1 := h.isSlowlyOnto_borderedMap (v := fun _ => v) hu hu0 hA hφ hR (X := X)
    (hv.comp continuous_snd) hρ hτ hB hC hRC (fun t y => inner_subtracted hZ) hm hn hβ hη hU hz'
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hw4 : ρ ^ (3 * τ) / (ρ ^ (1 / 8 : ℝ)) ^ 4 = ρ ^ (3 * τ - 1 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
    norm_num
  have hw8 : ρ ^ (3 * τ) / (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ ^ (3 * τ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
    norm_num
  have hS (F : testFields Y) : S F ≤ a F := h.pathMean_slowValue_le hu0 (v := fun _ => v)
    (fun _ => hv1) (isTestField_coe F).isCompactPath
  have h2 (W : testFields Y) := seminorm_sub_le h hv hv1 hu hu0 hθ hρ hV hVs hA hφ hA' hφ' hR hR' W
  have h3 (T : Seminorm ℝ (testFields Y)) (x : testFields Y × (Fin m → ℝ)) (hT : ∀ V, T V ≤ a V) :=
    borderSeminorm_borderedMap_sub_le (X := X) (hu := hu) (hu0 := hu0) (hA := hA) (hφ := hφ)
      (hR := hR) (A' := fun t y => A t y - 2 * star (V t y).fst) (hA' := hA')
      (φ' := fun t y => φ t y + (V t y).snd) (hφ' := hφ') (hR' := hR') hm hD hβ' hη' T x hT
  have h4 (x : testFields Y × (Fin m → ℝ)) :
      C * D * ‖x.2‖ + D * a x.1 ≤ ρ ^ (3 * τ - 1 / 2) * (‖x.2‖ + a x.1) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hCD (norm_nonneg _)) (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left hD hC).trans hCD) (apply_nonneg a _))
  have h5 (W : testFields Y) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hρ
    (by linarith : τ - 1 / 2 ≤ 3 * τ - 1 / 2)) (apply_nonneg p W)
  have h6 (W : testFields Y) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hρ
    (by linarith : τ - 1 / 2 ≤ 3 * τ - 1 / 2)) (apply_nonneg q W)
  have h7 (W : testFields Y) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hρ
    (by linarith : τ - 1 ≤ 3 * τ - 1)) (apply_nonneg p W)
  have h8 := isSlowlyOnto_of_borderSeminorm_sub_le (a := a) (s := S) (p := p) (q := q) h1 hz hw hS
    (fun x => by
      rw [hw4, mul_add]
      refine (h3 a x fun _ => le_rfl).trans (add_le_add ((h2 x.1).1.trans ?_) (h4 x))
      exact (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left (h5 x.1) (by norm_num)).trans_eq
        (mul_left_comm _ _ _)))
    fun x => by
      rw [hw4, hw8]
      refine (h3 S x hS).trans (add_le_add ((h2 x.1).2.trans ?_) (h4 x))
      exact mul_le_mul_of_nonneg_left (add_le_add (h6 x.1) (h7 x.1)) (by norm_num)
  exact exists_isTestField_of_isSlowlyOnto h8 (one_le_pow₀ (by linarith)) (Real.one_le_rpow hρ
    (by norm_num)) (fun x => add_le_add_left (hS x.1) _) F y ε hF hε

end

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hu hu0 hv hv1

/-- **The equations with further unknowns and equations are onto** at nearby fields. -/
theorem exists_isTestField_deformedHessian : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∀ K : ℝ,
    ∃ ρ₀ : ℝ, ∀ (ρ r : ℝ) (m : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair) (θ : ℝ → ℝ) (δ : ℝ) (b : FunctionBorder Y)
      (X : Matrix (Fin b.n) (Fin b.m) ℝ), ρ₀ ≤ ρ → ρ ^ 2 ≤ K * r →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      (∃ B, ∀ t y, ‖A t y‖ ≤ B) →
      (∀ t y, ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧ ‖betaPart (v y) (direction he u y) (φ t y)‖ ≤ K) →
      IsUniformlyOnto he u (fun _ => v) m τ ρ χ A φ → IsSlowlySmall he u (fun _ => v) m τ ρ χ V →
      ContDiff ℝ ∞ θ → (∀ t, θ t ∈ Set.Icc 0 1) → |δ| ≤ K → b.m ≤ K → b.n ≤ K →
      b.IsBounded e Set.univ K →
      (∀ h ∈ Set.range b.unknown ∪ Set.range b.equation, pathMean e (borderField r φ h) ≤ K) →
      (∀ (U : ℝ → Y → SpinorPair) (x : Fin b.n → ℝ), IsTestField Set.univ U →
        pathMean e U + ‖x‖ ≤ K * (pathMean e (fun t y =>
          deformedHessian he u (fun _ => v) (-1) A φ θ δ U t y +
            ∑ j, x j • borderField r φ (b.equation j) t y) +
          ‖fun i => ∫ p : ℝ × Y, ⟪U p.1 p.2, borderField r φ (b.unknown i) p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) + X.vecMul x i‖)) →
      let A' t y := A t y - 2 * star (V t y).fst
      let φ' t y := φ t y + (V t y).snd
      ∀ (F : ℝ → Y → SpinorPair) (y : Fin b.n → ℝ) (ε : ℝ), IsTestField Set.univ F → 0 < ε →
        ∃ (W : ℝ → Y → SpinorPair) (s : Fin b.m → ℝ), IsTestField Set.univ W ∧
          pathMean e W + ‖s‖ ≤ ρ ^ (N * τ) * (pathMean e F + ‖y‖) ∧
          pathMean e (fun t y => deformedHessian he u (fun _ => v) 1 A' φ' θ δ W t y +
            ∑ i, s i • borderField r φ' (b.unknown i) t y - F t y) ≤ ε ∧
          ‖(fun j => ∫ p : ℝ × Y, ⟪W p.1 p.2, borderField r φ' (b.equation j) p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) + X.mulVec s j) - y‖ ≤ ε := by
  obtain ⟨Z, hZ, hZs, -, hZe⟩ := exists_antilinearTerm_eq (he := he) hu hu0 hv hv1
  obtain ⟨Q, hQ⟩ := IsCompact.exists_bound_of_continuousOn (E := SpinorPair →L[ℝ] SpinorPair)
    isCompact_univ hZ.continuous.continuousOn
  obtain ⟨C₀, hC₀, hC⟩ := exists_pathMean_borderField_sub_le he
  refine ⟨200, by norm_num, fun τ hτ hNτ K => ?_⟩
  obtain ⟨C, hCe⟩ : ∃ C, C = |Q| + 2 * |K| + 1 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 800 + 10 * C ^ 4 + C₀ * C ^ 4 := ⟨_, rfl⟩
  refine ⟨Λ ^ (1 / τ), ?_⟩
  intro ρ r m χ A φ V θ δ b X hρ hρr hA hφ hV ⟨B, hB⟩ hφ1 h hVs hθ hθ1 hδ hm hn hb hbm hU A' φ' F y
    ε hF hε
  have hC1 : 1 ≤ C := by linarith [abs_nonneg Q, abs_nonneg K]
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC1
  have hΛ1 : 1 ≤ Λ := by linarith [mul_nonneg hC₀ (zero_le_one.trans hC4)]
  have hρ1 : 1 ≤ ρ := (Real.one_le_rpow hΛ1 (by positivity)).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hρΛ : Λ ≤ ρ ^ τ := by
    have h1 := Real.rpow_le_rpow (by positivity) hρ hτ.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hτ.ne', Real.rpow_one] at h1
  have hKC : K ≤ C := by linarith [abs_nonneg Q, le_abs_self K]
  have hr : ρ ^ 2 ≤ C * r := hρr.trans (mul_le_mul_of_nonneg_right hKC (pos_of_mul_pos_right
    ((pow_pos hρ0 2).trans_le hρr) (b.m.cast_nonneg.trans hm)).le)
  have hR := contMDiff_subtracted (he := he) (δ := δ) hZ hu hu0 hv hφ hθ
  have hA'c : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2 :=
    contMDiff_sub_two_mul_star_fst hA hV
  have hφ'c : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2 :=
    contMDiff_add_snd hφ hV
  have hR' := contMDiff_subtracted (he := he) (δ := δ) hZ hu hu0 hv hφ'c hθ
  have hb1 (i : Fin b.m) := hb _ (.inl ⟨i, rfl⟩)
  have hb2 (k : Fin b.n) := hb _ (.inr ⟨k, rfl⟩)
  have hRC (t : ℝ) (y : Y) (V : SpinorPair) : ‖subtracted he u v Z φ θ δ t y V‖ ≤ C * ‖V‖ := by
    refine (norm_subtracted_le (hu0 y) (hθ1 t) ((hQ y trivial).trans (le_abs_self Q)) V).trans ?_
    gcongr
    linarith [(hφ1 t y).2, le_abs_self K]
  have hE (s : ℝ) {A φ : ℝ → Y → ℍ[ℝ]} {W : ℝ → Y → SpinorPair} (hW : IsTestField Set.univ W)
      (t : ℝ) (y : Y) : deformedHessian he u (fun _ => v) s A φ θ δ W t y =
        pathHessian he u s A φ W t y + subtracted he u v Z φ θ δ t y (W t y) := by
    rw [deformedHessian, hZe s A φ W (t, y) (hW.1.mdifferentiableAt (by simp)), sub_eq_add_neg,
      ← neg_smul]
    rfl
  simp only [real_inner_comm (borderField _ _ _ _ _)] at hU ⊢
  obtain ⟨p1, p2, p3, p4⟩ := rpow_bounds hρ1 hτ.le hNτ
    (by linarith [mul_nonneg hC₀ (zero_le_one.trans hC4)]) hρΛ
  obtain ⟨D, hD⟩ : ∃ D, D = C₀ * C ^ 3 * ρ ^ (2 * τ - 1 / 2) := ⟨_, rfl⟩
  have hbD (h' : ℝ → Y → ℍ[ℝ]) (hh : h' ∈ Set.range b.unknown ∪ Set.range b.equation) :
      pathMean e (fun t y => borderField r φ' h' t y - borderField r φ h' t y) ≤ D := by
    obtain ⟨h3, h4, a, h5⟩ := hb h' hh
    exact hD ▸ hC C τ ρ r a φ h' V hC1 hρ1 hτ.le hr hφ.continuous h3.1.continuous hV.continuous
      (fun t y => (hφ1 t y).1) (fun s => (hVs s).1) (fun t y => (h4 t y 0).1.trans hKC)
      fun t y h6 => ⟨(h5 t y h6).1, (h5 t y h6).2.trans (add_le_add_right hKC a)⟩
  obtain ⟨W, s, hW, h3, h4, h5⟩ := exists_isTestField_add h hv.continuous hv1 hu hu0 hθ1 hρ1
    hV.continuous hVs hA hφ hA'c hφ'c hR hR'
    (β := fun i => ⟨_, isTestField_borderField r hφ (hb1 i).1⟩)
    (β' := fun i => ⟨_, isTestField_borderField r hφ'c (hb1 i).1⟩)
    (η := fun k => ⟨_, isTestField_borderField r hφ (hb2 k).1⟩)
    (η' := fun k => ⟨_, isTestField_borderField r hφ'c (hb2 k).1⟩) (X := X) (D := D)
    hC1 (by rw [hD]; positivity) (by
      have h3 : C₀ * C ^ 4 ≤ ρ ^ τ := by linarith
      calc C * D = C₀ * C ^ 4 * ρ ^ (2 * τ - 1 / 2) := by
            rw [hD]
            ring
        _ ≤ ρ ^ τ * ρ ^ (2 * τ - 1 / 2) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add hρ0]
          congr 1
          ring) hτ.le p1 ((mul_le_mul_of_nonneg_right (by
            linarith [mul_nonneg hC₀ (zero_le_one.trans hC4)]) (by positivity)).trans p2) p3
    ⟨max B (ρ ^ (1 + τ)), fun t y => ⟨(hB t y).trans (le_max_left _ _),
      (hφ1 t y).1.trans (le_max_right _ _)⟩⟩ hRC hZs (hm.trans hKC) (hn.trans hKC)
    (fun i => (hbm _ (.inl ⟨i, rfl⟩)).trans hKC) (fun k => (hbm _ (.inr ⟨k, rfl⟩)).trans hKC)
    (fun i => hbD _ (.inl ⟨i, rfl⟩)) (fun k => hbD _ (.inr ⟨k, rfl⟩)) (fun U hU1 x => by
      have h3 := (hU U x hU1).trans (mul_le_mul_of_nonneg_right hKC (add_nonneg (pathMean_nonneg _)
        (norm_nonneg _)))
      simp only [hE (-1) hU1] at h3
      exact h3) F y ε hF hε
  refine ⟨W, s, hW, h3.trans (mul_le_mul_of_nonneg_right p4 (add_nonneg (pathMean_nonneg _)
    (norm_nonneg _))), ?_, h5⟩
  simp only [hE 1 hW]
  exact h4

end SeibergWitten.VortexSurface
