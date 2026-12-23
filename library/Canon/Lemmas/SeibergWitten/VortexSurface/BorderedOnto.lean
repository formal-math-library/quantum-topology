/-
The deformed linearised Seiberg-Witten equations after small changes and gauge transformations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderChange
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine
import Canon.Lemmas.SeibergWitten.VortexSurface.TestSpace
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnVariation

/-!
# Deformed equations that can be solved up to small errors

The deformed linearised Seiberg-Witten equations at a pair, with further unknowns and equations, can
be solved up to small errors. This is true for pairs nearby, with larger solutions, and for pairs in
another gauge.

## Main results

* `SeibergWitten.VortexSurface.deformedHessian_turnVariation`: the equations in another gauge.
* `SeibergWitten.VortexSurface.IsBorderedOnto.change`: small changes of the pair.
* `SeibergWitten.VortexSurface.IsBorderedOnto.turn`: gauge transformations of the pair.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Equations that can be solved up to small errors**, after a small change. -/
private theorem exists_le_of_sub_le {S T : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup T]
    [Module ℝ T] {a : Seminorm ℝ S} {b : Seminorm ℝ T} {L L' : S → T} {K c : ℝ}
    (h : ∀ F, ∀ ε > 0, ∃ x, a x ≤ K * b F ∧ b (L x - F) ≤ ε) (hc : 0 ≤ c)
    (hL : ∀ x, b (L' x - L x) ≤ c * a x) (hL' : ∀ x x', L' (x + x') = L' x + L' x')
    (hK : 4 * (K * c) ≤ 1) (F : T) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, a x ≤ 2 * K * b F ∧ b (L' x - F) ≤ ε := by
  have h0 (x : S) (F : T) : b (L' x - F) ≤ c * a x + b (L x - F) := by
    rw [← sub_add_sub_cancel (L' x) (L x) F]
    exact (map_add_le_add b _ _).trans (add_le_add_left (hL x) _)
  obtain hF | hF := (apply_nonneg b F).eq_or_lt
  · obtain ⟨x, h1, h2⟩ := h F ε hε
    rw [← hF, mul_zero] at h1 ⊢
    exact ⟨x, h1, (h0 x F).trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hc h1])⟩
  have hK0 : 0 ≤ K := by
    obtain ⟨x, h1, -⟩ := h F 1 one_pos
    exact nonneg_of_mul_nonneg_left ((apply_nonneg a x).trans h1) hF
  have h1 (n : ℕ) : ∀ m > 0, ∀ F, b F ≤ m →
      ∃ x, a x ≤ (2 - 2 * (1 / 2) ^ n) * K * m ∧ b (L' x - F) ≤ (1 / 2) ^ n * m := by
    induction n with
    | zero =>
      intro m hm F hF
      have h1 : L' 0 = 0 := by simpa using hL' 0 0
      exact ⟨0, by simp, by simpa [h1, map_neg_eq_map] using hF⟩
    | succ n ih =>
      intro m hm F hF
      obtain ⟨x, h1, h2⟩ := h F (m / 4) (by positivity)
      have h3 : a x ≤ K * m := h1.trans (mul_le_mul_of_nonneg_left hF hK0)
      have h4 : b (F - L' x) ≤ m / 2 := by
        rw [map_sub_rev]
        refine (h0 x F).trans ?_
        have h5 := mul_le_mul_of_nonneg_left h3 hc
        have h6 := mul_le_mul_of_nonneg_right hK hm.le
        linarith
      obtain ⟨x', h5, h6⟩ := ih (m / 2) (half_pos hm) _ h4
      refine ⟨x + x', (map_add_le_add a x x').trans ?_, ?_⟩
      · rw [pow_succ]
        linarith
      · rw [hL', show L' x + L' x' - F = L' x' - (F - L' x) by abel, pow_succ]
        linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hF) one_half_lt_one
  obtain ⟨x, h2, h3⟩ := h1 n _ hF F le_rfl
  refine ⟨x, h2.trans ?_, h3.trans ((le_div_iff₀ hF).1 hn.le)⟩
  have h4 : 0 ≤ (1 / 2 : ℝ) ^ n * (K * b F) := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {δ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → ℝ}

include hu hu0 hv

/-- **The deformed equations** in another gauge. -/
theorem deformedHessian_turnVariation {Ω : Set (ℝ × Y)} {V : ℝ → Y → SpinorPair}
    (hV : IsTestField Ω V) {γ : ℝ → Y → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => γ p.1 p.2) (s t : ℝ) (y : Y) :
    deformedHessian he u (fun _ => v) s (fun t y => A t y - 2 * pathGradient e γ t y)
      (fun t y => spinorSMul (direction he u y) (Complex.exp (γ t y * Complex.I)) (φ t y)) θ δ
      (turnVariation he u γ V) t y =
        turnVariation he u γ (deformedHessian he u (fun _ => v) s A φ θ δ V) t y := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Y → SpinorPair →ₗ[ℝ] SpinorPair,
      ∀ U t y, turnVariation he u γ U t y = P t y (U t y) :=
    ⟨fun t y => { toFun V := WithLp.toLp 2 (V.fst, spinorSMul (direction he u y)
                    (Complex.exp (γ t y * Complex.I)) V.snd)
                  map_add' V W := turnVariation_add (V := fun _ _ => V) (W := fun _ _ => W)
                  map_smul' c V := turnVariation_smul (V := fun _ _ => V) c }, fun _ _ _ => rfl⟩
  have h1 (t : ℝ) (y : Y) (V : SpinorPair) : turnPair (v y) (direction he u y) (P t y V) =
      P t y (turnPair (v y) (direction he u y) V) := by
    rw [← hP (fun _ _ => V), ← hP (fun _ _ => turnPair (v y) (direction he u y) V)]
    have h1 (n : Fin 3 → ℝ) (z : ℂ) : Commute (imQ n) ((z.re : ℍ[ℝ]) - z.im • imQ n) :=
      (Quaternion.coe_commute _ _).symm.sub_right ((Commute.refl _).smul_right _)
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    exact (mul_assoc _ _ _).trans ((congrArg (V.snd * ·) (h1 _ _).eq.symm).trans
      (mul_assoc _ _ _).symm)
  have h2 (t : ℝ) (y : Y) (V : SpinorPair) : (WithLp.toLp 2 (0, δ • (P t y V).snd) : SpinorPair) =
      P t y (WithLp.toLp 2 (0, δ • V.snd)) := by
    rw [← hP (fun _ _ => V), ← hP (fun _ _ => WithLp.toLp 2 (0, δ • V.snd))]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (smul_mul_assoc _ _ _).symm)
  have h3 : (fun s' z => turnPair (v z) (direction he u z) (turnVariation he u γ V s' z)) =
      turnVariation he u γ fun s' z => turnPair (v z) (direction he u z) (V s' z) :=
    funext fun t => funext fun y => by rw [hP, hP, h1]
  simp only [deformedHessian, antilinearTerm, h3]
  rw [pathHessian_turnVariation hu0 hu hγ hV, pathHessian_turnVariation hu0 hu hγ
    (isTestField_turnPair (he := he) hu hu0 hv hV)]
  simp only [hP, h1, h2, deformedHessian, antilinearTerm, map_add, map_sub, map_smul]

/-- The values of the deformed equations on test fields. -/
theorem IsTestField.deformedHessian
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hθ : ContDiff ℝ ∞ θ) {Ω : Set (ℝ × Y)} {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V)
    (s : ℝ) : IsTestField Ω (deformedHessian he u (fun _ => v) s A φ θ δ V) := by
  have h1 {f : ℝ → Y → SpinorPair} (hf : IsTestField Ω f) : IsTestField Ω fun t y => θ t • f t y :=
    hf.of_eq_zero ((hθ.contMDiff.comp contMDiff_fst).smul hf.1) fun t y h => by rw [h, smul_zero]
  have h2 := hV.pathHessian (he := he) hu hu0 hA hφ s
  have h3 := isTestField_turnPair (he := he) hu hu0 hv
    ((isTestField_turnPair (he := he) hu hu0 hv hV).pathHessian (he := he) hu hu0 hA hφ s)
  have h4 : IsTestField Ω fun t y => (WithLp.toLp 2 (0, δ • (V t y).snd) : SpinorPair) :=
    hV.of_eq_zero ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_const.prodMk_space ((δ • WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1)))
      fun t y h => by simp [h]
  convert ((h2.sub (h1 (h2.smul (1 / 2)))).sub (h1 (h3.smul (1 / 2)))).sub (h1 h4) using 3
  rw [VortexSurface.deformedHessian, antilinearTerm]
  module

variable (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hv1

/-- The deformed equations are linear. -/
theorem deformedHessian_add {V W : ℝ → Y → SpinorPair} {s t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => W p.1 p.2)
      (t, y)) :
    deformedHessian he u (fun _ => v) s A φ θ δ (fun t y => V t y + W t y) t y =
      deformedHessian he u (fun _ => v) s A φ θ δ V t y +
        deformedHessian he u (fun _ => v) s A φ θ δ W t y := by
  obtain ⟨Z, -, -, h⟩ := exists_deformedHessian_eq (he := he) hu hu0 hv hv1
  have h1 : (WithLp.toLp 2 (0, δ • (V t y + W t y).snd) : SpinorPair) =
      WithLp.toLp 2 (0, δ • (V t y).snd) + WithLp.toLp 2 (0, δ • (W t y).snd) :=
    (WithLp.ofLp_injective 2) (Prod.ext (zero_add _).symm (smul_add _ _ _))
  rw [h s A φ θ δ V t y hV, h s A φ θ δ W t y hW, h s A φ θ δ _ t y (hV.add hW),
    pathHessian_add hV hW, map_add, map_add, h1]
  module

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {r K : ℝ}
  {φ₀ : ℝ → Y → ℍ[ℝ]} {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ}
  (h : IsBorderedOnto he u v r A φ φ₀ θ δ b X K)

include h

/-- **Small changes** of the pair. -/
theorem IsBorderedOnto.change
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₀ p.1 p.2)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, θ t ∈ Icc 0 1)
    (hb : ∀ i, IsTestField univ (b.unknown i)) (hb' : ∀ i, IsTestField univ (b.equation i))
    {A' φ' : ℝ → Y → ℍ[ℝ]} {η : ℝ}
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hη : ∀ t y, ‖A' t y - A t y‖ ≤ η ∧ ‖φ' t y - φ t y‖ ≤ η) (hK : 100 * K * η ≤ 1) :
    IsBorderedOnto he u v r A' φ' φ₀ θ δ b X (2 * K) := by
  intro F y ε hF hε
  have hβ (x : Fin b.m → ℝ) :
      IsTestField univ fun t y => ∑ i, x i • borderField r φ₀ (b.unknown i) t y :=
    .sum fun i => (isTestField_borderField r hφ₀ (hb i)).smul (x i)
  obtain ⟨R, hR⟩ : ∃ R : testFields Y × (Fin b.m → ℝ) → Fin b.n → ℝ, ∀ x j, R x j =
    ∫ p : ℝ × Y, ⟪x.1.1 p.1 p.2, borderField r φ₀ (b.equation j) p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) + X.mulVec x.2 j := ⟨_, fun _ _ => rfl⟩
  have hL {A φ : ℝ → Y → ℍ[ℝ]}
      (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
      (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
      ∃ L : testFields Y × (Fin b.m → ℝ) → testFields Y, ∀ x t y, (L x).1 t y =
        deformedHessian he u (fun _ => v) 1 A φ θ δ x.1.1 t y +
          ∑ i, x.2 i • borderField r φ₀ (b.unknown i) t y :=
    ⟨fun x => ⟨_, (testFields Y).add_mem
      ((isTestField_coe x.1).deformedHessian hu hu0 hv hA hφ hθ 1) (hβ x.2)⟩, fun _ _ _ => rfl⟩
  obtain ⟨L', hL'⟩ := hL hA' hφ'
  obtain ⟨L, hL⟩ := hL hA hφ
  let a := meanSeminorm he (fun _ _ => .id) fun _ hV => hV
  have ha (n : ℕ) (x : testFields Y × (Fin n → ℝ)) :
      borderSeminorm a n x = pathMean e x.1.1 + ‖x.2‖ := rfl
  have hs (V W : testFields Y) : pathMean e (V - W).1 = pathMean e fun t y => V.1 t y - W.1 t y :=
    rfl
  have h1 (F : testFields Y × (Fin b.n → ℝ)) (ε : ℝ) (hε : ε > 0) :
      ∃ x, borderSeminorm a b.m x ≤ K * borderSeminorm a b.n F ∧
        borderSeminorm a b.n ((L x, R x) - F) ≤ ε := by
    obtain ⟨W, s, hW, h1, h2, h3⟩ := h F.1.1 F.2 (ε / 2) (isTestField_coe F.1) (half_pos hε)
    refine ⟨(⟨W, hW⟩, s), h1, ?_⟩
    rw [ha, Prod.fst_sub, Prod.snd_sub, hs]
    simp only [hL]
    simp only [← hR (⟨W, hW⟩, s)] at h3
    exact (add_le_add h2 h3).trans_eq (add_halves ε)
  have h2 (x : testFields Y × (Fin b.m → ℝ)) :
      borderSeminorm a b.n ((L' x, R x) - (L x, R x)) ≤ 3 * max η 0 * borderSeminorm a b.m x := by
    rw [ha, ha, Prod.fst_sub, Prod.snd_sub, hs]
    simp only [hL, hL', add_sub_add_right_eq_sub, sub_self, norm_zero, add_zero]
    refine ((isTestField_coe x.1).isCompactPath.pathMean_le_mul he (by positivity)
      fun t y => ?_).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
        (by positivity))
    refine (norm_deformedHessian_sub_le hu hu0 hv hv1 (.inl rfl) (hθ' t)
      ((isTestField_coe x.1).1.mdifferentiableAt (by simp))).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [(hη t y).1, (hη t y).2, le_max_left η 0]
  have h3 (x x' : testFields Y × (Fin b.m → ℝ)) :
      (L' (x + x'), R (x + x')) = (L' x, R x) + (L' x', R x') := by
    refine Prod.ext (Subtype.ext (funext fun t => funext fun y => ?_)) (funext fun j => ?_)
    · refine (hL' _ t y).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hL' x t y) (hL' x' t y)).symm)
      have h3 := deformedHessian_add (he := he) (s := 1) (δ := δ) (A := A') (φ := φ') (θ := θ) hu
        hu0 hv hv1 ((isTestField_coe x.1).1.mdifferentiableAt (x := (t, y)) (by simp))
        ((isTestField_coe x'.1).1.mdifferentiableAt (by simp))
      refine (congrArg₂ (· + ·) h3 (Finset.sum_congr rfl fun i _ => add_smul (x.2 i) (x'.2 i)
        _)).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_add_add_comm _ _ _ _
    · refine (hR _ j).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hR x j) (hR x' j)).symm)
      have hc := (isTestField_borderField r hφ₀ (hb' j)).isCompactPath
      have h3 := integral_add ((isTestField_coe x.1).isCompactPath.integrable_inner he hc)
        ((isTestField_coe x'.1).isCompactPath.integrable_inner he hc)
      simp only [← inner_add_left] at h3
      refine (congrArg₂ (· + ·) h3 (congrFun (X.mulVec_add x.2 x'.2) j)).trans ?_
      exact add_add_add_comm _ _ _ _
  have h4 : 4 * (K * (3 * max η 0)) ≤ 1 := by
    obtain h | h := le_total η 0
    · rw [max_eq_right h]
      norm_num
    · rw [max_eq_left h]
      linarith
  obtain ⟨x, h5, h6⟩ := exists_le_of_sub_le h1 (by positivity) h2 h3 h4 (⟨F, hF⟩, y) hε
  rw [ha, Prod.fst_sub, Prod.snd_sub, hs] at h6
  simp only [hL'] at h6
  refine ⟨x.1.1, x.2, isTestField_coe x.1, h5, (le_add_of_nonneg_right (norm_nonneg _)).trans h6,
    ?_⟩
  simp only [← hR]
  exact (le_add_of_nonneg_left (pathMean_nonneg _)).trans h6

omit hv1 [CompactSpace Y] in
/-- **Gauge transformations** of the pair. -/
theorem IsBorderedOnto.turn {γ : ℝ → Y → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => γ p.1 p.2) :
    IsBorderedOnto he u v r (fun t y => A t y - 2 * pathGradient e γ t y)
      (fun t y => spinorSMul (direction he u y) (Complex.exp (γ t y * Complex.I)) (φ t y)) φ₀ θ δ b
        X K := by
  intro F y ε hF hε
  have hN (γ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair) :
      pathMean e (turnVariation he u γ V) = pathMean e V := by
    simp only [pathMean, norm_turnVariation hu0]
  obtain ⟨W, s, hW, h1, h2, h3⟩ := h _ y ε (hF.turnVariation (he := he) (θ := fun t y => -γ t y) hu0
    hu (contDiff_neg.comp_contMDiff hγ)) hε
  rw [hN] at h1
  refine ⟨turnVariation he u γ W, s, hW.turnVariation hu0 hu hγ, by rwa [hN], ?_, ?_⟩
  · refine ((congrArg (pathMean e) (funext fun t => funext fun y => ?_)).trans (hN γ _)).trans_le h2
    have h4 : (∑ i, s i • borderField r φ₀ (b.unknown i) t y).snd = 0 :=
      (map_sum (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]) _ _).trans (Finset.sum_eq_zero fun i _ =>
        smul_zero (s i))
    have h5 : turnVariation he u γ (fun t y => ∑ i, s i • borderField r φ₀ (b.unknown i) t y) t y =
        ∑ i, s i • borderField r φ₀ (b.unknown i) t y :=
      WithLp.ofLp_injective 2 (Prod.ext rfl ((congrArg (spinorSMul _ _) h4).trans
        ((zero_mul _).trans h4.symm)))
    rw [deformedHessian_turnVariation hu hu0 hv hW hγ, turnVariation_sub, turnVariation_add, h5,
      turnVariation_turnVariation_neg hu0]
  · convert h3 using 7 with j p
    simp [turnVariation, borderField, WithLp.prod_inner_apply]

end SeibergWitten.VortexSurface
