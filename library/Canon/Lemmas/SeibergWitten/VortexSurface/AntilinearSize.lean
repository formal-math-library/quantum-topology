/-
The size of the part of the linearised Seiberg-Witten equations that is not complex linear, near a
curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.AntilinearModes
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationParts
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The terms that are not complex linear, near a curve

The linearised Seiberg-Witten equations are complex linear up to terms of order zero. At vortices
along a curve, these terms are bounded by their values on the curve, up to terms which are small in
terms of the variation and of its image under the linearised equations.

## Main results

* `SeibergWitten.VortexSurface.antilinearTerm_eq_of_dotProduct_self`: the terms at a point where
  `w` is a unit vector.
* `SeibergWitten.VortexSurface.exists_norm_antilinearTerm_le_of_dotProduct_self`: their size.
* `SeibergWitten.VortexSurface.IsTransverseSection.exists_norm_sub_foot_le`: functions with bounded
  derivatives on normal discs.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_antilinearTerm_le`: the terms near
  the curve.
-/

open Manifold FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section Point

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **The terms that are not complex linear**, at a point where `w` is a unit vector. -/
theorem antilinearTerm_eq_of_dotProduct_self
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    {t : ℝ} {y : Y} (hw1 : w t y ⬝ᵥ w t y = 1) (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
    {V : ℝ → Y → SpinorPair} (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => V p.1 p.2) (t, y)) :
    antilinearTerm he u w s A φ V t y = geometryTerm he s w t y (V t y) + massTerm
      (betaPart (w t y) (direction he u y) (φ t y) * imQ (direction he u y)) (V t y) := by
  have h1 := antilinearTerm_eq (he := he) (v := fun _ _ => w t y) contMDiff_const
    (fun _ _ => hw1) hu hu0 s A φ hV
  have hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => imQ (w p.1 p.2))
      (t, y) := (imQCLM.contMDiff.comp hw).mdifferentiable (by simp) _
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => (V p.1 p.2).snd * imQ (direction he u p.2)) (t, y) :=
    MDifferentiableAt.mul ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV)
      (((imQCLM.contMDiff.comp (contMDiff_direction he u hu hu0)).comp
        contMDiff_snd).mdifferentiable (by simp) _)
  have e1 {g : ℝ → Y → ℍ[ℝ]} (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => g p.1 p.2) (t, y)) := fst_pathHessian_mul (he := he) (u := u) (A := A)
    (φ := φ) (s := s) (w := fun t y => (V t y).snd * imQ (direction he u y)) hV hg hN
  have e2 {g : ℝ → Y → ℍ[ℝ]} (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => g p.1 p.2) (t, y)) := pathHessian_snd (he := he) (u := u) (A := A)
    (φ := φ) (s := s) (t := t) (y := y) (V := fun t y => WithLp.toLp 2 ((V t y).fst * g t y,
      (V t y).snd * imQ (direction he u y))) ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
        ℍ[ℝ]).symm.differentiableAt.comp_mdifferentiableAt ((MDifferentiableAt.mul
          ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV) hg).prodMk_space
            hN))
  refine pair_ext ?_ ?_
  · have h2 := congrArg WithLp.fst h1
    change (1 / 2 : ℝ) • ((pathHessian he u s A φ V t y).fst + (pathHessian he u s A φ (fun t y =>
      WithLp.toLp 2 ((V t y).fst * imQ (w t y), (V t y).snd * imQ (direction he u y))) t y).fst *
        imQ (w t y)) = (1 / 2 : ℝ) • (formDefect he s _ t y (V t y).fst * imQ (w t y)) + _
    change (1 / 2 : ℝ) • ((pathHessian he u s A φ V t y).fst + (pathHessian he u s A φ (fun t' z =>
      WithLp.toLp 2 ((V t' z).fst * imQ (w t y), (V t' z).snd * imQ (direction he u z))) t y).fst *
        imQ (w t y)) = (1 / 2 : ℝ) • (formDefect he s _ t y (V t y).fst * imQ (w t y)) + _ at h2
    rw [e1 (g := fun t y => imQ (w t y)) hW]
    rw [e1 (g := fun _ _ => imQ (w t y)) mdifferentiableAt_const] at h2
    linear_combination (norm := (simp only [add_mul]; module)) h2
  · have h2 (w) : (geometryTerm he s w t y (V t y)).snd = 0 := rfl
    exact Eq.trans (congrArg (fun x => (1 / 2 : ℝ) • ((pathHessian he u s A φ V t y).snd + x *
      imQ (direction he u y))) ((e2 (g := fun t y => imQ (w t y)) hW).trans
        (e2 (g := fun _ _ => imQ (w t y)) mdifferentiableAt_const).symm))
          ((congrArg WithLp.snd h1).trans (congrArg (· + _) ((h2 _).trans (h2 w).symm)))

/-- **The size of the terms that are not complex linear**, where `w` is a unit field. -/
theorem exists_norm_antilinearTerm_le_of_dotProduct_self [CompactSpace Y]
    (hw : HasBoundedDerivs e w) : ∃ C, 0 ≤ C ∧ ∀ (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y), |s| ≤ 1 → w t y ⬝ᵥ w t y = 1 →
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y) →
        ‖antilinearTerm he u w s A φ V t y‖ ≤
          (C + ‖betaPart (w t y) (direction he u y) (φ t y)‖) * ‖V t y‖ := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_formDefect_le (he := he) hu hu0
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_pathDeriv_le_of_forall (e := e)
    (f := fun t y => imQ (w t y)) (hw.comp he (Φ := imQ) imQCLM.contDiff).exists_norm_le
  refine ⟨C₁ * (1 + 4 * C₂), by positivity, fun s A φ V t y hs hw1 hV => ?_⟩
  have h3 : ‖formDefect he s (fun t y => imQ (w t y)) t y‖ ≤ C₁ * (1 + 4 * C₂) := by
    refine (h1 s (fun t y => imQ (w t y)) t y hs).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    have h4 (k : Fin 4) : ‖pathDeriv e (fun t y => imQ (w t y)) t y (unit k)‖ ≤ C₂ :=
      (h2 t y (unit k)).trans_eq (by
        rw [← unitBasis_apply, unitBasis.norm_eq_one, mul_one])
    rw [norm_imQ hw1, Fin.sum_univ_four]
    linarith [h4 0, h4 1, h4 2, h4 3]
  rw [antilinearTerm_eq_of_dotProduct_self hu hu0 hw.contMDiff hw1 s A φ hV, add_mul]
  refine norm_add_le_of_le ?_ ?_
  · change ‖WithLp.toLp 2 ((1 / 2 : ℝ) • (formDefect he s (fun t y => imQ (w t y)) t y (V t y).fst *
      imQ (w t y)), (0 : ℍ[ℝ]))‖ ≤ _
    rw [WithLp.norm_toLp_fst, norm_smul, norm_mul, norm_imQ hw1, mul_one]
    have h4 := (ContinuousLinearMap.le_of_opNorm_le _ h3 (V t y).fst).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ (V t y)) (by positivity))
    rw [Real.norm_of_nonneg one_half_pos.le]
    linarith [norm_nonneg (formDefect he s (fun t y => imQ (w t y)) t y (V t y).fst)]
  · rw [norm_massTerm, norm_mul, norm_imQ (hn1 y), mul_one]

end Point

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **Normal discs are small**: functions with bounded derivatives and values in a normed space
hardly change on them. -/
theorem IsTransverseSection.exists_norm_sub_foot_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hσ : IsTransverseSection he u v σ)
    (h : IsCurveSetting he u v Ω σ P B d foot R) {f : ℝ → Y → E} (hf : HasBoundedDerivs e f) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
      ‖f p.1 p.2 - f (foot p).1 (foot p).2‖ ≤ C * ‖σ p.1 p.2‖ := by
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap h.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := exists_norm_pathDeriv_le_of_forall hf.exists_norm_le
  obtain ⟨c, hc, hσc⟩ := hσ.exists_le
  refine ⟨K * C, by positivity, fun p hp => ?_⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (f p.1 p.2 - f (foot p).1 (foot p).2)
  have h1 := abs_sub_foot_le (G := fun t y => g (f t y)) (K := K) hσ.contMDiff hσ.imQ_mul
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) hn1 h.contMDiff h.dotProduct_self
    h.isRetraction hC0 hC hp ?_ fun q _ _ =>
      ⟨.of_forall (g.contMDiff.comp hf.contMDiff), fun x => ?_⟩
  · rwa [← map_sub, hgx, RCLike.ofReal_real_eq_id, id, abs_norm] at h1
  · refine mem_regularSet_of_normalVector (h.dotProduct_self (foot p).1 (foot p).2)
      (hn1 (foot p).2) fun w hw hw0 => ?_
    have h1 := hσc _ _ (by rwa [h.isRetraction.eq_zero p hp, norm_zero]) w hw
    rw [hw0, norm_zero] at h1
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc)
  · have h2 := pathDeriv_comp (e := e) (f := f) (g := g) (t := q.1) (y := q.2)
      (hf.contMDiff.mdifferentiableAt (by simp)) g.differentiableAt x
    rw [g.fderiv] at h2
    rw [h2, ← Real.norm_eq_abs]
    exact (g.le_of_opNorm_le hg _).trans ((one_mul _).trans_le (hK q.1 q.2 x))

/-- Where the function `θ` is not zero on the curve, the sum of the norms of `G` and `B` is bounded
by `c`. Then it is hardly larger near the curve. -/
private theorem exists_mul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ) {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) {G : ℝ → Y → E} (hG : HasBoundedDerivs e G) {θ : ℝ → Y → ℝ}
    (hθ : HasBoundedDerivs e θ) (hθΩ : ∀ t y, θ t y ≠ 0 → (t, y) ∈ Ω)
    (hB : ∀ p ∈ interior Ω, σ p.1 p.2 = 0 → θ p.1 p.2 ≠ 0 →
      ‖G p.1 p.2‖ + C * ‖B p.1 p.2‖ ≤ c) : ∃ K, 0 ≤ K ∧ ∀ t y, ‖σ t y‖ < d →
        |θ t y| * (‖G t y‖ + C * ‖B t y‖) ≤ c * |θ t y| + K * ‖σ t y‖ := by
  have hBd := h.isNormalSection.hasBoundedDerivs.2.2
  obtain ⟨K₁, hK₁, h1⟩ := hσ.exists_norm_sub_foot_le h hθ
  obtain ⟨K₂, hK₂, h2⟩ := hσ.exists_norm_sub_foot_le h hG
  obtain ⟨K₃, hK₃, h3⟩ := hσ.exists_norm_sub_foot_le h hBd
  obtain ⟨M₁, hM₁⟩ := hθ.exists_norm_le []
  obtain ⟨M₂, hM₂⟩ := hG.exists_norm_le []
  obtain ⟨M₃, hM₃⟩ := hBd.exists_norm_le []
  refine ⟨K₁ * (|M₂| + C * |M₃|) + |M₁| * (K₂ + C * K₃), by positivity, fun t y hp => ?_⟩
  have hM₁ : |θ t y| ≤ |M₁| := (hM₁ t y).trans (le_abs_self M₁)
  have hM₂ : ‖G t y‖ ≤ |M₂| := (hM₂ t y).trans (le_abs_self M₂)
  have hM₃ : ‖B t y‖ ≤ |M₃| := (hM₃ t y).trans (le_abs_self M₃)
  by_cases h0 : θ (foot (t, y)).1 (foot (t, y)).2 = 0
  · have h1 : |θ t y| ≤ K₁ * ‖σ t y‖ := by
      simpa only [h0, sub_zero, Real.norm_eq_abs] using h1 (t, y) hp
    calc _ ≤ K₁ * ‖σ t y‖ * (|M₂| + C * |M₃|) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ c * |θ t y| + |M₁| * (K₂ + C * K₃) * ‖σ t y‖ := by positivity
        linarith
  · have h4 := hB (foot (t, y)) (interior_maximal (t := {p : ℝ × Y | θ p.1 p.2 ≠ 0})
      (fun q hq => hθΩ q.1 q.2 hq) (isOpen_ne_fun hθ.contMDiff.continuous continuous_const) h0)
      (h.isRetraction.eq_zero _ hp) h0
    have h5 := (norm_le_norm_add_norm_sub' (G t y) _).trans (add_le_add_right (h2 (t, y) hp) _)
    have h6 := (norm_le_norm_add_norm_sub' (B t y) _).trans (add_le_add_right (h3 (t, y) hp) _)
    calc _ ≤ |θ t y| * (c + (K₂ + C * K₃) * ‖σ t y‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith [mul_le_mul_of_nonneg_left h6 hC]
      _ ≤ c * |θ t y| + |M₁| * ((K₂ + C * K₃) * ‖σ t y‖) := by
        rw [mul_add, mul_comm _ c]
        gcongr
      _ ≤ _ := by
        have : 0 ≤ K₁ * (|M₂| + C * |M₃|) * ‖σ t y‖ := by positivity
        linarith

variable [MeasurableSpace Y] [BorelSpace Y] {κ m₀ : ℝ} {f : ℂ → ℝ} {μ : ℝ → Y → ℝ}

/-- **The terms that are not complex linear near a curve** are bounded by `c`, up to small terms, if
they are bounded by `c` on the curve. -/
theorem IsCurveSetting.exists_pathMean_antilinearTerm_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hf : IsProfile κ f) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hCB : ∀ ρ t y, 0 ≤ ρ →
      ‖betaPart (v t y) (direction he u y) (vortexSpinor κ f ρ σ B t y)‖ ≤ C * ‖B t y‖)
    (hG : HasBoundedDerivs e (geometryTerm he (-1) v)) {θ : ℝ → Y → ℝ} (hθ : HasBoundedDerivs e θ)
    (hθΩ : ∀ t y, θ t y ≠ 0 → (t, y) ∈ Ω)
    (hB : ∀ p ∈ interior Ω, σ p.1 p.2 = 0 → θ p.1 p.2 ≠ 0 →
      ‖geometryTerm he (-1) v p.1 p.2‖ + C * ‖B p.1 p.2‖ ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ ρ₀ : ℝ, 0 < δ₀ ∧ ∀ (ρ δ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      δ ≤ δ₀ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v f ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ δ ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ δ) → IsTestField univ V →
        pathMean e (fun t y => θ t y • antilinearTerm he u v (-1) A φ V t y) ≤
          c * pathMean e (fun t y => θ t y • V t y) +
            ε * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hd := h.isRetraction.pos
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  obtain ⟨hσd, -, hBd⟩ := h.isNormalSection.hasBoundedDerivs
  obtain ⟨K, hK, h1⟩ := exists_mul_norm_le h hσ hc hC hG hθ hθΩ hB
  obtain ⟨M, hM⟩ := hμσ
  obtain ⟨M₁, hM₁⟩ := hθ.exists_norm_le []
  obtain ⟨M₂, hM₂⟩ := hG.exists_norm_le []
  obtain ⟨M₃, hM₃⟩ := hBd.exists_norm_le []
  obtain ⟨M₄, hM₄⟩ := hμ.exists_norm_le []
  obtain ⟨K', hK'⟩ : ∃ K', K' = K + |M₁| * (|M| * d * (C * |M₃|)) := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := hK' ▸ by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = |M₂| + (1 + (1 + |M₄|) * (C * |M₃|)) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ by positivity
  -- the part near the curve
  obtain ⟨a, ha, had, haK⟩ : ∃ a > 0, a ≤ d ∧ K' * a ≤ ε / 4 := by
    refine ⟨min d (ε / 4 / (K' + 1)), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK'0).trans ?_⟩
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hq : HasBoundedDerivs e fun t y => (1 - tubeCutoff σ a t y) * θ t y :=
    ((hσd.comp he (contDiff_smoothTransition_norm ha)).prodMk he hθ).comp he
      (Φ := fun p : ℝ × ℝ => (1 - p.1) * p.2) (by fun_prop)
  obtain ⟨C₅, ρ₅, h5⟩ := h.isNormalSection.exists_pathMean_smul_le_of_strength h.contMDiff_field
    h.field_ne_zero hv h.dotProduct_self hf hκ hμ hm hμm (by positivity : 0 < a / 3) hq
    fun t y h0 => not_lt.1 fun h2 => h0 (by rw [tubeCutoff_eq_one ha h2.le, sub_self, zero_mul])
  refine ⟨min 1 (ε / 4 / (|M₁| + 1)), max 1 (max ρ₅ (2 * L * |C₅| / ε)), by positivity,
    fun ρ δ A φ V hρ hδ hA hφ hAφ hV => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, r5, rL⟩ := hρ
  obtain ⟨hδ1, hδM⟩ := le_min_iff.1 hδ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have e5 := h5 (-1) ρ A φ V (.inr rfl) r5 hA hφ (fun t y h0 =>
    (hAφ (t, y) (hθΩ t y (right_ne_zero_of_mul h0))).imp (·.trans hδ1) (·.trans hδ1)) hV
  have hpt (t : ℝ) (y : Y) : ‖θ t y • antilinearTerm he u v (-1) A φ V t y‖ ≤
      c * ‖θ t y • V t y‖ + 1 * ‖ε / 2 * ‖V t y‖ +
        L * ‖((1 - tubeCutoff σ a t y) * θ t y) • V t y‖‖ := by
    by_cases h0 : θ t y = 0
    · rw [h0, zero_smul, norm_zero]
      positivity
    have hp := hθΩ t y h0
    have k2 := (hAφ (t, y) hp).2
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans k2
    have k3 : ‖antilinearTerm he u v (-1) A φ V t y‖ ≤ (‖geometryTerm he (-1) v t y‖ +
        ‖betaPart (v t y) (direction he u y) (φ t y)‖) * ‖V t y‖ := by
      rw [antilinearTerm_eq h.contMDiff h.dotProduct_self h.contMDiff_field h.field_ne_zero (-1) A φ
        (hV.1.mdifferentiableAt (by simp)), add_mul]
      refine norm_add_le_of_le (ContinuousLinearMap.le_opNorm _ _) ?_
      rw [norm_massTerm, norm_mul, norm_imQ (hn1 y), mul_one]
    have k4 : ‖betaPart (v t y) (direction he u y) (φ t y)‖ ≤ δ + √(μ t y) * (C * ‖B t y‖) := by
      have k5 : betaPart (v t y) (direction he u y) (φ t y) = betaPart (v t y) (direction he u y)
          (φ t y - √(μ t y) • vortexSpinor κ f ρ σ B t y) + √(μ t y) •
            betaPart (v t y) (direction he u y) (vortexSpinor κ f ρ σ B t y) := by
        simp only [betaPart, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        module
      rw [k5]
      refine norm_add_le_of_le ((norm_betaPart_le (h.dotProduct_self t y) (hn1 y) _).trans k2) ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hCB ρ t y hρ0.le) (Real.sqrt_nonneg _)
    have hM₁ : |θ t y| ≤ |M₁| := (hM₁ t y).trans (le_abs_self M₁)
    have hM₂ : ‖geometryTerm he (-1) v t y‖ ≤ |M₂| := (hM₂ t y).trans (le_abs_self M₂)
    have hM₃ : ‖B t y‖ ≤ |M₃| := (hM₃ t y).trans (le_abs_self M₃)
    have k6 : |θ t y| * (‖geometryTerm he (-1) v t y‖ +
        ‖betaPart (v t y) (direction he u y) (φ t y)‖) ≤
          c * |θ t y| + (ε / 2 + L * |(1 - tubeCutoff σ a t y) * θ t y|) := by
      rcases lt_or_ge ‖σ t y‖ a with h7 | h7
      · have e1 := h1 t y (h7.trans_le had)
        have e2 : √(μ t y) ≤ 1 + |M| * d * ‖σ t y‖ := by
          have e3 : |μ t y - 1| ≤ |M| * d * ‖σ t y‖ := by
            refine (hM _ hp).trans ?_
            rw [mul_assoc, sq]
            gcongr
            · exact le_abs_self M
            · exact (h7.trans_le had).le
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          nlinarith [le_abs_self (μ t y - 1), abs_nonneg (μ t y - 1)]
        have e3 : |θ t y| * δ ≤ ε / 4 := by
          rw [le_div_iff₀ (by positivity)] at hδM
          linarith [mul_le_mul_of_nonneg_right hM₁ hδ0]
        have e4 : |θ t y| * (|M| * d * ‖σ t y‖ * (C * ‖B t y‖)) ≤
            |M₁| * (|M| * d * (C * |M₃|)) * ‖σ t y‖ := by
          calc _ ≤ |M₁| * (|M| * d * ‖σ t y‖ * (C * |M₃|)) := by gcongr
            _ = _ := by ring
        have e5 : K' * ‖σ t y‖ ≤ ε / 4 := (mul_le_mul_of_nonneg_left h7.le hK'0).trans haK
        have e6 : 0 ≤ L * |(1 - tubeCutoff σ a t y) * θ t y| := by positivity
        rw [hK', add_mul] at e5
        have e7 := mul_le_mul_of_nonneg_left (k4.trans (add_le_add_right
          (mul_le_mul_of_nonneg_right e2 (by positivity)) δ)) (abs_nonneg (θ t y))
        linarith
      · rw [tubeCutoff_eq_zero ha (by linarith), sub_zero, one_mul, mul_comm L]
        have e1 : √(μ t y) ≤ 1 + |M₄| := by
          have e2 : |μ t y| ≤ |M₄| := (hM₄ t y).trans (le_abs_self M₄)
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          nlinarith [le_abs_self (μ t y), abs_nonneg M₄]
        have e2 : ‖betaPart (v t y) (direction he u y) (φ t y)‖ ≤ 1 + (1 + |M₄|) * (C * |M₃|) :=
          k4.trans (by gcongr)
        have e3 : 0 ≤ c * |θ t y| + ε / 2 := by positivity
        have e4 := mul_le_mul_of_nonneg_left (add_le_add hM₂ e2) (abs_nonneg (θ t y))
        rw [← hL] at e4
        linarith
    have k7 : ‖ε / 2 * ‖V t y‖ + L * ‖((1 - tubeCutoff σ a t y) * θ t y) • V t y‖‖ =
        ε / 2 * ‖V t y‖ + L * (|(1 - tubeCutoff σ a t y) * θ t y| * ‖V t y‖) := by
      rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs]
    rw [k7, norm_smul, norm_smul, Real.norm_eq_abs]
    calc _ ≤ |θ t y| * ((‖geometryTerm he (-1) v t y‖ +
          ‖betaPart (v t y) (direction he u y) (φ t y)‖) * ‖V t y‖) := by gcongr
      _ = |θ t y| * (‖geometryTerm he (-1) v t y‖ +
          ‖betaPart (v t y) (direction he u y) (φ t y)‖) * ‖V t y‖ := (mul_assoc _ _ _).symm
      _ ≤ (c * |θ t y| + (ε / 2 + L * |(1 - tubeCutoff σ a t y) * θ t y|)) * ‖V t y‖ := by gcongr
      _ = _ := by ring
  have hθV : IsTestField univ fun t y => θ t y • V t y :=
    hV.smul_of_tsupport hθ.contMDiff (subset_univ _)
  have hqV : IsTestField univ fun t y => ((1 - tubeCutoff σ a t y) * θ t y) • V t y :=
    hV.smul_of_tsupport hq.contMDiff (subset_univ _)
  have hH : IsCompactPath fun t y =>
      ε / 2 * ‖V t y‖ + L * ‖((1 - tubeCutoff σ a t y) * θ t y) • V t y‖ :=
    hV.isCompactPath.of_eq_zero ((continuous_const.mul hV.1.continuous.norm).add
      (continuous_const.mul hqV.1.continuous.norm)) fun t y h => by simp [h]
  have e6 := (hθV.isCompactPath.norm_le_add he hH hc zero_le_one hpt).1
  have e7 := (hV.isCompactPath.norm_le_add he hqV.isCompactPath (half_pos hε).le hL0
    (h := fun t y => ε / 2 * ‖V t y‖ + L * ‖((1 - tubeCutoff σ a t y) * θ t y) • V t y‖)
      fun t y => (Real.norm_of_nonneg (by positivity)).le).1
  have e8 : L * pathMean e (fun t y => ((1 - tubeCutoff σ a t y) * θ t y) • V t y) ≤
      ε / 2 * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) := by
    have hN : 0 ≤ pathMean e V + pathMean e (pathHessian he u (-1) A φ V) :=
      add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
    rw [div_le_iff₀ hε] at rL
    refine le_of_mul_le_mul_left ?_ hρ0
    calc _ = L * (ρ * pathMean e fun t y => ((1 - tubeCutoff σ a t y) * θ t y) • V t y) := by ring
      _ ≤ L * (|C₅| * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V))) := by
        refine mul_le_mul_of_nonneg_left (e5.trans ?_) hL0
        gcongr
        exact le_abs_self C₅
      _ = L * |C₅| * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) :=
        (mul_assoc _ _ _).symm
      _ ≤ ρ * (ε / 2) * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) :=
        mul_le_mul_of_nonneg_right (by linarith) hN
      _ = _ := mul_assoc _ _ _
  have e9 := mul_nonneg (half_pos hε).le (pathMean_nonneg (e := e) (pathHessian he u (-1) A φ V))
  linarith

end SeibergWitten.VortexSurface
