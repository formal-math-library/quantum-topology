/-
The zeros of the solutions near the start of a surface tend to this surface.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumOff
import Canon.Lemmas.SeibergWitten.VortexEnd.SmallSection
import Canon.Lemmas.SeibergWitten.VortexEnd.StartLength
import Canon.Lemmas.SeibergWitten.VortexSurface.LineVelocity
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNear
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroLimit

/-!
# The zeros of the solutions near the start of a surface

Large perturbations of the Seiberg-Witten equations have approximate solutions along a surface, up
to the zeros of the perturbation. If there are solutions near them whose energy is bounded by the
perturbation, then their zeros tend to the surface, the zeros of the perturbation and the multiple
cores.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_hasZeroLimit`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (derivSize exists_derivSize_one_le exists_isVacuumOff
  norm_le_derivSize derivSize_pathDeriv_le)
open scoped ContDiff Manifold Matrix Quaternion

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

variable (he) in
include he in
/-- Functions with bounded derivatives are small near their zeros. -/
private theorem exists_forall_norm_lt : ∃ (n : ℕ) (κ : Y → EuclideanSpace ℝ (Fin n)),
    Continuous κ ∧ ∀ {s : ℝ → Y → ℍ[ℝ]}, HasBoundedDerivs e s → ∀ {δ : ℝ}, 0 < δ → ∃ η > 0,
      ∀ p q : ℝ × Y, dist (p.1, κ p.2) (q.1, κ q.2) ≤ η → s q.1 q.2 = 0 → ‖s p.1 p.2‖ < δ := by
  obtain hY | hY := isEmpty_or_nonempty Y
  · exact ⟨0, 0, continuous_zero, fun _ _ _ => ⟨1, one_pos, fun p => hY.elim p.2⟩⟩
  obtain ⟨n, ⟨A⟩⟩ := exists_ambient he
  obtain ⟨C, hC, h1⟩ := A.exists_norm_apply_sub_le (W := ℍ[ℝ])
  refine ⟨n, A.emb, A.contMDiff_emb.continuous, fun {s} hs δ hδ => ?_⟩
  obtain ⟨M, hM⟩ := exists_derivSize_one_le hs
  have h2 (i : Option (Fin 3)) (t : ℝ) (y : Y) :
      ‖FurtherProofs.MonopoleKnot.pathDeriv e i s t y‖ ≤ M :=
    (derivSize_pathDeriv_le 0 s i t y).trans (hM t y)
  refine ⟨δ / ((C + 1) * |M| + 1), by positivity, fun p q hpq hq => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (h2 none p.1 p.2)
  have h3 := h1 (s p.1) M (IsSmoothFunctionFamily.contMDiff hs.contMDiff p.1)
    (fun y => ⟨(norm_le_derivSize 1 s _ y).trans (hM _ y), fun i => h2 (some i) _ y⟩) p.2 q.2
  have h4 : ‖s p.1 q.2 - s q.1 q.2‖ ≤ M * ‖p.1 - q.1‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun t => s t q.2)
      (fun t _ => IsSmoothFunctionFamily.differentiableAt hs.contMDiff q.2 t)
      (fun t _ => h2 none t q.2) (mem_univ _) (mem_univ _)
  rw [hq, sub_zero] at h4
  rw [abs_of_nonneg hM0] at hpq
  have h5 : 0 < δ / ((C + 1) * M + 1) := by positivity
  have h6 : δ / ((C + 1) * M + 1) * ((C + 1) * M + 1) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨h7, h8⟩ := max_le_iff.1 hpq
  rw [dist_eq_norm] at h7 h8
  linarith [norm_le_norm_sub_add (s p.1 p.2) (s p.1 q.2), mul_le_mul_of_nonneg_left h7 hM0,
    mul_le_mul_of_nonneg_left h8 (mul_nonneg hC hM0)]

variable [MeasurableSpace Y] [BorelSpace Y]
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite J] [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **The zeros of the solutions near the start** of a surface tend to this surface. -/
theorem StillSet.HasSurface.exists_hasZeroLimit (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ S₀ : ℝ, ∀ {S l r ε ε₀ ε' K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → (∀ i, 2 * r ≤ (T i).radius) → IsNormalSection he u v Ω σ P B →
      IsPositiveMultiple Ω ε' σ₀ σ → ε ≤ 1 / 32 → ε₀ ≤ 1 →
      ∀ {D E τ : ℝ} {F v' m₁ : ℝ → ℝ → Y → Fin 3 → ℝ} {χ : ℝ → ℝ → Y → ℝ}
        {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {X : ℝ → ℝ → Y → SpinorPair} {x y : ℝ → MonopoleFloer.Field Y}
        {z : ℝ → ℝ → MonopoleFloer.Field Y}, τ ≤ 1 / 8 →
        (∀ᶠ ρ in atTop, let w (t : ℝ) : Y → Fin 3 → ℝ := ρ ^ 2 • F ρ t
          IsSmoothFunctionFamily (F ρ) ∧ (∀ t y, derivSize e 3 (F ρ) t y ≤ D) ∧
          N.IsPerturbation v μ (1 / 2) ρ 1 0 w ∧
          IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r 1 ε ε₀ K f σ P B a a' (A ρ) (φ ρ) ∧
          IsNearbyLine he u (v' ρ) (m₁ ρ) τ ρ (χ ρ) w (A ρ) (φ ρ) (X ρ) (z ρ) ∧
          IsMovingLine he u w (x ρ) (y ρ) (z ρ) ∧ ∀ s, ∫ t in (-s)..s, ∫ q,
            ‖extendedSection ((0, timeDeriv 1 (z ρ) t) : Extended Y) q‖ ^ 2 ∂frameVolume e ≤
              E * ρ ^ 2) →
        ∀ s : ℝ → Y → ℍ[ℝ], HasBoundedDerivs e s → (∀ p ∈ N.surface V Z, s p.1 p.2 = 0) →
          (∀ t y, (y ∈ N.domain ∧ N.field y = 0 ∨ ∃ i t', k i ≠ 0 ∧ T i (t', 0) = y) → s t y = 0) →
          ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → HasZeroLimit he u E (fun i => ρ i ^ 2)
            (fun i t => ρ i ^ 2 • F (ρ i) t) s fun i => z (ρ i) := by
  obtain ⟨n, κ, hκ, hsmall⟩ := exists_forall_norm_lt he
  obtain ⟨s₀, hs₀, h0, hnear⟩ := exists_isNearOver_of_norm_lt he hκ {q | q ∈ N.surface V Z ∨
    q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2}
  obtain ⟨S₀, hS₀⟩ := h.exists_le_norm_sq hdir hn hf (s := s₀) fun δ hδ => by
    obtain ⟨η, hη, h1⟩ := hsmall hs₀ hδ
    obtain ⟨c, hc, h2⟩ := h.exists_near hκ hη
    refine ⟨c, hc, fun t y hy => ?_⟩
    have h3 := fun h3 => (h2 t y h3).elim fun q hq => hy.not_gt (h1 (t, y) q hq.1 (h0 q hq.2))
    exact ⟨fun hyN => not_lt.1 fun h4 => h3 (.inl ⟨hyN, h4⟩),
      fun j p hp hpy hl => not_lt.1 fun h4 => h3 (.inr ⟨j, p, hp, hpy, hl, h4⟩)⟩
  refine ⟨S₀, fun hS hl hr hσ hp hε hε₀ => ?_⟩
  intro D E τ F v' m₁ χ A φ X x y z hτ H s hs hsZ hsF ρ hρ
  refine ⟨(hρ.eventually H).mono fun i hi => ⟨hi.2.2.2.2.2.1.smooth, hi.2.2.2.2.2.1.flow⟩,
    (hρ.eventually H).mono fun i hi => hi.2.2.2.2.2.2, fun δ hδ => ?_⟩
  -- where `s` is not small `s₀` is not small
  obtain ⟨η, hη, h1⟩ := hsmall hs hδ
  obtain ⟨δ', hδ', h2⟩ := hnear η hη
  have h3 (t : ℝ) (y : Y) (hy : δ ≤ ‖s t y‖) : δ' ≤ ‖s₀ t y‖ := not_lt.1 fun h3 => by
    obtain ⟨q, hq, hqd⟩ := h2 (t, y) h3 trivial
    exact hy.not_gt (h1 (t, y) q hqd (hq.elim (hsZ q) (hsF q.1 q.2)))
  obtain ⟨c, r₀, hc, h4⟩ := exists_isVacuumOff hdir hn hs₀ D E (lt_min hδ' hδ)
  obtain ⟨ρ₀, h5⟩ := hS₀ hS hl hr hσ hp hε hε₀ c hc
  have h6 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul_atTop
    hc).eventually_ge_atTop 210
  have hu0 (y : Y) : u y ≠ 0 := fun h => by simpa [direction, h] using hn y
  filter_upwards [hρ.eventually (H.and (h6.and ((eventually_ge_atTop ρ₀).and ((eventually_ge_atTop
    1).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop r₀)))))]
    with i ⟨⟨hF, hFD, hw, hst, hz, hm, hE⟩, g1, g2, g3, g4⟩ t y hy
  refine (h4 (F (ρ i)) (ρ i ^ 2) (z (ρ i)) g4 hF hFD hm.smooth hm.flow hE (fun t y hst' hFt => ?_)
    t y ((min_le_left _ _).trans (h3 t y hy))).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
  have g5 : √((ρ i ^ 2 • F (ρ i) t y) ⬝ᵥ (ρ i ^ 2 • F (ρ i) t y)) =
      ρ i ^ 2 * √(F (ρ i) t y ⬝ᵥ F (ρ i) t y) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (sq_nonneg _)]
  have g6 := h5 (ρ i) _ _ _ g2 hw hst t y hst'
  rw [Pi.smul_apply, g5, mul_comm c] at g6
  have g7 := g6 (mul_le_mul_of_nonneg_left hFt (sq_nonneg _))
  -- the variation is small
  have g8 : ‖(X (ρ i) t y).snd‖ ≤ ρ i ^ (5 / 8 : ℝ) := (WithLp.norm_snd_le _ _).trans
    ((hz.norm_le t y).trans (Real.rpow_le_rpow_of_exponent_le g3 (by linarith)))
  have g9 : ρ i ^ (3 / 4 : ℝ) * (ρ i ^ (5 / 8 : ℝ)) ^ 2 = ρ i ^ 2 := by
    have h0 : 0 < ρ i := one_pos.trans_le g3
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    norm_num
  have g10 : 210 * ‖(X (ρ i) t y).snd‖ ^ 2 ≤ ρ i ^ 2 * √(F (ρ i) t y ⬝ᵥ F (ρ i) t y) := by
    refine (mul_le_mul g1 (pow_le_pow_left₀ (norm_nonneg _) g8 2) (sq_nonneg _)
      (by positivity)).trans ?_
    rw [mul_assoc, g9, mul_comm]
    exact mul_le_mul_of_nonneg_left hFt (sq_nonneg _)
  rw [hz.norm_snd hu0]
  have g11 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_add_norm_add (φ (ρ i) t y) (X (ρ i) t y).snd) 2
  linarith [sq_nonneg (‖φ (ρ i) t y + (X (ρ i) t y).snd‖ - 14 * ‖(X (ρ i) t y).snd‖)]

end SeibergWitten.VortexEnd
