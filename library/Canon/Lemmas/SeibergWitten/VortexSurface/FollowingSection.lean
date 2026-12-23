/-
Sections of a line bundle whose zeros are a given surface.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexQuotient
import Canon.Lemmas.SeibergWitten.VortexSurface.MovedSection
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseZeros

/-!
# Sections that follow their zeros

Small motions take a surface in `ℝ × Y` to the zeros of a section on the three-manifold `Y`. If the
derivative of that section is nearly complex linear at the zeros, and the tangent planes of the
surface are complex lines, then the surface is the set of zeros of a section whose derivative is
complex linear there.

## Main results

* `SeibergWitten.VortexSurface.isSteady_time`: functions of the time.
* `SeibergWitten.VortexSurface.exists_isMovingSectionAt_of_isSmallMotion`: **sections follow their
  zeros**.
-/

open Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Functions of the time** which are constant far out come to rest. -/
theorem isSteady_time {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ} (hC : ∀ t, ‖θ t‖ ≤ C)
    (h : HasCompactSupport (deriv θ)) : IsSteady e fun t _ => θ t := by
  refine ⟨hasBoundedDerivs_time hθ hC h, 1, one_pos, fun l => ?_⟩
  obtain ⟨g, hg, hg', h1⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      pathDerivs e (fun t y => pathDeriv e (fun t _ => θ t) t y (unit 0)) l = fun t _ => g t := by
    induction l with
    | nil => exact ⟨deriv θ, hθ.deriv', h,
        funext₂ fun t y => pathDeriv_unit_zero (fun t _ => θ t) t y⟩
    | cons k l ih =>
      obtain ⟨g, hg, hg', h1⟩ := ih
      rw [pathDerivs, h1]
      refine Fin.cases ?_ (fun j => ?_) k
      · exact ⟨deriv g, hg.deriv', hg'.deriv, funext₂ fun t y => pathDeriv_unit_zero _ t y⟩
      · exact ⟨0, contDiff_const, .zero, funext₂ fun t y =>
          (pathDeriv_unit_succ _ t y j).trans (FrameHodge.frameDeriv_constant _ _ _)⟩
  have h2 : HasCompactSupport fun t => Real.exp |t| * g t := hg'.mul_left
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous (by have := hg.continuous; fun_prop)
  refine ⟨C, fun p _ => ?_⟩
  dsimp only
  rw [h1, one_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (le_of_eq ?_) (hC p.1)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

/-- Linear maps to the plane are onto if no vector is orthogonal to their values. -/
private theorem surjective_of_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (h : ∀ z : ℂ, (∀ a, ⟪L a, z⟫ = 0) → z = 0) : Function.Surjective L :=
  LinearMap.range_eq_top.1 ((Submodule.orthogonal_eq_bot_iff).1 (eq_bot_iff.2 fun z hz =>
    h z fun a => (Submodule.mem_orthogonal _ _).1 hz (L a) ⟨a, rfl⟩))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k : ι → ℕ} {S : Set (ℝ × Y)} {σ τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

/-- Sections with the zeros of `τ` and the same derivatives there. -/
private theorem IsMovingSectionAt.of_eventually (h : IsMovingSectionAt he u T k S v τ p)
    (hσ : IsSteady e σ)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (h0 : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 ↔ τ q.1 q.2 = 0)
    (hd : ∀ᶠ q in 𝓝 p, τ q.1 q.2 = 0 → (∀ a, defect e (v q.1) τ q.1 q.2 a = 0) →
      ∀ a, pathDeriv e σ q.1 q.2 a = pathDeriv e τ q.1 q.2 a)
    (hT : ∀ i r, k i ≠ 0 → p.2 = T i (r, 0) → ∀ᶠ q in 𝓝 p, σ q.1 q.2 = τ q.1 q.2) :
    IsMovingSectionAt he u T k S v σ p := by
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ S → (∀ a, defect e (v q.1) τ q.1 q.2 a = 0) ∧
      ∀ a, pathDeriv e σ q.1 q.2 a = pathDeriv e τ q.1 q.2 a := by
    filter_upwards [hd, h.eventually_eq_zero_iff, h.eventually_defect] with q hq h1 h2 h3
    exact ⟨h2 h3, hq (h1.2 (.inl h3)) (h2 h3)⟩
  refine ⟨.of_forall fun q => hσ.contMDiff.contMDiffAt, .of_forall fun q => hσv _ _, ?_, ?_,
    fun hp => ?_, fun i r hk hr => ?_⟩
  · filter_upwards [h0, h.eventually_eq_zero_iff] with q hq hq'
    rw [hq, hq']
  · filter_upwards [h1] with q hq hqS a
    rw [defect, (hq hqS).2, (hq hqS).2]
    exact (hq hqS).1 a
  · obtain ⟨a, ha⟩ := h.exists_ne_zero hp
    exact ⟨a, by rwa [(h1.self_of_nhds hp).2]⟩
  · obtain ⟨g, hg, hg'⟩ := h.exists_eq i r hk hr
    have h2 : ContinuousAt (fun q : ℝ × ℝ × ℂ => (q.1, T i q.2)) (p.1, r, 0) :=
      continuousAt_fst.prodMk (((T i).contMDiffAt
        (by simpa using (T i).radius_pos)).continuousAt.comp continuousAt_snd)
    have h3 : ∀ᶠ q in 𝓝 (p.1, T i (r, 0)), σ q.1 q.2 = τ q.1 q.2 := hr ▸ hT i r hk hr
    refine ⟨g, hg, ?_⟩
    filter_upwards [hg', h2.eventually h3] with q hq hq'
    exact ⟨hq.1, hq'.trans hq.2⟩

/-- Transverse sections with complex linear derivatives at the zeros, away from the cores. -/
private theorem isMovingSectionAt_of_defect (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsSteady e σ)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hS : ∀ᶠ q in 𝓝 p, (σ q.1 q.2 = 0 ↔ q ∈ S) ∧ ¬∃ i r, k i ≠ 0 ∧ q.2 = T i (r, 0))
    (hd : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 → ∀ a, defect e (v q.1) σ q.1 q.2 a = 0)
    (hσT : σ p.1 p.2 = 0 → ∀ w : ℍ[ℝ], imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
      normalVector e σ p.1 p.2 w = 0 → w = 0) : IsMovingSectionAt he u T k S v σ p := by
  refine ⟨.of_forall fun q => hσ.contMDiff.contMDiffAt, .of_forall fun q => hσv _ _,
    hS.mono fun q hq => hq.1.trans (or_iff_left hq.2).symm, ?_, fun hp => ?_,
    fun i r hk hr => (hS.self_of_nhds.2 ⟨i, r, hk, hr⟩).elim⟩
  · filter_upwards [hS, hd] with q hq hq' hqS using hq' (hq.1.2 hqS)
  · by_contra! h0
    obtain ⟨w, hw1, hw⟩ := SpinorFlow.exists_unit_spinor (hv1 p.1 p.2) (hn1 p.2)
    have h1 := hσT (hS.self_of_nhds.1.2 hp) w hw (by simp [normalVector, h0])
    simp [h1] at hw1

variable [T2Space Y] [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn hn1 hv hv1

/-- The derivative of a function that vanishes at the transverse zeros of `τ` vanishes on their
tangent spaces. -/
private theorem pathDeriv_eq_zero_of_eventually
    (hσ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => σ q.1 q.2) p)
    (hτ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => τ q.1 q.2) p)
    (hτv : ∀ᶠ q in 𝓝 p, imQ (v q.1 q.2) * τ q.1 q.2 = τ q.1 q.2 * imQ (direction he u q.2))
    (h0 : τ p.1 p.2 = 0) (h : ∀ᶠ q in 𝓝 p, τ q.1 q.2 = 0 → σ q.1 q.2 = 0)
    (hT : ∀ w : ℍ[ℝ], imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
      normalVector e τ p.1 p.2 w = 0 → w = 0) {a : ℍ[ℝ]} (ha : pathDeriv e τ p.1 p.2 a = 0) :
    pathDeriv e σ p.1 p.2 a = 0 := by
  set P : ℝ × Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun q => alphaCLM (v q.1 q.2) (direction he u q.2)
  have hP : Continuous P := (isSteady_alphaCLM he hn hv).contMDiff.continuous
  obtain ⟨s, hs1, hs⟩ := SpinorFlow.exists_unit_spinor (hv1 p.1 p.2) (hn1 p.2)
  -- a coordinate of the line bundle
  set π : ℍ[ℝ] →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ s +
    Complex.I • Complex.ofRealCLM ∘L innerSL ℝ (imQ (v p.1 p.2) * s) with hπ
  have hπre (w : ℍ[ℝ]) : (π w).re = ⟪s, w⟫ := by simp [hπ]
  have hπim (w : ℍ[ℝ]) : (π w).im = ⟪imQ (v p.1 p.2) * s, w⟫ := by simp [hπ]
  have hvs : imQ (v p.1 p.2) * (imQ (v p.1 p.2) * s) =
      imQ (v p.1 p.2) * s * imQ (direction he u p.2) := by rw [mul_assoc, ← hs]
  have hss : ⟪s, imQ (v p.1 p.2) * s⟫ = 0 := by
    linarith [inner_imQ_mul (v p.1 p.2) s s, real_inner_comm s (imQ (v p.1 p.2) * s)]
  have hvs1 : ‖imQ (v p.1 p.2) * s‖ = 1 := by rw [norm_mul, norm_imQ (hv1 _ _), hs1, one_mul]
  have hπ0 {w : ℍ[ℝ]} (hw : π w = 0) : P p w = 0 := by
    have h1 := eq_inner_smul_add (hn1 p.2) hs (imQ_mul_alphaCLM (hv1 p.1 p.2) (hn1 p.2) w) hs1
    rw [← inner_alphaCLM, ← inner_alphaCLM, alphaCLM_eq_self (hn1 _) hs,
      alphaCLM_eq_self (hn1 _) hvs, ← hπre, ← hπim, hw] at h1
    simpa using h1
  obtain ⟨L, hL⟩ : ∃ L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ],
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => τ q.1 q.2) p L :=
    ⟨_, (hτ.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ],
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => σ q.1 q.2) p N :=
    ⟨_, (hσ.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hM : Function.Surjective (π ∘L L) := surjective_of_inner _ fun z hz => by
    set w := z.re • s + z.im • (imQ (v p.1 p.2) * s) with hw
    have h1 : w = 0 := by
      refine hT w ?_ (ext_inner_left ℝ fun b => ?_)
      · rw [hw, mul_add, mul_smul_comm, mul_smul_comm, hvs, add_mul, smul_mul_assoc, smul_mul_assoc,
          hs]
      · have h1 : ⟪π (pathDeriv e τ p.1 p.2 b), z⟫ = 0 := by
          rw [pathDeriv_eq_mfderiv (e := e) hL b]
          exact hz _
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, hπre, hπim] at h1
        rw [← inner_pathDeriv, inner_zero_right, hw, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm s, real_inner_comm (imQ (v p.1 p.2) * s)]
        linarith
    have h2 : ⟪s, w⟫ = z.re := by
      rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, hss,
        real_inner_self_eq_norm_sq, hs1]
      ring
    have h3 : ⟪imQ (v p.1 p.2) * s, w⟫ = z.im := by
      rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm s, hss,
        real_inner_self_eq_norm_sq, hvs1]
      ring
    rw [h1, inner_zero_right] at h2 h3
    exact Complex.ext h2.symm h3.symm
  -- near `p` this coordinate is injective
  have h1 : ∀ᶠ q in 𝓝 p, π (τ q.1 q.2) = 0 → τ q.1 q.2 = 0 := by
    have h2 : ∀ᶠ q in 𝓝 p, ‖P q - P p‖ < 1 := by
      have h3 := ((continuous_norm (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ])).comp
        (hP.sub (continuous_const (y := P p)))).tendsto p
      refine h3.eventually_lt_const ?_
      simp [ContinuousLinearMap.opNorm_zero]
    filter_upwards [h2, hτv] with q h2 h3 h4
    by_contra h5
    have h6 := (P q - P p).le_opNorm (τ q.1 q.2)
    rw [sub_apply, hπ0 h4, sub_zero, alphaCLM_eq_self (hn1 _) h3] at h6
    exact absurd h6 (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 h5) h2))
  refine ext_inner_left ℝ fun b => ?_
  set β : ℍ[ℝ] →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ b
  have h2 (π : ℍ[ℝ] →L[ℝ] ℂ) {f : ℝ → Y → ℍ[ℝ]} {L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]}
      (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => f q.1 q.2) p)
      (hL : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => f q.1 q.2) p L) :=
    hasStrictFDerivAt_of_contMDiffAt (F := fun q : ℝ × Y => π (f q.1 q.2))
      (π.contDiff.contDiffAt.comp_contMDiffAt (x := p) hf) (L := π ∘L L)
        (HasMFDerivAt.comp p (π.hasFDerivAt.hasMFDerivAt) hL)
  have h3 : (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p).symm
      (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p p) = p := extChartAt_to_inv p
  have h4 : ∀ᶠ q in 𝓝 p, π (τ q.1 q.2) = 0 → β (σ q.1 q.2) = 0 := by
    filter_upwards [h1, h] with q h1 h h4
    rw [h (h1 h4), map_zero]
  have h5 := apply_eq_zero_of_forall_eq_zero (h2 π hτ hL) hM (by
    rw [Function.comp_apply, h3, h0, map_zero])
    ((continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) p).eventually (by rwa [h3]))
      (h2 β hσ hN) (w := tangentVector e p a) (by
        refine (congrArg π (pathDeriv_eq_mfderiv (e := e) hL a).symm).trans ?_
        rw [ha, map_zero])
  have h6 : β (pathDeriv e σ p.1 p.2 a) = 0 := by
    rw [pathDeriv_eq_mfderiv (e := e) hN a]
    exact h5
  rw [inner_zero_right]
  exact Complex.ofReal_eq_zero.1 h6

/-- The tangent planes of the surface are complex lines. -/
private theorem pathDeriv_imQ_mul_eq_zero (hτ : IsMovingSectionAt he u T k S v τ p)
    (hσ : IsSteady e σ) (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hS : ∀ᶠ q in 𝓝 p, (σ q.1 q.2 = 0 ↔ q ∈ S) ∧ ¬∃ i r, k i ≠ 0 ∧ q.2 = T i (r, 0))
    (hσT : ∀ w : ℍ[ℝ], imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
      normalVector e σ p.1 p.2 w = 0 → w = 0) (h0 : σ p.1 p.2 = 0) {a : ℍ[ℝ]}
    (ha : pathDeriv e σ p.1 p.2 a = 0) : pathDeriv e σ p.1 p.2 (imQ (v p.1 p.2) * a) = 0 := by
  have h1 : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 ↔ τ q.1 q.2 = 0 := by
    filter_upwards [hS, hτ.eventually_eq_zero_iff] with q hq hq'
    rw [hq.1, hq', or_iff_left hq.2]
  have hp : p ∈ S := hS.self_of_nhds.1.1 h0
  have hτ1 := hτ.eventually_contMDiffAt.self_of_nhds
  have hd := hτ.eventually_defect.self_of_nhds hp
  have h2 : τ p.1 p.2 = 0 := h1.self_of_nhds.1 h0
  have h3 := pathDeriv_eq_zero_of_eventually (he := he) (u := u) hn hn1 hv hv1 hτ1
    hσ.contMDiff.contMDiffAt (.of_forall fun q => hσv q.1 q.2) h0 (h1.mono fun q hq => hq.1) hσT ha
  refine pathDeriv_eq_zero_of_eventually (he := he) (u := u) hn hn1 hv hv1
    hσ.contMDiff.contMDiffAt hτ1 hτ.eventually_imQ_mul h2 (h1.mono fun q hq => hq.2)
    (hτ.isTransverseAt hn hv.contMDiff hv1 hp) ?_
  rw [eq_neg_of_add_eq_zero_left (hd a), h3, mul_zero, neg_zero]

/-- **Sections follow their zeros.** The static section `x` has the zeros `Z`, and its derivative is
nearly complex linear there. Small motions `φ t` take a surface `S` to `Z`. Then there is a section
with the zeros `S`. -/
theorem exists_isMovingSectionAt_of_isSmallMotion {v₀ : Y → Fin 3 → ℝ}
    (hv₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₀) (hv₀1 : ∀ y, v₀ y ⬝ᵥ v₀ y = 1)
    {V W W' Z : Set Y} {x : Y → ℍ[ℝ]} (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    (hxv : ∀ y, imQ (v₀ y) * x y = x y * imQ (direction he u y)) (hxZ : ∀ y ∉ W', x y = 0 ↔ y ∈ Z)
    (hxD : ∀ y ∈ Z \ W', let D := pathDeriv e (fun _ => x) 0 y
      (∃ h, D h ≠ 0) ∧ ∀ h, ∃ h', ‖h'‖ ≤ ‖h‖ ∧ ‖defect e v₀ (fun _ => x) 0 y h‖ ≤ ‖D h'‖ / 100)
    {φ : ℝ → Y → Y} (hφ : IsSmallMotion e (1 / 100) φ)
    (hφv : ∀ t y, ‖imQ (v t y - v₀ (φ t y))‖ ≤ 1 / 100 ∧
      ‖imQ (direction he u y - direction he u (φ t y))‖ ≤ 1 / 100) {ς b₀ : ℝ}
    (hς : ς = 1 ∨ ς = -1) (hS : ∀ t, b₀ ≤ ς * t → ∀ y ∉ W', (t, y) ∈ S ↔ φ t y ∈ Z)
    (hSτ : ∀ t, b₀ ≤ ς * t → ∀ y ∉ V, ∃ τ, IsMovingSectionAt he u T k S v τ (t, y)) (hW : IsOpen W)
    (hW' : IsClosed W') (hWW' : W' ⊆ W) (hVW : V ⊆ interior W')
    (hTW : ∀ i t, k i ≠ 0 → T i (t, 0) ∈ interior W')
    (hWφ : ∀ t, ∀ y ∈ W, v t y = v₀ y ∧ φ t y = y) (hφW : ∀ t, MapsTo (φ t) Wᶜ Wᶜ)
    (hWx : ∀ t, b₀ ≤ ς * t → ∀ y ∈ W \ V, IsMovingSectionAt he u T k S v (fun _ => x) (t, y)) :
    ∃ σ : ℝ → Y → ℍ[ℝ], IsSteady e σ ∧
      (∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) ∧ (∀ t, ∀ y ∈ W', σ t y = x y) ∧
      (∀ t, b₀ + 1 ≤ ς * t → ∀ y ∉ V, IsMovingSectionAt he u T k S v σ (t, y)) ∧
      (∃ c > 0, ∀ t, ∀ y ∉ interior W', ‖σ t y‖ < c → ∀ w : ℍ[ℝ],
        imQ (v t y) * w = w * imQ (direction he u y) → c * ‖w‖ ≤ ‖normalVector e σ t y w‖) ∧
      ∃ C, ∀ t y, ‖x (φ t y)‖ ≤ C * ‖σ t y‖ := by
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have hφA {A : Set Y} (hA : A ⊆ W) (t : ℝ) : MapsTo (φ t) Aᶜ Aᶜ := fun y hy => by
    by_cases h : y ∈ W
    · rwa [(hWφ t y h).2]
    · exact fun h' => hφW t h (hA h')
  have hW'c {y : Y} (hy : y ∉ W') : y ∈ (interior W')ᶜ := fun h => hy (interior_subset h)
  -- the moved section
  obtain ⟨s, hs⟩ : ∃ s, b₀ ≤ ς * s := ⟨ς * b₀, by rcases hς with rfl | rfl <;> simp⟩
  obtain ⟨σ, hσ, hσv, hσ0, hσx, hσφ, c, hc, h1⟩ := exists_movedSection (he := he) (u := u)
    (K := (interior W')ᶜ) hn hn1 hv₀ hx hxv isOpen_interior.isClosed_compl (fun y hy h0 => by
      by_cases hy' : y ∈ W'
      · have h1 := hWx s hs y ⟨hWW' hy', fun h => hy (hVW h)⟩
        have h2 : (s, y) ∈ S := (h1.eventually_eq_zero_iff.self_of_nhds.1 h0).resolve_right
          fun ⟨i, t, hk, ht⟩ => hy (by rw [show y = T i (t, 0) from ht]; exact hTW i t hk)
        have h3 := h1.exists_ne_zero h2
        have h4 := h1.eventually_defect.self_of_nhds h2
        simp only [defect, pathDeriv_static x s, (hWφ s y (hWW' hy')).1] at h3 h4
        exact ⟨h3, fun h => ⟨0, by simp, by rw [defect, h4 h, norm_zero]; positivity⟩⟩
      · exact hxD y ⟨(hxZ y hy').1 h0, hy'⟩) hv₀1 hv hv1 hφ (hφA (interior_subset.trans hWW')) hφv
  have hσW (t : ℝ) {y : Y} (hy : y ∈ W) : σ t y = x y := hσx t y (hWφ t y hy).1 (hWφ t y hy).2
  have hσS {t : ℝ} {y : Y} (ht : b₀ < ς * t) (hy : y ∉ W') : ∀ᶠ q : ℝ × Y in 𝓝 (t, y),
      (σ q.1 q.2 = 0 ↔ q ∈ S) ∧ ¬∃ i r, k i ≠ 0 ∧ q.2 = T i (r, 0) := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun q : ℝ × Y => ς * q.1)).mem_nhds ht,
      (continuous_snd.tendsto (t, y)).eventually (hW'.isOpen_compl.mem_nhds hy)] with q hq hq'
    rw [hσ0, hS q.1 (le_of_lt hq) q.2 hq', hxZ _ (hφA hWW' q.1 hq')]
    exact ⟨.rfl, fun ⟨i, r, hk, hr⟩ => hq' (hr ▸ interior_subset (hTW i r hk))⟩
  -- the cut-off
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤) hW'
    hW.isClosed_compl (disjoint_compl_right_iff_subset.2 hWW')
  obtain ⟨θ, hθ', hθ01, hθ, hθ0, hθ1⟩ := exists_timeStep hς0 (lt_add_of_pos_right b₀ one_half_pos)
  replace hθ : IsSteady e fun t _ => θ t := isSteady_time hθ' (C := 1) (fun t =>
    (Real.norm_of_nonneg (hθ01 _).1).trans_le (hθ01 _).2) hθ
  have hfW {y : Y} (hy : f y ≠ 0) : y ∉ W' := fun h => hy (hf0.self_of_nhdsSet y h)
  obtain ⟨σ', hσ', hσ'v, ⟨C, hC⟩, h2, h3, h4, h5⟩ := exists_defect_eq_zero (he := he) hn hn1 hv hv1
    hσ hσv (χ := fun t y => θ t * f y) (hθ.smul he (.const he f.contMDiff))
    (fun t y => ⟨mul_nonneg (hθ01 t).1 (hf y).1, mul_le_one₀ (hθ01 t).2 (hf y).1 (hf y).2⟩) hc
    (fun t y hχ h0 w hw => (h1 t y (hW'c (hfW (right_ne_zero_of_mul hχ))) h0 w hw).2)
    fun t y hχ h0 a ha => by
      have hχ0 : θ t * f y ≠ 0 := hχ ▸ one_ne_zero
      have ht : b₀ < ς * t := lt_of_not_ge fun ht => left_ne_zero_of_mul hχ0 (hθ0 t ht)
      have hy := hfW (right_ne_zero_of_mul hχ0)
      obtain ⟨τ, hτ⟩ := hSτ t ht.le y fun h => hy (interior_subset (hVW h))
      refine pathDeriv_imQ_mul_eq_zero hn hn1 hv hv1 hτ hσ hσv (hσS ht hy) (fun w hw hw0 => ?_) h0
        ha
      have h2 := (h1 t y (hW'c hy) (by rwa [h0, norm_zero]) w hw).1
      rw [hw0, norm_zero] at h2
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hc)
  obtain ⟨c', hc', h6⟩ := h5 {p | p.2 ∉ interior W'} ⟨c, hc, fun p hp h0 w hw =>
    (h1 p.1 p.2 hp h0 w hw).1⟩
  have hσ'0 (t : ℝ) (y : Y) : σ' t y = 0 ↔ σ t y = 0 :=
    ⟨fun h => by simpa [h] using (hC t y).1, fun h => by simpa [h] using (hC t y).2⟩
  have hσ'W (t : ℝ) {y : Y} (hy : y ∈ W') : σ' t y = x y := by
    rw [h2 t y (.inl (by rw [hf0.self_of_nhdsSet y hy, mul_zero])), hσW t (hWW' hy)]
  refine ⟨σ', hσ', hσ'v, fun t y hy => hσ'W t hy, fun t ht y hy => ?_,
    ⟨c', hc', fun t y hy => h6 (t, y) hy⟩, 2 * C, fun t y => by linarith [hσφ t y, (hC t y).1]⟩
  by_cases hyW : y ∈ W
  · have h7 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), q.2 ∈ W := (continuous_snd.tendsto _).eventually
      (hW.mem_nhds hyW)
    refine (hWx t (by linarith) y ⟨hyW, hy⟩).of_eventually hσ' hσ'v ?_ ?_ fun i r hk hr => ?_
    · filter_upwards [h7] with q hq
      rw [hσ'0, hσW _ hq]
    · filter_upwards [h7.eventually_nhds] with q hq h0 hd a
      have h8 : pathDeriv e σ q.1 q.2 = pathDeriv e (fun _ => x) q.1 q.2 :=
        pathDeriv_congr (hq.mono fun r hr => hσW r.1 hr)
      rw [h4 q.1 q.2 ((hσW q.1 hq.self_of_nhds).trans h0) (fun b => by rw [defect, h8]; exact hd b),
        h8]
    · filter_upwards [(continuous_snd.tendsto (t, y)).eventually (isOpen_interior.mem_nhds
        (show y ∈ interior W' by rw [show y = _ from hr]; exact hTW i r hk))] with q hq
      exact hσ'W q.1 (interior_subset hq)
  · have hyW' : y ∉ W' := fun h => hyW (hWW' h)
    refine isMovingSectionAt_of_defect hn1 hv1 hσ' hσ'v ?_ ?_ fun h0 w hw hw0 => ?_
    · simpa only [hσ'0] using hσS (show b₀ < ς * t by linarith) hyW'
    · filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun q : ℝ × Y => ς * q.1)).mem_nhds (show b₀ + 1 / 2 < ς * t by linarith),
        (continuous_snd.tendsto (t, y)).eventually ((eventually_nhdsSet_iff_forall.1 hf1) y hyW)]
        with q hq hq'
      exact h3 q.1 q.2 (by rw [hθ1 _ (le_of_lt hq), hq', one_mul])
    · have h7 := h6 (t, y) (hW'c hyW') (by rwa [show σ' t y = 0 from h0, norm_zero]) w hw
      rw [show normalVector e σ' t y w = 0 from hw0, norm_zero] at h7
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h7 hc')

end SeibergWitten.VortexSurface
