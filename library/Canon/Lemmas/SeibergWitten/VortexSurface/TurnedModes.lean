/-
The modes of two sections with near zeros.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.NearCores
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSections
import Canon.Lemmas.SeibergWitten.VortexSurface.StripModes

/-!
# The modes of two sections with near zeros

Late in time the zeros of two sections `σ` and `σ₁` are near each other, and functions on a strip
are normal fields of both. If the vortices of `σ` and those of `σ₁` are near each other, up to a
gauge transformation `c`, then so are the modes of such functions near the zeros, compared with the
scale `ρ`; away from the zeros the modes are small.

## Main definitions

* `SeibergWitten.VortexSurface.IsSeen`: functions on a strip may have a field other than zero at a
  point.
* `SeibergWitten.VortexSurface.AreNearLifts`: functions on a strip are normal fields of two sections
  with near zeros.
* `SeibergWitten.VortexSurface.turnedModes`: the modes of both types, after a change of gauge.

## Main results

* `SeibergWitten.VortexSurface.AreNearLifts.exists_norm_turnedModes_sub_le`: the modes of both
  sections are near each other near the zeros.
* `SeibergWitten.VortexSurface.IsStripLift.exists_lintegral_turnedModes_le`: bounds for the modes.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexLine Topology Complex
open scoped ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {κ : ℝ} {f : ℂ → ℝ}

/-- The variations of a vortex depend continuously on the distance of its centre. -/
private theorem continuous_modeValue (hf : ContDiff ℝ ∞ f) :
    Continuous fun x : ℝ × ℍ[ℝ] × ℍ[ℝ] => modeValue κ f 1 x.1 x.2.1 x.2.2 := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => f s := hf.comp Complex.ofRealCLM.contDiff
  have h2 : Continuous fun s : ℝ => s ^ 2 * slope f s := by
    refine (continuous_id.mul (h1.continuous_deriv (by simp))).congr fun s => ?_
    obtain rfl | hs := eq_or_ne s 0
    · simp
    · show s * deriv (fun s : ℝ => f s) s = _
      rw [slope]
      field_simp
  have h3 : Continuous fun x : ℝ × ℝ × ℝ × ℍ[ℝ] × ℍ[ℝ] => WithLp.toLp 2
      (-(√(κ / 2) * (1 - (x.1 * Real.exp x.2.1) ^ 2)) • x.2.2.2.1,
        (Real.exp x.2.1 * (1 + x.2.2.1)) • x.2.2.2.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp (by fun_prop)
  refine (h3.comp (continuous_fst.prodMk ((h1.continuous.comp continuous_fst).prodMk
    ((h2.comp continuous_fst).prodMk continuous_snd)))).congr fun x => ?_
  simp only [modeValue, one_mul, one_smul, Function.comp_apply]

/-- Unit vectors `v`, `n`, derivatives `D` of a section at a point and `D'` at the centre of its
normal disc, its length, two motions and a factor. -/
private abbrev ModeData : Type :=
  (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 4 → ℍ[ℝ]) × (Fin 4 → ℍ[ℝ]) × ℝ × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]

/-- The modes of both types at a point, for such data. -/
private def modePair (κ : ℝ) (f : ℂ → ℝ) (v n : Fin 3 → ℝ) (D D' : Fin 4 → ℍ[ℝ]) (t : ℝ)
    (b b' h : ℍ[ℝ]) : SpinorPair × SpinorPair :=
  (modeValue κ f 1 t (star (∑ k, ⟪D k, alphaPart v n (∑ k, ⟪unit k, b⟫ • D' k)⟫ • unit k) * imQ v)
      (alphaPart v n (∑ k, ⟪unit k, b⟫ • D' k)),
    modeValue κ f 1 t (-(1 / 2 : ℝ) • (∑ k, unit k * (h * ∑ k, ⟪unit k, b'⟫ • D' k) * imQ n *
      star (D k)).im) (h * ∑ k, ⟪unit k, b'⟫ • D' k))

section

variable {X : Type*} [TopologicalSpace X] {v n : X → Fin 3 → ℝ} {t : X → ℝ} {q w b : X → ℍ[ℝ]}
  {D : X → Fin 4 → ℍ[ℝ]}

private theorem continuous_imQ (hv : Continuous v) : Continuous fun x => imQ (v x) :=
  imQCLM.continuous.comp hv

private theorem continuous_sum_smul (hb : Continuous b) (hD : Continuous D) :
    Continuous fun x => ∑ k, ⟪unit k, b x⟫ • D x k :=
  continuous_finsetSum _ fun k _ =>
    (continuous_const.inner hb).fun_smul ((continuous_apply k).comp hD)

private theorem continuous_alphaPart (hv : Continuous v) (hn : Continuous n) (hw : Continuous w) :
    Continuous fun x => alphaPart (v x) (n x) (w x) :=
  (hw.fun_sub (((continuous_imQ hv).fun_mul hw).fun_mul (continuous_imQ hn))).fun_const_smul _

private theorem continuous_modeValue_comp (hf : ContDiff ℝ ∞ f) (ht : Continuous t)
    (hq : Continuous q) (hw : Continuous w) :
    Continuous fun x => modeValue κ f 1 (t x) (q x) (w x) := by
  have h := (continuous_modeValue (κ := κ) hf).comp (ht.prodMk (hq.prodMk hw))
  exact h

end

private theorem continuous_modePair (hf : ContDiff ℝ ∞ f) : Continuous fun x : ModeData =>
    modePair κ f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2 := by
  have hv : Continuous fun x : ModeData => x.1 := continuous_fst
  have hn : Continuous fun x : ModeData => x.2.1 := by fun_prop
  have hD (k : Fin 4) : Continuous fun x : ModeData => x.2.2.1 k := by fun_prop
  have hD' : Continuous fun x : ModeData => x.2.2.2.1 := by fun_prop
  have ht : Continuous fun x : ModeData => x.2.2.2.2.1 := by fun_prop
  have hb : Continuous fun x : ModeData => x.2.2.2.2.2.1 := by fun_prop
  have hb' : Continuous fun x : ModeData => x.2.2.2.2.2.2.1 := by fun_prop
  have hh : Continuous fun x : ModeData => x.2.2.2.2.2.2.2 := by fun_prop
  have hw := continuous_alphaPart hv hn (continuous_sum_smul hb hD')
  have hw' := hh.fun_mul (continuous_sum_smul hb' hD')
  have hq : Continuous fun x : ModeData => star (∑ k, ⟪x.2.2.1 k, alphaPart x.1 x.2.1
      (∑ k, ⟪unit k, x.2.2.2.2.2.1⟫ • x.2.2.2.1 k)⟫ • unit k) * imQ x.1 :=
    .fun_mul (.star (continuous_finsetSum _ fun k _ =>
      ((hD k).inner hw).fun_smul continuous_const)) (continuous_imQ hv)
  have hq' : Continuous fun x : ModeData => -(1 / 2 : ℝ) • (∑ k, unit k * (x.2.2.2.2.2.2.2 *
      ∑ k, ⟪unit k, x.2.2.2.2.2.2.1⟫ • x.2.2.2.1 k) * imQ x.2.1 * star (x.2.2.1 k)).im :=
    .fun_const_smul (Quaternion.continuous_im.comp (continuous_finsetSum _ fun k _ =>
      ((continuous_const.fun_mul hw').fun_mul (continuous_imQ hn)).fun_mul (hD k).star)) _
  exact (continuous_modeValue_comp hf ht hq hw).prodMk (continuous_modeValue_comp hf ht hq' hw')

/-- Multiplication from the right by a unit quaternion that commutes with `n` changes the gauge. -/
private theorem modePair_mul {v n : Fin 3 → ℝ} {c : ℍ[ℝ]} (hc : c * star c = 1)
    (hcn : imQ n * c = c * imQ n) (D D' : Fin 4 → ℍ[ℝ]) (t : ℝ) (b b' h : ℍ[ℝ]) :
    modePair κ f v n (fun k => D k * c) (fun k => D' k * c) t b b' h =
      (.toLp 2 ((modePair κ f v n D D' t b b' h).1.fst, (modePair κ f v n D D' t b b' h).1.snd * c),
        .toLp 2 ((modePair κ f v n D D' t b b' h).2.fst,
          (modePair κ f v n D D' t b b' h).2.snd * c)) := by
  have h1 (b : ℍ[ℝ]) : ∑ k, ⟪unit k, b⟫ • (D' k * c) = (∑ k, ⟪unit k, b⟫ • D' k) * c := by
    simp only [Finset.sum_mul, smul_mul_assoc]
  have h2 (w : ℍ[ℝ]) : alphaPart v n (w * c) = alphaPart v n w * c := by
    rw [alphaPart, alphaPart, smul_mul_assoc, sub_mul, mul_assoc _ (imQ n), hcn]
    simp only [mul_assoc]
  have h3 (a b : ℍ[ℝ]) : (a * c) * star (b * c) = a * star b := by
    rw [star_mul, mul_assoc, ← mul_assoc c, hc, one_mul]
  have h4 (a b : ℍ[ℝ]) : ⟪a * c, b * c⟫ = ⟪a, b⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, h3]
  have h5 (k : Fin 4) (w : ℍ[ℝ]) :
      unit k * (w * c) * imQ n * star (D k * c) = unit k * w * imQ n * star (D k) := by
    rw [← h3 (unit k * w * imQ n) (D k), mul_assoc _ (imQ n) c, hcn]
    simp only [mul_assoc]
  have h6 (q w : ℍ[ℝ]) : modeValue κ f 1 t q (w * c) =
      .toLp 2 ((modeValue κ f 1 t q w).fst, (modeValue κ f 1 t q w).snd * c) := by
    simp [modeValue]
  simp only [modePair, h1, h2, h4, h5, ← mul_assoc h, h6]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {d ρ : ℝ}
  {foot : ℝ × Y → ℝ × Y}

/-- The modes of both types near the zeros, in terms of the motion of the foot. -/
private theorem unitMode_eq_modePair {t : ℝ} {y : Y} (hd : 0 < d) (hσ : ‖σ t y‖ ≤ d / 3)
    {w w' : ℝ → Y → ℍ[ℝ]} {b b' h : ℍ[ℝ]}
    (hw : w (foot (t, y)).1 (foot (t, y)).2 = pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 b)
    (hw' : w' (foot (t, y)).1 (foot (t, y)).2 =
      h * pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 b') :
    (unitMode he u v κ f σ d foot w ρ t y, unitComode he u κ f σ d foot w' ρ t y) =
      ((√(∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ * ρ) • modePair κ f (v t y) (direction he u y)
        (fun k => pathDeriv e σ t y (unit k))
        (fun k => pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 (unit k)) (ρ * ‖σ t y‖) b b' h := by
  have h1 (w : ℝ → Y → ℍ[ℝ]) :
      spread σ d foot w t y = w (foot (t, y)).1 (foot (t, y)).2 := by
    rw [spread, tubeCutoff_eq_one hd hσ, one_smul]
  have h2 (r : ℝ) (q w : ℍ[ℝ]) : modeValue κ f ρ r q w = ρ • modeValue κ f 1 (ρ * r) q w := by
    simp [modeValue]
  rw [unitMode, unitComode, mode, comode, normalField, h1, h1, hw, hw', h2, h2, modePair,
    pathDeriv_eq_sum, pathDeriv_eq_sum σ _ _ b', mul_smul, Prod.smul_mk, Prod.smul_mk]
  rfl

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {v₁ : ℝ → Y → Fin 3 → ℝ} {Ω Ω₁ : Set (ℝ × Y)}
  {P B σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]} {d₁ K α β ς : ℝ} {foot₁ : ℝ × Y → ℝ × Y}
  {R R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {μ μ₁ : ℝ → Y → ℝ}
  {n : ℕ} {W : Fin n → Set ℂ} {π π₁ : ℝ × Y → ℂ}
  {L L' L₁ L₁' X X' X₁ X₁' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
  {A A' C A₁ A₁' C₁ : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}
  {H H₁ : ℝ × Y → ℍ[ℝ]} {D D₁ : Set (ℝ × Y)} {χ : Fin n → ℂ → ℝ} {m : ℝ → Y → ℝ}

/-- At `p` functions on a strip may have a normal field, or a value of the linearised equation,
other than zero, if they are multiplied by the functions `χ j`. -/
def IsSeen {Y : Type*} (χ : Fin n → ℂ → ℝ) (π : ℝ × Y → ℂ)
    (L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) (p : ℝ × Y) : Prop :=
  ∃ b : EuclideanSpace ℂ (Fin n), L p (.toLp 2 fun j => χ j (π p) • b j) ≠ 0 ∨
    L' p (.toLp 2 fun j => χ j (π p) • b j) ≠ 0

/-- Functions on a strip are normal fields of two sections `σ` and `σ₁`. At the end `ς` of the time
the zeros of both are near each other where functions that are multiplied by the functions `χ j`
have a field other than zero. On the sets `D` and `D₁` the fields are given by the motions `X`, `X'`
and `X₁`, `X₁'` with the factors `H` and `H₁`. -/
structure AreNearLifts (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v v₁ : ℝ → Y → Fin 3 → ℝ)
    (σ σ₁ : ℝ → Y → ℍ[ℝ]) (d d₁ : ℝ) (foot foot₁ : ℝ × Y → ℝ × Y) (K ς : ℝ) (χ : Fin n → ℂ → ℝ)
    (π π₁ : ℝ × Y → ℂ) (L L' L₁ L₁' X X' X₁ X₁' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ])
    (H H₁ : ℝ × Y → ℍ[ℝ]) (D D₁ : Set (ℝ × Y)) : Prop where
  isClosed : IsClosed D₁
  continuousOn : ContinuousOn π₁ D₁
  motion (p : ℝ × Y) (hp : p ∈ D) : ‖X p‖ ≤ K ∧ ‖X' p‖ ≤ K ∧ ‖H p‖ ≤ K ∧ ∀ b,
    L p b = pathDeriv e σ p.1 p.2 (X p b) ∧ L' p b = H p * pathDeriv e σ p.1 p.2 (X' p b)
  motion' (p : ℝ × Y) (hp : p ∈ D₁) : ‖X₁ p‖ ≤ K ∧ ‖X₁' p‖ ≤ K ∧ ‖H₁ p‖ ≤ K ∧ ∀ b,
    L₁ p b = pathDeriv e σ₁ p.1 p.2 (X₁ p b) ∧ L₁' p b = H₁ p * pathDeriv e σ₁ p.1 p.2 (X₁' p b)
  integral_le (r : ℝ) (hr : r ∈ Ioc 0 d₁) (b : ℂ → ℝ) (hb : Continuous b)
    (hbc : HasCompactSupport b) (hb0 : ∀ z, 0 ≤ b z) :
    IntegrableOn (fun p => b (π₁ (foot₁ p))) {p | ‖σ₁ p.1 p.2‖ < r ∧ foot₁ p ∈ D₁}
      (volume.prod (frameVolume e)) ∧
    ∫ p in {p | ‖σ₁ p.1 p.2‖ < r ∧ foot₁ p ∈ D₁}, b (π₁ (foot₁ p))
      ∂(volume.prod (frameVolume e)) ≤ K * r ^ 2 * ∫ z, b z
  tendsto {l : Filter (ℝ × Y)} (hl : Tendsto (fun p => ς * p.1) l atTop)
    (hσ : Tendsto (fun p => min ‖σ p.1 p.2‖ ‖σ₁ p.1 p.2‖) l (𝓝 0))
    (hp : ∀ᶠ p in l, ‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∨
      ‖σ₁ p.1 p.2‖ < d₁ ∧ IsSeen χ π₁ L₁ L₁' (foot₁ p)) :
    (∀ᶠ p in l, foot p ∈ D ∧ foot₁ p ∈ D₁) ∧
      Tendsto (fun p => ‖σ p.1 p.2‖ + ‖σ₁ p.1 p.2‖) l (𝓝 0) ∧
      Tendsto (fun p => v p.1 p.2 - v₁ p.1 p.2) l (𝓝 0) ∧
      Tendsto (fun p => π (foot p) - π₁ (foot₁ p)) l (𝓝 0) ∧
      Tendsto (fun p => X (foot p) - X₁ (foot₁ p)) l (𝓝 0) ∧
      Tendsto (fun p => X' (foot p) - X₁' (foot₁ p)) l (𝓝 0) ∧
      Tendsto (fun p => H (foot p) - H₁ (foot₁ p)) l (𝓝 0)
  exists_le (N : ℝ) : ∃ T, ∀ p : ℝ × Y,
    (‖σ p.1 p.2‖ < d → IsSeen χ π L L' (foot p) → T ≤ ς * (π (foot p)).im → N ≤ ς * p.1) ∧
    (‖σ₁ p.1 p.2‖ < d₁ → IsSeen χ π₁ L₁ L₁' (foot₁ p) → T ≤ ς * (π₁ (foot₁ p)).im → N ≤ ς * p.1)

omit [T2Space Y] [CompactSpace Y] in
/-- Points near the zeros, late in time. -/
private theorem AreNearLifts.exists_forall_norm_le
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    {τ : ℝ} (hτ : 0 < τ) : ∃ T r : ℝ, 0 < r ∧ ∀ p : ℝ × Y, T ≤ ς * p.1 →
      min ‖σ p.1 p.2‖ ‖σ₁ p.1 p.2‖ ≤ r → (‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∨
        ‖σ₁ p.1 p.2‖ < d₁ ∧ IsSeen χ π₁ L₁ L₁' (foot₁ p)) → (foot p ∈ D ∧ foot₁ p ∈ D₁) ∧
      ‖σ p.1 p.2‖ + ‖σ₁ p.1 p.2‖ ≤ τ ∧ ‖v p.1 p.2 - v₁ p.1 p.2‖ ≤ τ ∧
        ‖π (foot p) - π₁ (foot₁ p)‖ ≤ τ ∧ ‖X (foot p) - X₁ (foot₁ p)‖ ≤ τ ∧
        ‖X' (foot p) - X₁' (foot₁ p)‖ ≤ τ ∧ ‖H (foot p) - H₁ (foot₁ p)‖ ≤ τ := by
  set S : Set (ℝ × Y) := {p | ‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∨
    ‖σ₁ p.1 p.2‖ < d₁ ∧ IsSeen χ π₁ L₁ L₁' (foot₁ p)}
  obtain ⟨h0, h1⟩ := hN.tendsto (l := (comap (fun p : ℝ × Y => ς * p.1) atTop ⊓
    comap (fun p : ℝ × Y => min ‖σ p.1 p.2‖ ‖σ₁ p.1 p.2‖) (𝓝 0)) ⊓ 𝓟 S)
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_left))
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_right))
    (eventually_inf_principal.2 (.of_forall fun _ h => h))
  have h2 := (h1.1.prodMk_nhds (h1.2.1.prodMk_nhds (h1.2.2.1.prodMk_nhds (h1.2.2.2.1.prodMk_nhds
    (h1.2.2.2.2.1.prodMk_nhds h1.2.2.2.2.2))))).eventually (Metric.closedBall_mem_nhds _ hτ)
  obtain ⟨⟨T, r⟩, ⟨-, hr⟩, h3⟩ := (((atTop_basis.comap _).inf
    (Metric.nhds_basis_closedBall.comap _)).inf_principal S).eventually_iff.1 (h0.and h2)
  refine ⟨T, r, hr, fun p hT hp hS => ?_⟩
  have h4 := h3 (x := p) ⟨⟨hT, ?_⟩, hS⟩
  · simp only [Prod.dist_eq, max_le_iff, dist_zero_right] at h4
    obtain ⟨h4, h5, h6⟩ := h4
    exact ⟨h4, (le_abs_self _).trans h5, h6⟩
  · rw [mem_preimage, mem_closedBall_zero_iff, Real.norm_of_nonneg]
    · exact hp
    · positivity

/-- Late points near the zeros of one section are near those of the other one. -/
private theorem AreNearLifts.exists_forall_le
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (h₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁) (hσ : IsTransverseSection he u v σ)
    (hσ₁ : IsTransverseSection he u v₁ σ₁) (hm : HasBoundedDerivs e m)
    (hmχ : ∃ T, ∀ p : ℝ × Y, T ≤ ς * p.1 → σ p.1 p.2 = 0 ∧ IsSeen χ π L L' p ∨
      σ₁ p.1 p.2 = 0 ∧ IsSeen χ π₁ L₁ L₁' p → 2 ≤ m p.1 p.2) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r > 0, ∀ N, ∃ T, ∀ p : ℝ × Y, min ‖σ p.1 p.2‖ ‖σ₁ p.1 p.2‖ ≤ r →
      (‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∧ T ≤ ς * (π (foot p)).im ∨
        ‖σ₁ p.1 p.2‖ < d₁ ∧ IsSeen χ π₁ L₁ L₁' (foot₁ p) ∧ T ≤ ς * (π₁ (foot₁ p)).im) →
      N ≤ ς * p.1 ∧ 1 ≤ m p.1 p.2 ∧ (foot p ∈ D ∧ foot₁ p ∈ D₁) ∧
      ‖σ p.1 p.2‖ + ‖σ₁ p.1 p.2‖ ≤ τ ∧ ‖v p.1 p.2 - v₁ p.1 p.2‖ ≤ τ ∧
        ‖π (foot p) - π₁ (foot₁ p)‖ ≤ τ ∧ ‖X (foot p) - X₁ (foot₁ p)‖ ≤ τ ∧
        ‖X' (foot p) - X₁' (foot₁ p)‖ ≤ τ ∧ ‖H (foot p) - H₁ (foot₁ p)‖ ≤ τ := by
  obtain ⟨A, hA⟩ := h.exists_abs_sub_foot_le hσ hm
  obtain ⟨A₁, hA₁⟩ := h₁.exists_abs_sub_foot_le hσ₁ hm
  obtain ⟨Tm, hTm⟩ := hmχ
  obtain ⟨T₀, r, hr, h0⟩ := hN.exists_forall_norm_le
    (τ := min τ (1 / (|A| + |A₁| + 1))) (by positivity)
  refine ⟨r, hr, fun N => ?_⟩
  obtain ⟨T, hT⟩ := hN.exists_le (max N (max T₀ Tm))
  simp only [max_le_iff] at hT
  refine ⟨T, fun p hp hS => ?_⟩
  have h1 : N ≤ ς * p.1 ∧ T₀ ≤ ς * p.1 ∧ Tm ≤ ς * p.1 :=
    hS.elim (fun h2 => (hT p).1 h2.1 h2.2.1 h2.2.2) fun h2 => (hT p).2 h2.1 h2.2.1 h2.2.2
  obtain ⟨hD, h2, h3, h4, h5, h6, h7⟩ := h0 p h1.2.1 hp
    (hS.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩)
  obtain ⟨h8, h9⟩ := le_min_iff.1 h2
  have key {x a : ℝ} (ha : a ≤ |A| + |A₁|) (hx : 0 ≤ x) (hxτ : x ≤ 1 / (|A| + |A₁| + 1)) {q : ℝ}
      (hq : 2 ≤ q) (h : |m p.1 p.2 - q| ≤ a * x) : 1 ≤ m p.1 p.2 := by
    rw [le_div_iff₀ (by positivity)] at hxτ
    linarith [neg_le_of_abs_le h, mul_le_mul_of_nonneg_right ha hx]
  refine ⟨h1.1, ?_, hD, h8, h3.trans (min_le_left _ _), h4.trans (min_le_left _ _),
    h5.trans (min_le_left _ _), h6.trans (min_le_left _ _), h7.trans (min_le_left _ _)⟩
  obtain ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ := hS
  · have k4 := h.isRetraction.eq_zero p k1
    have k5 := h.isRetraction.eq_self (foot p) k4
    have k6 := (hT (foot p)).1 (by rw [k4, norm_zero]; exact h.isRetraction.pos) (by rwa [k5])
      (by rwa [k5])
    exact key (by linarith [le_abs_self A, abs_nonneg A₁]) (norm_nonneg _)
      (by linarith [norm_nonneg (σ₁ p.1 p.2)]) (hTm _ k6.2.2 (.inl ⟨k4, k2⟩)) (hA p.1 p.2 k1)
  · have k4 := h₁.isRetraction.eq_zero p k1
    have k5 := h₁.isRetraction.eq_self (foot₁ p) k4
    have k6 := (hT (foot₁ p)).2 (by rw [k4, norm_zero]; exact h₁.isRetraction.pos) (by rwa [k5])
      (by rwa [k5])
    exact key (by linarith [le_abs_self A₁, abs_nonneg A]) (norm_nonneg _)
      (by linarith [norm_nonneg (σ p.1 p.2)]) (hTm _ k6.2.2 (.inr ⟨k4, k2⟩)) (hA₁ p.1 p.2 k1)

/-- A change of gauge on the other side. -/
private theorem norm_sub_spinorSMul_conj {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (x y : ℍ[ℝ]) : ‖x - spinorSMul n (starRingEnd ℂ z) y‖ = ‖y - spinorSMul n z x‖ := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [← hn, Matrix.vec3_dotProduct]
    ring
  have h1 : spinorSMul n z (spinorSMul n (starRingEnd ℂ z) y) = y := by
    rw [spinorSMul_spinorSMul hn', mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp [spinorSMul]
  rw [← norm_spinorSMul hn' hz, norm_sub_rev y]
  conv_rhs => rw [← h1]
  simp only [spinorSMul, sub_mul]

/-- A quotient of lengths, for narrow vortices. -/
private theorem le_of_mul_le_add {s x C δ ρ η : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hs : η ≤ ρ * s) (hC : 2 * |C| ≤ η * ρ) (hCδ : 2 * |C| * δ ≤ η ^ 2)
    (h : s * x ≤ C * (s + δ) / ρ) : x ≤ η := by
  have hs0 : 0 < s := pos_of_mul_pos_right (hη.trans_le hs) hρ.le
  have h1 : |C| / ρ ≤ η / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have h2 : |C| * δ / ρ ≤ s * (η / 2) := by
    rw [div_le_iff₀ hρ]
    have h3 := mul_le_mul_of_nonneg_left hs hη.le
    linarith
  refine le_of_mul_le_mul_left ?_ hs0
  calc s * x ≤ C * (s + δ) / ρ := h
    _ ≤ |C| * (s + δ) / ρ := by
      gcongr
      exact le_abs_self C
    _ = s * (|C| / ρ) + |C| * δ / ρ := by ring
    _ ≤ s * (η / 2) + s * (η / 2) := add_le_add (mul_le_mul_of_nonneg_left h1 hs0.le) h2
    _ = s * η := by ring

/-- Near the zeros both sections and their derivatives are near each other, after a change of
gauge. -/
private theorem AreNearLifts.exists_forall_near
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (h₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁) (hσ : IsTransverseSection he u v σ)
    (hσ₁ : IsTransverseSection he u v₁ σ₁) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hμ₁ : ∃ M, ∀ p ∈ Ω₁, |μ₁ p.1 p.2 - 1| ≤ M * ‖σ₁ p.1 p.2‖ ^ 2) (hm : HasBoundedDerivs e m)
    (hmΩ : ∀ t y, 0 < m t y → (t, y) ∈ Ω ∩ Ω₁)
    (hmχ : ∃ T, ∀ p : ℝ × Y, T ≤ ς * p.1 → σ p.1 p.2 = 0 ∧ IsSeen χ π L L' p ∨
      σ₁ p.1 p.2 = 0 ∧ IsSeen χ π₁ L₁ L₁' p → 2 ≤ m p.1 p.2) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ δ₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < δ₀ ∧ ∀ (ρ : ℝ) (c : Y → ℂ), ρ₀ ≤ ρ → (∀ y, ‖c y‖ = 1) →
      (∃ T, ∀ t y, T ≤ ς * t → 0 < m t y → ‖√(μ t y) • vortexSpinor κ f ρ σ B t y -
        spinorSMul (direction he u y) (c y) (√(μ₁ t y) • vortexSpinor κ f ρ σ₁ B₁ t y)‖ ≤
          δ₀ * ρ) →
      ∃ T, ∀ p : ℝ × Y,
        (‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∧ T ≤ ς * (π (foot p)).im ∨
          ‖σ₁ p.1 p.2‖ < d₁ ∧ IsSeen χ π₁ L₁ L₁' (foot₁ p) ∧ T ≤ ς * (π₁ (foot₁ p)).im) →
        (ρ * ‖σ p.1 p.2‖ ≤ r → ρ * ‖σ₁ p.1 p.2‖ ≤ ρ * ‖σ p.1 p.2‖ + 1 ∧ foot₁ p ∈ D₁) ∧
        (ρ * ‖σ₁ p.1 p.2‖ ≤ r → |ρ * ‖σ p.1 p.2‖ - ρ * ‖σ₁ p.1 p.2‖| ≤ η ∧
          (η ≤ ρ * ‖σ₁ p.1 p.2‖ → ∀ k, ‖pathDeriv e σ p.1 p.2 (unit k) -
            spinorSMul (direction he u p.2) (c p.2) (pathDeriv e σ₁ p.1 p.2 (unit k))‖ ≤ η) ∧
          (foot p ∈ D ∧ foot₁ p ∈ D₁) ∧
          ‖σ p.1 p.2‖ + ‖σ₁ p.1 p.2‖ ≤ η ∧ ‖v p.1 p.2 - v₁ p.1 p.2‖ ≤ η ∧
            ‖π (foot p) - π₁ (foot₁ p)‖ ≤ η ∧ ‖X (foot p) - X₁ (foot₁ p)‖ ≤ η ∧
            ‖X' (foot p) - X₁' (foot₁ p)‖ ≤ η ∧ ‖H (foot p) - H₁ (foot₁ p)‖ ≤ η) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, ρ₁, δ, hδ, h2⟩ := h.exists_norm_pathDeriv_sub_le h₁ hf hκ hμ hμ₁ (ς := ς) hm hmΩ r
  obtain ⟨C', ρ₂, δ', hδ', h3⟩ := h₁.exists_norm_pathDeriv_sub_le h hf hκ hμ₁ hμ (ς := ς) hm
    (fun t y h => (hmΩ t y h).symm) r
  obtain ⟨r₀, hr₀, h4⟩ := hN.exists_forall_le h h₁ hσ hσ₁ hm hmχ (τ := min η (min δ δ'))
    (by positivity)
  obtain ⟨δ₀, hδ₀, d1, d2, d3, d4, d5⟩ : ∃ δ₀ > 0, δ₀ ≤ δ ∧ δ₀ ≤ δ' ∧ (|C| + 1) * δ₀ ≤ 1 ∧
      (|C'| + 1) * δ₀ ≤ η ∧ (2 * |C'| + 1) * δ₀ ≤ η ^ 2 := by
    refine ⟨min δ (min δ' (min (1 / (|C| + 1)) (min (η / (|C'| + 1)) (η ^ 2 / (2 * |C'| + 1))))),
      by positivity, ?_⟩
    rw [← le_div_iff₀' (by positivity), ← le_div_iff₀' (by positivity),
      ← le_div_iff₀' (by positivity)]
    simp only [← le_min_iff, le_refl]
  refine ⟨max 1 (max (max ρ₁ ρ₂) (max (r / r₀) (max (1 / δ₀) (2 * |C'| / η)))), δ₀,
    le_max_left _ _, hδ₀, fun ρ c hρ hc hT => ?_⟩
  simp only [max_le_iff, div_le_iff₀ hr₀, div_le_iff₀ hη, div_le_iff₀ hδ₀] at hρ
  obtain ⟨hρ1, ⟨r1, r2⟩, r3, r4, r5⟩ := hρ
  rw [mul_comm ρ η] at r5
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have r6 : ρ⁻¹ ≤ δ₀ := (inv_le_iff_one_le_mul₀ hρ0).2 (by linarith)
  obtain ⟨T₀, hT₀⟩ := hT
  obtain ⟨T, hT⟩ := h4 (T₀ + |ς|)
  have hr {x : ℝ} (hx : ρ * x ≤ r) : x ≤ r₀ := by
    refine le_of_mul_le_mul_left ?_ hρ0
    linarith
  have hCρ {C x : ℝ} (h : x ≤ C * δ₀ / ρ) : ρ * x ≤ (|C| + 1) * δ₀ := by
    rw [le_div_iff₀ hρ0] at h
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hδ₀.le]
  have hc' (x : ℍ[ℝ]) (y : Y) : ‖spinorSMul (direction he u y) (c y) x‖ = ‖x‖ :=
    norm_spinorSMul (by rw [← hn1 y, Matrix.vec3_dotProduct]; ring) (hc y) x
  refine ⟨T, fun p hS => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨k1, k2, kD, k3, -⟩ := hT p ((min_le_left _ _).trans (hr hp)) hS
    simp only [le_min_iff] at k3
    refine ⟨?_, kD.2⟩
    have k5 := (h2 ρ δ₀ T₀ c r1 ⟨r6, d1⟩ hc hT₀ p.1 p.2 k1 k2 hp
      (by linarith [norm_nonneg (σ p.1 p.2)])).1
    have k6 := norm_sub_norm_le (spinorSMul (direction he u p.2) (c p.2) (σ₁ p.1 p.2)) (σ p.1 p.2)
    rw [hc', norm_sub_rev] at k6
    linarith [mul_le_mul_of_nonneg_left k6 hρ0.le, hCρ k5]
  · obtain ⟨k1, k2, kD, k3, k4⟩ := hT p ((min_le_right _ _).trans (hr hp)) hS
    simp only [le_min_iff] at k3 k4
    obtain ⟨k5, k6⟩ := h3 ρ δ₀ T₀ (fun y => starRingEnd ℂ (c y)) r2 ⟨r6, d2⟩
      (fun y => by rw [RCLike.norm_conj, hc]) (fun t y ht hm => by
        rw [norm_sub_spinorSMul_conj (hn1 y) (hc y)]
        exact hT₀ t y ht hm) p.1 p.2 k1 k2 hp (by linarith [norm_nonneg (σ₁ p.1 p.2)])
    rw [norm_sub_spinorSMul_conj (hn1 _) (hc _)] at k5
    refine ⟨?_, fun h5 k => ?_, kD, k3.1, k4.1.1, k4.2.1.1, k4.2.2.1.1, k4.2.2.2.1.1, k4.2.2.2.2.1⟩
    · have k7 := abs_norm_sub_norm_le (σ p.1 p.2)
        (spinorSMul (direction he u p.2) (c p.2) (σ₁ p.1 p.2))
      rw [hc'] at k7
      rw [← mul_sub, abs_mul, abs_of_pos hρ0]
      exact ((mul_le_mul_of_nonneg_left k7 hρ0.le).trans (hCρ k5)).trans d4
    · have k7 := k6 (unit k)
      rw [norm_sub_spinorSMul_conj (hn1 _) (hc _), norm_unit, mul_one] at k7
      exact le_of_mul_le_add hη hρ0 hδ₀.le h5 r5 (by linarith) k7

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The derivatives of the section near the zeros and at the centres of the normal discs. -/
private theorem exists_norm_pathDeriv_sub_foot_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) : ∃ C, 0 ≤ C ∧ ∀ t y,
      (∀ k, ‖pathDeriv e σ t y (unit k)‖ ≤ C) ∧ (‖σ t y‖ < d → ∀ k, ‖pathDeriv e σ t y (unit k) -
        pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 (unit k)‖ ≤ C * ‖σ t y‖) := by
  have h1 : HasBoundedDerivs e σ := ⟨hσ.contMDiff, hσ.exists_norm_le⟩
  choose M hM using fun k : Fin 4 => hσ.exists_norm_le [k]
  choose C hC using fun k j : Fin 4 => h.exists_abs_sub_foot_le hσ
    ((h1.pathDeriv he k).comp he (innerSL ℝ (unit j)).contDiff)
  refine ⟨∑ k, (|M k| + ∑ j, |C k j|), by positivity, fun t y => ⟨fun k => ?_, fun hp k => ?_⟩⟩
  · refine ((hM k t y).trans (le_abs_self _)).trans (le_trans (le_add_of_nonneg_right ?_)
      (Finset.single_le_sum (f := fun k => |M k| + ∑ j, |C k j|) (fun _ _ => by positivity)
        (Finset.mem_univ k)))
    positivity
  · set x := pathDeriv e σ t y (unit k) - pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 (unit k)
    have h2 : ‖x‖ ≤ (∑ j, |C k j|) * ‖σ t y‖ := by
      rw [← sum_inner_unit_smul x, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul, norm_unit, mul_one, inner_sub_right]
      exact (hC k j t y hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    refine h2.trans (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (abs_nonneg (M k)))
      (Finset.single_le_sum (f := fun k => |M k| + ∑ j, |C k j|) (fun _ _ => by positivity)
        (Finset.mem_univ k))) (norm_nonneg _))

variable (κ f he u v σ d foot) in
/-- The modes of both types, after a change of gauge. -/
def turnedModes (c : Y → ℂ) (w w' : ℝ → Y → ℍ[ℝ]) (ρ t : ℝ) (y : Y) :
    SpinorPair × SpinorPair :=
  (.toLp 2 ((unitMode he u v κ f σ d foot w ρ t y).fst,
      spinorSMul (direction he u y) (c y) (unitMode he u v κ f σ d foot w ρ t y).snd),
    .toLp 2 ((unitComode he u κ f σ d foot w' ρ t y).fst,
      spinorSMul (direction he u y) (c y) (unitComode he u κ f σ d foot w' ρ t y).snd))

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The turned modes near the zeros, in terms of the motion of the foot. -/
private theorem turnedModes_eq {t : ℝ} {y : Y} (hd : 0 < d) (hσ : ‖σ t y‖ ≤ d / 3)
    (hn : direction he u y ⬝ᵥ direction he u y = 1) {c : Y → ℂ} (hc : ‖c y‖ = 1)
    {w w' : ℝ → Y → ℍ[ℝ]} {b b' h : ℍ[ℝ]}
    (hw : w (foot (t, y)).1 (foot (t, y)).2 = pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 b)
    (hw' : w' (foot (t, y)).1 (foot (t, y)).2 =
      h * pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 b') :
    turnedModes κ f he u v σ d foot c w w' ρ t y =
      ((√(∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ * ρ) • modePair κ f (v t y) (direction he u y)
        (fun k => spinorSMul (direction he u y) (c y) (pathDeriv e σ t y (unit k)))
        (fun k => spinorSMul (direction he u y) (c y)
          (pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 (unit k))) (ρ * ‖σ t y‖) b b' h := by
  have h1 := unitMode_eq_modePair (he := he) (u := u) (v := v) (κ := κ) (f := f) (ρ := ρ) hd hσ hw
    hw'
  set q : ℍ[ℝ] := ((c y).re : ℍ[ℝ]) - (c y).im • imQ (direction he u y) with hq
  have h2 : q * star q = 1 := by
    have h3 : ‖q‖ = 1 := by
      have h3 := norm_spinorSMul (n := direction he u y)
        (by rw [← hn, Matrix.vec3_dotProduct]; ring) hc 1
      rwa [spinorSMul, one_mul, norm_one] at h3
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h3]
    norm_num
  have h3 : imQ (direction he u y) * q = q * imQ (direction he u y) := by
    rw [hq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, (Quaternion.coe_commutes _ _)]
  have h4 := modePair_mul (κ := κ) (f := f) (v := v t y) h2 h3
    (fun k => pathDeriv e σ t y (unit k))
    (fun k => pathDeriv e σ (foot (t, y)).1 (foot (t, y)).2 (unit k)) (ρ * ‖σ t y‖) b b' h
  simp only [spinorSMul, ← hq, h4]
  rw [Prod.ext_iff] at h1
  obtain ⟨h5, h6⟩ := h1
  simp only [Prod.smul_fst, Prod.smul_snd] at h5 h6
  simp only [turnedModes, h5, h6, spinorSMul, ← hq, WithLp.smul_fst, WithLp.smul_snd,
    smul_mul_assoc]
  rfl

/-- Unit vectors have components of absolute value at most one. -/
private theorem norm_le_one_of_dotProduct {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (i : Fin 3) :
    ‖v i‖ ≤ 1 := by
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hv, sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- **The modes near the zeros** of both sections are near each other, after a change of gauge. -/
theorem AreNearLifts.exists_norm_turnedModes_sub_le
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (h₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁) (hσ : IsTransverseSection he u v σ)
    (hσ₁ : IsTransverseSection he u v₁ σ₁) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hμ₁ : ∃ M, ∀ p ∈ Ω₁, |μ₁ p.1 p.2 - 1| ≤ M * ‖σ₁ p.1 p.2‖ ^ 2) (hm : HasBoundedDerivs e m)
    (hmΩ : ∀ t y, 0 < m t y → (t, y) ∈ Ω ∩ Ω₁)
    (hmχ : ∃ T, ∀ p : ℝ × Y, T ≤ ς * p.1 → σ p.1 p.2 = 0 ∧ IsSeen χ π L L' p ∨
      σ₁ p.1 p.2 = 0 ∧ IsSeen χ π₁ L₁ L₁' p → 2 ≤ m p.1 p.2) (r G : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ η > 0, ∃ ρ₀ δ₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < δ₀ ∧ ∀ (ρ : ℝ) (c : Y → ℂ), ρ₀ ≤ ρ →
      (∀ y, ‖c y‖ = 1) →
      (∃ T, ∀ t y, T ≤ ς * t → 0 < m t y → ‖√(μ t y) • vortexSpinor κ f ρ σ B t y -
        spinorSMul (direction he u y) (c y) (√(μ₁ t y) • vortexSpinor κ f ρ σ₁ B₁ t y)‖ ≤
          δ₀ * ρ) →
      ∃ T, ∀ p : ℝ × Y,
        (‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∧ T ≤ ς * (π (foot p)).im ∨
          ‖σ₁ p.1 p.2‖ < d₁ ∧ IsSeen χ π₁ L₁ L₁' (foot₁ p) ∧ T ≤ ς * (π₁ (foot₁ p)).im) →
        (ρ * ‖σ p.1 p.2‖ ≤ r → ρ * ‖σ₁ p.1 p.2‖ ≤ ρ * ‖σ p.1 p.2‖ + 1 ∧ foot₁ p ∈ D₁) ∧
        (ρ * ‖σ₁ p.1 p.2‖ ≤ r → foot₁ p ∈ D₁ ∧ ‖π (foot p) - π₁ (foot₁ p)‖ ≤ η ∧
          ∀ b b₁ : EuclideanSpace ℂ (Fin n), ‖b‖ ≤ G → ‖b₁‖ ≤ G →
            ‖b - b₁‖ ≤ G * ‖π (foot p) - π₁ (foot₁ p)‖ →
            let V := turnedModes κ f he u v σ d foot 1 (fun t y => L (t, y) b)
                (fun t y => L' (t, y) b) ρ p.1 p.2 -
              turnedModes κ f he u v₁ σ₁ d₁ foot₁ c (fun t y => L₁ (t, y) b₁)
                (fun t y => L₁' (t, y) b₁) ρ p.1 p.2
            ‖V‖ ≤ C₀ * ρ ∧ (η ≤ ρ * ‖σ₁ p.1 p.2‖ → ‖V‖ ≤ η * ρ)) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hd := h.isRetraction.pos
  have hd₁ := h₁.isRetraction.pos
  obtain ⟨E, hE0, hE⟩ := exists_norm_pathDeriv_sub_foot_le h hσ
  obtain ⟨E₁, hE₁0, hE₁⟩ := exists_norm_pathDeriv_sub_foot_le h₁ hσ₁
  obtain ⟨s, hs⟩ : ∃ s, s = (√(∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + E + E₁ + (|r| + 1) + (|K| + 1) * (|G| + 1) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hΦ := continuous_modePair (κ := κ) hf.contDiff
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ModeData) Z).exists_bound_of_continuousOn
    hΦ.continuousOn
  refine ⟨s * (2 * |C|), by positivity, fun η hη => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : ModeData) Z).uniformContinuousOn_of_continuous hΦ.continuousOn)
    (η / (s + 1)) (by positivity)
  obtain ⟨η', hη', l1, l2, l3, l4, l5⟩ : ∃ η' > 0, η' ≤ η ∧ η' ≤ 1 ∧ η' ≤ d / 3 ∧ η' ≤ d₁ / 3 ∧
      Z * η' ≤ δ := by
    refine ⟨min η (min 1 (min (d / 3) (min (d₁ / 3) (δ / Z)))), by positivity, ?_⟩
    rw [← le_div_iff₀' hZ0]
    simp only [← le_min_iff, le_refl]
  obtain ⟨ρ₀, δ₀, hρ₀, hδ₀, near⟩ := hN.exists_forall_near h h₁ hσ hσ₁ hf hκ hμ hμ₁ hm hmΩ hmχ r hη'
  refine ⟨ρ₀, δ₀, hρ₀, hδ₀, fun ρ c hρ hc hT => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le (hρ₀.trans hρ)
  obtain ⟨T, hT⟩ := near ρ c hρ hc hT
  refine ⟨T, fun p hS => ⟨(hT p hS).1, fun hp => ?_⟩⟩
  obtain ⟨k1, k2, ⟨kD, kD₁⟩, k3, k4, k5, k6, k7, k8⟩ := (hT p hS).2 hp
  refine ⟨kD₁, k5.trans l1, fun b b₁ hb hb₁ hbb => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := hN.motion' (foot₁ p) kD₁
  have n1 : ‖σ p.1 p.2‖ ≤ η' := by linarith [norm_nonneg (σ₁ p.1 p.2)]
  have n2 : ‖σ₁ p.1 p.2‖ ≤ η' := by linarith [norm_nonneg (σ p.1 p.2)]
  have n3 : ‖σ p.1 p.2‖ < d := by linarith
  have n4 : ‖σ₁ p.1 p.2‖ < d₁ := by linarith
  have m0 := (hN.motion (foot p) kD).2.2.2 b
  intro V
  obtain ⟨x, hx⟩ : ∃ x : ModeData, x = (v p.1 p.2, direction he u p.2,
    (fun k => spinorSMul (direction he u p.2) ((1 : Y → ℂ) p.2) (pathDeriv e σ p.1 p.2 (unit k))),
    (fun k => spinorSMul (direction he u p.2) ((1 : Y → ℂ) p.2)
      (pathDeriv e σ (foot p).1 (foot p).2 (unit k))),
    ρ * ‖σ p.1 p.2‖, X (foot p) b, X' (foot p) b, H (foot p)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ModeData, y = (v₁ p.1 p.2, direction he u p.2,
    (fun k => spinorSMul (direction he u p.2) (c p.2) (pathDeriv e σ₁ p.1 p.2 (unit k))),
    (fun k => spinorSMul (direction he u p.2) (c p.2)
      (pathDeriv e σ₁ (foot₁ p).1 (foot₁ p).2 (unit k))),
    ρ * ‖σ₁ p.1 p.2‖, X₁ (foot₁ p) b₁, X₁' (foot₁ p) b₁, H₁ (foot₁ p)) := ⟨_, rfl⟩
  let Φ (x : ModeData) := modePair κ f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
    x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2
  have hV : V = (s * ρ) • (Φ x - Φ y) := by
    have h1 := turnedModes_eq (he := he) (u := u) (v := v) (κ := κ) (f := f) (ρ := ρ) (c := 1) hd
      (n1.trans l3) (hn1 _) (by simp) (w := fun t y => L (t, y) b) (w' := fun t y => L' (t, y) b)
      m0.1 m0.2
    have h2 := turnedModes_eq (he := he) (u := u) (v := v₁) (κ := κ) (f := f) (ρ := ρ) (c := c) hd₁
      (n2.trans l4) (hn1 _) (hc _) (w := fun t y => L₁ (t, y) b₁) (w' := fun t y => L₁' (t, y) b₁)
      (m4 b₁).1 (m4 b₁).2
    simp only [V, h1, h2, ← hs, ← smul_sub, Φ, hx, hy]
  have hc1 (c : ℂ) (hc : ‖c‖ = 1) (q : ℍ[ℝ]) : ‖spinorSMul (direction he u p.2) c q‖ = ‖q‖ :=
    norm_spinorSMul (by rw [← hn1 p.2, Matrix.vec3_dotProduct]; ring) hc q
  have hKG : 0 ≤ |K| * |G| := by positivity
  have near {X X₁ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]} (hX : ‖X - X₁‖ ≤ η') (hX₁ : ‖X₁‖ ≤ K) :
      ‖X b‖ ≤ (|K| + 1) * (|G| + 1) ∧ ‖X₁ b₁‖ ≤ (|K| + 1) * (|G| + 1) ∧
        ‖X b - X₁ b₁‖ ≤ (|K| + 1) * (|G| + 1) * η' := by
    have h1 : ‖X‖ ≤ |K| + 1 := by linarith [norm_le_norm_add_norm_sub' X X₁, le_abs_self K]
    have h2 : ‖b‖ ≤ |G| + 1 := by linarith [le_abs_self G]
    have h3 : ‖b₁‖ ≤ |G| + 1 := by linarith [le_abs_self G]
    have h4 : ‖X₁‖ ≤ |K| + 1 := by linarith [le_abs_self K]
    refine ⟨(X.le_opNorm b).trans (by gcongr), (X₁.le_opNorm b₁).trans (by gcongr), ?_⟩
    have h5 : X b - X₁ b₁ = (X - X₁) b + X₁ (b - b₁) := by
      rw [sub_apply, map_sub]
      abel
    have h6 : ‖b - b₁‖ ≤ |G| * η' := hbb.trans (mul_le_mul (le_abs_self G) k5 (norm_nonneg _)
      (abs_nonneg G))
    rw [h5]
    calc ‖(X - X₁) b + X₁ (b - b₁)‖ ≤ η' * |G| + |K| * (|G| * η') :=
          norm_add_le_of_le (((X - X₁).le_opNorm b).trans (mul_le_mul hX (hb.trans (le_abs_self G))
            (norm_nonneg _) hη'.le)) ((X₁.le_opNorm _).trans (mul_le_mul (hX₁.trans (le_abs_self K))
              h6 (norm_nonneg _) (abs_nonneg K)))
      _ ≤ (|K| + 1) * (|G| + 1) * η' := by
          have h7 : 0 ≤ (|K| + 1) * η' := by positivity
          linarith
  obtain ⟨q1, q2, q3⟩ := near k6 m1
  obtain ⟨q4, q5, q6⟩ := near k7 m2
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ : 1 ≤ Z ∧ E ≤ Z ∧ E₁ ≤ Z ∧ |r| + 1 ≤ Z ∧
      (|K| + 1) * (|G| + 1) ≤ Z ∧ |K| + 1 ≤ Z := by
    have h1 := abs_nonneg K
    have h2 := abs_nonneg G
    have h3 := abs_nonneg r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hρσ : ρ * ‖σ p.1 p.2‖ ≤ Z := by linarith [le_of_abs_le k1, le_abs_self r]
  have hρσ₁ : ρ * ‖σ₁ p.1 p.2‖ ≤ Z := by linarith [le_abs_self r]
  have hxZ : x ∈ Metric.closedBall 0 Z := by
    simp only [hx, mem_closedBall_zero_iff, Prod.norm_mk, max_le_iff,
      pi_norm_le_iff_of_nonneg hZ0.le, hc1 _ norm_one, Pi.one_apply,
      Real.norm_of_nonneg (mul_nonneg hρ0.le (norm_nonneg (σ p.1 p.2)))]
    exact ⟨fun i => (norm_le_one_of_dotProduct (h.dotProduct_self _ _) i).trans z1,
      fun i => (norm_le_one_of_dotProduct (hn1 _) i).trans z1, fun k => ((hE _ _).1 k).trans z2,
      fun k => ((hE _ _).1 k).trans z2, hρσ, q1.trans z5, q4.trans z5, by
        linarith [norm_le_norm_add_norm_sub' (H (foot p)) (H₁ (foot₁ p)), le_abs_self K]⟩
  have hyZ : y ∈ Metric.closedBall 0 Z := by
    simp only [hy, mem_closedBall_zero_iff, Prod.norm_mk, max_le_iff,
      pi_norm_le_iff_of_nonneg hZ0.le, hc1 _ (hc _),
      Real.norm_of_nonneg (mul_nonneg hρ0.le (norm_nonneg (σ₁ p.1 p.2)))]
    exact ⟨fun i => (norm_le_one_of_dotProduct (h₁.dotProduct_self _ _) i).trans z1,
      fun i => (norm_le_one_of_dotProduct (hn1 _) i).trans z1, fun k => ((hE₁ _ _).1 k).trans z3,
      fun k => ((hE₁ _ _).1 k).trans z3, hρσ₁, q2.trans z5, q5.trans z5, by
        linarith [le_abs_self K]⟩
  rw [hV, norm_smul, Real.norm_of_nonneg (by positivity)]
  constructor
  · have h1 := norm_sub_le_of_le (hC x hxZ) (hC y hyZ)
    calc s * ρ * ‖Φ x - Φ y‖ ≤ s * ρ * (|C| + |C|) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact add_le_add (le_abs_self C) (le_abs_self C)
      _ = s * (2 * |C|) * ρ := by ring
  · intro hη₁
    have h1' (q : ℍ[ℝ]) : spinorSMul (direction he u p.2) 1 q = q := by simp [spinorSMul]
    have h1 : dist x y ≤ δ := by
      have h2 := k2 (l1.trans hη₁)
      have h3 : 1 * η' ≤ δ := (mul_le_mul_of_nonneg_right z1 hη'.le).trans l5
      have h4 : (|K| + 1) * (|G| + 1) * η' ≤ δ := (mul_le_mul_of_nonneg_right z5 hη'.le).trans l5
      rw [one_mul] at h3
      rw [dist_eq_norm]
      simp only [hx, hy, Prod.mk_sub_mk, Prod.norm_mk, max_le_iff, Pi.sub_apply, sub_self,
        pi_norm_le_iff_of_nonneg hδ.le]
      refine ⟨fun i => ((norm_le_pi_norm (v p.1 p.2 - v₁ p.1 p.2) i).trans k4).trans h3,
        fun i => by simpa using hδ.le, fun k => ?_, fun k => ?_, ?_, q3.trans h4, q6.trans h4,
        k8.trans h3⟩
      · rw [Pi.one_apply, h1']
        exact (h2 k).trans h3
      · have h5 := (hE p.1 p.2).2 n3 k
        have h6 := (hE₁ p.1 p.2).2 n4 k
        rw [norm_sub_rev] at h5
        rw [← hc1 _ (hc p.2)] at h6
        have h7 := norm_add_le_of_le (norm_add_le_of_le h5 (h2 k)) h6
        have h8 := mul_le_mul_of_nonneg_left n1 hE0
        have h9 := mul_le_mul_of_nonneg_left n2 hE₁0
        have h10 : (1 + E + E₁) * η' ≤ Z * η' := by
          refine mul_le_mul_of_nonneg_right ?_ hη'.le
          rw [hZ]
          linarith [mul_nonneg (add_nonneg (abs_nonneg K) zero_le_one)
            (add_nonneg (abs_nonneg G) zero_le_one), abs_nonneg r]
        rw [Pi.one_apply, h1']
        refine le_trans (le_of_eq_of_le (congrArg norm ?_) h7) (by linarith)
        simp only [spinorSMul, sub_mul]
        abel
      · exact k1.trans h3
    have h2 := hδ' x hxZ y hyZ h1
    rw [dist_eq_norm] at h2
    calc s * ρ * ‖Φ x - Φ y‖ ≤ s * ρ * (η / (s + 1)) := by gcongr
      _ = s / (s + 1) * (η * ρ) := by ring
      _ ≤ 1 * (η * ρ) := by
        gcongr
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      _ = η * ρ := one_mul _

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Changes of gauge keep the length of the modes. -/
private theorem norm_turnedModes {t : ℝ} {y : Y} (hn : direction he u y ⬝ᵥ direction he u y = 1)
    {c : Y → ℂ} (hc : ‖c y‖ = 1) (w w' : ℝ → Y → ℍ[ℝ]) :
    ‖turnedModes κ f he u v σ d foot c w w' ρ t y‖ =
      max ‖unitMode he u v κ f σ d foot w ρ t y‖ ‖unitComode he u κ f σ d foot w' ρ t y‖ := by
  have h1 (V : SpinorPair) : ‖(WithLp.toLp 2 (V.fst, spinorSMul (direction he u y) (c y) V.snd) :
      SpinorPair)‖ = ‖V‖ := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    show √(‖V.fst‖ ^ 2 + ‖spinorSMul (direction he u y) (c y) V.snd‖ ^ 2) = _
    rw [norm_spinorSMul (by rw [← hn, Matrix.vec3_dotProduct]; ring) hc]
  rw [turnedModes, Prod.norm_mk, h1, h1]

/-- Bounds for a pair, in terms of both entries. -/
private theorem enorm_smul_sq_le {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {V : F} {a b : F'} (h : ‖V‖ = max ‖a‖ ‖b‖) (x : ℝ) :
    ‖x • V‖ₑ ^ 2 ≤ ‖x • a‖ₑ ^ 2 + ‖x • b‖ₑ ^ 2 := by
  obtain h1 | h1 := max_choice ‖a‖ ‖b‖
  · rw [enorm_smul, ← enorm_norm V, h, h1, enorm_norm, ← enorm_smul]
    exact le_add_right le_rfl
  · rw [enorm_smul, ← enorm_norm V, h, h1, enorm_norm, ← enorm_smul]
    exact le_add_left le_rfl

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A field near the zeros, if `m` is not small at the zeros where the field is not zero. -/
private theorem isTestField_curveRegion (h : IsRetraction e σ d foot R)
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (hm : Continuous fun p : ℝ × Y => m p.1 p.2)
    {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ (spread σ d foot η))
    (hηm : ∀ t y, σ t y = 0 → η t y ≠ 0 → 1 ≤ m t y) :
    IsTestField (curveRegion σ d foot {p | 1 ≤ m p.1 p.2}) (spread σ d foot η) := by
  refine ⟨hη.1, hη.2.1, fun p hp hpd => ?_⟩
  by_contra h1
  have h2 : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.norm continuous_const
  have h3 : ∀ᶠ q in 𝓝 p, m (foot q).1 (foot q).2 < 1 :=
    ((hm.tendsto _).comp (h.contMDiffOn.continuousOn.continuousAt (h2.mem_nhds hpd))).eventually_lt
      tendsto_const_nhds (not_le.1 h1)
  obtain ⟨q, h4, h5, h6⟩ := ((mem_closure_iff_frequently.1 hp).and_eventually
    (h3.and (h2.mem_nhds hpd))).exists
  exact h5.not_ge (hηm _ _ (h.eq_zero q h6) fun h7 => h4 (by
    show tubeCutoff σ d q.1 q.2 • η (foot q).1 (foot q).2 = 0
    rw [h7, smul_zero]))

/-- **Bounds for the modes of functions on a strip.** The modes are concentrated near the zeros. -/
theorem IsStripLift.exists_lintegral_turnedModes_le
    (hL : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hf : IsProfile κ f) (hκ : 0 < κ) (hm : HasBoundedDerivs e m)
    (hmΩ : ∀ t y, 0 < m t y → (t, y) ∈ Ω) : ∃ C₀ : ℝ≥0, ∀ (ρ : ℝ) (c : Y → ℂ)
      (a : ℂ → EuclideanSpace ℂ (Fin n)), 1 ≤ ρ → Continuous c → (∀ y, ‖c y‖ = 1) →
      (∀ j, IsPlaneTest (W j) fun z => a z j) →
      (∀ p : ℝ × Y, σ p.1 p.2 = 0 → L p (a (π p)) ≠ 0 ∨ L' p (a (π p)) ≠ 0 → 1 ≤ m p.1 p.2) →
      let V := turnedModes κ f he u v σ d foot c (fun t y => L (t, y) (a (π (t, y))))
        (fun t y => L' (t, y) (a (π (t, y)))) ρ
      Continuous (fun p : ℝ × Y => V p.1 p.2) ∧ ∀ x ∈ ({fun _ => 1, fun p => ρ * ‖σ p.1 p.2‖} :
        Set (ℝ × Y → ℝ)), ∫⁻ p : ℝ × Y, ‖x p • V p.1 p.2‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
          C₀ * ∫⁻ z, ‖a z‖ₑ ^ 2 := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have h' : IsCurveSetting he u v (curveRegion σ d foot {p | 1 ≤ m p.1 p.2}) σ P B d foot R :=
    { h with isNormalSection := h.isNormalSection_curveRegion hσ hm hmΩ }
  obtain ⟨C₁, hC₁, h1⟩ := h'.exists_pathMean_unitMode_le hf hκ
  refine ⟨2 * (C₁ ^ 2 * |K|).toNNReal, fun ρ c a hρ hc hc1 ha ham => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hac : Continuous a := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => (ha j).contDiff.continuous)
  have hac' : HasCompactSupport a :=
    .intro (isCompact_iUnion fun j => (ha j).hasCompactSupport.isCompact) fun z hz =>
      PiLp.ext fun j => image_eq_zero_of_notMem_tsupport (f := fun z => a z j)
        fun h => hz (mem_iUnion.2 ⟨j, h⟩)
  have key {w : ℝ → Y → ℍ[ℝ]} {M : ℝ → Y → SpinorPair} (hw : IsTestField univ w)
      (hwΩ : IsTestField (curveRegion σ d foot {p | 1 ≤ m p.1 p.2}) (spread σ d foot w))
      (hM : M ∈ ({unitMode he u v κ f σ d foot w ρ, unitComode he u κ f σ d foot w ρ} :
        Set (ℝ → Y → SpinorPair))) (hMc : IsTestField univ M)
      (hwa : curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2) :
      ∀ x ∈ ({fun _ => 1, fun p => ρ * ‖σ p.1 p.2‖} : Set (ℝ × Y → ℝ)),
        ∫⁻ p : ℝ × Y, ‖x p • M p.1 p.2‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
          (C₁ ^ 2 * |K|).toNNReal * ∫⁻ z, ‖a z‖ₑ ^ 2 := by
    obtain ⟨k1, k2⟩ := h1 ρ 1 w (fun t y => ‖σ t y‖) hρ zero_le_one hw hwΩ (by simp) M hM
    have k3 {b : ℝ × Y → ℝ} (hb : Continuous b)
        (hbM : pathMean e (fun t y => b (t, y) • M t y) ≤
          C₁ * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) :
        ∫⁻ p : ℝ × Y, ‖b p • M p.1 p.2‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
          (C₁ ^ 2 * |K|).toNNReal * ∫⁻ z, ‖a z‖ₑ ^ 2 := by
      have k4 : IsCompactPath fun t y => b (t, y) • M t y :=
        hMc.isCompactPath.of_eq_zero (hb.smul hMc.1.continuous) fun t y h => by rw [h, smul_zero]
      rw [FloerAnalysis.lintegral_enorm_sq_eq ((k4.memLp he 2).integrable_norm_pow two_ne_zero),
        FloerAnalysis.lintegral_enorm_sq_eq
          ((hac.memLp_of_hasCompactSupport hac').integrable_norm_pow two_ne_zero),
        ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k5 : 0 ≤ ∫ z, ‖a z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have k6 := hbM.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hwa.trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) k5))) hC₁)
      have k7 := pow_le_pow_left₀ (pathMean_nonneg _) k6 2
      rw [pathMean_sq, mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at k7
      exact k7
    rintro x (rfl | rfl)
    · exact k3 continuous_const (by simpa only [one_smul] using k1)
    · refine k3 (continuous_const.mul h.isNormalSection.contMDiff.continuous.norm) ?_
      rw [one_mul] at k2
      refine le_of_eq_of_le ?_ k2
      rw [pathMean, pathMean, ← Real.sqrt_sq hρ0.le, ← Real.sqrt_mul (sq_nonneg ρ),
        ← integral_const_mul, Real.sqrt_sq hρ0.le]
      simp only [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  obtain ⟨η, _, hη, -, hηv, hη0, hηΩ⟩ := hL.exists_field a ha
  obtain ⟨q, hq, hqv, hq0, hqΩ⟩ := hL.exists_conormal a ha
  intro V
  have hM : IsTestField univ (unitMode he u v κ f σ d foot η ρ) :=
    .smul (isTestField_mode hf hρ0 hn hn1 h.contMDiff h.dotProduct_self
        h.isNormalSection.contMDiff h.isNormalSection.imQ_mul
        (isTestField_normalField hn h.contMDiff (hηΩ univ fun _ _ _ => mem_univ _))) _
  have hM' : IsTestField univ (unitComode he u κ f σ d foot q ρ) :=
    .smul (isTestField_comode hf hρ0 hn hn1 h.contMDiff h.dotProduct_self
        h.isNormalSection.contMDiff h.isNormalSection.imQ_mul (hqΩ univ fun _ _ _ => mem_univ _)) _
  have hσc := h.isNormalSection.contMDiff.continuous
  have hη' := isTestField_curveRegion h.isRetraction hσc hm.contMDiff.continuous
    (hηΩ univ fun _ _ _ => mem_univ _) fun t y h0 h1 => ham (t, y) h0 (.inl ((hη0 t y h0).1 ▸ h1))
  have hq' := isTestField_curveRegion h.isRetraction hσc hm.contMDiff.continuous
    (hqΩ univ fun _ _ _ => mem_univ _) fun t y h0 h1 => ham (t, y) h0 (.inr (hq0 t y h0 ▸ h1))
  have k1 := key hη hη' (.inl rfl) hM (hL.curveIntegral_le η hη.1.continuous a ha
    (.inl fun t y h0 => (hη0 t y h0).1))
  have k2 := key hq hq' (.inr rfl) hM' (hL.curveIntegral_le q hq.1.continuous a ha
    (.inr hq0))
  -- Fields that are constant on normal discs depend on the values at the curve.
  have hspread {w w' : ℝ → Y → ℍ[ℝ]} (hw : ∀ t y, σ t y = 0 → w t y = w' t y) :
      spread σ d foot w = spread σ d foot w' := by
    have hd := h.isRetraction
    funext t y
    rcases lt_or_ge ‖σ t y‖ d with h1 | h1
    · rw [spread, spread, hw _ _ (hd.eq_zero (t, y) h1)]
    · have h2 : 2 - 3 * ‖σ t y‖ / d ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hd.pos]
        linarith [hd.pos]
      rw [spread, spread, tubeCutoff, Real.smoothTransition.zero_of_nonpos h2, zero_smul, zero_smul]
  have hV : V = turnedModes κ f he u v σ d foot c η q ρ := by
    have h4 := hspread fun t y h0 => (hη0 t y h0).1
    have h5 := hspread hq0
    have h6 : normalField he u v σ d foot η =
        normalField he u v σ d foot fun t y => L (t, y) (a (π (t, y))) :=
      funext₂ fun t y => by rw [normalField, normalField, h4]
    exact funext₂ fun t y => by simp only [V, turnedModes, unitMode, unitComode, h5, h6]
  constructor
  · have h3 : Continuous fun p : ℝ × Y =>
        (((c p.2).re : ℍ[ℝ]) - (c p.2).im • imQ (direction he u p.2)) := by
      have h4 := hc.comp (continuous_snd (X := ℝ) (Y := Y))
      exact (Quaternion.continuous_coe.comp (continuous_re.comp h4)).fun_sub
        ((continuous_im.comp h4).fun_smul (continuous_imQ (hn.continuous.comp continuous_snd)))
    have h4 {M : ℝ → Y → SpinorPair} (hM : IsTestField univ M) : Continuous fun p : ℝ × Y =>
        (.toLp 2 ((M p.1 p.2).fst, spinorSMul (direction he u p.2) (c p.2) (M p.1 p.2).snd) :
          SpinorPair) := by
      have h5 := (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hM.1.continuous
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
        ((continuous_fst.comp h5).prodMk ((continuous_snd.comp h5).fun_mul h3))
    rw [hV]
    exact (h4 hM).prodMk (h4 hM')
  · intro x hx
    have h3 : Continuous x := by
      obtain rfl | rfl := hx
      · exact continuous_const
      · exact continuous_const.mul h.isNormalSection.contMDiff.continuous.norm
    refine (lintegral_mono fun p => enorm_smul_sq_le (hV ▸ norm_turnedModes (hn1 p.2) (hc1 p.2) η q)
      (x p)).trans ?_
    rw [lintegral_add_left' ((h3.fun_smul hM.1.continuous).aestronglyMeasurable.enorm.pow_const 2)]
    refine (add_le_add (k1 x hx) (k2 x hx)).trans_eq ?_
    push_cast
    ring

end SeibergWitten.VortexSurface
