/-
The limits of paths of pairs, of variations and of gauge transformations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros

/-!
# Pairs between a solution and an approximate solution

Let a solution of the Seiberg-Witten equations on the product of the line with a three-manifold be
a small variation `V` of an explicit path `(A, φ)` of pairs, after a gauge transformation with the
phase `θ`. The pairs between them are `(A, φ) + r V`, turned by the phase `f θ`. At both ends they
tend to static pairs of the same kind.

## Main definitions

* `SeibergWitten.VortexSurface.turnedForm`, `SeibergWitten.VortexSurface.turnedSpinor`: the pairs
  between them.
* `SeibergWitten.VortexSurface.TendsToStatic`: static limits.

## Main results

* `SeibergWitten.VortexSurface.TendsToStatic.exists_turned`: **limits** of the pairs between them.
* `SeibergWitten.VortexSurface.IsNearbyEnd.tendsToStatic`: **ends of small variations.**
* `SeibergWitten.VortexSurface.IsNearbyLine.exists_tendsToStatic`: **solutions near a path** that
  comes to rest are turned variations of it, with static limits.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

variable (e) in
/-- The one-form of the connection `A` after `r` times the variation `V` and the gauge
transformation with the phase `f` times `θ`. -/
def turnedForm (A : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (θ : ℝ → Y → ℝ) (f r t : ℝ) (y : Y) :
    ℍ[ℝ] :=
  A t y - 2 * star (r • V t y).fst - 2 * pathGradient e (fun t y => f * θ t y) t y

/-- The spinor `φ` after `r` times the variation `V` and the gauge transformation with the phase `f`
times `θ`. -/
def turnedSpinor (n : Y → Fin 3 → ℝ) (φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (θ : ℝ → Y → ℝ)
    (f r t : ℝ) (y : Y) : ℍ[ℝ] :=
  spinorSMul (n y) (exp ((f * θ t y : ℝ) * I)) (φ t y + (r • V t y).snd)

/-- At the end of the way there is the first connection. -/
theorem turnedForm_zero (A : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (θ : ℝ → Y → ℝ) :
    turnedForm e A V θ 0 0 = A := by
  funext t y
  have h1 : (0 : SpinorPair).fst = 0 := rfl
  have h2 (i : Fin 3) : frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 := by
    rw [frameDeriv, mfderiv_const]
    rfl
  have h3 : imQ (fun _ => 0) = 0 := imQCLM.map_zero
  simp [turnedForm, pathGradient_eq, h1, h2, h3]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- At the end of the way there is the first spinor. -/
theorem turnedSpinor_zero (n : Y → Fin 3 → ℝ) (φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
    (θ : ℝ → Y → ℝ) : turnedSpinor n φ V θ 0 0 = φ := by
  funext t y
  simp [turnedSpinor, spinorSMul]

/-- The connections `A`, the spinors `φ`, the variations `V` and the phases `θ` tend to static
ones. -/
structure TendsToStatic (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (l : Filter ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (θ : ℝ → Y → ℝ) (A' φ' : Y → ℍ[ℝ])
    (V' : Y → SpinorPair) (θ' : Y → ℝ) : Prop where
  contMDiff_form : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A'
  contMDiff_spinor : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ'
  contMDiff_variation : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V'
  contMDiff_phase : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ'
  tendstoUniformly : TendstoUniformly
    (fun t y => (A t y, φ t y, V t y, θ t y, pathGradient e θ t y))
    (fun y => (A' y, φ' y, V' y, θ' y, pathGradient e (fun _ => θ') 0 y)) l

/-- Gradients of differences with static functions. -/
private theorem pathGradient_sub_static {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) {η : Y → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η) (t : ℝ) (y : Y) :
    pathGradient e (fun t y => θ t y - η y) t y =
      pathGradient e θ t y - pathGradient e (fun _ => η) 0 y := by
  have h1 (i : Fin 3) : frameDeriv e i (fun y => θ t y - η y) y =
      frameDeriv e i (θ t) y - frameDeriv e i η y :=
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e i y))
      (((hθ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
        (x := y)).hasMFDerivAt.sub (hη.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt).mfderiv
  simp only [pathGradient_eq, deriv_sub_const, deriv_const, h1]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- Static limits after another static gauge transformation. -/
theorem TendsToStatic.sub_phase {l : Filter ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    {θ : ℝ → Y → ℝ} {A' φ' : Y → ℍ[ℝ]} {V' : Y → SpinorPair} {θ' : Y → ℝ}
    (h : TendsToStatic e l A φ V θ A' φ' V' θ')
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) {η : Y → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η) :
    TendsToStatic e l A φ V (fun t y => θ t y - η y) A' φ' V' fun y => θ' y - η y := by
  refine ⟨h.contMDiff_form, h.contMDiff_spinor, h.contMDiff_variation, h.contMDiff_phase.sub hη, ?_⟩
  let c (y : Y) : ℍ[ℝ] × ℍ[ℝ] × SpinorPair × ℝ × ℍ[ℝ] :=
    (0, 0, 0, η y, pathGradient e (fun _ => η) 0 y)
  have h1 : TendstoUniformly (fun _ : ℝ => c) c l :=
    fun u hu => .of_forall fun _ _ => refl_mem_uniformity hu
  have h2 := h.tendstoUniformly.sub h1
  simp only [pathGradient_sub_static hθ hη, pathGradient_sub_static (θ := fun _ => θ')
    (h.contMDiff_phase.comp contMDiff_snd) hη]
  simpa [Pi.sub_def, c] using h2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Continuous functions of functions that converge uniformly. -/
private theorem tendstoUniformly_comp [CompactSpace Y] {F G : Type*} [UniformSpace F]
    [UniformSpace G] {Φ : F → G} (hΦ : Continuous Φ) {f : ℝ → Y → F} (hf : ∀ t, Continuous (f t))
    {x : Y → F} (hx : Continuous x) {l : Filter ℝ} (h : TendstoUniformly f x l) :
    TendstoUniformly (fun t y => Φ (f t y)) (fun y => Φ (x y)) l :=
  ContinuousMap.tendsto_iff_tendstoUniformly.1
    (((ContinuousMap.continuous_postcomp (X := Y) ⟨Φ, hΦ⟩).tendsto ⟨x, hx⟩).comp
      (ContinuousMap.tendsto_iff_tendstoUniformly (F := fun t => ⟨f t, hf t⟩)
        (f := ⟨x, hx⟩).2 h))

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Pairs of functions that converge uniformly. -/
private theorem tendstoUniformly_prodMk {F G : Type*} [UniformSpace F] [UniformSpace G]
    {f : ℝ → Y → F} {g : ℝ → Y → G} {x : Y → F} {y : Y → G} {l : Filter ℝ}
    (h : TendstoUniformly f x l) (h' : TendstoUniformly g y l) :
    TendstoUniformly (fun t a => (f t a, g t a)) (fun a => (x a, y a)) l := fun u hu =>
  tendsto_diag.eventually (h.prodMk h' u hu)

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {θ : ℝ → Y → ℝ} {n : Y → Fin 3 → ℝ} (f r : ℝ)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Turned connections are linear in the gradient of the phase. -/
theorem turnedForm_eq
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
    turnedForm e A V θ f r =
      fun t y => A t y - 2 * star (r • V t y).fst - 2 * (f • pathGradient e θ t y) :=
  funext₂ fun t y => congrArg (fun a => A t y - 2 * star (r • V t y).fst - 2 * a) <|
    pathGradient_eq_smul fun w => by
      simpa [mul_comm] using pathDeriv_comp (e := e) (g := fun x : ℝ => f * x)
        (hθ.mdifferentiable (by simp) _) (by fun_prop) w

include he in
/-- Turned connections are smooth. -/
theorem contMDiff_turnedForm
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => turnedForm e A V θ f r p.1 p.2 :=
  (contMDiff_sub_two_mul_star_fst (V := fun t y => r • V t y) hA
    ((contDiff_const_smul _).contMDiff.comp hV)).sub
      ((contDiff_const.mul contDiff_id).comp_contMDiff
        (contMDiff_pathGradient he (contMDiff_const.mul hθ)))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Turned spinors are smooth. -/
theorem contMDiff_turnedSpinor (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => turnedSpinor n φ V θ f r p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => exp (t * I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have h2 := contDiff_spinorSMul.comp_contMDiff ((hn.comp contMDiff_snd).prodMk_space
    ((h1.comp_contMDiff ((contMDiff_const (c := f)).mul hθ)).prodMk_space (contMDiff_add_snd
      (V := fun t y => r • V t y) hφ ((contDiff_const_smul r).contMDiff.comp hV))))
  exact h2

section Turned

variable [CompactSpace Y] {l : Filter ℝ} {A' φ' : Y → ℍ[ℝ]} {V' : Y → SpinorPair} {θ' : Y → ℝ}
  (h : TendsToStatic e l A φ V θ A' φ' V' θ')
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
  (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
include he h hA hφ hV hθ

/-- **Turned pairs** tend to turned static pairs. -/
theorem TendsToStatic.exists_turned (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ∃ A'' φ'' : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A'' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ'' ∧
      turnedForm e (fun _ => A') (fun _ => V') (fun _ => θ') f r = (fun _ => A'') ∧
      turnedSpinor n (fun _ => φ') (fun _ => V') (fun _ => θ') f r = (fun _ => φ'') ∧
      TendstoUniformly (turnedForm e A V θ f r) A'' l ∧
      TendstoUniformly (turnedSpinor n φ V θ f r) φ'' l := by
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.2 :=
    h.contMDiff_form.comp contMDiff_snd
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.2 :=
    h.contMDiff_spinor.comp contMDiff_snd
  have hV' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V' p.2 :=
    h.contMDiff_variation.comp contMDiff_snd
  have hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ' p.2 :=
    h.contMDiff_phase.comp contMDiff_snd
  have hs : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨_, _, (contMDiff_turnedForm (he := he) (A := fun _ => A') (V := fun _ => V')
    (θ := fun _ => θ') f r hA' hV' hθ').comp hs, (contMDiff_turnedSpinor (φ := fun _ => φ')
      (V := fun _ => V') (θ := fun _ => θ') f r hn hφ' hV' hθ').comp hs,
    funext₂ fun t y => ?_, rfl, ?_⟩
  · simp only [turnedForm, pathGradient_eq, deriv_const, Function.comp_def]
  have hfst : Continuous fun f : SpinorPair => f.fst := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous
  have hsnd : Continuous fun f : SpinorPair => f.snd := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous
  have h0 {F : Type} [TopologicalSpace F] {f : ℝ → Y → F}
      (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (t : ℝ) : Continuous (f t) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have h1 (t : ℝ) : Continuous fun y =>
      (n y, A t y, φ t y, V t y, θ t y, pathGradient e θ t y) :=
    hn.continuous.prodMk ((h0 hA.continuous t).prodMk ((h0 hφ.continuous t).prodMk
      ((h0 hV.continuous t).prodMk ((h0 hθ.continuous t).prodMk
        (h0 (contMDiff_pathGradient he hθ).continuous t)))))
  have h2 : Continuous fun y =>
      (n y, A' y, φ' y, V' y, θ' y, pathGradient e (fun _ => θ') 0 y) :=
    hn.continuous.prodMk (h.contMDiff_form.continuous.prodMk (h.contMDiff_spinor.continuous.prodMk
      (h.contMDiff_variation.continuous.prodMk (h.contMDiff_phase.continuous.prodMk
        (h0 (contMDiff_pathGradient he (c := fun _ => θ')
          (h.contMDiff_phase.comp contMDiff_snd)).continuous 0)))))
  have h3 : TendstoUniformly (fun _ => n) n l := fun u hu =>
    .of_forall fun _ _ => refl_mem_uniformity hu
  have h4 := tendstoUniformly_prodMk h3 h.tendstoUniformly
  constructor
  · have h5 := tendstoUniformly_comp
      (Φ := fun q : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair × ℝ × ℍ[ℝ] =>
        q.2.1 - 2 * star (r • q.2.2.2.1).fst - 2 * (f • q.2.2.2.2.2)) (by fun_prop) h1 h2 h4
    rw [turnedForm_eq f r hθ, turnedForm_eq f r (θ := fun _ => θ') hθ']
    exact h5
  · have h5 {q : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair × ℝ × ℍ[ℝ] → (Fin 3 → ℝ) × ℂ × ℍ[ℝ]}
        (hq : Continuous q) := contDiff_spinorSMul.continuous.comp hq
    exact tendstoUniformly_comp
      (h5 (q := fun q => (q.1, exp ((f * q.2.2.2.2.1 : ℝ) * I), q.2.2.1 + (r • q.2.2.2.1).snd))
        (by fun_prop)) h1 h2 h4

end Turned

/-- A variation is determined by the pairs. -/
private theorem toLp_eq (a p : ℍ[ℝ]) (W : SpinorPair) :
    WithLp.toLp 2 ((1 / 2 : ℝ) • star (a - (a - 2 * star W.fst)), p + W.snd - p) = W := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (add_sub_cancel_left p W.snd))
  change (1 / 2 : ℝ) • star (a - (a - 2 * star W.fst)) = W.fst
  rw [sub_sub_cancel, two_mul, star_add, star_star, ← two_smul ℝ, smul_smul]
  norm_num

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Functions that converge smoothly converge uniformly, with their derivatives. -/
private theorem tendstoUniformly_of_tendsSmoothly {l : Filter ℝ} {θ' : Y → ℝ}
    (h : TendsSmoothly e l θ θ') :
    TendstoUniformly (fun t y => (θ t y, fun i => frameDeriv e i (θ t) y))
      (fun y => (θ' y, fun i => frameDeriv e i θ' y)) l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h [] ε hε, eventually_all.2 fun i => h [i] ε hε] with t h1 h2 y
  rw [dist_comm]
  exact max_lt ((dist_eq_norm (θ t y) _).trans_lt (h1 y)) ((dist_pi_lt_iff hε).2 fun i =>
    (dist_eq_norm (frameDeriv e i (θ t) y) _).trans_lt (h2 i y))

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- **The ends of small variations** of a path of pairs that comes to rest are static pairs. -/
theorem IsNearbyEnd.tendsToStatic {s S τ ρ : ℝ} {x : MonopoleFloer.Field Y} {V' : Y → SpinorPair}
    (hV' : IsNearbyEnd e τ ρ (A (s * S)) (φ (s * S)) V' x) (hs : s * s = 1) {l : Filter ℝ}
    (hl : Tendsto (fun t => s * t) l atTop)
    (hend : ∀ t, S ≤ t → A (s * t) = A (s * S) ∧ φ (s * t) = φ (s * S))
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hx : IsSmoothField x)
    (h1 : HasEnd e (fun y => imQ (x.1 y)) fun t y => A (s * t) y - 2 * star (V (s * t) y).fst)
    (h2 : HasEnd e x.2 fun t y => φ (s * t) y + (V (s * t) y).snd) {θ' : Y → ℝ}
    (hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ')
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y - 2 * star (V t y).fst).re / 2)
    (h : TendsSmoothly e l θ θ') :
    TendsToStatic e l A φ V θ (A (s * S)) (φ (s * S)) V' θ' := by
  have h0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Y → F}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2) (t : ℝ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (f t) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨h0 hA _, h0 hφ _, hV'.contMDiff, hθ', ?_⟩
  have hl' {F : Type} [UniformSpace F] {f : ℝ → Y → F} {a : Y → F}
      (h : TendstoUniformly (fun t => f (s * t)) a atTop) : TendstoUniformly f a l := fun u hu =>
    (hl.eventually (h u hu)).mono fun t ht => by simpa only [← mul_assoc, hs, one_mul] using ht
  have hc {f : ℝ → Y → ℍ[ℝ]} (h : ∀ t, S ≤ t → f (s * t) = f (s * S)) :
      TendstoUniformly f (f (s * S)) l := hl' fun u hu =>
    (eventually_ge_atTop S).mono fun t ht y => by
        change (f (s * S) y, f (s * t) y) ∈ u
        rw [h t ht]
        exact refl_mem_uniformity hu
  have h3 := tendstoUniformly_prodMk (hc fun t ht => (hend t ht).1) (tendstoUniformly_prodMk
    (hl' (f := fun t y => A t y - 2 * star (V t y).fst) h1.tendstoUniformly)
      (tendstoUniformly_prodMk (hc fun t ht => (hend t ht).2) (tendstoUniformly_prodMk
        (hl' (f := fun t y => φ t y + (V t y).snd) h2.tendstoUniformly)
          (tendstoUniformly_of_tendsSmoothly h))))
  have h4 := tendstoUniformly_comp (Φ := fun q : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] × ℝ × (Fin 3 → ℝ) =>
    (q.1, q.2.2.1, WithLp.toLp 2 ((1 / 2 : ℝ) • star (q.1 - q.2.1), q.2.2.2.1 - q.2.2.1),
      q.2.2.2.2.1, ((q.2.1.re / 2 : ℝ) : ℍ[ℝ]) + imQ q.2.2.2.2.2)) ?_ ?_ ?_ h3
  · have h5 (y : Y) : pathGradient e (fun _ => θ') 0 y =
        (((imQ (x.1 y)).re / 2 : ℝ) : ℍ[ℝ]) + imQ fun i => frameDeriv e i θ' y := by
      rw [pathGradient_eq, deriv_const, imQ_re, zero_div]
    simpa only [toLp_eq, ← hθA, ← pathGradient_eq, h5, ← hV'.form_eq, ← hV'.spinor_eq] using h4
  · have h5 : Continuous (WithLp.toLp 2 : ℍ[ℝ] × ℍ[ℝ] → SpinorPair) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous
    have h6 : Continuous imQ := imQCLM.continuous
    have h7 := Quaternion.continuous_re
    have h8 := Quaternion.continuous_coe
    fun_prop
  · intro t
    exact (h0 hA t).continuous.prodMk
      ((h0 (f := fun t y => A t y - 2 * star (V t y).fst)
        (contMDiff_sub_two_mul_star_fst hA hV) t).continuous.prodMk
      ((h0 hφ t).continuous.prodMk ((h0 (f := fun t y => φ t y + (V t y).snd)
        (contMDiff_add_snd hφ hV) t).continuous.prodMk ((h0 hθ t).continuous.prodMk
          (FrameHodge.contMDiff_frameDeriv_pi he (h0 hθ t)).continuous))))
  · exact (h0 hA _).continuous.prodMk ((imQCLM.continuous.comp hx.1.continuous).prodMk
      ((h0 hφ _).continuous.prodMk (hx.2.continuous.prodMk
        (hθ'.continuous.prodMk (FrameHodge.contMDiff_frameDeriv_pi he hθ').continuous))))

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Phases with the same velocity differ by a static phase. -/
private theorem exp_eq_of_deriv_eq {θ θ' : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ' p.1 p.2)
    (h : ∀ t y, deriv (fun s => θ s y) t = deriv (fun s => θ' s y) t) (t : ℝ) (y : Y) :
    exp (θ t y * I) = exp ((1 * (θ 0 y - θ' 0 y) : ℝ) * I) * exp (θ' t y * I) := by
  have h1 {θ : ℝ → Y → ℝ}
      (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
      Differentiable ℝ fun s => θ s y :=
    (contMDiff_iff_contDiff.1 (hθ.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      (by simp)
  have h2 := is_const_of_deriv_eq_zero (f := fun s => θ s y - θ' s y) ((h1 hθ).sub (h1 hθ'))
    (fun s => by
      refine (deriv_sub (h1 hθ s) (h1 hθ' s)).trans ?_
      rw [h, sub_self]) 0 t
  rw [← exp_add, ← add_mul, ← ofReal_add, one_mul, h2, sub_add_cancel]

variable [T2Space Y] {u : (y : Y) → TangentSpace (𝓡 3) y} (hu0 : ∀ y, u y ≠ 0)
include hu0

/-- **Solutions near a path that comes to rest** are turned variations of it, with static limits. -/
theorem IsNearbyLine.exists_tendsToStatic {v m w : ℝ → Y → Fin 3 → ℝ} {K τ₀ τ ρ : ℝ}
    {χ : ℝ → Y → ℝ} {k : ℕ} {W : Fin k → ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}
    (hV : IsNearbyLine he u v m τ ρ χ w A φ V z) (h : IsMovingStart he u w v m K τ₀ ρ χ W A φ) :
    ∃ (g : Y → ℂ) (θ : ℝ → Y → ℝ) (θ' : Y → ℝ) (V₀ V₁ : Y → SpinorPair)
      (x₀ x₁ : MonopoleFloer.Field Y), g ∈ gaugeGroup Y ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
      (∀ t y, deriv (fun s => θ s y) t = (A t y - 2 * star (V t y).fst).re / 2) ∧
      (∀ t, z t = MonopoleFloer.gaugeField he u g (MonopoleFloer.gaugeField he u
          (fun y => exp (θ t y * I))
        (fun y => imPart (A t y - 2 * star (V t y).fst), fun y => φ t y + (V t y).snd))) ∧
      IsNearbyEnd e τ ρ (A (-ρ ^ τ₀)) (φ (-ρ ^ τ₀)) V₀ x₀ ∧
      IsNearbyEnd e τ ρ (A (ρ ^ τ₀)) (φ (ρ ^ τ₀)) V₁ x₁ ∧
      TendsToStatic e atBot A φ V θ (A (-ρ ^ τ₀)) (φ (-ρ ^ τ₀)) V₀ 0 ∧
      TendsToStatic e atTop A φ V θ (A (ρ ^ τ₀)) (φ (ρ ^ τ₀)) V₁ θ' := by
  obtain ⟨x₀, hx₀, hA₀, hφ₀⟩ := hV.exists_hasEnd (-1) (by simp)
  obtain ⟨x₁, hx₁, hA₁, hφ₁⟩ := hV.exists_hasEnd 1 (by simp)
  obtain ⟨θ₁, g, hg, hθ₁, hθ₁A, hz⟩ := hV.exists_gauge
  have hA := contMDiff_sub_two_mul_star_fst h.contMDiff_form hV.contMDiff
  obtain ⟨θ, θ', hθ, hθ', hθA, h0, h1⟩ := exists_phase he
    (A := fun t y => A t y - 2 * star (V t y).fst) hA hx₀.1 hx₁.1
    (by simpa only [neg_one_mul] using hA₀) (by simpa only [one_mul] using hA₁)
  obtain ⟨V₀, hV₀⟩ := exists_isNearbyEnd he (s := -1) (S := ρ ^ τ₀) (by simp) h.contMDiff_form
    h.contMDiff_spinor (fun t ht => (h.eq_end (-1) (by simp) t ht).2.2.2.2) hx₀ hA₀ hφ₀ hV.contMDiff
      hV.norm_le hV.windowMean_le
  obtain ⟨V₁, hV₁⟩ := exists_isNearbyEnd he (s := 1) (S := ρ ^ τ₀) (by simp) h.contMDiff_form
    h.contMDiff_spinor (fun t ht => (h.eq_end 1 (by simp) t ht).2.2.2.2) hx₁ hA₁ hφ₁ hV.contMDiff
      hV.norm_le hV.windowMean_le
  have h2 := hV₀.tendsToStatic (he := he) (by norm_num) (l := atBot)
    (by simpa only [neg_one_mul] using tendsto_neg_atBot_atTop)
    (fun t ht => (h.eq_end (-1) (by simp) t ht).2.2.2.2) h.contMDiff_form h.contMDiff_spinor
    hV.contMDiff hθ hx₀ hA₀ hφ₀ (θ' := 0) contMDiff_const hθA h0
  have h3 := hV₁.tendsToStatic (he := he) (by norm_num) (l := atTop)
    (by
      simp only [one_mul]
      exact tendsto_id)
    (fun t ht => (h.eq_end 1 (by simp) t ht).2.2.2.2) h.contMDiff_form h.contMDiff_spinor
    hV.contMDiff hθ hx₁ hA₁ hφ₁ hθ' hθA h1
  simp only [neg_one_mul, one_mul] at hV₀ hV₁ h2 h3
  have hg' : (fun y => exp ((1 * (θ₁ 0 y - θ 0 y) : ℝ) * I)) ∈ gaugeGroup Y :=
    exp_mem_gaugeGroup ((hθ₁.comp (contMDiff_const.prodMk contMDiff_id)).sub
      (hθ.comp (contMDiff_const.prodMk contMDiff_id))) 1
  refine ⟨_, θ, θ', V₀, V₁, x₀, x₁, mul_mem_gaugeGroup hg' hg, hθ, hθA, fun t => ?_, hV₀, hV₁, h2,
    h3⟩
  have h4 {θ : ℝ → Y → ℝ}
      (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
      (fun y => exp (θ t y * I)) ∈ gaugeGroup Y := by
    simpa only [one_mul, Function.comp_def, id] using
      exp_mem_gaugeGroup (hθ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)) 1
  rw [hz, gaugeField_gaugeField hu0 hg (h4 hθ₁),
    gaugeField_gaugeField hu0 (mul_mem_gaugeGroup hg' hg) (h4 hθ)]
  refine congrArg (fun a => MonopoleFloer.gaugeField he u a _) (funext fun y => ?_)
  rw [exp_eq_of_deriv_eq hθ₁ hθ (fun t y => (hθ₁A t y).trans (hθA t y).symm)]
  ring

end SeibergWitten.VortexSurface
