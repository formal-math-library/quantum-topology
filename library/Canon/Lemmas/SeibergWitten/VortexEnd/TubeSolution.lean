/-
Solutions of the Seiberg-Witten equations in a linear tube as fields on the manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Field
import Canon.Lemmas.SeibergWitten.VortexEnd.NearCore
import Canon.Lemmas.SeibergWitten.VortexEnd.SeamFactor
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection

/-!
# Solutions in a tube as fields on the manifold

The field of a section `P exp g` over an end with many sheets is periodic, so it is a field on the
tube. If `g` solves the curvature equation, then the field solves the Seiberg-Witten equations, in
any gauge.

## Main results

* `SeibergWitten.VortexEnd.contDiffAt_tubeForm`: the one-form is smooth.
* `SeibergWitten.VortexEnd.IsSheets.exists_solution`: the fields on the manifold.
-/

open Complex Filter InnerProductSpace Laplacian Manifold MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Quaternions with smooth components. -/
private theorem contDiffAt_of_components {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℍ[ℝ]} {a b c d : E → ℝ} {x : E} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hc : ContDiffAt ℝ ∞ c x) (hd : ContDiffAt ℝ ∞ d x)
    (h : ∀ᶠ x in 𝓝 x, f x = ⟨a x, b x, c x, d x⟩) : ContDiffAt ℝ ∞ f x := by
  have h1 : ContDiffAt ℝ ∞ (fun x => ![b x, c x, d x]) x := contDiffAt_pi.2 fun i => by
    fin_cases i <;> assumption
  refine ((ha.smul (contDiffAt_const (c := (1 : ℍ[ℝ])))).add
    (imQCLM.contDiff.contDiffAt.comp x h1)).congr_of_eventuallyEq (h.mono fun x hx => ?_)
  change _ = a x • (1 : ℍ[ℝ]) + imQ ![b x, c x, d x]
  rw [hx]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

section Plane

variable {ν k ρ s : ℝ} {p : ℝ × ℂ} {g : ℂ → ℂ → ℝ}

/-- The flat coordinates after a turn along the orbit. -/
theorem flatPoint_add (ν ρ s τ : ℝ) (p : ℝ × ℂ) : flatPoint ν ρ s (p.1 + τ, p.2) =
    ((flatPoint ν ρ s p).1 + τ * I, exp (-(ν * τ * I)) * (flatPoint ν ρ s p).2) := by
  refine Prod.ext (Complex.ext (by simp [flatPoint]) (by simp [flatPoint])) ?_
  simp only [flatPoint]
  push_cast
  rw [mul_add, add_mul, neg_add, exp_add]
  ring

/-- Products with phases are smooth. -/
private theorem contDiffAt_phase_mul (l : ℝ) {h : ℂ × ℂ → ℂ}
    (hh : ContDiffAt ℝ ∞ h (flatPoint ν ρ s p)) : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × ℂ => exp (l * q.2.1 * I) * h (flatPoint ν ρ q.1 q.2)) (s, p) :=
  ((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd.fst)).mul
    contDiff_const).cexp.contDiffAt.mul (hh.comp (s, p) (contDiff_flatPoint ν ρ).contDiffAt)

/-- The one-form of `P exp g` is smooth where `g` is. -/
theorem contDiffAt_tubeForm
    (hg : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => tubeForm ν k ρ g q.1 q.2) (s, p) := by
  have h1 := (contDiff_flatPoint ν ρ).contDiffAt (x := (s, p))
  have h2 (v : ℂ × ℂ) : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ =>
      fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c v) (flatPoint ν ρ s p) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h3 := contDiffAt_phase_mul ν ((ofRealCLM.contDiff.contDiffAt.comp _ (h2 (0, I))).sub
    (contDiffAt_const (c := I).mul (ofRealCLM.contDiff.contDiffAt.comp _ (h2 (0, 1)))))
  have h4 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p),
      ContDiffAt ℝ 1 (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ q.1 q.2) :=
    h1.continuousAt.eventually ((hg.of_le (by simp)).eventually (by simp))
  exact contDiffAt_of_components (contDiffAt_const.mul ((h2 _).comp (s, p) h1)).neg
    ((contDiffAt_const.mul ((h2 _).comp (s, p) h1)).sub contDiffAt_const)
    (contDiffAt_const.mul (reCLM.contDiff.contDiffAt.comp (s, p) h3)).neg
    (contDiffAt_const.mul (imCLM.contDiff.contDiffAt.comp (s, p) h3)).neg
    (h4.mono fun q hq => tubeForm_eq (k := k) (hq.differentiableAt one_ne_zero))

/-- The spinor of `P exp g` is smooth where `P` and `g` are. -/
theorem contDiffAt_tubeSpinor (κ : ℝ) {P : ℂ → ℂ[X]}
    (hP : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => (P c.1).eval c.2) (flatPoint ν ρ s p))
    (hg : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => tubeSpinor κ ν k ρ P g q.1 q.2) (s, p) := by
  have h1 := contDiffAt_phase_mul k (hP.mul (ofRealCLM.contDiff.contDiffAt.comp _ hg.exp))
  exact (contDiffAt_of_components contDiffAt_const contDiffAt_const
    (reCLM.contDiff.contDiffAt.comp (s, p) h1) (imCLM.contDiff.contDiffAt.comp (s, p) h1).neg
    (.of_forall fun q => rfl)).const_smul _

/-- The one-form of `P exp g` after a turn along the orbit. -/
theorem tubeForm_add {τ : ℝ}
    (hg : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p))
    (hg' : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s (p.1 + τ, p.2)))
    (h : ∀ᶠ c in 𝓝 (flatPoint ν ρ s p), g (c.1 + τ * I) (exp (-(ν * τ * I)) * c.2) = g c.1 c.2) :
    tubeForm ν k ρ g s (p.1 + τ, p.2) = tubeForm ν k ρ g s p := by
  rw [tubeForm_eq hg, tubeForm_eq hg']
  have h2 : HasFDerivAt (fun c : ℂ × ℂ => (c.1 + τ * I, exp (-(ν * τ * I)) * c.2)) _
      (flatPoint ν ρ s p) := ((hasFDerivAt_fst (𝕜 := ℝ)).add_const _).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul _)
  rw [flatPoint_add] at hg' ⊢
  have h3 := (HasFDerivAt.comp (f := fun c : ℂ × ℂ => (c.1 + τ * I, exp (-(ν * τ * I)) * c.2))
    (flatPoint ν ρ s p) hg'.hasFDerivAt h2).unique (hg.hasFDerivAt.congr_of_eventuallyEq h)
  set L := fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) ((flatPoint ν ρ s p).1 + τ * I,
    exp (-(ν * τ * I)) * (flatPoint ν ρ s p).2)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ w : ℂ, L (0, w) = a * w.re + b * w.im := by
    refine ⟨L (0, 1), L (0, I), fun w => ?_⟩
    have h4 : ((0, w) : ℂ × ℂ) = w.re • (0, 1) + w.im • (0, I) := by
      refine Prod.ext (by simp) ?_
      simp
    rw [h4, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have h4 : exp (ν * (p.1 + τ : ℝ) * I) * (L (0, I) - I * L (0, 1)) = exp (ν * p.1 * I) *
      (L (0, exp (-(ν * τ * I)) * I) - I * L (0, exp (-(ν * τ * I)))) := by
    have h5 : exp (ν * (p.1 + τ : ℝ) * I) = exp (ν * p.1 * I) * conj (exp (-(ν * τ * I))) := by
      rw [← exp_conj, ← exp_add]
      congr 1
      simp
      ring
    rw [h5, mul_assoc]
    congr 1
    simp only [hab]
    apply Complex.ext <;> simp <;> ring
  rw [← h3]
  ext
  · simp
  · simp
  · simpa using Or.inl (congrArg re h4)
  · simpa using Or.inl (congrArg im h4)

end Plane

/-- An end of the cylinder, seen from the other side. -/
theorem laplacian_comp_sign {g : ℂ → ℂ → ℝ} {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {b w : ℂ}
    (hg : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) (ς * b, w)) :
    Δ (fun c => g (ς * c) w) b = Δ (fun c => g c w) (ς * b) := by
  have h1 := laplacian_comp_eq (H := fun c : ℂ × ℂ => g c.1 c.2) (z := b)
    (j := fun b => ((ς * b, w) : ℂ × ℂ)) (L := (ς • ContinuousLinearMap.id ℝ ℂ).prod 0)
    (fun z => ?_) hg
  · rw [(laplacian_eq_fderiv hg).1]
    refine h1.trans ?_
    have h2 (z : ℂ) : ((ς • ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) z =
        ς • ((z, 0) : ℂ × ℂ) := by simp
    have h3 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
    simp only [h2, map_smul, smul_apply, smul_smul, h3, one_smul]
  · exact (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul ς).congr_of_eventuallyEq
      (.of_forall fun b => (real_smul (x := ς) (z := b)).symm)).prodMk (hasFDerivAt_const _ _)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}

/-- **Solutions in a tube** as fields on the manifold, in any gauge. -/
theorem IsSheets.exists_solution (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {κ ν ς S ρ ε k : ℝ}
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hκ : 0 ≤ κ) (hς : ς = 1 ∨ ς = -1) {m : ℕ}
    {a : Fin m → ℂ → ℂ} (ha : IsSheets T.period (ς * ν * T.period) S a)
    (hk : exp (k * T.period * I) = exp (m * ν * T.period * I)) {g : ℂ → ℂ → ℝ}
    (hg : IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g)
    (hgv : IsEndVortex κ ρ S (sheetPolynomial ρ a) g) {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Y => θ q.1 q.2) :
    ∃ A φ : ℝ → Y → ℍ[ℝ], ∀ s p, S < ς * s → ‖p.2‖ < T.radius →
      A s (T p) = tubeForm ν k ρ (fun b => g (ς * b)) s p - 2 * pathGradient e θ s (T p) ∧
      φ s (T p) = spinorSMul (direction he u (T p)) (exp (θ s (T p) * I))
        (tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p) ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) (s, T p) ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) (s, T p) ∧
      pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ s (T p) = 0 := by
  have hU : IsOpen {c : ℂ × ℂ | S < c.1.re} :=
    isOpen_lt continuous_const (continuous_re.comp continuous_fst)
  have hj : ContDiff ℝ ∞ fun c : ℂ × ℂ => ((ς * c.1, c.2) : ℂ × ℂ) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hj' {c : ℂ × ℂ} (hc : S < ς * c.1.re) :
      ((ς * c.1, c.2) : ℂ × ℂ) ∈ {c : ℂ × ℂ | S < c.1.re} := by simpa using hc
  set G : ℂ → ℂ → ℝ := fun b => g (ς * b)
  set P : ℂ → ℂ[X] := fun b => sheetPolynomial ρ a (ς * b)
  have hG {c : ℂ × ℂ} (hc : S < ς * c.1.re) : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => G c.1 c.2) c :=
    ContDiffAt.comp (g := fun c : ℂ × ℂ => g c.1 c.2) c
      (hg.contDiffOn.contDiffAt (hU.mem_nhds (hj' hc))) hj.contDiffAt
  have hP {c : ℂ × ℂ} (hc : S < ς * c.1.re) :
      ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => (P c.1).eval c.2) c :=
    ContDiffAt.comp (g := fun c : ℂ × ℂ => (sheetPolynomial ρ a c.1).eval c.2) c
      ((ha.eval_sheetPolynomial ρ).1.contDiffAt (hU.mem_nhds (hj' hc))) hj.contDiffAt
  -- the fields are periodic
  have hper (b w : ℂ) (hb : S < ς * b.re) :
      G (b + T.period * I) (exp (-(ν * T.period * I)) * w) = G b w ∧
        endSection P G (b + T.period * I) (exp (-(ν * T.period * I)) * w) =
          exp (-(m * ν * T.period * I)) * endSection P G b w := by
    have h1 := ha.isEndPair hg
    rcases hς with rfl | rfl
    · have h2 := h1.real_apply_add b w (by simpa using hb)
      have h3 := h1.section_apply_add b w (by simpa using hb)
      simp only [G, P, endSection] at h2 h3 ⊢
      simp only [ofReal_one, one_mul, Int.cast_natCast, ofReal_mul] at h2 h3 ⊢
      refine ⟨h2, h3.trans ?_⟩
      ring_nf
    · have hb' : S < (-b - T.period * I).re := by simpa using hb
      have h2 := h1.real_apply_add (-b - T.period * I) (exp (-(ν * T.period * I)) * w) hb'
      have h3 := h1.section_apply_add (-b - T.period * I) (exp (-(ν * T.period * I)) * w) hb'
      have h4 : exp (-((-1 * ν * T.period : ℝ) * I)) * (exp (-(ν * T.period * I)) * w) = w := by
        rw [← mul_assoc, ← exp_add]
        simp
      have h5 : exp (-(m * ν * T.period * I)) * exp (-((m : ℤ) * (-1 * ν * T.period : ℝ) * I)) =
          1 := by
        rw [← exp_add, ← exp_zero]
        congr 1
        push_cast
        ring
      rw [h4, sub_add_cancel] at h2 h3
      have h6 : ((-1 : ℝ) : ℂ) * (b + T.period * I) = -b - T.period * I := by
        push_cast
        ring
      have h7 : ((-1 : ℝ) : ℂ) * b = -b := by
        push_cast
        ring
      simp only [G, P, endSection, h6, h7] at h2 h3 ⊢
      exact ⟨h2.symm, by rw [h3, ← mul_assoc, h5, one_mul]⟩
  have hA (s t : ℝ) (z : ℂ) (hs : S < ς * s) :
      tubeForm ν k ρ G s (t + T.period, z) = tubeForm ν k ρ G s (t, z) :=
    tubeForm_add (p := (t, z)) ((hG hs).differentiableAt (by simp))
      ((hG hs).differentiableAt (by simp)) (by
        filter_upwards [(hU.preimage hj.continuous).mem_nhds (hj' (c := flatPoint ν ρ s (t, z)) hs)]
          with c hc using (hper c.1 c.2 (by simpa using hc)).1)
  have hφ (s t : ℝ) (z : ℂ) (hs : S < ς * s) :
      tubeSpinor κ ν k ρ P G s (t + T.period, z) = tubeSpinor κ ν k ρ P G s (t, z) := by
    have h1 := flatPoint_add ν ρ s T.period (t, z)
    have h2 := (hper (flatPoint ν ρ s (t, z)).1 (flatPoint ν ρ s (t, z)).2 hs).2
    have h3 : exp (k * (t + T.period : ℝ) * I) * exp (-(m * ν * T.period * I)) =
        exp (k * t * I) := by
      push_cast
      rw [mul_add, add_mul, exp_add, hk, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    simp only [tubeSpinor, h1, h2]
    rw [← mul_assoc, h3]
  have hτ {s : ℝ} {p : ℝ × ℂ} (hs : S < ς * s) (hp : ‖p.2‖ < T.radius) :
      ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), S < ς * q.1 ∧ ‖q.2.2‖ < T.radius :=
    ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      (isOpen_lt continuous_snd.snd.norm continuous_const)).mem_nhds ⟨hs, hp⟩
  have hA' {s : ℝ} {p : ℝ × ℂ} (hs : S < ς * s) (hp : ‖p.2‖ < T.radius) :
      T.extend (tubeForm ν k ρ G s) (T p) = tubeForm ν k ρ G s p :=
    T.extend_apply (fun t z => hA s t z hs) hp
  have hφ' {s : ℝ} {p : ℝ × ℂ} (hs : S < ς * s) (hp : ‖p.2‖ < T.radius) :
      T.extend (tubeSpinor κ ν k ρ P G s) (T p) = tubeSpinor κ ν k ρ P G s p :=
    T.extend_apply (fun t z => hφ s t z hs) hp
  refine ⟨fun s y => T.extend (tubeForm ν k ρ G s) y - 2 * pathGradient e θ s y, fun s y =>
    spinorSMul (direction he u y) (exp (θ s y * I)) (T.extend (tubeSpinor κ ν k ρ P G s) y),
    fun s p hs hp => ?_⟩
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y =>
      T.extend (tubeForm ν k ρ G q.1) q.2 - 2 * pathGradient e θ q.1 q.2) (s, T p) := by
    simp only [two_mul]
    refine (contMDiffAt_path_of_tube (he := he) T (q := (s, p)) hp
      (f := fun s => T.extend (tubeForm ν k ρ G s)) ?_).sub
        ((contMDiff_pathGradient he hθ _).add (contMDiff_pathGradient he hθ _))
    exact (contDiffAt_tubeForm (hG hs)).congr_of_eventuallyEq
      ((hτ hs hp).mono fun q hq => hA' hq.1 hq.2)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => spinorSMul
      (direction he u q.2) (exp (θ q.1 q.2 * I)) (T.extend (tubeSpinor κ ν k ρ P G q.1) q.2))
        (s, T p) := by
    have h3 := contMDiffAt_path_of_tube (he := he) T (q := (s, p)) hp
      (f := fun s => T.extend (tubeSpinor κ ν k ρ P G s))
        ((contDiffAt_tubeSpinor κ (hP hs) (hG hs)).congr_of_eventuallyEq
          ((hτ hs hp).mono fun q hq => hφ' hq.1 hq.2))
    have h4 : ContDiff ℝ ∞ fun x : ℝ => exp (x * I) :=
      ((ofRealCLM.contDiff).mul contDiff_const).cexp
    exact contDiff_spinorSMul.contMDiff.contMDiffAt.comp (s, T p)
      ((hn.comp contMDiff_snd).contMDiffAt.prodMk_space
        ((h4.contMDiff.comp hθ).contMDiffAt.prodMk_space h3))
  refine ⟨?_, ?_, h1, h2, ?_⟩
  · simp only [hA' hs hp]
  · simp only [hφ' hs hp]
  · refine pathError_tube_eq_zero (k := k) (P := P) (g := G) hT hn hp hν hκ hθ
      (h1.mdifferentiableAt (by simp)) ((hτ hs hp).mono fun q hq => ?_)
        ((hτ hs hp).mono fun q hq => ?_) ?_ ((hG hs).of_le ENat.LEInfty.out) ?_
    · simp only [hA' hq.1 hq.2]
    · exact congrArg _ (hφ' hq.1 hq.2)
    · have h3 := ha.differentiableAt_prod (ν := ν) (ρ := ρ) (p := p) hs Finset.univ
      simpa only [P, sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C] using h3
    · have h3 := hgv (ς * (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2 (hj' hs)
      rw [← laplacian_comp_sign hς
        ((hg.contDiffOn.contDiffAt (hU.mem_nhds (hj' hs))).of_le ENat.LEInfty.out)] at h3
      exact h3

end SeibergWitten.VortexEnd
