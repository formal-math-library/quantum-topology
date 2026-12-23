/-
A field with tangent ends extended over the new solid tori of a surgery.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.FrameReading
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SectionTransport
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.TransverseSection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extension of a field over the new cores

Let the ends of the exterior piece of a surgery be the punctured new solid tori, with the height
along them minus the logarithm of the radius, and let a field there have a constant direction
along the tori.  Then a field which has this direction far out agrees on the compact core of the
piece with a field of the whole result of the surgery which runs backwards along the new cores
and stays tangent to the tori.

## Main definitions

* `SeibergWitten.TorsionSide.tubeVector`: the constant fields along the tori.
* `SeibergWitten.TorsionSide.IsTubeEnds`: the hypothesis on the ends.

## Main results

* `SeibergWitten.TorsionSide.IsTubeEnds.exists_adapted_extension`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {e : Fin 3 → (x : P) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {Φ : P → M}

/-- The field of a solid torus which goes `w.re` along it and turns round the core at the rate
`w.im`. -/
def tubeVector (w : ℂ) (z : ℂ) : ℝ × ℂ :=
  (w.re, w.im • (Complex.I * z))

theorem tubeVector_ne_zero {w z : ℂ} (hw : w ≠ 0) (h : z ≠ 0 ∨ w.re ≠ 0) :
    tubeVector w z ≠ 0 := fun h0 => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
  rcases h with h | h
  · exact hw (Complex.ext h1 (by simpa [tubeVector, h] using h2))
  · exact h h1

variable (σ he Φ) in
/-- Near the missing cores the piece is the punctured solid tori of radii `r`, its height `ρ` is
minus the logarithm of the radius up to a constant and the last coordinate of the frame is its
derivative, and the direction `n₀` is that of constant fields along the tori. -/
structure IsTubeEnds (ρ : P → ℝ) (n₀ : P → Fin 3 → ℝ) (r : Fin L.numComponents → ℝ) : Prop where
  /-- The height is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ
  /-- It is proper. -/
  isCompact_le : ∀ R, IsCompact {x | ρ x ≤ R}
  /-- The radii are positive. -/
  pos : ∀ i, 0 < r i
  /-- The height in the tori. -/
  height : ∀ x i (p : ℝ × ℂ), Φ x = σ i p → ‖p.2‖ < r i →
    ρ x = Real.log (r i) - Real.log ‖p.2‖
  /-- The height is positive only in the tori. -/
  cover : ∀ x, 0 < ρ x → ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < r i ∧ Φ x = σ i p
  /-- There the last coordinate is the derivative of the height. -/
  deriv_two : ∀ x, 0 < ρ x → ∀ a : TangentSpace (𝓡 3) x,
    frameCoords he x a 2 = mfderiv (𝓡 3) 𝓘(ℝ) ρ x a
  /-- The direction is constant along the tori. -/
  direction : ∀ i, ∃ w : ℂ, w ≠ 0 ∧ ∀ x (p : ℝ × ℂ), Φ x = σ i p → ‖p.2‖ < r i →
    ∀ a : TangentSpace (𝓡 3) x, differential (𝓡 3) (𝓡 3) Φ x a =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (tubeVector w p.2) →
      ∃ c : ℝ, 0 < c ∧ frameCoords he x a = c • n₀ x

/-- Minus the logarithm of the radius is constant along the constant fields and falls at unit
rate outwards. -/
theorem fderiv_neg_log_norm {z : ℂ} (hz : z ≠ 0) (t : ℝ) (c : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℂ => c - Real.log ‖q.2‖) (t, z) ∧
      (∀ w : ℂ, fderiv ℝ (fun q : ℝ × ℂ => c - Real.log ‖q.2‖) (t, z) (tubeVector w z) = 0) ∧
      fderiv ℝ (fun q : ℝ × ℂ => c - Real.log ‖q.2‖) (t, z) (0, z) = -1 := by
  have h0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
  have hn : HasFDerivAt (fun q : ℝ × ℂ => ‖q.2‖ ^ 2)
      ((2 • innerSL ℝ z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, z) :=
    HasFDerivAt.comp (f := Prod.snd) (g := fun v : ℂ => ‖v‖ ^ 2) (t, z)
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt hasFDerivAt_snd
  have hev : (fun q : ℝ × ℂ => c - Real.log ‖q.2‖) =
      fun q : ℝ × ℂ => c - 2⁻¹ * Real.log (‖q.2‖ ^ 2) := by
    funext q
    rw [Real.log_pow]
    push_cast
    ring
  have hd := ((hn.log (by positivity)).const_mul (2⁻¹ : ℝ)).const_sub c
  rw [hev]
  refine ⟨hd.differentiableAt, fun w => ?_, ?_⟩
  · rw [hd.fderiv]
    simp [tubeVector, Complex.inner]
    ring_nf
    simp
  · rw [hd.fderiv]
    simp
    field_simp

omit [IsManifold (𝓡 3) ∞ P] in
/-- The derivative on the piece of a function given on a tube is the one on the tube. -/
theorem IsExteriorPiece.mfderiv_eq_fderiv_tube (hp : IsExteriorPiece L o σ e Φ)
    (hσ : Canon.IsTubeSystem σ) {F : P → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F) {G : ℝ × ℂ → ℝ}
    {x : P} {i : Fin L.numComponents} {p : ℝ × ℂ} (hxp : Φ x = σ i p)
    (hFG : ∀ᶠ q in 𝓝 p, ∀ y, Φ y = σ i q → F y = G q) {a : TangentSpace (𝓡 3) x} {ξ : ℝ × ℂ}
    (ha : differential (𝓡 3) (𝓡 3) Φ x a = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p ξ) :
    mfderiv (𝓡 3) 𝓘(ℝ) F x a = fderiv ℝ G p ξ := by
  have hΦ := hp.isLocalDiffeomorph x
  set l := hΦ.localInverse
  have hlx : l (σ i p) = x := hxp ▸ hΦ.localInverse_left_inv hΦ.localInverse_mem_target
  have hsrc : l.source ∈ 𝓝 (σ i p) :=
    hxp ▸ hΦ.localInverse_open_source.mem_nhds hΦ.localInverse_mem_source
  have hld : MDifferentiableAt (𝓡 3) (𝓡 3) l (σ i p) :=
    (hΦ.contmdiffOn_localInverse.contMDiffAt hsrc).mdifferentiableAt (by simp)
  have hσd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p :=
    (hσ.isLocalDiffeomorph i p).contMDiffAt.mdifferentiableAt (by simp)
  have hΦd : MDifferentiableAt (𝓡 3) (𝓡 3) Φ (l (σ i p)) := by
    rw [hlx]
    exact hΦ.contMDiffAt.mdifferentiableAt (by simp)
  have hh := hld.hasMFDerivAt.comp p hσd.hasMFDerivAt
  have hev : Φ ∘ (l ∘ σ i) =ᶠ[𝓝 p] σ i := by
    filter_upwards [hσd.continuousAt.eventually hsrc] with q hq
    exact hΦ.localInverse_right_inv hq
  have hc : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p = (mfderiv (𝓡 3) (𝓡 3) Φ (l (σ i p))).comp
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (l ∘ σ i) p) := by
    rw [← hev.mfderiv_eq]
    exact mfderiv_comp p hΦd (hld.comp p hσd)
  have hbij := hp.bijective_differential x
  have haξ : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (l ∘ σ i) p ξ = (a : E3) := by
    refine hbij.1 ?_
    rw [ha]
    have h1 := DFunLike.congr_fun hc ξ
    rw [hlx] at h1
    exact h1.symm
  have hFl : F ∘ (l ∘ σ i) =ᶠ[𝓝 p] G := by
    filter_upwards [hFG, hσd.continuousAt.eventually hsrc] with q hq hq'
    exact hq _ (hΦ.localInverse_right_inv hq')
  have hFd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) F (l (σ i p)) := hF.mdifferentiableAt (by simp)
  have h2 := DFunLike.congr_fun
    ((mfderiv_comp p hFd (hld.comp p hσd)).symm.trans (hFl.mfderiv_eq.trans mfderiv_eq_fderiv)) ξ
  simp only [comp_apply] at h2
  rw [hlx] at h2
  rw [← haξ]
  exact h2

namespace IsTubeEnds

variable {ρ : P → ℝ} {n₀ : P → Fin 3 → ℝ} {r : Fin L.numComponents → ℝ}
  (hE : IsTubeEnds σ he Φ ρ n₀ r) (hp : IsExteriorPiece L o σ e Φ)
  (g : L.IsSurgeryGluing o τ ψ σ)

include hE hp g

/-- The last coordinates of the constant fields and of the radial field. -/
theorem frameCoords_two {x : P} (hx : 0 < ρ x) {i : Fin L.numComponents} {p : ℝ × ℂ}
    (hp' : ‖p.2‖ < r i) (hxp : Φ x = σ i p) {a : TangentSpace (𝓡 3) x} :
    (∀ w, differential (𝓡 3) (𝓡 3) Φ x a =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (tubeVector w p.2) → frameCoords he x a 2 = 0) ∧
    (differential (𝓡 3) (𝓡 3) Φ x a = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) →
      frameCoords he x a 2 = -1) := by
  have hz : p.2 ≠ 0 := by
    intro hz
    have h : σ i p ∈ range Φ := ⟨x, hxp⟩
    rw [hp.range_eq] at h
    exact h i p.1 (congrArg (σ i) (Prod.ext rfl hz.symm))
  have hFG : ∀ᶠ q in 𝓝 p, ∀ y, Φ y = σ i q → ρ y = Real.log (r i) - Real.log ‖q.2‖ :=
    eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp')
      fun q hq y hy => hE.height y i q hy hq
  obtain ⟨-, h1, h2⟩ := fderiv_neg_log_norm hz p.1 (Real.log (r i))
  refine ⟨fun w ha => ?_, fun ha => ?_⟩
  · rw [hE.deriv_two x hx a, hp.mfderiv_eq_fderiv_tube g.isTubeSystem_solid hE.contMDiff hxp
      hFG ha]
    exact h1 w
  · rw [hE.deriv_two x hx a, hp.mfderiv_eq_fderiv_tube g.isTubeSystem_solid hE.contMDiff hxp
      hFG ha]
    exact h2

/-- **The extension.**  It agrees with the field up to the height `R + 1/4`, is tangent to the
tori from the height `R` on and runs backwards along the thin ones. -/
theorem exists_adapted_extension {u : (x : P) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P))
    (hu0 : ∀ x, u x ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hdir : ∀ x, R < ρ x → SeibergWitten.direction he u x = n₀ x) :
    ∃ (G : Canon.NonsingularVectorField 3 M) (u' : (x : P) → TangentSpace (𝓡 3) x) (δ : ℝ),
      0 < δ ∧ ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P)) ∧
      (∀ x, u' x ≠ 0) ∧ (∀ x, (G (Φ x) : E3) = differential (𝓡 3) (𝓡 3) Φ x (u' x)) ∧
      (∀ x, ρ x ≤ R + 1 / 4 → u' x = u x) ∧
      (∀ x, R < ρ x → SeibergWitten.direction he u' x 2 = 0) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ → (G (σ i p) : E3) =
        -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := by
  classical
  have := g.t2Space
  have hsys := g.isTubeSystem_solid
  have hdb : ∀ i p, Bijective (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p) := fun i p =>
    Canon.bijective_differential (hsys.isLocalDiffeomorph i p) (by simp)
  choose w hw0 hw using hE.direction
  -- the field along the tori
  let r₁ : Fin L.numComponents → ℝ := fun i => r i * Real.exp (-(R + 1))
  have hr₁ : ∀ i, 0 < r₁ i := fun i => mul_pos (hE.pos i) (Real.exp_pos _)
  let A : Fin L.numComponents → ℂ → ℝ := fun i z =>
    Real.smoothTransition (2 - ‖z‖ ^ 2 / r₁ i ^ 2)
  let S : Fin L.numComponents → ℂ → ℝ := fun i z =>
    Real.smoothTransition (2 - ‖z‖ ^ 2 / (r₁ i / 2) ^ 2)
  let γ : Fin L.numComponents → ℂ → ℂ := fun i z => Complex.exp
    (S i z • Complex.log (-Canon.tubeSign (τ i) : ℝ) + (1 - S i z) • Complex.log (w i))
  have hAs : ∀ i, ContDiff ℝ ∞ (A i) := fun i => Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have hγs : ∀ i, ContDiff ℝ ∞ (γ i) := fun i => by
    have hS : ContDiff ℝ ∞ (S i) := Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
    exact ((hS.smul contDiff_const).add ((contDiff_const.sub hS).smul contDiff_const)).cexp
  have hγw : ∀ i z, A i z ≠ 1 → γ i z = w i := fun i z hA => by
    have hS : S i z = 0 := Real.smoothTransition.zero_of_nonpos (by
      have h1 : ¬ 1 ≤ 2 - ‖z‖ ^ 2 / r₁ i ^ 2 := fun h => hA (Real.smoothTransition.one_of_one_le h)
      rw [div_pow, div_div_eq_mul_div, mul_div_right_comm]
      linarith)
    simp [γ, hS, Complex.exp_log (hw0 i)]
  have hthin : ∀ i z, ‖z‖ ≤ r₁ i / 2 → A i z = 1 ∧ γ i z = (-Canon.tubeSign (τ i) : ℝ) :=
    fun i z hz => by
    have h2 : ‖z‖ ^ 2 / (r₁ i / 2) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos (half_pos (hr₁ i)) 2)]
      exact pow_le_pow_left₀ (norm_nonneg z) hz 2
    have h1 : ‖z‖ ^ 2 / r₁ i ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos (hr₁ i) 2)]
      exact pow_le_pow_left₀ (norm_nonneg z) (hz.trans (half_le_self (hr₁ i).le)) 2
    refine ⟨Real.smoothTransition.one_of_one_le (by linarith), ?_⟩
    have hS : S i z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [γ, hS, one_smul, sub_self, zero_smul, add_zero]
    exact Complex.exp_log (by
      exact_mod_cast neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i))
  let T : Fin L.numComponents → ℝ × ℂ → E3 := fun i p =>
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (tubeVector (γ i p.2) p.2)
  let U : M → E3 := fun q => if h : q ∈ range Φ then
    (differential (𝓡 3) (𝓡 3) Φ h.choose (u h.choose) : E3) else 0
  have hU : ∀ x, U (Φ x) = differential (𝓡 3) (𝓡 3) Φ x (u x) := fun x => by
    have key : ∀ z, Φ z = Φ x → (differential (𝓡 3) (𝓡 3) Φ z (u z) : E3) =
        differential (𝓡 3) (𝓡 3) Φ x (u x) := fun z hz => by
      obtain rfl := hp.isOpenEmbedding.injective hz
      rfl
    exact (dif_pos (mem_range_self x)).trans (key _ (mem_range_self x).choose_spec)
  let V : Fin L.numComponents → ℝ × ℂ → E3 := fun i p =>
    (1 - A i p.2) • U (σ i p) + A i p.2 • T i p
  let radius : Fin L.numComponents → ℝ := fun i => r i * Real.exp (-R)
  let G₀ : M → E3 := fun q =>
    if h : ∃ s : Fin L.numComponents × (ℝ × ℂ), ‖s.2.2‖ < radius s.1 ∧ σ s.1 s.2 = q then
      V h.choose.1 h.choose.2 else U q
  have hVeq : ∀ i j p q, σ i p = σ j q → V i p = V j q := fun i j p q h => by
    obtain ⟨rfl, hz, k, hk⟩ := hsys.eq_imp _ _ _ _ h
    have hper : Periodic (fun t => differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (t, p.2)) 1 :=
      fun t => hsys.differential_add_one i t p.2
    have hd : differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (q.1, p.2) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (p.1, p.2) := by
      rw [hk]
      simpa using hper.int_mul k p.1
    simp only [V, h, T, ← hz]
    rw [show q = (q.1, p.2) from Prod.ext rfl hz.symm]
    exact congrArg (fun D : ℝ × ℂ →L[ℝ] E3 => _ + A i p.2 • D (tubeVector (γ i p.2) p.2)) hd.symm
  have hGt : ∀ i p, ‖p.2‖ < radius i → G₀ (σ i p) = V i p := fun i p hp' => by
    have h : ∃ s : Fin L.numComponents × (ℝ × ℂ), ‖s.2.2‖ < radius s.1 ∧ σ s.1 s.2 = σ i p :=
      ⟨(i, p), hp', rfl⟩
    exact (dif_pos h).trans (hVeq _ _ _ _ h.choose_spec.2)
  have hA0 : ∀ i (z : ℂ), radius i * Real.exp (-(1 / 4)) ≤ ‖z‖ → A i z = 0 := fun i z hz =>
    Real.smoothTransition.zero_of_nonpos (by
      have h2 : 2 * r₁ i ^ 2 ≤ ‖z‖ ^ 2 := by
        refine le_trans ?_ (pow_le_pow_left₀
          (mul_pos (mul_pos (hE.pos i) (Real.exp_pos _)) (Real.exp_pos _)).le hz 2)
        have he2 : 2 * Real.exp (-1) ^ 2 ≤ Real.exp (-(1 / 4)) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          push_cast
          have h3 : 2 * Real.exp (2 * -1) ≤ Real.exp 1 * Real.exp (2 * -1) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)])
              (Real.exp_pos _).le
          rw [← Real.exp_add] at h3
          exact h3.trans (Real.exp_le_exp.2 (by norm_num))
        simp only [r₁, neg_add, Real.exp_add, mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left he2
          (by positivity : (0 : ℝ) ≤ r i ^ 2 * Real.exp (-R) ^ 2)]
      have := (le_div_iff₀ (pow_pos (hr₁ i) 2)).2 h2
      linarith)
  have hnear : ∀ x, ρ x ≤ R + 1 / 4 → G₀ (Φ x) = U (Φ x) := fun x hx => by
    by_cases h : ∃ s : Fin L.numComponents × (ℝ × ℂ), ‖s.2.2‖ < radius s.1 ∧ σ s.1 s.2 = Φ x
    · obtain ⟨⟨i, p⟩, hp', hxp⟩ := h
      rw [← hxp, hGt i p hp']
      have hz : (0 : ℝ) < ‖p.2‖ := norm_pos_iff.2 fun hz => by
        have h : σ i p ∈ range Φ := ⟨x, hxp.symm⟩
        rw [hp.range_eq] at h
        exact h i p.1 (congrArg (σ i) (Prod.ext rfl hz.symm))
      rw [hE.height x i p hxp.symm (hp'.trans_le (mul_le_of_le_one_right (hE.pos i).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hR))))] at hx
      have hA : A i p.2 = 0 := hA0 i _ (by
        rw [← Real.exp_log hz]
        rw [mul_assoc, ← Real.exp_add]
        nth_rw 1 [← Real.exp_log (hE.pos i)]
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith)
      simp [V, hA]
    · exact dif_neg h
  have hfar : ∀ x, R < ρ x → ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < radius i ∧ p.2 ≠ 0 ∧ Φ x = σ i p := by
    intro x hx
    obtain ⟨i, p, hp', hxp⟩ := hE.cover x (hR.trans_lt hx)
    have hz : p.2 ≠ 0 := fun hz => by
      have h : σ i p ∈ range Φ := ⟨x, hxp⟩
      rw [hp.range_eq] at h
      exact h i p.1 (congrArg (σ i) (Prod.ext rfl hz.symm))
    rw [hE.height x i p hxp hp'] at hx
    refine ⟨i, p, ?_, hz, hxp⟩
    simp only [radius]
    rw [← Real.exp_log (norm_pos_iff.2 hz), ← Real.exp_log (mul_pos (hE.pos i) (Real.exp_pos _)),
      Real.exp_lt_exp, Real.log_mul (hE.pos i).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  -- on the thin tori
  have hmid : ∀ x, R < ρ x → ∀ i (p : ℝ × ℂ), ‖p.2‖ < radius i → p.2 ≠ 0 → Φ x = σ i p →
      ∃ a : TangentSpace (𝓡 3) x, differential (𝓡 3) (𝓡 3) Φ x a = G₀ (Φ x) ∧ a ≠ 0 ∧
        frameCoords he x a 2 = 0 := by
    intro x hx i p hp' hz hxp
    have hr' : ‖p.2‖ < r i := hp'.trans_le (mul_le_of_le_one_right (hE.pos i).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 hR)))
    have hb := hp.bijective_differential x
    obtain ⟨(a : TangentSpace (𝓡 3) x), ha⟩ :=
      hb.2 (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (tubeVector (w i) p.2))
    obtain ⟨(b : TangentSpace (𝓡 3) x), hb'⟩ := hb.2 (T i p)
    have ha2 := (hE.frameCoords_two hp g (hR.trans_lt hx) hr' hxp).1 _ ha
    have hb2 := (hE.frameCoords_two hp g (hR.trans_lt hx) hr' hxp).1 _ hb'
    obtain ⟨c, hc, hac⟩ := hw i x p hxp hr' a ha
    obtain ⟨c', hc', hu'⟩ := exists_direction_eq_smul he u (hu0 x)
    have hua : u x = (c'⁻¹ / c) • a := (frameCoords he x).injective (by
      rw [map_smul, hac, ← hdir x hx, hu', smul_smul, smul_smul, div_mul_cancel₀ _ hc.ne',
        inv_mul_cancel₀ hc'.ne', one_smul])
    refine ⟨(1 - A i p.2) • u x + A i p.2 • b, ?_, ?_, ?_⟩
    · rw [hxp, hGt i p hp']
      exact (map_add _ _ _).trans (congrArg₂ (· + ·)
        ((map_smul _ _ _).trans (congrArg _ (by rw [← hxp, hU])))
        ((map_smul _ _ _).trans (congrArg _ hb')))
    · intro h0
      by_cases hA : A i p.2 = 1
      · rw [hA, sub_self, zero_smul, zero_add, one_smul] at h0
        have h1 : T i p = 0 := by rw [← hb', h0]; exact map_zero _
        exact tubeVector_ne_zero (Complex.exp_ne_zero _) (Or.inl hz)
          ((hdb i p).1 (h1.trans (map_zero _).symm))
      · have hba : b = a := hb.1 (hb'.trans (by rw [ha]; simp only [T, hγw i _ hA]))
        rw [hba, hua, smul_smul, ← add_smul] at h0
        have hpos : 0 < (1 - A i p.2) * (c'⁻¹ / c) + A i p.2 := by
          have h1 := Real.smoothTransition.nonneg (2 - ‖p.2‖ ^ 2 / r₁ i ^ 2)
          have h2 : A i p.2 < 1 := lt_of_le_of_ne (Real.smoothTransition.le_one _) hA
          have : 0 < (1 - A i p.2) * (c'⁻¹ / c) := mul_pos (by linarith) (by positivity)
          linarith
        have ha0 : a = 0 := (smul_eq_zero.1 h0).resolve_left hpos.ne'
        rw [ha0] at ha
        exact tubeVector_ne_zero (hw0 i) (Or.inl hz)
          ((hdb i p).1 (ha.symm.trans ((map_zero _).trans (map_zero _).symm)))
    · rw [map_add, map_smul, map_smul]
      simp [hua, ha2, hb2]
  have hG0 : ∀ q, G₀ q ≠ 0 := fun q => by
    by_cases hq : q ∈ range Φ
    · obtain ⟨x, rfl⟩ := hq
      by_cases hx : R < ρ x
      · obtain ⟨i, p, hp', hz, hxp⟩ := hfar x hx
        obtain ⟨a, ha, ha0, -⟩ := hmid x hx i p hp' hz hxp
        rw [← ha]
        exact fun h => ha0 ((hp.bijective_differential x).1 (h.trans (map_zero _).symm))
      · rw [hnear x (by linarith [not_lt.1 hx]), hU]
        exact fun h => hu0 x ((hp.bijective_differential x).1 (h.trans (map_zero _).symm))
    · rw [hp.range_eq] at hq
      simp only [mem_ofPred_eq, not_forall, not_not] at hq
      obtain ⟨i, t, rfl⟩ := hq
      have h0 : ‖((t, (0 : ℂ)) : ℝ × ℂ).2‖ ≤ r₁ i / 2 := by simpa using (half_pos (hr₁ i)).le
      rw [hGt i (t, 0) (by simpa using mul_pos (hE.pos i) (Real.exp_pos (-R)))]
      obtain ⟨hA, hγ⟩ := hthin i 0 (by simpa using (half_pos (hr₁ i)).le)
      simp only [V, T, hA, hγ, sub_self, zero_smul, zero_add, one_smul]
      exact fun h => tubeVector_ne_zero (w := ((-Canon.tubeSign (τ i) : ℝ) : ℂ))
        (by exact_mod_cast neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i))
        (Or.inr (by simpa using g.tubes.tubeSign_ne_zero i))
        ((hdb i _).1 (h.trans (map_zero _).symm))
  -- the pulled field
  let u' : (x : P) → TangentSpace (𝓡 3) x := fun x =>
    (Function.surjInv (hp.bijective_differential x).2 (G₀ (Φ x)) : E3)
  have hu' : ∀ x, differential (𝓡 3) (𝓡 3) Φ x (u' x) = G₀ (Φ x) := fun x =>
    Function.surjInv_eq (hp.bijective_differential x).2 _
  let Gs : (q : M) → TangentSpace (𝓡 3) q := fun q => G₀ q
  have hUs : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, (U q : E3)⟩ : TangentBundle (𝓡 3) M)) (Φ x) := fun x =>
    contMDiffAt_section_of_differential (s := fun q => (U q : TangentSpace (𝓡 3) q))
      (hp.isLocalDiffeomorph x) hu.contMDiffAt (Eventually.of_forall fun z => (hU z).symm)
  have hGs : ∀ q, ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, Gs q⟩ : TangentBundle (𝓡 3) M)) q := by
    intro q
    by_cases hq : ∃ s : Fin L.numComponents × (ℝ × ℂ), ‖s.2.2‖ < radius s.1 ∧ σ s.1 s.2 = q
    · obtain ⟨⟨i, p⟩, hp', rfl⟩ := hq
      have hopen : {s : ℝ × ℂ | ‖s.2‖ < radius i} ∈ 𝓝 p :=
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp'
      by_cases hA : A i p.2 = 1 ∧ p.2 = 0
      · -- near the core
        refine contMDiffAt_section_of_differential
          (b := fun s : ℝ × ℂ => tubeVector (γ i s.2) s.2) (hsys.isLocalDiffeomorph i p)
          (contMDiffAt_section_modelSpace_iff.2 ?_) ?_
        · exact ((Complex.reCLM.contDiff.comp ((hγs i).comp contDiff_snd)).prodMk
            ((Complex.imCLM.contDiff.comp ((hγs i).comp contDiff_snd)).smul
              (contDiff_const.mul contDiff_snd))).contDiffAt
        · filter_upwards [hopen, (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
            (show p ∈ {s : ℝ × ℂ | ‖s.2‖ < r₁ i / 2} by simp [hA.2, hr₁ i])] with s hs hs'
          show T i s = G₀ (σ i s)
          rw [hGt i s hs]
          simp [V, (hthin i s.2 (le_of_lt hs')).1]
      · have hz : p.2 ≠ 0 := fun hz => hA ⟨(hthin i p.2
          (by rw [hz, norm_zero]; exact (half_pos (hr₁ i)).le)).1, hz⟩
        obtain ⟨x, hx⟩ : σ i p ∈ range Φ := by
          rw [hp.range_eq]
          intro j t h
          exact hz (hsys.eq_imp _ _ _ _ h).2.1.symm
        have hpull := contMDiffAt_section_pullback
          (s := fun q => (U q : TangentSpace (𝓡 3) q))
          (b := fun s : ℝ × ℂ => Function.surjInv (hdb i s).2 (U (σ i s)))
          (hsys.isLocalDiffeomorph i p) (hx ▸ hUs x)
          (Eventually.of_forall fun s => Function.surjInv_eq (hdb i s).2 _)
        refine contMDiffAt_section_of_differential
          (b := fun s : ℝ × ℂ => (1 - A i s.2) • Function.surjInv (hdb i s).2 (U (σ i s)) +
            A i s.2 • tubeVector (γ i s.2) s.2) (hsys.isLocalDiffeomorph i p)
          (contMDiffAt_section_modelSpace_iff.2 ?_) ?_
        · exact ((contDiffAt_const.sub ((hAs i).comp contDiff_snd).contDiffAt).smul
            (contMDiffAt_section_modelSpace_iff.1 hpull)).add
            ((((hAs i).comp contDiff_snd).smul
              ((Complex.reCLM.contDiff.comp ((hγs i).comp contDiff_snd)).prodMk
                ((Complex.imCLM.contDiff.comp ((hγs i).comp contDiff_snd)).smul
                  (contDiff_const.mul contDiff_snd)))).contDiffAt)
        · filter_upwards [hopen] with s hs
          show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) s _ = G₀ (σ i s)
          rw [hGt i s hs]
          exact (map_add _ _ _).trans (congrArg₂ (· + ·)
            ((map_smul _ _ _).trans (congrArg _ (Function.surjInv_eq (hdb i s).2 _)))
            (map_smul _ _ _))
    · obtain ⟨x, rfl⟩ : q ∈ range Φ := by
        rw [hp.range_eq]
        exact fun i t h => hq ⟨(i, (t, 0)),
          by simpa [radius] using mul_pos (hE.pos i) (Real.exp_pos (-R)), h⟩
      have hx : ρ x < R + 1 / 4 := by
        by_contra h
        obtain ⟨i, p, hp', -, hxp⟩ := hfar x (by linarith [not_lt.1 h])
        exact hq ⟨(i, p), hp', hxp.symm⟩
      refine contMDiffAt_section_of_differential (hp.isLocalDiffeomorph x) hu.contMDiffAt ?_
      filter_upwards [(hE.contMDiff.continuous.tendsto x).eventually (eventually_lt_nhds hx)]
        with z hz
      exact ((hnear z hz.le).trans (hU z)).symm
  have hu's : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P) :=
    fun x => contMDiffAt_section_pullback (s := Gs) (hp.isLocalDiffeomorph x) (hGs _)
      (Eventually.of_forall hu')
  have hu'0 : ∀ x, u' x ≠ 0 := fun x h => hG0 (Φ x) (by
    rw [← hu', h]
    exact map_zero _)
  have hsmall : ∀ i, ∃ d : ℝ, 0 < d ∧ d ≤ r₁ i / 2 ∧ d < radius i := fun i =>
    ⟨r₁ i / 2, half_pos (hr₁ i), le_rfl, (half_lt_self (hr₁ i)).trans
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (hE.pos i))⟩
  choose d hd hd1 hd2 using hsmall
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ d i := by
    by_cases hn : Nonempty (Fin L.numComponents)
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty d, (Finset.lt_inf'_iff _).2 fun i _ => hd i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hn⟩
  refine ⟨⟨Gs, continuous_iff_continuousAt.2 fun q => (hGs q).continuousAt, hG0⟩, u', δ, hδ,
    hu's, hu'0, fun x => (hu' x).symm, fun x hx => ?_, fun x hx => ?_, fun i p hp' => ?_⟩
  · refine (hp.bijective_differential x).1 ?_
    rw [hu', hnear x hx, hU]
  · obtain ⟨i, p, hp', hz, hxp⟩ := hfar x hx
    obtain ⟨a, ha, -, ha2⟩ := hmid x hx i p hp' hz hxp
    obtain ⟨c, -, hc⟩ := exists_direction_eq_smul he u' (hu'0 x)
    rw [hc, show u' x = a from (hp.bijective_differential x).1 ((hu' x).trans ha.symm)]
    simp [ha2]
  · show G₀ (σ i p) = _
    rw [hGt i p ((hp'.trans (hδd i)).trans_lt (hd2 i))]
    obtain ⟨hA, hγ⟩ := hthin i p.2 ((hp'.trans (hδd i)).trans (hd1 i))
    simp only [V, T, hA, hγ, sub_self, zero_smul, zero_add, one_smul, tubeVector,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [← map_smul]
    exact congrArg _ (by simp)

end IsTubeEnds

end SeibergWitten.TorsionSide
