/-
Derivatives of functions of two complex variables.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearVortex
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic

/-!
# Derivatives of functions of two variables

The linearised equation over an end with many sheets acts on functions of two complex variables, the
first along the cylinder and the second along the plane. We collect the calculus of their Wirtinger
derivatives in each variable.

## Main results

* `SeibergWitten.VortexEnd.wirtinger_comm`: the derivatives in the two variables commute.
-/

open Complex Set SeibergWitten.PlaneVortex StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {b z : ℂ} {S : ℝ}

theorem wirtinger_zero (z : ℂ) :
    wirtinger (fun _ => 0) z = 0 ∧ wirtingerBar (fun _ => 0) z = 0 := by
  simp [wirtinger, wirtingerBar]

theorem conj_realConnection {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f z) :
    conj (realConnection f z) = 2 * I * wirtinger (fun w => (f w : ℂ)) z := by
  have h1 : DifferentiableAt ℝ (fun w => (f w : ℂ)) z := ofRealCLM.differentiableAt.comp z hf
  have h2 := (wirtinger_conj h1).1
  simp only [conj_ofReal] at h2
  rw [h2, realConnection, map_neg, map_mul, map_mul, conj_I, Complex.conj_ofNat]
  ring

/-- The derivatives of what a connection makes of a section. -/
theorem wirtinger_covariant {u p f : ℂ → ℂ} (c d : ℂ) (hu : DifferentiableAt ℝ u z)
    (hp : DifferentiableAt ℝ p z) (hf : DifferentiableAt ℝ f z) :
    wirtinger (fun w => c * u w - d * p w * f w) z =
        c * wirtinger u z - d * (wirtinger p z * f z + p z * wirtinger f z) ∧
      wirtingerBar (fun w => c * u w - d * p w * f w) z =
        c * wirtingerBar u z - d * (wirtingerBar p z * f z + p z * wirtingerBar f z) := by
  have h1 : (fun w => c * u w - d * p w * f w) = fun w => c * u w + -d * (p w * f w) :=
    funext fun w => by ring
  have h2 := wirtinger_add (hu.const_mul c) ((hp.fun_mul hf).const_mul (-d))
  rw [h1, h2.1, h2.2, (wirtinger_const_mul c hu).1, (wirtinger_const_mul c hu).2,
    (wirtinger_const_mul _ (hp.fun_mul hf)).1, (wirtinger_const_mul _ (hp.fun_mul hf)).2,
    (wirtinger_mul hp hf).1, (wirtinger_mul hp hf).2]
  constructor <;> ring

theorem isOpen_end (S : ℝ) : IsOpen {p : ℂ × ℂ | S < p.1.re} :=
  isOpen_lt continuous_const (continuous_re.comp continuous_fst)

/-- A smooth function on the end, in each variable. -/
theorem differentiableAt_fiber_base {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℂ → ℂ → V}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re}) (hb : S < b.re) (z : ℂ) :
    DifferentiableAt ℝ (f b) z ∧ DifferentiableAt ℝ (fun c => f c z) b := by
  have h1 : DifferentiableAt ℝ (fun p : ℂ × ℂ => f p.1 p.2) (b, z) :=
    (hf.contDiffAt ((isOpen_end S).mem_nhds hb)).differentiableAt (by simp)
  exact ⟨h1.comp (f := fun z => (b, z)) z (by fun_prop),
    h1.comp (f := fun c => (c, z)) b (by fun_prop)⟩

/-- A smooth function on the end is smooth on each plane. -/
theorem contDiff_fiber {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ × ℂ → V}
    (hf : ContDiffOn ℝ ∞ f {p | S < p.1.re}) (hb : S < b.re) : ContDiff ℝ ∞ fun z => f (b, z) :=
  contDiffOn_univ.1 (hf.comp (contDiff_prodMk_right b).contDiffOn fun _ _ => hb)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℂ → ℂ → V} {Ω : Set (ℂ × ℂ)}

/-- The derivatives of a function of two variables in the second one. -/
theorem fderiv_fiber (hx : DifferentiableAt ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z)) (v : ℂ) :
    fderiv ℝ (x b) z v = fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z) (0, v) :=
  congrArg (fun L : ℂ →L[ℝ] V => L v)
    (HasFDerivAt.comp z hx.hasFDerivAt (hasFDerivAt_prodMk_right b z)).fderiv

/-- The derivatives of a function of two variables in the first one. -/
theorem fderiv_base (hx : DifferentiableAt ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z)) (v : ℂ) :
    fderiv ℝ (fun c => x c z) b v = fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z) (v, 0) :=
  congrArg (fun L : ℂ →L[ℝ] V => L v) (HasFDerivAt.comp (f := fun c => (c, z)) b hx.hasFDerivAt
    (hasFDerivAt_prodMk_left b z)).fderiv

variable (hΩ : IsOpen Ω) (hx : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) Ω)
include hΩ hx

theorem contDiffOn_fderiv (v : ℂ) : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => fderiv ℝ (x p.1) p.2 v) Ω ∧
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => fderiv ℝ (fun c => x c p.2) p.1 v) Ω := by
  have h1 (v : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) p v) Ω :=
    (hx.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have h2 (p : ℂ × ℂ) (hp : p ∈ Ω) : DifferentiableAt ℝ (fun p : ℂ × ℂ => x p.1 p.2) p :=
    (hx.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  exact ⟨(h1 (0, v)).congr fun p hp => fderiv_fiber (h2 p hp) v,
    (h1 (v, 0)).congr fun p hp => fderiv_base (h2 p hp) v⟩

/-- The derivatives in the two variables commute. -/
theorem fderiv_comm (h : (b, z) ∈ Ω) (v w : ℂ) :
    fderiv ℝ (fun c => fderiv ℝ (x c) z w) b v =
      fderiv ℝ (fun y => fderiv ℝ (fun c => x c y) b v) z w := by
  set X : ℂ × ℂ → V := fun p => x p.1 p.2 with hX
  have h1 : ContDiffAt ℝ ∞ X (b, z) := hx.contDiffAt (hΩ.mem_nhds h)
  have h2 := ((h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ᶠ p in 𝓝 (b, z), DifferentiableAt ℝ X p := by
    filter_upwards [hΩ.mem_nhds h] with p hp
    exact (hx.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have h4 : (fun c => fderiv ℝ (x c) z w) =ᶠ[𝓝 b] fun c => fderiv ℝ X (c, z) (0, w) :=
    ((Continuous.prodMk_left z).continuousAt.eventually h3).mono fun c hc => fderiv_fiber hc w
  have h5 : (fun y => fderiv ℝ (fun c => x c y) b v) =ᶠ[𝓝 z] fun y => fderiv ℝ X (b, y) (v, 0) :=
    ((Continuous.prodMk_right b).continuousAt.eventually h3).mono fun c hc => fderiv_base hc v
  have h6 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have h7 : fderiv ℝ (fun c => fderiv ℝ X (c, z) (0, w)) b v =
      fderiv ℝ (fderiv ℝ X) (b, z) (v, 0) (0, w) :=
    congrArg (fun L : ℂ →L[ℝ] V => L v)
      ((ContinuousLinearMap.apply ℝ V ((0 : ℂ), w)).hasFDerivAt.comp b
        (HasFDerivAt.comp b h2 (hasFDerivAt_prodMk_left b z))).fderiv
  have h8 : fderiv ℝ (fun y => fderiv ℝ X (b, y) (v, 0)) z w =
      fderiv ℝ (fderiv ℝ X) (b, z) (0, w) (v, 0) :=
    congrArg (fun L : ℂ →L[ℝ] V => L w)
      ((ContinuousLinearMap.apply ℝ V (v, (0 : ℂ))).hasFDerivAt.comp z
        (HasFDerivAt.comp z h2 (hasFDerivAt_prodMk_right b z))).fderiv
  rw [h4.fderiv_eq, h5.fderiv_eq, h7, h8, h1.isSymmSndFDerivAt h6 (v, 0) (0, w)]

omit hx in
/-- The Wirtinger derivatives of a smooth function of two variables are smooth. -/
theorem contDiffOn_wirtinger_fiber {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) Ω) :
    (ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => wirtinger (f p.1) p.2) Ω ∧
      ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => wirtingerBar (f p.1) p.2) Ω) ∧
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => wirtinger (fun c => f c p.2) p.1) Ω ∧
      ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => wirtingerBar (fun c => f c p.2) p.1) Ω := by
  have h1 := contDiffOn_fderiv hΩ hf 1
  have h2 := contDiffOn_fderiv hΩ hf I
  exact ⟨⟨(h1.1.sub (contDiffOn_const.mul h2.1)).div_const 2,
    (h1.1.add (contDiffOn_const.mul h2.1)).div_const 2⟩,
    (h1.2.sub (contDiffOn_const.mul h2.2)).div_const 2,
    (h1.2.add (contDiffOn_const.mul h2.2)).div_const 2⟩

omit hx in
private theorem fderiv_combination {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) Ω) (h : (b, z) ∈ Ω) (σ v : ℂ) :
    fderiv ℝ (fun c => (fderiv ℝ (f c) z 1 + σ * fderiv ℝ (f c) z I) / 2) b v =
        (fderiv ℝ (fun c => fderiv ℝ (f c) z 1) b v +
          σ * fderiv ℝ (fun c => fderiv ℝ (f c) z I) b v) / 2 ∧
      fderiv ℝ (fun w => (fderiv ℝ (fun c => f c w) b 1 + σ * fderiv ℝ (fun c => f c w) b I) / 2) z
        v = (fderiv ℝ (fun w => fderiv ℝ (fun c => f c w) b 1) z v +
          σ * fderiv ℝ (fun w => fderiv ℝ (fun c => f c w) b I) z v) / 2 := by
  have h1 (v : ℂ) : DifferentiableAt ℝ (fun c => fderiv ℝ (f c) z v) b :=
    (((contDiffOn_fderiv hΩ hf v).1.contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp)).comp
      (f := fun c => (c, z)) b (by fun_prop)
  have h2 (v : ℂ) : DifferentiableAt ℝ (fun w => fderiv ℝ (fun c => f c w) b v) z :=
    (((contDiffOn_fderiv hΩ hf v).2.contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp)).comp
      (f := fun w => (b, w)) z (by fun_prop)
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const ((h1 1).fun_add ((h1 I).const_mul σ)),
    fderiv_mul_const ((h2 1).fun_add ((h2 I).const_mul σ)),
    fderiv_fun_add (h1 1) ((h1 I).const_mul σ),
    fderiv_fun_add (h2 1) ((h2 I).const_mul σ), fderiv_const_mul (h1 I), fderiv_const_mul (h2 I)]
  constructor <;> simp <;> ring

omit hx in
/-- The Wirtinger derivatives in the two variables commute. -/
theorem wirtinger_comm {f : ℂ → ℂ → ℂ} (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) Ω)
    (h : (b, z) ∈ Ω) :
    (wirtinger (fun c => wirtinger (f c) z) b =
        wirtinger (fun w => wirtinger (fun c => f c w) b) z ∧
      wirtinger (fun c => wirtingerBar (f c) z) b =
        wirtingerBar (fun w => wirtinger (fun c => f c w) b) z) ∧
    wirtingerBar (fun c => wirtinger (f c) z) b =
        wirtinger (fun w => wirtingerBar (fun c => f c w) b) z ∧
      wirtingerBar (fun c => wirtingerBar (f c) z) b =
        wirtingerBar (fun w => wirtingerBar (fun c => f c w) b) z := by
  have h1 := fderiv_combination hΩ hf h
  simp only [wirtinger, wirtingerBar, sub_eq_add_neg, ← neg_mul, h1, fderiv_comm hΩ hf h]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

end SeibergWitten.VortexEnd
