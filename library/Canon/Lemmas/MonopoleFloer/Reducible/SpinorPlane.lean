/-
Combinations of two eigenvectors of the Dirac operator of one connection.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasGauge

/-!
# The plane of two eigenvectors

Over a reducible connection with flat curvature, the critical points of the blow-up are unit
eigenvectors of the perturbed Dirac operator. Two of them with different eigenvalues span a complex
plane of spinors.

## Main results

* `MonopoleFloer.spinorSum`: the combinations of two spinors.
* `MonopoleFloer.reducibleDirac_spinorSum`: the Dirac operator on them.
* `MonopoleFloer.integral_inner_spinorSum`: their scalar products.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

private theorem spinorSMul_add_left (n : Fin 3 → ℝ) (z w : ℂ) (p : ℍ[ℝ]) :
    spinorSMul n (z + w) p = spinorSMul n z p + spinorSMul n w p := by
  rw [spinorSMul_re_add_im n (z + w), spinorSMul_re_add_im n z, spinorSMul_re_add_im n w,
    Complex.add_re, Complex.add_im]
  module

private theorem spinorSMul_smul_left (n : Fin 3 → ℝ) (c : ℝ) (z : ℂ) (p : ℍ[ℝ]) :
    spinorSMul n (c • z) p = c • spinorSMul n z p := by
  rw [spinorSMul_re_add_im n (c • z), spinorSMul_re_add_im n z, Complex.smul_re, Complex.smul_im]
  module

/-- The spinor `z φ + w ψ` for the pair `(z, w)` of complex numbers. -/
def spinorSum (φ ψ : Y → ℍ[ℝ]) : ℂ × ℂ →ₗ[ℝ] Y → ℍ[ℝ] where
  toFun z y := spinorSMul (direction he u y) z.1 (φ y) + spinorSMul (direction he u y) z.2 (ψ y)
  map_add' z w := funext fun y => by
    simp only [Prod.fst_add, Prod.snd_add, spinorSMul_add_left, Pi.add_apply]
    abel
  map_smul' c z := funext fun y => by
    simp only [Prod.smul_fst, Prod.smul_snd, spinorSMul_smul_left, Pi.smul_apply, RingHom.id_apply,
      smul_add]

variable {he u} {φ ψ : Y → ℍ[ℝ]} {a : Y → Fin 3 → ℝ}

/-- The values of the combinations. -/
theorem spinorSum_apply (z : ℂ × ℂ) (y : Y) : spinorSum he u φ ψ z y =
    spinorSMul (direction he u y) z.1 (φ y) + spinorSMul (direction he u y) z.2 (ψ y) :=
  rfl

section Smooth

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)

include hn hφ

private theorem contMDiff_multiples {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P → ℂ} (hz : ContDiff ℝ ∞ z) : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : P × Y => spinorSMul (direction he u p.2) (z p.1) (φ p.2) := by
  have hI := contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hφ
  refine ((((Complex.reCLM.contDiff.comp hz).contMDiff.comp contMDiff_fst).smul
    (hφ.comp contMDiff_snd)).add (((Complex.imCLM.contDiff.comp hz).contMDiff.comp
      contMDiff_fst).smul (hI.comp contMDiff_snd))).congr fun p => ?_
  exact spinorSMul_re_add_im _ _ _

private theorem tendsSmoothly_multiples [CompactSpace Y] {l : Filter ℝ} {z : ℝ → ℂ} {w : ℂ}
    (hz : Tendsto z l (𝓝 w)) :
    TendsSmoothly e l (fun t y => spinorSMul (direction he u y) (z t) (φ y))
      fun y => spinorSMul (direction he u y) w (φ y) := by
  have hI := contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hφ
  have hs (c : ℝ) {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c • χ) := (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hχ
  have hc {χ : Y → ℍ[ℝ]} : TendsSmoothly e l (fun _ => χ) χ := fun w ε hε =>
    .of_forall fun t y => by simpa using hε
  have h1 := tendsSmoothly_add he (fun t => hs _ hφ) (fun t => hs _ hI) (hs _ hφ) (hs _ hI)
    (tendsSmoothly_smul he (fun _ => hφ) hφ ((Complex.continuous_re.tendsto w).comp hz) hc)
    (tendsSmoothly_smul he (fun _ => hI) hI ((Complex.continuous_im.tendsto w).comp hz) hc)
  have h2 (z : ℂ) : (fun y => spinorSMul (direction he u y) z (φ y)) =
      z.re • φ + z.im • fun y => spinorSMul (direction he u y) Complex.I (φ y) :=
    funext fun y => spinorSMul_re_add_im _ _ _
  rw [h2 w, show (fun t y => spinorSMul (direction he u y) (z t) (φ y)) = _ from
    funext fun t => h2 (z t)]
  exact h1

include hψ

/-- Smooth families of sums. -/
theorem contMDiff_spinorSum_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P → ℂ × ℂ} (hz : ContDiff ℝ ∞ z) : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : P × Y => spinorSum he u φ ψ (z p.1) p.2 :=
  (contMDiff_multiples hn hφ (contDiff_fst.comp hz)).add
    (contMDiff_multiples hn hψ (contDiff_snd.comp hz))

/-- Sums of multiples of smooth spinors are smooth. -/
theorem contMDiff_spinorSum (z : ℂ × ℂ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (spinorSum he u φ ψ z) :=
  (contMDiff_spinorSMul hn contMDiff_const hφ).add (contMDiff_spinorSMul hn contMDiff_const hψ)

/-- Sums converge smoothly with their coefficients. -/
theorem tendsSmoothly_spinorSum [CompactSpace Y] {l : Filter ℝ} {z : ℝ → ℂ × ℂ} {w : ℂ × ℂ}
    (hz : Tendsto z l (𝓝 w)) :
    TendsSmoothly e l (fun t => spinorSum he u φ ψ (z t)) (spinorSum he u φ ψ w) :=
  tendsSmoothly_add he (fun _ => contMDiff_spinorSMul hn contMDiff_const hφ)
    (fun _ => contMDiff_spinorSMul hn contMDiff_const hψ)
    (contMDiff_spinorSMul hn contMDiff_const hφ) (contMDiff_spinorSMul hn contMDiff_const hψ)
    (tendsSmoothly_multiples hn hφ ((continuous_fst.tendsto w).comp hz))
    (tendsSmoothly_multiples hn hψ ((continuous_snd.tendsto w).comp hz))

end Smooth

/-- The scalar product of two multiples of spinors. -/
private theorem inner_spinorSMul_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (z w : ℂ) (p r : ℍ[ℝ]) : ⟪spinorSMul n z p, spinorSMul n w r⟫ =
      (conj z * w).re * ⟪p, r⟫ + (conj z * w).im * ⟪p, spinorSMul n Complex.I r⟫ := by
  rw [← real_inner_comm, inner_spinorSMul_right, ← real_inner_comm,
    SeibergWitten.spinorSMul_spinorSMul hn, spinorSMul_re_add_im, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, mul_comm w]

variable [MeasurableSpace Y] [BorelSpace Y] {q : Field Y → Field Y}

section Compact

variable [T2Space Y] [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- Eigenvectors for different eigenvalues are orthogonal. -/
theorem integral_inner_eq_zero_of_ne (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) {κ μ : ℝ}
    (h : κ ≠ μ) (h1 : reducibleDirac he u q a φ = κ • φ) (h2 : reducibleDirac he u q a ψ = μ • ψ) :
    ∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e = 0 := by
  have h3 := integral_inner_reducibleDirac hu hu0 hq ha hφ hψ
  simp only [h1, h2, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right] at h3
  rw [integral_const_mul, integral_const_mul] at h3
  exact (mul_eq_zero.1 (by linear_combination h3 :
    (κ - μ) * ∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e = 0)).resolve_left (sub_ne_zero.2 h)

variable (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) (hc' : IsCriticalPoint he u q ⟨a, 0, ψ⟩)
  (hlt : rate he u q ⟨a, 0, ψ⟩ < rate he u q ⟨a, 0, φ⟩)

include hc hc'

/-- The Dirac operator on sums of eigenvectors. -/
theorem reducibleDirac_spinorSum (z : ℂ × ℂ) : reducibleDirac he u q a (spinorSum he u φ ψ z) =
    spinorSum he u φ ψ (rate he u q ⟨a, 0, φ⟩ • z.1, rate he u q ⟨a, 0, ψ⟩ • z.2) := by
  have hn := contMDiff_direction he u hu hu0
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc'.1.1.2
  refine (reducibleDirac_add hu hu0 hq ha (contMDiff_spinorSMul hn contMDiff_const hφ)
    (contMDiff_spinorSMul hn contMDiff_const hψ)).trans ?_
  rw [reducibleDirac_spinorSMul hu hu0 hq ha hφ, reducibleDirac_spinorSMul hu hu0 hq ha hψ,
    hc.reducibleDirac_eq, hc'.reducibleDirac_eq]
  funext y
  simp only [spinorSum_apply, Pi.add_apply, Pi.smul_apply, spinorSMul_smul_left,
    SeibergWitten.spinorSMul_smul]

include hlt

/-- The scalar products of sums. -/
theorem integral_inner_spinorSum (z w : ℂ × ℂ) :
    ∫ y, ⟪spinorSum he u φ ψ z y, spinorSum he u φ ψ w y⟫ ∂frameVolume e =
      (conj z.1 * w.1 + conj z.2 * w.2).re := by
  have hn := contMDiff_direction he u hu hu0
  have hd (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc'.1.1.2
  have hI {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) (z : ℂ) :=
    contMDiff_spinorSMul hn (contMDiff_const (c := z)) hχ
  have hint {χ ρ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪χ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hχ.continuous.inner hρ.continuous)
  have key {χ ρ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) (z w : ℂ) :
      ∫ y, ⟪spinorSMul (direction he u y) z (χ y), spinorSMul (direction he u y) w (ρ y)⟫
        ∂frameVolume e = (conj z * w).re * ∫ y, ⟪χ y, ρ y⟫ ∂frameVolume e + (conj z * w).im *
          ∫ y, ⟪χ y, spinorSMul (direction he u y) Complex.I (ρ y)⟫ ∂frameVolume e := by
    simp only [inner_spinorSMul_spinorSMul (hd _)]
    rw [integral_add ((hint hχ hρ).const_mul _) ((hint hχ (hI hρ _)).const_mul _),
      integral_const_mul, integral_const_mul]
  have hI0 {χ : Y → ℍ[ℝ]} :
      ∫ y, ⟪χ y, spinorSMul (direction he u y) Complex.I (χ y)⟫ ∂frameVolume e = 0 := by
    simp [inner_spinorSMul_I]
  have hDI {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) {κ : ℝ}
      (h : reducibleDirac he u q a χ = κ • χ) :
      reducibleDirac he u q a (fun y => spinorSMul (direction he u y) Complex.I (χ y)) =
        κ • fun y => spinorSMul (direction he u y) Complex.I (χ y) := by
    rw [reducibleDirac_spinorSMul hu hu0 hq ha hχ, h]
    exact funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _
  have h1 := hc.reducibleDirac_eq
  have h2 := hc'.reducibleDirac_eq
  have o1 := integral_inner_eq_zero_of_ne hu hu0 hq ha hφ hψ hlt.ne' h1 h2
  have o2 := integral_inner_eq_zero_of_ne hu hu0 hq ha hφ (hI hψ _) hlt.ne' h1 (hDI hψ h2)
  have o3 := integral_inner_eq_zero_of_ne hu hu0 hq ha hψ hφ hlt.ne h2 h1
  have o4 := integral_inner_eq_zero_of_ne hu hu0 hq ha hψ (hI hφ _) hlt.ne h2 (hDI hφ h1)
  have n1 : ∫ y, ⟪φ y, φ y⟫ ∂frameVolume e = 1 := by
    simpa only [real_inner_self_eq_norm_sq] using hc.1.2.2
  have n2 : ∫ y, ⟪ψ y, ψ y⟫ ∂frameVolume e = 1 := by
    simpa only [real_inner_self_eq_norm_sq] using hc'.1.2.2
  simp only [spinorSum_apply, inner_add_left, inner_add_right]
  refine (integral_add ((hint (hI hφ _) (hI hφ _)).add (hint (hI hψ _) (hI hφ _)))
    ((hint (hI hφ _) (hI hψ _)).add (hint (hI hψ _) (hI hψ _)))).trans ((congrArg₂ (· + ·)
      (integral_add (hint (hI hφ _) (hI hφ _)) (hint (hI hψ _) (hI hφ _)))
      (integral_add (hint (hI hφ _) (hI hψ _)) (hint (hI hψ _) (hI hψ _)))).trans ?_)
  rw [key hφ hφ, key hψ hφ, key hφ hψ, key hψ hψ, o1, o2, o3, o4, n1, n2, hI0, hI0, Complex.add_re]
  ring

end Compact

end MonopoleFloer
