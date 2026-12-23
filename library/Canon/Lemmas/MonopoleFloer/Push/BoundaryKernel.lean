/-
The rescaled equation is regular at a non-degenerate critical point on the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.FixedEquation
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate

/-!
# Regularity on the boundary

Let `(a, 0, φ)` be a non-degenerate critical point on the boundary of the blow-up, with the
eigenvalue `Λ`.  The linearised equation of monopoles at `(a, 0)`, with the gauge fixing by `φ`,
with `-Λ` added to the Dirac operator and with a non-zero term in the direction of `φ`, has no
kernel.

## Main results

* `MonopoleFloer.orbitAdjoint_zero_eq_zero`: the two parts of the gauge fixing vanish separately.
* `MonopoleFloer.IsNondegenerate.eq_zero_of_fixed`: there is no kernel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a : Y → Fin 3 → ℝ} {φ χ : Y → ℍ[ℝ]}

/-- The two parts of the gauge fixing by a spinor vanish separately. -/
theorem orbitAdjoint_zero_eq_zero
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hμ : (frameVolume e).real univ ≠ 0) {h : Field Y} (hh : IsSmoothField h)
    (h0 : fixingAdjoint he u χ h = 0) : orbitAdjoint he u 0 h = 0 ∧
      ∫ y, ⟪spinorSMul (direction he u y) Complex.I (χ y), h.2 y⟫ ∂frameVolume e = 0 := by
  set c := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (χ y), h.2 y⟫ ∂frameVolume e
  have h1 (y : Y) : orbitAdjoint he u 0 h y = -c := eq_neg_of_add_eq_zero_left (congrFun h0 y)
  have hc : c = 0 := by
    have h2 := fieldInner_orbitDirection hn (x := 0) ⟨contMDiff_const, contMDiff_const⟩ hh
      (f := fun _ => 1) contMDiff_const
    have h3 : orbitDirection he u 0 (fun _ => 1) = 0 := Prod.ext (funext fun y => funext fun k => by
      simp [orbitDirection, FrameHodge.frameDeriv_constant]) (funext fun y => by
        simp [orbitDirection, spinorSMul])
    simp only [h3, h1, one_mul, integral_const, smul_eq_mul] at h2
    refine neg_eq_zero.1 ((mul_eq_zero.1 (h2.symm.trans ?_)).resolve_left hμ)
    simp [fieldInner]
  exact ⟨funext fun y => by rw [h1, hc, neg_zero, Pi.zero_apply], hc⟩

variable [ConnectedSpace Y]

/-- **Regularity on the boundary.** -/
theorem IsNondegenerate.eq_zero_of_fixed
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hc : IsNondegenerate he u q ⟨a, 0, φ⟩) {κ : ℝ} (hκ : κ ≠ 0) {f : Y → ℝ} {b : Y → Fin 3 → ℝ}
    {ψ : Y → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (h1 : fixingAdjoint he u φ (b, ψ) = 0)
    (h2 : fieldDerivative (gradient he u q) ![(b, ψ)] (a, 0) + fixingDirection he u φ f +
      (0, -rate he u q ⟨a, 0, φ⟩ • ψ + (κ * ∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e) • φ) = 0) :
    f = 0 ∧ b = 0 ∧ ψ = 0 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨hM, -, hs⟩ := (isNondegenerate_reducible_iff hu hu0 hq hc.1).1 hc
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.1.2
  have hφ1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 := hc.1.1.2.2
  have hK := hc.1.reducibleDirac_eq
  have h00 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hμ : (frameVolume e).real univ ≠ 0 := fun h => by
    have := isLocallyFiniteMeasure_frameVolume he
    rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h
    rw [h, integral_zero_measure] at hφ1
    exact zero_ne_one hφ1
  obtain ⟨hdiv, hI⟩ := orbitAdjoint_zero_eq_zero hn hμ ⟨hb, hψ⟩ h1
  rw [fieldDerivative_reducible hu hu0 hq ha hb hψ] at h2
  -- the function is constant, and the one-form vanishes
  have h3 : (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      fun y k => -2 * frameDeriv e k (-f) y := funext fun y => funext fun k => by
    have h4 := congrFun (congrFun (congrArg Prod.fst h2) y) k
    have h5 : frameDeriv e k (-f) y = -frameDeriv e k f y :=
      frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ) (hf.mdifferentiableAt (by simp))
    simp only [fixingDirection, orbitDirection, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      smul_zero, add_zero, Prod.fst_zero, Pi.zero_apply] at h4
    linarith
  have h4 := fst_fieldDerivative_eq_zero hu hu0 hq ha hb hf.neg h3
  obtain ⟨t, ht⟩ := exists_eq_const he hf.neg (h3.symm.trans h4)
  have ht' (y : Y) : f y = -t := neg_eq_iff_eq_neg.1 (congrFun ht y)
  obtain ⟨g, hg, hbg⟩ := hM b hb h4
  have hb0 : b = 0 := by
    have h5 := fieldInner_orbitDirection hn h00 (h := (b, ψ)) ⟨hb, hψ⟩ hg
    simp only [hdiv, Pi.zero_apply, mul_zero, integral_zero] at h5
    refine hbg.trans (congrArg Prod.fst (eq_zero_of_fieldInner_self he
      (isSmoothField_orbitDirection hg hn h00) (.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
        h5)))
    simp [orbitDirection, spinorSMul, hbg]
  -- the spinor is in the eigenspace
  set Λ := rate he u q ⟨a, 0, φ⟩
  set m := ∫ y, f y ∂frameVolume e
  set c := ∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e
  have hIφ := contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hφ
  have h5 (y : Y) : reducibleDirac he u q a ψ y = Λ • ψ y -
      (m • spinorSMul (direction he u y) Complex.I (φ y) + (κ * c) • φ y) := by
    have h6 := congrFun (congrArg Prod.snd h2) y
    simp only [fixingDirection, orbitDirection, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, Prod.snd_zero, neg_smul, Pi.neg_apply] at h6
    have h7 : spinorSMul (direction he u y) Complex.I 0 = 0 := by simp [spinorSMul]
    rw [h7, smul_zero, zero_add] at h6
    rw [← sub_eq_zero, ← h6]
    abel
  have hint {ψ ρ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hψ.continuous.inner hρ.continuous)
  have h6 {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)
      (hηK : reducibleDirac he u q a η = Λ • η) :
      m * ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y), η y⟫ ∂frameVolume e +
        κ * c * ∫ y, ⟪φ y, η y⟫ ∂frameVolume e = 0 := by
    have h7 := integral_inner_reducibleDirac hu hu0 hq ha hψ hη
    rw [hηK] at h7
    simp only [h5, inner_sub_left, inner_add_left, real_inner_smul_left, Pi.smul_apply,
      real_inner_smul_right] at h7
    have i1 : Integrable (fun y => m * ⟪spinorSMul (direction he u y) Complex.I (φ y), η y⟫ +
        κ * c * ⟪φ y, η y⟫) (frameVolume e) :=
      ((hint hIφ hη).const_mul m).add ((hint hφ hη).const_mul (κ * c))
    rwa [integral_sub ((hint hψ hη).const_mul _) i1, sub_eq_self,
      integral_add ((hint hIφ hη).const_mul _) ((hint hφ hη).const_mul _), integral_const_mul,
      integral_const_mul] at h7
  have hIK : reducibleDirac he u q a (fun y => spinorSMul (direction he u y) Complex.I (φ y)) =
      Λ • fun y => spinorSMul (direction he u y) Complex.I (φ y) := by
    rw [reducibleDirac_spinorSMul hu hu0 hq ha hφ, hK]
    exact funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _
  have hφφ : ∫ y, ⟪φ y, φ y⟫ ∂frameVolume e = 1 := by simpa [real_inner_self_eq_norm_sq] using hφ1
  have hφI : ∫ y, ⟪φ y, spinorSMul (direction he u y) Complex.I (φ y)⟫ ∂frameVolume e = 0 := by
    simp [inner_spinorSMul_I]
  have hc0 : c = 0 := by
    have h7 := h6 hφ hK
    simp only [real_inner_comm (φ _) (spinorSMul _ _ _)] at h7
    rw [hφI, hφφ, mul_zero, zero_add, mul_one] at h7
    exact (mul_eq_zero.1 h7).resolve_left hκ
  have hm0 : m = 0 := by
    have h7 := h6 hIφ hIK
    simp only [inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 _)) Complex.norm_I] at h7
    rwa [hφI, hφφ, mul_zero, add_zero, mul_one] at h7
  obtain ⟨z, hz⟩ := hs ψ hψ (funext fun y => by
    rw [h5, hc0, hm0, mul_zero, zero_smul, zero_smul, add_zero, sub_zero, Pi.smul_apply])
  have hz' (y : Y) : ψ y = z.re • φ y + z.im • spinorSMul (direction he u y) Complex.I (φ y) :=
    (congrFun hz y).trans (spinorSMul_re_add_im _ _ _)
  have hre : z.re = 0 := by
    have h7 : ∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e = 0 := hc0
    simp only [hz', inner_add_right, real_inner_smul_right, inner_spinorSMul_I, mul_zero,
      add_zero] at h7
    rwa [integral_const_mul, hφφ, mul_one] at h7
  have him : z.im = 0 := by
    simp only [hz', inner_add_right, real_inner_smul_right, hre, zero_mul, zero_add,
      inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 _)) Complex.norm_I] at hI
    rwa [integral_const_mul, hφφ, mul_one] at hI
  refine ⟨funext fun y => ?_, hb0, funext fun y => by
    rw [hz', hre, him, zero_smul, zero_smul, add_zero, Pi.zero_apply]⟩
  have h7 : ∫ y, f y ∂frameVolume e = 0 := hm0
  simp only [ht', integral_const, smul_eq_mul] at h7
  rw [ht', (mul_eq_zero.1 h7).resolve_left hμ, Pi.zero_apply]

end MonopoleFloer
