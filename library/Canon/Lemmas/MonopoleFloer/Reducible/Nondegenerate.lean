/-
Non-degenerate critical points on the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian

/-!
# Non-degenerate reducible critical points

A critical point `(a, 0, φ)` on the boundary of the blow-up is non-degenerate if and only if the
connection `a` is non-degenerate among the connections and the eigenvalue of `φ` is simple, over the
complex numbers, and different from zero.

## Main results

* `MonopoleFloer.IsCriticalPoint.reducibleDirac_eq`: the spinor is an eigenvector.
* `MonopoleFloer.isNondegenerate_reducible_iff`: the criterion.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Gauge transformations that preserve the connection are constant. -/
theorem exists_eq_const (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : (fun y k => -2 * frameDeriv e k f y) = (0 : Y → Fin 3 → ℝ)) : ∃ t, f = fun _ => t := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  refine ⟨f y₀, funext fun y => eq_of_frameDeriv_eq_zero he (hf.mdifferentiable (by simp))
    (fun k x => ?_) y y₀⟩
  simpa using congrFun (congrFun h x) k

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- The spinor of a reducible critical point is an eigenvector of the Dirac operator. -/
theorem IsCriticalPoint.reducibleDirac_eq (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) :
    reducibleDirac he u q a φ = rate he u q ⟨a, 0, φ⟩ • φ := by
  have h := congrArg (fun v : Tangent Y => v.2.2) hc.2
  rw [← spinorGradient_reducible]
  exact sub_eq_zero.1 h

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

omit [ConnectedSpace Y] in
/-- The derivative of the gradient at a reducible pair is orthogonal to the gauge orbit. -/
theorem fst_fieldDerivative_eq_zero {b : Y → Fin 3 → ℝ} {f : Y → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      fun y k => -2 * frameDeriv e k f y) :
    (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have ho := isSmoothField_orbitDirection hf hn hx
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
  have h2 := hL.fieldInner_fieldDerivative he (isSmoothMap_gradient hn hq.smooth) hx (h := (b, 0))
    ⟨hb, contMDiff_const⟩ ho
  rw [fieldDerivative_gradient_orbitDirection hf hu hu0 hq hx,
    gradient_reducible_snd hu hu0 hq ha] at h2
  refine h.trans (congrArg Prod.fst (eq_zero_of_fieldInner_self he ho (Eq.trans ?_ (h2.trans ?_))))
  · simp [fieldInner, h, orbitDirection, spinorSMul]
  · simp [fieldInner, spinorSMul]

/-- **Non-degenerate reducible critical points.** -/
theorem isNondegenerate_reducible_iff (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) :
    IsNondegenerate he u q ⟨a, 0, φ⟩ ↔ IsMorseZero he u q a ∧ rate he u q ⟨a, 0, φ⟩ ≠ 0 ∧
      ∀ η : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η →
        reducibleDirac he u q a η = rate he u q ⟨a, 0, φ⟩ • η →
        ∃ z : ℂ, η = fun y => spinorSMul (direction he u y) z (φ y) := by
  have hn := contMDiff_direction he u hu hu0
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have h1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 := hc.1.2.2
  have hK := hc.reducibleDirac_eq
  have hH := fun {b : Y → Fin 3 → ℝ} {η : Y → ℍ[ℝ]} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) (h0 : ∫ y, ⟪φ y, η y⟫ ∂frameVolume e = 0) =>
      hessian_reducible hu hu0 hq ha hb hφ hη hK h0
  set Λ := rate he u q ⟨a, 0, φ⟩
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorSMul (direction he u y) Complex.I (φ y) :=
    contMDiff_spinorSMul hn contMDiff_const hφ
  have hsmul (t : ℝ) {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (t • ψ) := (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ
  have hint {ψ ρ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hψ.continuous.inner hρ.continuous)
  have hproj {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
      ∫ y, ⟪φ y, (η - (∫ y, ⟪φ y, η y⟫ ∂frameVolume e) • φ) y⟫ ∂frameVolume e = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [integral_sub (hint hφ hη), integral_const_mul, h1, mul_one, sub_self]
    simpa only [real_inner_self_eq_norm_sq] using (hint hφ hφ).const_mul _
  have hsub {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) (t : ℝ) :
      reducibleDirac he u q a (η - t • φ) - Λ • (η - t • φ) =
        reducibleDirac he u q a η - Λ • η := by
    have h2 := reducibleDirac_add hu hu0 hq ha hη (hsmul (-t) hφ)
    rw [reducibleDirac_smul hu hu0 hq ha hφ, hK] at h2
    rw [sub_eq_add_neg η, ← neg_smul, h2]
    module
  have h00 (η : Y → ℍ[ℝ]) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)
      (h0 : ∫ y, ⟪φ y, η y⟫ ∂frameVolume e = 0) (t : ℝ) : hessian he u q ⟨a, 0, φ⟩ (0, t, η) =
        (0, Λ * t, reducibleDirac he u q a η - Λ • η) := by
    have h2 : diracVariation he u q a 0 φ = 0 := funext fun y => by simp [diracVariation]
    have h3 := hH (b := 0) contMDiff_const hη h0 t
    rw [h3, h2]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · simp [fieldDerivative_succ, fieldDerivative_zero]
    · simp
  have hg (t : ℝ) : gaugeDirection he u ⟨a, 0, φ⟩ (fun _ => t) =
      (0, 0, t • fun y => spinorSMul (direction he u y) Complex.I (φ y)) :=
    Prod.ext (funext fun y => funext fun k => by
      simp [gaugeDirection, FrameHodge.frameDeriv_constant]) rfl
  have h0I : ∫ y, ⟪φ y, spinorSMul (direction he u y) Complex.I (φ y)⟫ ∂frameVolume e = 0 := by
    simp [inner_spinorSMul_I]
  have hI1 (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  have h1I : ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y),
      spinorSMul (direction he u y) Complex.I (φ y)⟫ ∂frameVolume e = 1 := by
    simpa only [inner_spinorSMul (hI1 _) Complex.norm_I,
      real_inner_self_eq_norm_sq] using h1
  constructor
  · intro hN
    have hs : ∀ η : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η →
        reducibleDirac he u q a η = Λ • η →
        ∃ z : ℂ, η = fun y => spinorSMul (direction he u y) z (φ y) := by
      intro η hη hηK
      set t := ∫ y, ⟪φ y, η y⟫ ∂frameVolume e
      have hη' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (η - t • φ) := hη.sub (hsmul t hφ)
      obtain ⟨f, hf, hv⟩ := hN.2 (0, 0, η - t • φ) ⟨⟨contMDiff_const, hη'⟩, hproj hη⟩
        ⟨fun _ => 0, contMDiff_const, by
          rw [h00 _ hη' (hproj hη), hsub hη, hηK, sub_self, mul_zero, hg, zero_smul]⟩
      obtain ⟨w, rfl⟩ := exists_eq_const he hf (congrArg Prod.fst hv).symm
      refine ⟨⟨t, w⟩, funext fun y => ?_⟩
      have h2 := congrFun (congrArg (fun v : Tangent Y => v.2.2) hv) y
      rw [spinorSMul_re_add_im]
      exact sub_eq_iff_eq_add'.1 h2
    refine ⟨fun b hb hb0 => ?_, fun hΛ => ?_, hs⟩
    · have hB := contMDiff_diracVariation hu hu0 hq ha hb hφ
      set B := diracVariation he u q a b φ
      set t := ∫ y, ⟪φ y, B y⟫ ∂frameVolume e
      set w := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y), B y⟫ ∂frameVolume e
      obtain ⟨η, hη, hηK⟩ := exists_reducibleDirac_sub_eq hu hu0 hq ha Λ
        (((hsmul t hφ).add (hsmul w hI)).sub hB) fun ψ hψ hψK => by
          obtain ⟨z, rfl⟩ := hs ψ hψ hψK
          have h2 (y : Y) : ⟪(t • φ + w • (fun y => spinorSMul (direction he u y) Complex.I (φ y)) -
              B) y, spinorSMul (direction he u y) z (φ y)⟫ = z.re * (t * ⟪φ y, φ y⟫ - ⟪φ y, B y⟫) +
                z.im * (w * ⟪spinorSMul (direction he u y) Complex.I (φ y),
                  spinorSMul (direction he u y) Complex.I (φ y)⟫ -
                    ⟪spinorSMul (direction he u y) Complex.I (φ y), B y⟫) := by
            rw [spinorSMul_re_add_im _ z]
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, inner_add_left, inner_add_right,
              inner_sub_left, real_inner_smul_left, real_inner_smul_right, inner_spinorSMul_I,
              real_inner_comm (φ y) (spinorSMul _ _ _), real_inner_comm _ (B y)]
            ring
          have i1 : Integrable (fun y => t * ⟪φ y, φ y⟫ - ⟪φ y, B y⟫) (frameVolume e) :=
            ((hint hφ hφ).const_mul t).sub (hint hφ hB)
          have i2 : Integrable (fun y => w * ⟪spinorSMul (direction he u y) Complex.I (φ y),
              spinorSMul (direction he u y) Complex.I (φ y)⟫ -
                ⟪spinorSMul (direction he u y) Complex.I (φ y), B y⟫) (frameVolume e) :=
            ((hint hI hI).const_mul w).sub (hint hI hB)
          refine (integral_congr_ae (ae_of_all _ h2)).trans ?_
          rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul, integral_sub ((hint hφ hφ).const_mul t) (hint hφ hB),
            integral_sub ((hint hI hI).const_mul w) (hint hI hB), integral_const_mul,
            integral_const_mul, h1I]
          simp only [real_inner_self_eq_norm_sq, h1]
          simp [t, w]
      have h2 := hproj hη
      set κ := ∫ y, ⟪φ y, η y⟫ ∂frameVolume e
      obtain ⟨f, hf, hv⟩ := hN.2 (b, 0, η - κ • φ) ⟨⟨hb, hη.sub (hsmul κ hφ)⟩, h2⟩
        ⟨fun _ => w, contMDiff_const, by
          rw [hH hb (η := η - κ • φ) (hη.sub (hsmul κ hφ)) h2, hg, hb0, mul_zero]
          refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
          have h3 := congrFun ((hsub hη κ).trans hηK) y
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h3 ⊢
          rw [add_sub_assoc, h3]
          abel⟩
      exact ⟨f, hf, congrArg Prod.fst hv⟩
    · obtain ⟨f, -, hf⟩ := hN.2 (0, 1, 0) ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
        ⟨fun _ => 0, contMDiff_const, by
          have h2 := reducibleDirac_smul hu hu0 hq ha hφ 0
          rw [zero_smul, zero_smul] at h2
          rw [h00 0 contMDiff_const (by simp), hΛ, hg, h2, smul_zero, sub_zero, zero_smul,
            zero_mul]⟩
      exact one_ne_zero (congrArg (fun v : Tangent Y => v.2.1) hf)
  · rintro ⟨hM, hΛ, hs⟩
    refine ⟨hc, ?_⟩
    rintro ⟨b, t, η⟩ ⟨⟨hb, hη⟩, h0⟩ ⟨f, hf, hv⟩
    rw [hH hb hη h0] at hv
    obtain rfl : t = 0 := (mul_eq_zero.1 (congrArg (fun v : Tangent Y => v.2.1) hv)).resolve_left hΛ
    have hv1 : (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      fun y k => -2 * frameDeriv e k f y := congrArg Prod.fst hv
    have hv2 (y : Y) := congrFun (congrArg (fun v : Tangent Y => v.2.2) hv) y
    have hf0 := fst_fieldDerivative_eq_zero hu hu0 hq ha hb hf hv1
    obtain ⟨w, rfl⟩ := exists_eq_const he hf (hv1.symm.trans hf0)
    obtain ⟨g, hg', rfl⟩ := hM b hb hf0
    set I : Y → ℍ[ℝ] := fun y => spinorSMul (direction he u y) Complex.I (φ y)
    set G : Y → ℍ[ℝ] := fun y => g y • I y with hGdef
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G := hg'.smul hI
    have hη' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (η - G) := hη.sub hG
    set B := diracVariation he u q a (fun y k => -2 * frameDeriv e k g y) φ
    set t := ∫ y, ⟪φ y, B y⟫ ∂frameVolume e
    have h2 (y : Y) : reducibleDirac he u q a (η - G) y - Λ • (η - G) y = t • φ y + w • I y := by
      have h3 := congrFun (reducibleDirac_add hu hu0 hq ha hη' hG) y
      have h4 := diracVariation_add_reducibleDirac hu hu0 hq ha hφ hg' y
      have h5 : B y + reducibleDirac he u q a η y - Λ • η y - t • φ y = w • I y := hv2 y
      rw [sub_add_cancel] at h3
      rw [hK, Pi.smul_apply, SeibergWitten.spinorSMul_smul] at h4
      have h6 : B y + reducibleDirac he u q a G y = g y • Λ • I y := h4
      rw [eq_sub_of_add_eq h6] at h5
      rw [← h5, h3]
      simp only [Pi.sub_apply, Pi.add_apply, hGdef]
      module
    have h3 {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
        (hψK : reducibleDirac he u q a ψ = Λ • ψ) :
        t * ∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e + w * ∫ y, ⟪I y, ψ y⟫ ∂frameVolume e = 0 := by
      have h4 := integral_inner_reducibleDirac hu hu0 hq ha hη' hψ
      rw [← sub_eq_zero, ← integral_sub (hint (contMDiff_reducibleDirac hu hu0 hq ha hη') hψ)
        (hint hη' (contMDiff_reducibleDirac hu hu0 hq ha hψ))] at h4
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint hφ hψ).const_mul t)
        ((hint hI hψ).const_mul w), ← h4]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h5 := congrArg (fun x => ⟪x, ψ y⟫) (h2 y)
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h5
      beta_reduce
      rw [hψK, Pi.smul_apply, real_inner_smul_right, h5]
    have h1' : ∫ y, ⟪φ y, φ y⟫ ∂frameVolume e = 1 := by simpa [real_inner_self_eq_norm_sq] using h1
    have hKI : reducibleDirac he u q a I = Λ • I := by
      rw [reducibleDirac_spinorSMul hu hu0 hq ha hφ, hK]
      exact funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _
    have ht : t = 0 := by
      have h4 := h3 hφ hK
      simp only [real_inner_comm (φ _) (I _)] at h4
      rwa [h1', h0I, mul_one, mul_zero, add_zero] at h4
    have hw : w = 0 := by
      have h4 := h3 hI hKI
      rwa [h1I, h0I, mul_one, mul_zero, zero_add] at h4
    obtain ⟨z, hz⟩ := hs (η - G) hη' (funext fun y => by
      have h4 := h2 y
      rw [ht, hw, zero_smul, zero_smul, add_zero] at h4
      exact sub_eq_zero.1 h4)
    have hz' (y : Y) : η y = (g y + z.im) • I y + z.re • φ y := by
      have h4 : η y - g y • I y = z.re • φ y + z.im • I y :=
        (congrFun hz y).trans (spinorSMul_re_add_im _ _ _)
      rw [sub_eq_iff_eq_add.1 h4]
      module
    have hz0 : z.re = 0 := by
      have h4 : ∫ y, ⟪φ y, η y⟫ ∂frameVolume e = 0 := h0
      simp only [hz', inner_add_right, real_inner_smul_right, I, inner_spinorSMul_I, mul_zero,
        zero_add] at h4
      rwa [integral_const_mul, h1', mul_one] at h4
    refine ⟨fun y => g y + z.im, hg'.add contMDiff_const, Prod.ext (funext fun y => funext fun k =>
      congrArg (-2 * ·) ?_) (Prod.ext rfl (funext fun y => ?_))⟩
    · refine ((frameDeriv_fun_add e k (g := fun _ => z.im) (hg'.mdifferentiableAt (by simp))
        mdifferentiableAt_const).trans ?_).symm
      rw [FrameHodge.frameDeriv_constant, add_zero]
    · refine (hz' y).trans ?_
      rw [hz0, zero_smul, add_zero]
      rfl

end MonopoleFloer
