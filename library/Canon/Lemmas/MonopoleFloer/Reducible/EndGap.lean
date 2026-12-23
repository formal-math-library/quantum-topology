/-
The operator of a reducible critical point has no imaginary eigenvalue.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndGap

/-!
# The gap of the operator of a reducible critical point

At a reducible pair the extended Hessian splits into an operator on functions and one-forms and the
Dirac operator.  The operator of a non-degenerate critical point on the boundary of the blow-up is
triangular for this splitting up to a map of rank one, and it has no imaginary eigenvalue.

## Main results

* `MonopoleFloer.eq_zero_of_blocks`: the statement on operators of this form.
* `MonopoleFloer.pairHessian_reducible`: the extended Hessian splits.
* `MonopoleFloer.exists_reducibleTerm`: the operator of a reducible critical point.
* `MonopoleFloer.eq_zero_of_isWeakEigenvector`: the adjoint of the operator of a critical point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module UniformSpace FurtherProofs FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction imQ)
open FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

/-- **Imaginary eigenvalues of an operator in blocks**: the symmetric operator `S` preserves the
image of the projection `P` and its complement, and `T` maps the complement to the image.  The
eigenvectors `f` and `g` of `S` span their eigenspace in the image. -/
theorem eq_zero_of_blocks {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S P T K : End ℝ V} {f g r : V} {Λ μ : ℝ} (hS : S.IsSymmetric) (hP : P.IsSymmetric)
    (hPP : ∀ v, P (P v) = P v) (hSP : ∀ v, S (P v) = P (S v)) (hPT : ∀ v, P (T v) = T v)
    (hTP : ∀ v, T (P v) = 0) (hPf : P f = f) (hPg : P g = g) (hPr : P r = 0) (hr : r ≠ 0)
    (hf : ⟪f, f⟫ = 1) (hfg : ⟪f, g⟫ = 0) (hSf : S f = Λ • f) (hSg : S g = Λ • g) (hΛ : Λ ≠ 0)
    (hT : ∀ v, ⟪g, T v⟫ = ⟪r, v⟫)
    (h1 : ∀ (x : V) (c : ℝ), P x = 0 → ⟪r, x⟫ = 0 → S x + c • r = 0 → x = 0)
    (h2 : ∀ x, P x = x → S x = Λ • x → ⟪f, x⟫ = 0 → ⟪g, x⟫ = 0 → x = 0)
    (hK : ∀ v, K v = S v + ⟪g, v⟫ • r + (T v - ⟪f, T v⟫ • f) - Λ • (P v - ⟪f, v⟫ • f))
    {v w : V} (hv : K v = -μ • w) (hw : K w = μ • v) : v = 0 ∧ w = 0 := by
  have hgr : ⟪g, r⟫ = 0 := by rw [← hPg, hP, hPr, inner_zero_right]
  have hgf : ⟪g, f⟫ = 0 := (real_inner_comm _ _).trans hfg
  have hgP (v : V) : ⟪g, P v⟫ = ⟪g, v⟫ := by rw [← hP, hPg]
  have hfP (v : V) : ⟪f, P v⟫ = ⟪f, v⟫ := by rw [← hP, hPf]
  have hrP (v : V) : ⟪r, P v⟫ = 0 := by rw [← hP, hPr, inner_zero_left]
  have hgK (v : V) : ⟪g, K v⟫ = ⟪r, v⟫ := by
    simp only [hK, inner_add_right, inner_sub_right, real_inner_smul_right, hgr, hgf, hT, hgP,
      ← hS g, hSg, real_inner_smul_left]
    ring
  -- the part on the functions and forms
  have hx (v w : V) : ⟪K v, w - P w⟫ = ⟪S (v - P v), w - P w⟫ + ⟪g, v⟫ * ⟪r, w⟫ := by
    have h3 (z : V) : ⟪P z, w - P w⟫ = 0 := by rw [hP, map_sub, hPP, sub_self, inner_zero_right]
    have h4 : ⟪S (P v), w - P w⟫ = 0 := by rw [hSP, h3]
    have h5 : ⟪T v, w - P w⟫ = 0 := by rw [← hPT, h3]
    have h6 : ⟪f, w - P w⟫ = 0 := by rw [← hPf, h3]
    rw [hK, map_sub, inner_sub_left (S v), h4]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, h5, h6, h3]
    rw [inner_sub_right r, hrP]
    ring
  have hxx (v : V) : ⟪v, v - P v⟫ = ⟪v - P v, v - P v⟫ := by
    rw [inner_sub_left v, hP, map_sub, hPP, sub_self, inner_zero_right, sub_zero]
  have h3 := hx v w
  have h4 := hx w v
  rw [hv, ← hgK w, hw, real_inner_smul_left, real_inner_smul_right, hxx] at h3
  rw [hw, ← hgK v, hv, real_inner_smul_left, real_inner_smul_right, hxx, hS] at h4
  have hN {v : V} (h5 : v - P v = 0) (h6 : ⟪g, v⟫ = 0) : K v = S v - Λ • (v - ⟪f, v⟫ • f) := by
    have h7 : P v = v := (sub_eq_zero.1 h5).symm
    have h8 : T v = 0 := by rw [← h7, hTP]
    rw [hK, h6, h7, h8, inner_zero_right, zero_smul, zero_smul, sub_zero, add_zero, add_zero]
  by_cases hμ : μ = 0
  · subst hμ
    have key {v : V} (h0 : K v = 0) : v = 0 := by
      have h5 : ⟪r, v⟫ = 0 := by rw [← hgK, h0, inner_zero_right]
      have h6 : S (v - P v) + ⟪g, v⟫ • r = 0 := by
        have h7 : K v - P (K v) = 0 := by rw [h0, map_zero, sub_zero]
        rw [← h7, hK]
        simp only [map_add, map_sub, map_smul, hPP, hPT, hPf, hPr, hSP]
        module
      have h7 := h1 _ _ (by rw [map_sub, hPP, sub_self])
        (by rw [inner_sub_right, hrP, h5, sub_self]) h6
      rw [h7, map_zero, zero_add] at h6
      have h8 := (smul_eq_zero.1 h6).resolve_right hr
      have h9 := hN h7 h8
      have h10 : ⟪f, v⟫ = 0 := by
        have h11 := congrArg (fun x => ⟪f, x⟫) (h0.symm.trans h9)
        simp only [inner_sub_right, real_inner_smul_right, hf, ← hS f, hSf, real_inner_smul_left,
          inner_zero_right] at h11
        exact (mul_eq_zero.1 (by linarith : Λ * ⟪f, v⟫ = 0)).resolve_left hΛ
      rw [h0, h10, zero_smul, sub_zero] at h9
      exact h2 v (sub_eq_zero.1 h7).symm (sub_eq_zero.1 h9.symm) h10 h8
    exact ⟨key (by simpa using hv), key (by simpa using hw)⟩
  · have h5 : ⟪v - P v, v - P v⟫ + ⟪w - P w, w - P w⟫ + ⟪g, v⟫ ^ 2 + ⟪g, w⟫ ^ 2 = 0 :=
      (mul_eq_zero.1 (by linear_combination h4 - h3 + real_inner_comm (S (v - P v)) (w - P w) :
        μ * _ = 0)).resolve_left hμ
    have h6 := real_inner_self_nonneg (x := v - P v)
    have h7 := real_inner_self_nonneg (x := w - P w)
    have h8 := sq_nonneg ⟪g, v⟫
    have h9 := sq_nonneg ⟪g, w⟫
    have h10 := hN ((inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith))
      ((pow_eq_zero_iff two_ne_zero).1 (by linarith : ⟪g, v⟫ ^ 2 = 0))
    have h11 := hN ((inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith))
      ((pow_eq_zero_iff two_ne_zero).1 (by linarith : ⟪g, w⟫ ^ 2 = 0))
    have h12 : ⟪K v, w⟫ = ⟪v, K w⟫ := by
      rw [h10, h11]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hS v,
        real_inner_comm f v]
      ring
    rw [hv, hw, real_inner_smul_left, real_inner_smul_right] at h12
    have h13 : ⟪v, v⟫ + ⟪w, w⟫ = 0 :=
      (mul_eq_zero.1 (by linear_combination -h12 : μ * _ = 0)).resolve_left hμ
    have h14 := real_inner_self_nonneg (x := v)
    have h15 := real_inner_self_nonneg (x := w)
    exact ⟨(inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith),
      (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)⟩

section Frame

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)

include hu hu0 hq ha

/-- **The extended Hessian at a reducible pair splits.** -/
theorem pairHessian_reducible {w : Extended Y} (hw : IsSmoothExtended w) :
    pairHessian he u q (a, 0) w = (orbitAdjoint he u (a, 0) (w.2.1, 0),
      (fieldDerivative (gradient he u q) ![((w.2.1, 0) : Field Y)] (a, 0)).1 +
        (orbitDirection he u (a, 0) w.1).1, reducibleDirac he u q a w.2.2) := by
  have h := fieldDerivative_reducible hu hu0 hq ha hw.2.1 hw.2.2
  refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp [pairHessian, orbitAdjoint, spinorSMul]
  · refine (congrArg (fun x : Field Y => x.1 + (orbitDirection he u (a, 0) w.1).1) h).trans ?_
    rfl
  · refine (congrArg (fun x : Field Y => x.2 y + (orbitDirection he u (a, 0) w.1).2 y) h).trans ?_
    simp [orbitDirection, spinorSMul]

/-- **The kernel on functions and forms** at a non-degenerate connection, up to a function with
integral one. -/
theorem eq_zero_of_pairHessian_reducible [ConnectedSpace Y] (hM : IsMorseZero he u q a)
    {f : Y → ℝ} {b : Y → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {m : Y → ℝ}
    (h1 : ∫ y, m y ∂frameVolume e = 1) (h0 : ∫ y, m y * f y ∂frameVolume e = 0) {c : ℝ}
    (h : pairHessian he u q (a, 0) (f, b, 0) + c • (m, 0) = 0) : f = 0 ∧ b = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hb' : IsSmoothField ((b, 0) : Field Y) := ⟨hb, contMDiff_const⟩
  rw [pairHessian_reducible hu hu0 hq ha ⟨hf, hb, contMDiff_const⟩] at h
  have h2 (y : Y) : orbitAdjoint he u (a, 0) (b, 0) y = -(c * m y) :=
    eq_neg_of_add_eq_zero_left (congrFun (congrArg Prod.fst h) y)
  have h3 : (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      -(orbitDirection he u (a, 0) f).1 :=
    eq_neg_of_add_eq_zero_left (by simpa using congrArg (fun w : Extended Y => w.2.1) h)
  have h4 := fst_fieldDerivative_eq_zero hu hu0 hq ha hb hf.neg (h3.trans
    (funext fun y => funext fun k => ((congrArg (-2 * ·) (frameDeriv_clm_apply e k
      (-ContinuousLinearMap.id ℝ ℝ) (hf.mdifferentiableAt (by simp)))).trans (mul_neg _ _)).symm))
  obtain ⟨g, hg, hbg⟩ := hM b hb h4
  have hS {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :=
    fieldInner_orbitDirection hn hx hb' hf
  have hc : c = 0 := by
    have h5 := hS (f := fun _ => 1) contMDiff_const
    simp only [one_mul, h2] at h5
    rw [integral_neg, integral_const_mul, h1, mul_one] at h5
    have h6 : orbitDirection he u (a, 0) (fun _ => 1) = 0 :=
      Prod.ext (funext fun y => funext fun k => by
        simp [orbitDirection, FrameHodge.frameDeriv_constant]) (funext fun y => by
          simp [orbitDirection, spinorSMul])
    rw [h6] at h5
    simpa [fieldInner] using h5
  have h5 := hS hg
  simp only [h2, hc, zero_mul, neg_zero, mul_zero, integral_zero] at h5
  have h6 : orbitDirection he u (a, 0) g = (b, 0) :=
    Prod.ext hbg.symm (funext fun y => by simp [orbitDirection, spinorSMul])
  rw [h6] at h5
  refine ⟨?_, congrArg Prod.fst (eq_zero_of_fieldInner_self he hb' h5)⟩
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have h7 (y : Y) : f y = f y₀ :=
    eq_of_frameDeriv_eq_zero he (hf.mdifferentiable (by simp)) (fun k x => ?_) y y₀
  · simp only [h7] at h0
    rw [integral_mul_const, h1, one_mul] at h0
    exact funext fun y => (h7 y).trans h0
  · simpa [orbitDirection] using congrFun (congrFun (neg_eq_zero.1 (h3.symm.trans h4)) x) k

end Frame

section Term

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsTame e.isFrame u q)
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))

include hu hu0 hq in
/-- The extended Hessian at a reducible pair on spinors. -/
theorem pairHessian_spinor (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) : pairHessian e.isFrame u q (a, 0) (0, 0, ψ) =
      (0, 0, reducibleDirac e.isFrame u q a ψ) := by
  rw [pairHessian_reducible hu hu0 hq ha ⟨contMDiff_const, contMDiff_const, hψ⟩]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_) rfl)
  · simp [orbitAdjoint, spinorSMul, FrameHodge.frameDeriv_constant]
  · simp only [orbitDirection, fieldDerivative]
    simp [show frameDeriv e.toFun k (0 : Y → ℝ) y = 0 from FrameHodge.frameDeriv_constant _ _ _]

include hu hu0 hq in
/-- **The operator of a non-degenerate reducible critical point** is `-T` plus a term of order
zero and has no imaginary eigenvalue. -/
theorem exists_reducibleTerm [ConnectedSpace Y] (hN : IsNondegenerate e.isFrame u q ⟨a, 0, φ⟩) :
    ∃ B ∈ adjointableTerms hT,
      (∀ (w : Extended Y) (v : FrameFields e.isFrame SpinorPair), extendedSection w = ⇑v →
        extendedSection (extendedHessian e.isFrame u q ⟨a, 0, φ⟩ w) =
          ⇑(B v - freeOperator hn v)) ∧
      ∀ (v w : FrameFields e.isFrame SpinorPair) (μ : ℝ), B v - freeOperator hn v = -μ • w →
        B w - freeOperator hn w = μ • v → v = 0 ∧ w = 0 := by
  have hc := hN.1
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hI := contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
    (contMDiff_const (c := Complex.I)) hφ
  obtain ⟨T, hTm, hT'⟩ := exists_variationTerm hu hu0 hn hq hT ha hφ
  set f := spinorField e hφ
  set Q := (innerₛₗ ℝ f).smulRight f
  set P := fieldMul e (contMDiff_const (c := sectionSpinor))
  set S := sliceOperator (he := e.isFrame) hn hq.isSmoothMap hx with hS
  set Λ := rate e.isFrame u q ⟨a, 0, φ⟩
  have hQm : Q ∈ adjointableTerms hT := smulRight_mem_adjointableTerms f f
  have hPm : P ∈ adjointableTerms hT :=
    fieldMul_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT) contMDiff_const
  refine ⟨(S + freeOperator hn) + (orbitTerm hn hc.1 + (T - Q * T) - Λ • (P - Q)),
    add_mem (sliceOperator_add_mem_adjointableTerms hu hu0 hn hq hT hx) (sub_mem (add_mem
      (smulRight_mem_adjointableTerms _ _) (sub_mem hTm (mul_mem hQm hTm)))
        ((adjointableTerms hT).smul_mem (sub_mem hPm hQm) _)), fun w v hv => ?_,
          fun v w μ hv hw => ?_⟩
  · rw [extendedSection_extendedHessian_reducible hu hu0 hn hq hc (hT' w v hv) hv]
    refine congrArg DFunLike.coe ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Q, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
    abel
  · set g := spinorField e hI
    have hcoe (v : FrameFields e.isFrame SpinorPair) :
        extendedSection (extendedSection.symm ⇑v) = ⇑v := extendedSection.apply_symm_apply _
    have hsm (v : FrameFields e.isFrame SpinorPair) := isSmoothExtended_symm v.contMDiff
    have hinj {v v' : FrameFields e.isFrame SpinorPair}
        (h : extendedSection.symm ⇑v = extendedSection.symm ⇑v') : v = v' :=
      DFunLike.coe_injective (extendedSection.symm.injective h)
    have hPv (v : FrameFields e.isFrame SpinorPair) : extendedSection.symm ⇑(P v) =
        (0, 0, (extendedSection.symm ⇑v).2.2) := by
      rw [← extendedSection_spinor (hcoe v), LinearEquiv.symm_apply_apply]
    have hSv (v : FrameFields e.isFrame SpinorPair) : extendedSection.symm ⇑(S v) =
        pairHessian e.isFrame u q (a, 0) (extendedSection.symm ⇑v) := by
      rw [hS, coe_sliceOperator, LinearEquiv.symm_apply_apply]
    have hTv (v : FrameFields e.isFrame SpinorPair) : extendedSection.symm ⇑(T v) =
        (0, 0, fun y => diracVariation e.isFrame u q a (extendedSection.symm ⇑v).2.1 φ y +
          (extendedSection.symm ⇑v).1 y •
            spinorSMul (direction e.isFrame u y) Complex.I (φ y)) := by
      rw [← hT' _ v (hcoe v), LinearEquiv.symm_apply_apply]
    have hψ {ψ : Y → ℍ[ℝ]} (h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
        extendedSection.symm ⇑(spinorField e h) = (0, 0, ψ) := extendedSection.symm_apply_apply _
    have hin (v v' : FrameFields e.isFrame SpinorPair) : ⟪v, v'⟫ =
        ∫ y, ((extendedSection.symm ⇑v).1 y * (extendedSection.symm ⇑v').1 y +
          (⟪(extendedSection.symm ⇑v).2.2 y, (extendedSection.symm ⇑v').2.2 y⟫ +
            1 / 4 * ∑ k, (extendedSection.symm ⇑v).2.1 y k * (extendedSection.symm ⇑v').2.1 y k))
              ∂frameVolume e.toFun := by
      rw [FrameFields.inner_def]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      beta_reduce
      rw [← inner_extendedSection, hcoe, hcoe]
    have hm : IsSmoothExtended ((fun y => ‖φ y‖ ^ 2, 0) : Extended Y) :=
      ⟨(contDiff_norm_sq ℝ).contMDiff.comp hφ, contMDiff_const, contMDiff_const⟩
    set r := tripleField e hm
    have hr : extendedSection.symm ⇑r = (fun y => ‖φ y‖ ^ 2, 0) :=
      extendedSection.symm_apply_apply _
    obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
    obtain ⟨hM, hΛ0, hs⟩ := (isNondegenerate_reducible_iff hu hu0 hq hc).1 hN
    refine eq_zero_of_blocks (S := S) (P := P) (T := T) (f := f) (g := g)
      (r := r) (Λ := Λ) (μ := μ)
      (K := (S + freeOperator hn) + (orbitTerm hn hc.1 + (T - Q * T) - Λ • (P - Q)) -
        freeOperator hn) (isSymmetric_sliceOperator hn hq.isSmoothMap hx hL) ?_ (fun v => rfl)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hΛ0 ?_ ?_ ?_ ?_ hv hw
    · refine fun v w => (hin _ _).trans (Eq.trans ?_ (hin _ _).symm)
      simp [hPv]
    · refine fun v => hinj ?_
      rw [hSv, hPv, hPv, hSv, pairHessian_spinor hu hu0 hq ha (hsm v).2.2,
        pairHessian_reducible hu hu0 hq ha (hsm v)]
    · refine fun v => hinj ?_
      rw [hPv, hTv]
    · refine fun v => hinj ?_
      rw [hTv, hPv, FrameFields.coe_zero, map_zero]
      exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [diracVariation]))
    · refine hinj ?_
      rw [hPv, hψ]
    · refine hinj ?_
      rw [hPv, hψ]
    · refine hinj ?_
      rw [hPv, hr]
      exact (map_zero extendedSection.symm).symm
    · intro h
      have h1 : (fun y => ‖φ y‖ ^ 2) = (0 : Y → ℝ) := by
        rw [h, FrameFields.coe_zero, map_zero] at hr
        exact (congrArg Prod.fst hr).symm
      have h2 := hc.1.2.2
      simp only [fun y => congrFun h1 y, Pi.zero_apply, integral_zero, zero_ne_one] at h2
    · refine (hin f f).trans (Eq.trans ?_ hc.1.2.2)
      simp [f, hψ]
    · simp [hin, f, g, hψ, inner_spinorSMul_I]
    · refine hinj ?_
      rw [hSv, hψ, pairHessian_spinor hu hu0 hq ha hφ, hc.reducibleDirac_eq, FrameFields.coe_smul,
        map_smul, hψ]
      simp [Λ]
    · refine hinj ?_
      rw [hSv, hψ, pairHessian_spinor hu hu0 hq ha hI, reducibleDirac_spinorSMul hu hu0 hq ha hφ,
        hc.reducibleDirac_eq, FrameFields.coe_smul, map_smul, hψ]
      exact Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm
        (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _))
    · refine fun v => ?_
      have hv := hsm v
      have hB := contMDiff_diracVariation hu hu0 hq ha hv.2.1 hφ
      have h1 (y : Y) : ⟪spinorSMul (direction e.isFrame u y) Complex.I (φ y),
          diracVariation e.isFrame u q a (extendedSection.symm ⇑v).2.1 φ y +
            (extendedSection.symm ⇑v).1 y • spinorSMul (direction e.isFrame u y) Complex.I (φ y)⟫ =
          ⟪spinorSMul (direction e.isFrame u y) Complex.I (φ y),
            diracVariation e.isFrame u q a (extendedSection.symm ⇑v).2.1 φ y⟫ +
              ‖φ y‖ ^ 2 * (extendedSection.symm ⇑v).1 y := by
        rw [inner_add_right, real_inner_smul_right, inner_spinorSMul
          (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I,
            real_inner_self_eq_norm_sq, mul_comm]
      simp only [hin, g, hψ, hr, hTv]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero, h1]
      rw [integral_add, integral_inner_diracVariation hu hu0 hq ha hv.2.1 hφ, zero_add]
      · simp
      · exact integrable_frameVolume e.isFrame (hI.continuous.inner hB.continuous)
      · exact integrable_frameVolume e.isFrame ((hφ.continuous.norm.pow 2).mul hv.1.continuous)
    · intro x c hx1 hx2 hx3
      have h1 : (extendedSection.symm ⇑x).2.2 = 0 := by
        have h1 := hPv x
        rw [hx1, FrameFields.coe_zero, map_zero] at h1
        exact (congrArg (fun w : Extended Y => w.2.2) h1).symm
      have h2 : extendedSection.symm ⇑x =
          ((extendedSection.symm ⇑x).1, (extendedSection.symm ⇑x).2.1, 0) :=
        Prod.ext rfl (Prod.ext rfl h1)
      have h3 := congrArg (fun v : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑v) hx3
      simp only [FrameFields.coe_add, FrameFields.coe_smul, map_add, map_smul, hSv, hr,
        FrameFields.coe_zero, map_zero] at h3
      rw [h2] at h3
      obtain ⟨h4, h5⟩ := eq_zero_of_pairHessian_reducible hu hu0 hq ha hM (hsm x).1 (hsm x).2.1
        hc.1.2.2 (by simpa [hin, hr] using hx2) h3
      refine hinj ?_
      rw [h2, h4, h5, FrameFields.coe_zero, map_zero]
      rfl
    · intro x hx1 hx2 hx3 hx4
      have h1 := hPv x
      rw [hx1] at h1
      have h2 := congrArg (fun v : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑v) hx2
      simp only [hSv, FrameFields.coe_smul, map_smul] at h2
      rw [h1, pairHessian_spinor hu hu0 hq ha (hsm x).2.2] at h2
      obtain ⟨z, hz⟩ := hs _ (hsm x).2.2 (congrArg (fun w : Extended Y => w.2.2) h2)
      have h3 (y : Y) : (extendedSection.symm ⇑x).2.2 y = z.re • φ y +
          z.im • spinorSMul (direction e.isFrame u y) Complex.I (φ y) :=
        (congrFun hz y).trans (spinorSMul_re_add_im _ _ _)
      have h4 (y : Y) : ‖spinorSMul (direction e.isFrame u y) Complex.I (φ y)‖ = ‖φ y‖ :=
        SeibergWitten.norm_spinorSMul
          (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I _
      have h5 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e.toFun = 1 := hc.1.2.2
      have h6 : z.re = 0 := by
        simpa [hin, f, hψ, h3, inner_add_right, real_inner_smul_right, inner_spinorSMul_I,
          integral_const_mul, h5] using hx3
      have h7 : z.im = 0 := by
        simpa [hin, g, hψ, h3, inner_add_right, real_inner_smul_right, h4, h6,
          integral_const_mul, h5] using hx4
      refine hinj ?_
      rw [h1, FrameFields.coe_zero, map_zero]
      exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [h3, h6, h7]))
    · intro v
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply, Q, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
      rw [show orbitTerm hn hc.1 v = ⟪g, v⟫ • r from rfl]
      abel

end Term

set_option maxSynthPendingDepth 3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c : BlownUp Y}

include hu hu0 hq

/-- **The adjoint of the operator of a non-degenerate critical point** has no imaginary
eigenvalue. -/
theorem eq_zero_of_isWeakEigenvector (hc : IsNondegenerate he u q c)
    {Q Q' : End ℝ (FrameFields he SpinorPair)}
    (hQ : ∀ v : FrameFields he SpinorPair, extendedSection (deformedHessian he u q 0 c
      (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ} {x y : Completion (FrameFields he SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 := by
  by_cases hr : c.radius = 0
  · obtain ⟨a, r, φ⟩ := c
    obtain rfl : r = 0 := hr
    obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
    have hT := solvableOperator_freeOperator hu hu0 hn
    obtain ⟨B, ⟨B', hb, -⟩, hBv, hgap⟩ := exists_reducibleTerm hu hu0 hn hq hT hc
    have h1 : B = Q := LinearMap.ext fun v => by
      have h2 := DFunLike.coe_injective ((hBv _ v (extendedSection.apply_symm_apply _)).symm.trans
        (Eq.trans (by simp [deformedHessian]) (hQ v)))
      rwa [sub_left_inj] at h2
    obtain ⟨v, w, rfl, rfl, hv, hw⟩ := h.exists_coe_eq (hasSmoothCore_freeOperator hu hu0 hn hT)
      (fun n => h1 ▸ (hb n).1) hQQ'
    rw [← h1] at hv hw
    obtain ⟨rfl, rfl⟩ := hgap v w τ (by simpa using hv) (by simpa using hw)
    exact ⟨Completion.coe_zero, Completion.coe_zero⟩
  · exact FurtherProofs.MonopoleKnot.eq_zero_of_isWeakEigenvector hu hu0 hq hc hr hQ hQQ' h

end MonopoleFloer
