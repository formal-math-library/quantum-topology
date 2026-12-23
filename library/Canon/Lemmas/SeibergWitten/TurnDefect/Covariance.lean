/-
Turns of triples and the turn defect in a rotated frame.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.TripleJets
import Canon.Lemmas.SeibergWitten.Invariance.Sign.JetTransport
import Canon.Lemmas.SeibergWitten.TurnDefect.Operator

/-!
# Rotations of the frame and turns

If two frames differ by a rotation `A` at every point, rotating triples carries the turn by a
vector `q` to the turn by `A q` and the turn defect of a field to that of the rotated field.  At
the zero configuration it carries the scaled operator to the scaled operator, up to the term of
the form by which the rotation shifts the connection.

## Main definitions

* `SeibergWitten.tripleRotation`: the rotation of triples as a continuous linear map.

## Main results

* `SeibergWitten.turnPair_tripleRotation`: the turns.
* `SeibergWitten.jetTransportAt_tripleRotation`: jets of rotated triples.
* `SeibergWitten.scaledSymbol_tripleRotation`: the operator.
* `SeibergWitten.turnDefect_tripleRotation`: the defect.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold Matrix MeasureTheory

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The rotation of triples, as a continuous linear map. -/
def tripleRotation (A : Matrix (Fin 3) (Fin 3) ℝ) : V₈ →L[ℝ] V₈ :=
  LinearMap.toContinuousLinearMap
    { toFun := rotTriple A
      map_add' := rotTriple_add A
      map_smul' := rotTriple_smul A }

/-- The value of the rotation. -/
theorem tripleRotation_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v : V₈) :
    tripleRotation A v = rotTriple A v := rfl

/-- The rotation is affine in the matrix. -/
theorem tripleRotation_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tripleRotation A = rotTripleConst + ∑ i, ∑ j, A i j • rotTripleEntry i j := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [tripleRotation_apply, rotTriple_eq_sum]

/-- The part of the rotation which is linear in the matrix, at a triple. -/
private theorem sum_rotTripleEntry (D : Fin 3 → Fin 3 → ℝ) (v : V₈) :
    ∑ j, ∑ l, D j l • rotTripleEntry j l v = (rotImL D v.1, Matrix.of D *ᵥ v.2.1, 0) := by
  have h := rotTriple_eq_sum (Matrix.of D) v
  refine (eq_sub_of_add_eq' h.symm).trans (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show rotQ (Matrix.of D) v.1 - (v.1.re : ℍ[ℝ]) = _
    rw [rotImL_apply, rotQ_eq_coe_add_imQ, add_sub_cancel_left]
  · show Matrix.of D *ᵥ v.2.1 - 0 = _
    rw [sub_zero]
  · show v.2.2 - v.2.2 = _
    rw [sub_self]

/-- The rotation commutes with scalings of the function. -/
theorem scaleFunction_tripleRotation (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (v : V₈) :
    scaleFunction c (tripleRotation A v) = tripleRotation A (scaleFunction c v) := rfl

/-- The transpose of a matrix acts by the adjoint. -/
theorem inner_tripleRotation (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : V₈) :
    ⟪tripleEquiv (tripleRotation A v), tripleEquiv w⟫ =
      ⟪tripleEquiv v, tripleEquiv (tripleRotation Aᵀ w)⟫ := by
  have h : ∀ a b : Fin 3 → ℝ, (A *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Aᵀ *ᵥ b) := fun a b => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hq : ∀ a b : ℍ[ℝ], (spinorInner 0 a b).re = a.re * b.re + imVec a ⬝ᵥ imVec b := by
    intro a b
    simp [spinorInner, imVec, dotProduct, Fin.sum_univ_three]
    ring
  simp only [tripleRotation_apply, rotTriple, inner_tripleEquiv 0, hq, rotQ_re, imVec_rotQ, h]

/-- **Turns of forms and functions are rotated**. -/
theorem formTurn_tripleRotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (q : Fin 3 → ℝ) (v : V₈) :
    formTurn (A *ᵥ q) (tripleRotation A v) = tripleRotation A (formTurn q v) := by
  simp only [formTurn_apply, tripleRotation_apply, rotTriple, mulVec_cross hA hdet,
    dotProduct_mulVec_mulVec (mul_eq_one_comm.mp hA), mulVec_sub, mulVec_smul, rotQ_zero]

/-- **Turns of triples are rotated**. -/
theorem turnPair_tripleRotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (n q : Fin 3 → ℝ) (v : V₈) :
    turnPair (A *ᵥ n, A *ᵥ q) (tripleRotation A v) = tripleRotation A (turnPair (n, q) v) := by
  simp only [turnPair_apply, tripleRotation_apply, rotTriple, mulVec_cross hA hdet,
    dotProduct_mulVec_mulVec (mul_eq_one_comm.mp hA), mulVec_sub, mulVec_smul,
    rotQ_spinorSMul hA hdet]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)

omit [IsManifold I ∞ M] in
/-- A smooth function times a fixed map is smooth. -/
private theorem contMDiff_smul_entry {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (L : V₈ →L[ℝ] V₈) :
    ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞ fun x => g x • L :=
  ((ContinuousLinearMap.contMDiff ((ContinuousLinearMap.id ℝ ℝ).smulRight L)).comp hg).congr
    fun x => by simp

/-- The field of rotations is smooth. -/
theorem contMDiff_tripleRotation [FiniteDimensional ℝ E] (he' : IsLocalFrameOn I E ∞ e' univ) :
    ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞ fun x => tripleRotation (frameMatrix he e' x) := by
  simp only [tripleRotation_eq_sum]
  exact contMDiff_const.add (contMDiff_finsetSum fun i _ => contMDiff_finsetSum fun j _ =>
    contMDiff_smul_entry (contMDiff_frameMatrix he he' i j) _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
include he' in
/-- The derivative of the field of rotations. -/
theorem frameDeriv_tripleRotation (i : Fin 3) (x : M) :
    frameDeriv e' i (fun y => tripleRotation (frameMatrix he e' y)) x =
      ∑ j, ∑ l, frameDeriv e' i (fun y => frameMatrix he e' y j l) x • rotTripleEntry j l := by
  have hs : ∀ j l, ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞
      (fun y => frameMatrix he e' y j l • rotTripleEntry j l) := fun j l =>
    contMDiff_smul_entry (contMDiff_frameMatrix he he' j l) _
  simp only [tripleRotation_eq_sum]
  rw [frameDeriv_fun_add e' i (mdifferentiableAt_const (c := rotTripleConst))
    ((contMDiff_finsetSum fun j _ => contMDiff_finsetSum fun l _ =>
      hs j l).mdifferentiableAt (by simp)),
    frameDeriv_fun_const, zero_add, frameDeriv_finsetSum e' i Finset.univ fun j _ =>
      (contMDiff_finsetSum fun l _ => hs j l).mdifferentiableAt (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frameDeriv_finsetSum e' i Finset.univ fun l _ => (hs j l).mdifferentiableAt (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact frameDeriv_clm_apply e' i
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (rotTripleEntry j l))
    ((contMDiff_frameMatrix he he' j l).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
include he' in
/-- **The jet of a rotated triple.** -/
theorem jetTransportAt_tripleRotation
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) (x : M)
    (J : V₈ × (Fin 3 → V₈)) :
    jetTransportAt he e' (fun y => tripleRotation (frameMatrix he e' y)) x J =
      rotatedTripleJet he e' x J := by
  set A := frameMatrix he e' x
  refine Prod.ext rfl (funext fun i => ?_)
  set D : Fin 3 → Fin 3 → ℝ := fun j l => frameDeriv e' i (fun y => frameMatrix he e' y j l) x
  have hD : frameDeriv e' i (fun y j l => frameMatrix he e' y j l) x = D := by
    funext j l
    have h := contMDiff_frameMatrix_pi he he'
    exact (frameDeriv_clm_apply e' i ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) l).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => Fin 3 → ℝ) j)) (h.mdifferentiableAt (by simp))).symm
  have h1 : rotImL D J.1.1 = ∑ k, A i k • rotQ A ((1 / 2 : ℝ) •
      (imQ (frameAngularVelocity he e' k x) * J.1.1 -
        J.1.1 * imQ (frameAngularVelocity he e' k x))) := by
    rw [← hD, frameDeriv_eq_sum_frameMatrix_smul he e', map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, _root_.smul_apply, rotImL_frameDeriv_frameMatrix he he' hA k x]
  simp only [jetTransportAt, frameDeriv_tripleRotation he he', _root_.sum_apply,
    _root_.smul_apply]
  rw [sum_rotTripleEntry D J.1, h1]
  simp only [rotatedTripleJet, tripleRotation_apply, rotTriple, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst, rotQ_sum, rotQ_smul, rotQ_add, smul_add,
      Finset.sum_add_distrib, A]
  · funext m
    simp [Matrix.mulVec, dotProduct, Prod.snd_sum, Prod.fst_sum, Finset.sum_add_distrib, D,
      add_comm]
  · simp [Prod.snd_sum]

include he' in
/-- **The scaled operator at zero in a rotated frame.** -/
theorem scaledSymbol_tripleRotation [T2Space M] [SigmaCompactSpace M]
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (x : M) (J : V₈ × (Fin 3 → V₈)) :
    scaledSymbol he' u x 0
        (jetTransportAt he e' (fun y => tripleRotation (frameMatrix he e' y)) x J) =
      tripleRotation (frameMatrix he e' x)
        (scaledSymbol he u x (0, fun n => frameRotationForm he e' u n x) J) := by
  set B := fun y => tripleRotation (frameMatrix he e' y)
  have hs : (scaleFunction 2⁻¹ (jetTransportAt he e' B x J).1,
      fun i => scaleFunction 2⁻¹ ((jetTransportAt he e' B x J).2 i)) =
      jetTransportAt he e' B x
        (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i)) := by
    have hd : ∀ i v, scaleFunction 2⁻¹ (frameDeriv e' i B x v) =
        frameDeriv e' i B x (scaleFunction 2⁻¹ v) := fun i v => by
      have he1 : ∀ j l w, scaleFunction 2⁻¹ (rotTripleEntry j l w) =
          rotTripleEntry j l (scaleFunction 2⁻¹ w) := fun j l w => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show (2 : ℝ)⁻¹ * 0 = 0
        rw [mul_zero]
      simp only [B, frameDeriv_tripleRotation he he', _root_.sum_apply, _root_.smul_apply,
        map_sum, map_smul, he1]
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [jetTransportAt, map_add, hd, B, scaleFunction_tripleRotation, map_sum, map_smul]
  have h := linearizationSymbol_rotatedTripleJet he he' hA hdet hu.1 hu.2 x 0
    (fun n => frameRotationForm he e' u n x)
    (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i))
  rw [rotQ_zero, ← jetTransportAt_tripleRotation he he' hA, ← hs] at h
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
  unfold scaledSymbol
  rw [← scaleFunction_tripleRotation]
  exact congrArg (scaleFunction 2⁻¹) h

include he' in
/-- The operator on forms and functions is carried along by the rotation. -/
private theorem formSymbol_tripleRotation [T2Space M] [SigmaCompactSpace M]
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (x : M) (J : V₈ × (Fin 3 → V₈)) :
    (∑ i, tripleClifford i
        ((jetTransportAt he e' (fun y => tripleRotation (frameMatrix he e' y)) x J).2 i) +
      formBase he' x (tripleRotation (frameMatrix he e' x) J.1)).2 =
    (tripleRotation (frameMatrix he e' x)
      (∑ i, tripleClifford i (J.2 i) + formBase he x J.1)).2 := by
  have hu : ContMDiff I I.tangent ∞ (fun y => (⟨y, e 0 y⟩ : TangentBundle I M)) ∧
      ∀ y, e 0 y ≠ 0 :=
    ⟨contMDiffOn_univ.1 (he.contMDiffOn 0),
      fun y => (he.linearIndependent (mem_univ y)).ne_zero 0⟩
  have h := congrArg Prod.snd (scaledSymbol_tripleRotation he he' hA hdet hu x J)
  rw [scaledSymbol_zero_snd he'] at h
  refine h.trans ?_
  have hsn : ∀ {a b : V₈}, a.2 = b.2 → (tripleRotation (frameMatrix he e' x) a).2 =
      (tripleRotation (frameMatrix he e' x) b).2 :=
    fun hab => by simp only [tripleRotation_apply, rotTriple, hab]
  refine hsn ?_
  rw [scaledSymbol_eq_add he (e 0), Prod.snd_add, scaledSymbol_zero_snd he (e 0) J]
  simp [linearizationCross_apply, linearizationCrossFun, quadraticPolar_im, spinorInner, clifford,
    spinorSMul, funext_iff]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
include he' in
/-- The derivative of the rotated turn. -/
private theorem frameDeriv_formTurn_tripleRotation
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {q q' : M → Fin 3 → ℝ}
    (hqs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq's : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q')
    (hq' : ∀ y, q' y = frameMatrix he e' y *ᵥ q y) (i : Fin 3) (x : M) (w : V₈) :
    formTurn (frameDeriv e' i q' x) (tripleRotation (frameMatrix he e' x) w) +
        formTurn (q' x)
          (frameDeriv e' i (fun y => tripleRotation (frameMatrix he e' y)) x w) =
      frameDeriv e' i (fun y => tripleRotation (frameMatrix he e' y)) x (formTurn (q x) w) +
        tripleRotation (frameMatrix he e' x)
          (formTurn (∑ k, frameMatrix he e' x i k • frameDeriv e k q x) w) := by
  set B := fun y => tripleRotation (frameMatrix he e' y)
  have hBd : MDifferentiableAt I 𝓘(ℝ, V₈ →L[ℝ] V₈) B x :=
    (contMDiff_tripleRotation he he').mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) q x := hqs.mdifferentiableAt (by simp)
  -- the two factors at a fixed triple
  let ev : (V₈ →L[ℝ] V₈) →L[ℝ] V₈ := ContinuousLinearMap.apply ℝ V₈ w
  let K : (Fin 3 → ℝ) →L[ℝ] V₈ := formTurn.flip w
  have hBw : MDifferentiableAt I 𝓘(ℝ, V₈) (fun y => ev (B y)) x :=
    ((hasMFDerivAt_iff_hasFDerivAt.mpr ev.hasFDerivAt).comp x
      hBd.hasMFDerivAt).mdifferentiableAt
  have hKw : MDifferentiableAt I 𝓘(ℝ, V₈) (fun y => K (q y)) x :=
    ((hasMFDerivAt_iff_hasFDerivAt.mpr K.hasFDerivAt).comp x
      hqd.hasMFDerivAt).mdifferentiableAt
  have h1 := frameDeriv_fun_bilin e' i (formTurn : (Fin 3 → ℝ) →L[ℝ] V₈ →L[ℝ] V₈)
    (hq's.mdifferentiableAt (by simp)) hBw
  have h2 := frameDeriv_fun_bilin e' i (ContinuousLinearMap.id ℝ (V₈ →L[ℝ] V₈)) hBd hKw
  have hfun : (fun y => formTurn (q' y) (ev (B y))) =
      fun y => ContinuousLinearMap.id ℝ (V₈ →L[ℝ] V₈) (B y) (K (q y)) := funext fun y => by
    rw [hq' y]
    exact formTurn_tripleRotation (hA y) (hdet y) (q y) w
  rw [hfun, h2, frameDeriv_clm_apply e' i ev hBd, frameDeriv_clm_apply e' i K hqd,
    frameDeriv_eq_sum_frameMatrix_smul he e' i q] at h1
  exact h1.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- Twice the defect is the operator on forms and functions plus its conjugate by the turn. -/
theorem turnDefect_eq_symbol_turn {q : M → Fin 3 → ℝ} {x : M} (hq : q x ⬝ᵥ q x = 1)
    (v : V₈) (dv : Fin 3 → V₈) :
    ((-2 : ℝ) • turnDefect he q x v).2 =
      (∑ i, tripleClifford i (dv i) + formBase he x v).2 +
        (formTurn (q x) (∑ i, tripleClifford i
            (formTurn (q x) (dv i) + formTurn (frameDeriv e i q x) v) +
          formBase he x (formTurn (q x) v))).2 := by
  have hKK : ∀ w : V₈, formTurn (q x) (formTurn (q x) w) = -(0, w.2) := formTurn_formTurn hq
  rw [turnDefect_apply, smul_smul, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, one_smul]
  simp only [map_add, map_sum, Finset.sum_add_distrib, tripleClifford_formTurn, hKK,
    Prod.snd_add, Prod.snd_sum, Prod.snd_neg, Finset.sum_neg_distrib]
  abel

include he' in
/-- **The defect in a rotated frame.** -/
theorem turnDefect_tripleRotation [T2Space M] [SigmaCompactSpace M]
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {q : M → Fin 3 → ℝ}
    (hqs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) {x : M} (hq : q x ⬝ᵥ q x = 1) (v : V₈) :
    turnDefect he' (fun y => frameMatrix he e' y *ᵥ q y) x
        (tripleRotation (frameMatrix he e' x) v) =
      tripleRotation (frameMatrix he e' x) (turnDefect he q x v) := by
  set A := frameMatrix he e' x
  set B := fun y => tripleRotation (frameMatrix he e' y)
  set q' := fun y => frameMatrix he e' y *ᵥ q y
  have hq' : q' x ⬝ᵥ q' x = 1 :=
    (dotProduct_mulVec_mulVec (mul_eq_one_comm.mp (hA x)) _ _).trans hq
  have hP : ∀ J : V₈ × (Fin 3 → V₈),
      (∑ i, tripleClifford i ((jetTransportAt he e' B x J).2 i) +
        formBase he' x (tripleRotation A J.1)).2 =
      (tripleRotation A (∑ i, tripleClifford i (J.2 i) + formBase he x J.1)).2 :=
    formSymbol_tripleRotation he he' hA hdet x
  have hq's : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q' := contMDiff_pi_space.2 fun m => by
    simp only [q', Matrix.mulVec, dotProduct]
    exact contMDiff_finsetSum fun n _ =>
      (contMDiff_frameMatrix he he' m n).mul (contMDiff_pi_space.1 hqs n)
  have hd := fun i w =>
    frameDeriv_formTurn_tripleRotation he he' hA hdet hqs hq's (fun _ => rfl) i x w
  set dv : Fin 3 → V₈ := fun _ => 0
  have hJ : ∀ i, formTurn (q' x) ((jetTransportAt he e' B x (v, dv)).2 i) +
      formTurn (frameDeriv e' i q' x) (tripleRotation A v) =
      (jetTransportAt he e' B x (formTurn (q x) v,
        fun k => formTurn (q x) (dv k) + formTurn (frameDeriv e k q x) v)).2 i := fun i => by
    simp only [jetTransportAt, dv, smul_zero, Finset.sum_const_zero, map_zero, zero_add]
    rw [add_comm, hd i v, add_comm]
    simp only [B, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
  have h := turnDefect_eq_symbol_turn he hq v dv
  have h' := turnDefect_eq_symbol_turn he' hq' (tripleRotation A v)
    (jetTransportAt he e' B x (v, dv)).2
  simp only [hJ] at h'
  rw [show formTurn (q' x) (tripleRotation A v) = tripleRotation A (formTurn (q x) v) from
    formTurn_tripleRotation (hA x) (hdet x) _ _, hP (v, dv)] at h'
  have hsn : ∀ {a b : V₈}, a.2 = b.2 → (formTurn (q' x) a).2 = (formTurn (q' x) b).2 :=
    fun hab => by simp [formTurn_apply, hab]
  rw [hsn (hP (formTurn (q x) v, fun k => formTurn (q x) (dv k) +
      formTurn (frameDeriv e k q x) v)), formTurn_tripleRotation (hA x) (hdet x),
    ← Prod.snd_add, ← map_add] at h'
  have hsn' : ∀ {a b : V₈}, a.2 = b.2 → (tripleRotation A a).2 = (tripleRotation A b).2 :=
    fun hab => by simp only [tripleRotation_apply, rotTriple, hab]
  replace h' := h'.trans (hsn' (b := (-2 : ℝ) • turnDefect he q x v) ?_)
  swap
  · rw [h, Prod.snd_add]
  rw [map_smul, Prod.smul_snd, Prod.smul_snd] at h'
  refine Prod.ext ?_ (smul_right_injective _ (by norm_num : (-2 : ℝ) ≠ 0) h')
  simp [tripleRotation_apply, rotTriple, rotQ_zero]

end SeibergWitten

end
