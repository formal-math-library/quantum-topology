import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalUniversalRMatrix

/-!
# The universal R-matrix at the doubled symmetrizers

The proofs of the existence of the universal R-matrix use the quantum group over formal power series
with `q_i = e^{ℏ d_i}` and `K_i = e^{ℏ d_i H_i}`. It is the official quantum group at
`q = e^{ℏ / 2}` for the Cartan datum `doubled C`, which has the symmetrizers `2 d_i` in the place of
the `d_i`.

## Main results

* `Published3.Links.DoubledDatum.uhSquare_rMatrixOp`: the element
  `Canon.FormalQuantumGroup.transportedRMatrix` is the official element `D Θ⁻¹`.
* `Published3.Links.DoubledDatum.uhPlace_diagonalPart`: the Cartan factor in two legs of a tensor
  power is the official Cartan part `D`, placed in these legs.
-/

noncomputable section

namespace Published3.Links.DoubledDatum

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)
open Published3.Links.FormalQuantumGroup

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- The Cartan datum with the same Cartan matrix and the symmetrizers `2 d_i`. -/
def doubled : CartanDatum I where
  cartan := C.cartan
  d i := 2 * C.d i
  cartan_diag := C.cartan_diag
  cartan_nonpos := C.cartan_nonpos
  d_pos i := Nat.mul_pos two_pos (C.d_pos i)
  symm i j := by
    push_cast
    rw [mul_assoc, C.symm i j, mul_assoc]

/-- The scalings `2 d_i` of the proofs are the symmetrizers of the doubled datum. -/
theorem doubledScaling_eq (k : Type*) [CommRing k] [Algebra ℚ k] (i : I) :
    (C.toOther.doubledScaling k i : k) = (doubled C).d i := by
  simp [Canon.CartanDatum.doubledScaling, doubled, map_ofNat]

variable {C}

/-- The doubled datum is of finite type when the datum is. -/
theorem isFiniteType_doubled [Fintype I] (hC : C.IsFiniteType) : (doubled C).IsFiniteType := by
  intro β hβ
  have h : (doubled C).rootNorm β = 2 * C.rootNorm β := by
    rw [CartanDatum.rootNorm, CartanDatum.rootNorm, CartanDatum.form, CartanDatum.form,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (doubled C).toWeight β = C.toWeight β from rfl, doubled]
    push_cast
    ring
  rw [h]
  exact mul_pos two_pos (hC β hβ)

section Legs

variable {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i) {n : ℕ}
  {p q : Fin n} (h : p ≠ q)

/-- The completed tensor square in the legs `p` and `q` of a completed tensor power. -/
def uhPlace :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) →ₐ[k⟦X⟧]
      TensorPower C.toOther.a d n :=
  Hadic.completedTensorLift k ((tensorLeg C.toOther.a d p).comp (equiv C d hd).symm.toAlgHom)
    ((tensorLeg C.toOther.a d q).comp (equiv C d hd).symm.toAlgHom)
    fun _ _ => commute_tensorLeg_of_ne h _ _

/-- A tensor product goes to the product of its factors in the two legs. -/
theorem uhPlace_tmul (x y : Canon.FormalQuantumGroup C.toOther.a d) :
    uhPlace hd h (Hadic.tmul k (equiv C d hd x) (equiv C d hd y)) =
      tensorLeg C.toOther.a d p x * tensorLeg C.toOther.a d q y := by
  refine (Hadic.completedTensorLift_tmul k _ _ _ _ _).trans ?_
  simp

/-- The series over the tensor square, placed in two legs. -/
theorem uhPlace_symm_tensorMk (σ : Fin 2 ↪ Fin n) (hp : σ 0 = p) (hq : σ 1 = q)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    uhPlace hd h ((uhSquare hd).symm (tensorMk C.toOther.a d u)) =
      tensorMk C.toOther.a d (mapAlgHom (Canon.placeLegs σ) u) := by
  let P : TensorPower C.toOther.a d 2 →ₐ[k⟦X⟧] TensorPower C.toOther.a d n :=
    (uhPlace hd h).comp (uhSquare hd).symm.toAlgHom
  have hP (i : Fin 2) (x : Canon.FormalQuantumGroup C.toOther.a d) :
      P (tensorLeg C.toOther.a d i x) = tensorLeg C.toOther.a d (σ i) x := by
    have h0 := uhSquare_tmul hd x 1
    have h1 := uhSquare_tmul hd 1 x
    have h0' := uhPlace_tmul hd h x 1
    have h1' := uhPlace_tmul hd h 1 x
    simp only [map_one, mul_one, one_mul] at h0 h1 h0' h1'
    match i with
    | 0 => exact (congrArg (uhPlace hd h) ((AlgEquiv.symm_apply_eq _).2 h0.symm)).trans (hp ▸ h0')
    | 1 => exact (congrArg (uhPlace hd h) ((AlgEquiv.symm_apply_eq _).2 h1.symm)).trans (hq ▸ h1')
  refine DFunLike.congr_fun (seriesHom_ext
    (f := P.toRingHom.comp (tensorMk C.toOther.a d).toRingHom)
    (g := (tensorMk C.toOther.a d).toRingHom.comp (mapAlgHom (Canon.placeLegs σ)).toRingHom)
    ?_ ?_ (fun c => ?_) fun i u => ?_) u
  · simp [tensorMk_X]
  · simp [tensorMk_X, mapAlgHom_apply]
  · have e (m : ℕ) : tensorMk C.toOther.a d
        (PowerSeries.C (algebraMap k (⨂[k] _ : Fin m, Free I k) c)) =
          algebraMap k⟦X⟧ (TensorPower C.toOther.a d m) (PowerSeries.C c) := by
      change _ = tensorMk C.toOther.a d (scalarSeries (PowerSeries.C c))
      rw [scalarSeries, PowerSeries.map_C]
    have e' : mapAlgHom (Canon.placeLegs σ)
        (PowerSeries.C (algebraMap k (⨂[k] _ : Fin 2, Free I k) c)) =
          PowerSeries.C (algebraMap k (⨂[k] _ : Fin n, Free I k) c) := by
      rw [mapAlgHom_apply, PowerSeries.map_C]
      exact congrArg PowerSeries.C ((Canon.placeLegs (k := k) (A := Free I k) σ).commutes c)
    exact (congrArg P (e 2)).trans ((P.commutes _).trans ((e n).symm.trans (congrArg _ e'.symm)))
  · exact (hP i (mk C.toOther.a d u)).trans
      (congrArg (tensorMk C.toOther.a d) (Canon.HAdic.mapAlgHom_placeLegs_legSeries σ i u).symm)

end Legs

variable [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]

/-- The official element `D Θ⁻¹` of any word. -/
theorem uhSquare_rMatrixOp_word {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType)
    (w : List I) : uhSquare hd (UhB.rMatrixOp k C (halfParameter k) hC w) =
      tensorMk C.toOther.a d (universalRMatrix C.toOther.a d w) := by
  have hu := (isUnit_quasiRMatrix C.toOther.a d w).map (tensorMk C.toOther.a d)
  refine hu.mul_left_injective ?_
  show _ * _ = _ * _
  rw [← map_mul, universalRMatrix_mul_quasiRMatrix, ← uhSquare_diagonalPart hd hC,
    ← uhSquare_quasiRMatrixOp hd hC, ← map_mul, UhB.rMatrixOp, mul_assoc,
    Ring.inverse_mul_cancel _ ((MulEquiv.isUnit_map (uhSquare hd)).1 ?_), mul_one]
  rwa [uhSquare_quasiRMatrixOp hd hC]

/-- **The universal R-matrix.**  For every word the element `transportedRMatrix` of the proofs, with
`q_i = e^{ℏ d_i}`, is the official element `D Θ⁻¹`. -/
theorem uhSquare_rMatrixOp (hC : C.IsFiniteType) (w : List I) :
    uhSquare (doubledScaling_eq C k)
        (UhB.rMatrixOp k (doubled C) (halfParameter k) (isFiniteType_doubled hC) w) =
      tensorMk C.toOther.a (C.toOther.doubledScaling k) (transportedRMatrix k C.toOther w) := by
  have h := uhSquare_rMatrixOp_word (doubledScaling_eq C k) (isFiniteType_doubled hC) w
  rw [← universalRMatrix_doubledScaling (C.isFiniteType_toOther hC) w]
  exact h

/-- **The Cartan factor in two legs.**  The factor `legCartan` of the proofs in the legs `p` and `q`
of a completed tensor power is the official Cartan part `D` with its two tensor factors in these
legs. -/
theorem uhPlace_diagonalPart (hC : C.IsFiniteType) {n : ℕ} {p q : Fin n} (h : p ≠ q) :
    uhPlace (doubledScaling_eq C k) h (UhB.diagonalPart k (doubled C) (halfParameter k)
        (isFiniteType_doubled hC) : (Hadic.completedTensor k _ _)ˣ) =
      tensorMk C.toOther.a (C.toOther.doubledScaling k) (legCartan k C.toOther p q) := by
  have hD := uhSquare_diagonalPart (doubledScaling_eq C k) (isFiniteType_doubled hC)
  have hF : Canon.FormalQuantumGroup.cartanFactor (gramMatrix C.toOther.a
      (C.toOther.doubledScaling k))⁻¹ = legCartan k C.toOther (0 : Fin 2) 1 := by
    rw [← universalRMatrix_mul_quasiRMatrix _ _ [],
      universalRMatrix_doubledScaling (C.isFiniteType_toOther hC),
      transportedRMatrix_mul_quasiRMatrix]
  have hσ : Function.Injective ![p, q] := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all
  have key := uhPlace_symm_tensorMk (doubledScaling_eq C k) h ⟨![p, q], hσ⟩ rfl rfl
    (legCartan k C.toOther (0 : Fin 2) 1)
  rw [placeLegs_legCartan] at key
  refine Eq.trans (congrArg _ ((AlgEquiv.eq_symm_apply _).2 (hD.trans ?_))) key
  exact congrArg _ hF

end Published3.Links.DoubledDatum
