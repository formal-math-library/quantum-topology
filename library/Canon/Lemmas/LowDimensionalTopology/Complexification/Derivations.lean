/-
The Lie algebra of the closure of a simply connected compact group of unitary matrices.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Algebra
import Canon.Lemmas.Lie.CompactReal.FundamentalSum
import Canon.Lemmas.WittenVolume.Differential
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Point derivations of the closure of a group of matrices

A point derivation of the coordinate ring of the Zariski closure of a group of matrices is
determined by its values at the coordinates, a matrix.  For a simply connected compact group of
unitary matrices whose Lie algebra consists of such matrices, every one of these matrices lies in
the complex span of the Lie algebra: the part orthogonal to the span commutes with the group and
has trace zero against every projection commuting with the group, as the corresponding characters
are trivial, and so it vanishes.

## Main results

* `LowDimensionalTopology.Complexification.derivMatrix_injective`: a derivation is its matrix.
* `LowDimensionalTopology.Complexification.derivMatrix_mem_span`: it lies in the complex span.
-/

noncomputable section

open HopfAlgebra Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LowDimensionalTopology.Complexification

variable {G : Type*} [Group G] {N : ℕ} {ρ : G →* Matrix (Fin N) (Fin N) ℂ}

/-- The counit of the closure is evaluation at the identity. -/
theorem counit_eq_toPoints_one (f : ClosureRing ρ) :
    Coalgebra.counit (R := ℂ) f = (toPoints ρ 1).ofConv f := by
  rw [map_one]
  rfl

/-- The universal matrix on the closure. -/
def coordMatrix (ρ : G →* Matrix (Fin N) (Fin N) ℂ) (c : Bool) :
    Matrix (Fin N) (Fin N) (ClosureRing ρ) :=
  Matrix.of fun i j => coord ρ c i j

/-- A matrix of functions at a point of the group. -/
def evalMatrix (g : G) : Matrix (Fin N) (Fin N) (ClosureRing ρ) →+* Matrix (Fin N) (Fin N) ℂ :=
  (toPoints ρ g).ofConv.toRingHom.mapMatrix

/-- The universal matrix at a point. -/
theorem evalMatrix_coordMatrix (g : G) (c : Bool) :
    evalMatrix g (coordMatrix ρ c) = if c then ρ g⁻¹ else ρ g := by
  ext i j
  cases c <;> simp [evalMatrix, coordMatrix, toPoints_coord]

/-- A constant matrix of functions. -/
def constMatrix (ρ : G →* Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →+* Matrix (Fin N) (Fin N) (ClosureRing ρ) :=
  (algebraMap ℂ (ClosureRing ρ)).mapMatrix

/-- A constant matrix at a point. -/
@[simp]
theorem evalMatrix_constMatrix (g : G) (X : Matrix (Fin N) (Fin N) ℂ) :
    evalMatrix g (constMatrix ρ X) = X := by
  ext i j
  simp [evalMatrix, constMatrix]

/-- A matrix of functions is determined by its values at the points of the group. -/
theorem matrix_ext {M M' : Matrix (Fin N) (Fin N) (ClosureRing ρ)}
    (h : ∀ g, evalMatrix g M = evalMatrix g M') : M = M' :=
  Matrix.ext fun i j => eval_injective ρ (funext fun g => congrFun (congrFun (h g) i) j)

/-- The two universal matrices are inverse to each other. -/
theorem coordMatrix_mul_inv : coordMatrix ρ false * coordMatrix ρ true = 1 :=
  matrix_ext fun g => by
    rw [map_mul, map_one, evalMatrix_coordMatrix, evalMatrix_coordMatrix]
    simp [← map_mul]

/-- The values of a point derivation at the entries of a matrix of functions. -/
def applyMatrix (ξ : PointDerivation ℂ (ClosureRing ρ))
    (M : Matrix (Fin N) (Fin N) (ClosureRing ρ)) : Matrix (Fin N) (Fin N) ℂ :=
  M.map fun f => PointDerivation.toForm ℂ _ ξ f

/-- The Leibniz rule for matrices. -/
theorem applyMatrix_mul (ξ : PointDerivation ℂ (ClosureRing ρ))
    (M M' : Matrix (Fin N) (Fin N) (ClosureRing ρ)) :
    applyMatrix ξ (M * M') =
      evalMatrix 1 M * applyMatrix ξ M' + applyMatrix ξ M * evalMatrix 1 M' := by
  ext i j
  simp [applyMatrix, evalMatrix, Matrix.mul_apply, PointDerivation.toForm_mul,
    ← Finset.sum_add_distrib]

/-- A point derivation kills constant matrices. -/
@[simp]
theorem applyMatrix_constMatrix (ξ : PointDerivation ℂ (ClosureRing ρ))
    (X : Matrix (Fin N) (Fin N) ℂ) : applyMatrix ξ (constMatrix ρ X) = 0 := by
  ext i j
  simp [applyMatrix, constMatrix, Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one]

variable (ρ) in
/-- The matrix of a point derivation: its values at the coordinates. -/
def derivMatrix : PointDerivation ℂ (ClosureRing ρ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun ξ := applyMatrix ξ (coordMatrix ρ false)
  map_add' ξ η := by
    ext i j
    simp [applyMatrix]
  map_smul' a ξ := by
    ext i j
    simp [applyMatrix]

/-- The matrix of a point derivation at the inverse coordinates. -/
theorem applyMatrix_coordMatrix_true (ξ : PointDerivation ℂ (ClosureRing ρ)) :
    applyMatrix ξ (coordMatrix ρ true) = -derivMatrix ρ ξ := by
  have h := applyMatrix_mul ξ (coordMatrix ρ false) (coordMatrix ρ true)
  rw [coordMatrix_mul_inv, ← map_one (constMatrix ρ), applyMatrix_constMatrix] at h
  simp only [evalMatrix_coordMatrix, inv_one, map_one, ↓reduceIte, Bool.false_eq_true, one_mul,
    mul_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **A point derivation is determined by its matrix.** -/
theorem derivMatrix_injective : Function.Injective (derivMatrix ρ) := by
  intro ξ η h
  refine PointDerivation.ext fun f => ?_
  induction f using closureRing_induction ρ with
  | const a => simp [PointDerivation.toForm_one]
  | coord c i j =>
    cases c
    · exact congrFun (congrFun h i) j
    · have h' : applyMatrix ξ (coordMatrix ρ true) = applyMatrix η (coordMatrix ρ true) := by
        rw [applyMatrix_coordMatrix_true, applyMatrix_coordMatrix_true, h]
      exact congrFun (congrFun h' i) j
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [PointDerivation.toForm_mul, PointDerivation.toForm_mul, hx, hy]

/-- A function with the value one at all points makes the derivative of a determinant vanish. -/
theorem trace_applyMatrix_eq_zero (ξ : PointDerivation ℂ (ClosureRing ρ))
    {M : Matrix (Fin N) (Fin N) (ClosureRing ρ)} (h1 : evalMatrix 1 M = 1)
    (hdet : ∀ g, (evalMatrix g M).det = 1) : (applyMatrix ξ M).trace = 0 := by
  have hM : M.det = 1 := by
    refine eval_injective ρ (funext fun g => ?_)
    show (toPoints ρ g).ofConv M.det = (toPoints ρ g).ofConv 1
    rw [map_one (toPoints ρ g).ofConv, AlgHom.map_det]
    exact hdet g
  let φ : ClosureRing ρ →ₐ[ℂ] DualNumber ℂ :=
    AlgHom.ofLinearMap
      { toFun := fun f => TrivSqZeroExt.inl (Coalgebra.counit (R := ℂ) f) +
          TrivSqZeroExt.inr (PointDerivation.toForm ℂ _ ξ f)
        map_add' := fun x y => by ext <;> simp
        map_smul' := fun a x => by ext <;> simp }
      (by ext <;> simp [PointDerivation.toForm_one])
      (fun x y => by
        ext
        · simp
        · simp [PointDerivation.toForm_mul, mul_comm])
  have hφM : φ.mapMatrix M =
      1 + (DualNumber.eps : DualNumber ℂ) • (applyMatrix ξ M).map (algebraMap ℂ _) := by
    ext i j : 1
    have hε : Coalgebra.counit (R := ℂ) (M i j) = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
      rw [counit_eq_toPoints_one, ← h1]
      rfl
    rcases eq_or_ne i j with rfl | hij
    · ext <;> simp [φ, hε, applyMatrix, TrivSqZeroExt.algebraMap_eq_inl]
    · ext <;> simp [φ, hε, applyMatrix, hij, TrivSqZeroExt.algebraMap_eq_inl]
  have h := congrArg φ hM
  rw [AlgHom.map_det, hφM, Matrix.det_one_add_smul, map_one, pow_two, DualNumber.eps_mul_eps,
    mul_zero, add_zero, add_eq_left] at h
  have h' := congrArg TrivSqZeroExt.snd h
  simpa [Matrix.trace, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sum,
    TrivSqZeroExt.algebraMap_eq_inl] using h'

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SimplyConnectedSpace G]
  (hρ : Continuous ρ) (hinj : Function.Injective ρ) (hu : ∀ g, ρ g ∈ unitaryGroup (Fin N) ℂ)

omit [IsTopologicalGroup G] [CompactSpace G] [SimplyConnectedSpace G] [TopologicalSpace G] in
/-- Conjugates of the Lie algebra stay in it. -/
theorem conj_mem_lieAlgebra (g : G) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ρ)) :
    ρ g * X * ρ g⁻¹ ∈ Gauge.lieAlgebra (MonoidHom.mrange ρ) := by
  intro t
  obtain ⟨h, hh⟩ := hX t
  refine ⟨g * h * g⁻¹, ?_⟩
  have hgg : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hgg' : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have he := WittenVolume.exp_mul_eq_mul_exp (A := t • (ρ g * X * ρ g⁻¹)) (B := t • X) (M := ρ g)
    (by rw [smul_mul_assoc, mul_smul_comm, mul_assoc _ _ (ρ g), hgg', mul_one])
  rw [map_mul, map_mul, hh, ← he, mul_assoc, hgg, mul_one]

omit [IsTopologicalGroup G] [CompactSpace G] [SimplyConnectedSpace G] [TopologicalSpace G] in
/-- The matrix of a point derivation normalises the complex span of the Lie algebra. -/
theorem lie_derivMatrix_mem_span (ξ : PointDerivation ℂ (ClosureRing ρ))
    {x : Matrix (Fin N) (Fin N) ℂ}
    (hx : x ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ρ))) :
    derivMatrix ρ ξ * x - x * derivMatrix ρ ξ ∈
      Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ρ)) := by
  induction hx using Submodule.span_induction with
  | mem X hX =>
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ℓ hℓ
    let M := coordMatrix ρ false * constMatrix ρ X * coordMatrix ρ true
    let a : ClosureRing ρ := ∑ i, ∑ j, ℓ (Matrix.single i j 1) • M i j
    have hℓM : ∀ Y : Matrix (Fin N) (Fin N) ℂ, ℓ Y = ∑ i, ∑ j, ℓ (Matrix.single i j 1) * Y i j := by
      intro Y
      conv_lhs => rw [matrix_eq_sum_single Y]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    have ha : a = 0 := eq_zero_of_forall_toPoints ρ fun g => by
      have h0 : ℓ (evalMatrix g M) = 0 := (Submodule.mem_dualAnnihilator ℓ).1 hℓ _
        (Submodule.subset_span (by
          simpa [M, evalMatrix_coordMatrix] using conj_mem_lieAlgebra g hX))
      rw [hℓM] at h0
      simpa [a, evalMatrix] using h0
    have h := congrArg (PointDerivation.toForm ℂ _ ξ) ha
    rw [map_zero] at h
    refine Eq.trans ?_ h
    have hM : applyMatrix ξ M = derivMatrix ρ ξ * X - X * derivMatrix ρ ξ := by
      simp [M, applyMatrix_mul, evalMatrix_coordMatrix, applyMatrix_coordMatrix_true, derivMatrix,
        sub_eq_neg_add, add_comm]
    rw [← hM, hℓM]
    simp [a, applyMatrix]
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    noncomm_ring
  | smul r x _ hx =>
    convert Submodule.smul_mem _ r hx using 1
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]

omit [IsTopologicalGroup G] [CompactSpace G] [SimplyConnectedSpace G] [TopologicalSpace G] in
/-- What commutes with the group commutes with its Lie algebra. -/
theorem commute_lieAlgebra {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : ∀ g, Q * ρ g = ρ g * Q)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ρ)) :
    Q * X = X * Q := by
  have h1 := (JonesRep.hasDerivAt_exp_smul_zero X).const_mul Q
  have h2 := (JonesRep.hasDerivAt_exp_smul_zero X).mul_const Q
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  obtain ⟨g, hg⟩ := hX t
  show Q * exp (t • X) = exp (t • X) * Q
  rw [← hg, hQ g]

include hρ hinj in
/-- The characters `det (ρ g Q + 1 - Q)` of an idempotent commuting with the group are trivial. -/
theorem det_mul_idempotent_eq_one {Q : Matrix (Fin N) (Fin N) ℂ} (hQQ : Q * Q = Q)
    (hQ : ∀ g, Q * ρ g = ρ g * Q) (g : G) : (ρ g * Q + (1 - Q)).det = 1 := by
  refine WittenVolume.forall_of_forall_exp hρ (P := fun g => (ρ g * Q + (1 - Q)).det = 1)
    (by simp) (fun a b ha hb => ?_) (fun a X hX ha => ?_) g
  · have h : ρ (a * b) * Q + (1 - Q) = (ρ a * Q + (1 - Q)) * (ρ b * Q + (1 - Q)) := by
      have e : Q * (ρ b * Q) = ρ b * Q := by rw [← mul_assoc, hQ b, mul_assoc, hQQ]
      rw [map_mul, add_mul, mul_add, mul_add, sub_mul, one_mul, mul_sub, mul_one, mul_assoc,
        mul_assoc (ρ a) Q Q, hQQ, mul_assoc, e, sub_mul, one_mul, mul_sub, mul_one, hQQ]
      abel
    rw [h, det_mul, ha, hb, one_mul]
  · have hQX := commute_lieAlgebra hQ hX
    have htr : ∀ c ∈ Submodule.span ℝ {c | ∃ u ∈ Gauge.lieAlgebra (MonoidHom.mrange ρ),
        ∃ v ∈ Gauge.lieAlgebra (MonoidHom.mrange ρ), u * v - v * u = c}, (c * Q).trace = 0 := by
      intro c hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨u, hu', v, -, rfl⟩ := hc
        rw [sub_mul, trace_sub, mul_assoc u, trace_mul_comm u, mul_assoc v Q,
          commute_lieAlgebra hQ hu', ← mul_assoc, sub_self]
      | zero => simp
      | add u v _ _ hu' hv => rw [add_mul, trace_add, hu', hv, add_zero]
      | smul r u _ h => rw [smul_mul_assoc, trace_smul, h, smul_zero]
    have e1 : exp (X * Q) * Q = exp X * Q := by
      rw [WittenVolume.exp_mul_eq_mul_exp (A := X * Q) (B := X) (M := Q)
        (by rw [mul_assoc, hQQ, hQX]), ← ha, hQ a]
    have e2 : exp (X * Q) * (1 - Q) = 1 - Q := by
      rw [WittenVolume.exp_mul_eq_mul_exp (A := X * Q) (B := 0) (M := 1 - Q)
        (by rw [mul_zero, mul_sub, mul_one, mul_assoc, hQQ, sub_self]), NormedSpace.exp_zero,
        mul_one]
    have e3 : exp (X * Q) = exp X * Q + (1 - Q) :=
      calc exp (X * Q) = exp (X * Q) * Q + exp (X * Q) * (1 - Q) := by
            rw [← mul_add, add_sub_cancel, mul_one]
        _ = exp X * Q + (1 - Q) := by rw [e1, e2]
    rw [ha, ← e3, Gauge.det_exp_of_trace_eq_zero
      (htr X (WittenVolume.lieAlgebra_subset_span_commutator hρ hinj hX))]

include hρ hinj in
/-- Against a Hermitian matrix commuting with the group a point derivation has trace zero. -/
theorem trace_mul_derivMatrix_eq_zero (ξ : PointDerivation ℂ (ClosureRing ρ))
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hcomm : ∀ g, H * ρ g = ρ g * H) :
    (derivMatrix ρ ξ * H).trace = 0 := by
  classical
  let d := hH.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : H = U * diagonal (RCLike.ofReal ∘ d) * star U := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  let P : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r =>
    U * diagonal (fun i => if d i = r then 1 else 0) * star U
  have hPP : ∀ r, P r * P r = P r := fun r => by
    simp only [P, mul_assoc]
    rw [← mul_assoc (star U) U, hUU, one_mul, ← mul_assoc (diagonal _) (diagonal _),
      diagonal_mul_diagonal]
    congr 3
    funext i
    split_ifs <;> simp only [mul_one, mul_zero]
  have hPc : ∀ r g, P r * ρ g = ρ g * P r := fun r g => by
    set M := star U * ρ g * U with hM
    have hρM : ρ g = U * M * star U := by
      simp only [hM, mul_assoc]
      rw [hUU', mul_one, ← mul_assoc U, hUU', one_mul]
    have hd : diagonal (RCLike.ofReal ∘ d : Fin N → ℂ) * M = M * diagonal (RCLike.ofReal ∘ d) := by
      have h := congrArg (fun Y => star U * Y * U) (hcomm g)
      rw [hspec, hρM] at h
      simp only [mul_assoc, ← mul_assoc (star U) U, hUU, one_mul, mul_one] at h
      exact h
    have hd' : diagonal (fun i => if d i = r then (1 : ℂ) else 0) * M =
        M * diagonal (fun i => if d i = r then (1 : ℂ) else 0) := by
      ext i j
      have hij := congrFun (congrFun hd i) j
      simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at hij ⊢
      rcases eq_or_ne (d i) (d j) with h | h
      · simp [h, mul_comm]
      · have : M i j = 0 := by
          rw [mul_comm (M i j), ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero] at hij
          exact hij.resolve_left fun e => h (Complex.ofReal_inj.1 e)
        simp [this]
    simp only [P, hρM, mul_assoc]
    rw [← mul_assoc (star U) U, hUU, one_mul, ← mul_assoc (diagonal _) M, hd', mul_assoc,
      ← mul_assoc (star U) U, hUU, one_mul]
  have hzero : ∀ r, (derivMatrix ρ ξ * P r).trace = 0 := fun r => by
    have h := trace_applyMatrix_eq_zero ξ
      (M := coordMatrix ρ false * constMatrix ρ (P r) + constMatrix ρ (1 - P r))
      (by simp [evalMatrix_coordMatrix]) fun g => by
        simpa [evalMatrix_coordMatrix] using det_mul_idempotent_eq_one hρ hinj (hPP r) (hPc r) g
    rw [show applyMatrix ξ (coordMatrix ρ false * constMatrix ρ (P r) +
        constMatrix ρ (1 - P r)) = derivMatrix ρ ξ * P r by
      rw [show ∀ M M', applyMatrix ξ (M + M') = applyMatrix ξ M + applyMatrix ξ M' from
        fun M M' => by ext i j; simp [applyMatrix], applyMatrix_constMatrix, add_zero,
        applyMatrix_mul, applyMatrix_constMatrix, mul_zero, zero_add, evalMatrix_constMatrix]
      rfl] at h
    exact h
  have hsum : H = ∑ r ∈ Finset.univ.image d, (r : ℂ) • P r := by
    have hdiag : diagonal (RCLike.ofReal ∘ d : Fin N → ℂ) =
        ∑ r ∈ Finset.univ.image d, (r : ℂ) •
          diagonal (fun i => if d i = r then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply, diagonal_apply_ne _ hij]
    rw [hspec, hdiag, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [mul_smul_comm, smul_mul_assoc]
  rw [hsum, Finset.mul_sum, trace_sum]
  exact Finset.sum_eq_zero fun r _ => by rw [mul_smul_comm, trace_smul, hzero, smul_zero]

include hρ hinj hu in
/-- **The Lie algebra of the closure.** If the Lie algebra of the group consists of matrices of
point derivations, then every such matrix lies in its complex span. -/
theorem derivMatrix_mem_span
    (hsub : Gauge.lieAlgebra (MonoidHom.mrange ρ) ⊆ Set.range (derivMatrix ρ))
    (ξ : PointDerivation ℂ (ClosureRing ρ)) :
    derivMatrix ρ ξ ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ρ)) := by
  set s := Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ρ))
  have hs : s ≤ LinearMap.range (derivMatrix ρ) := Submodule.span_le.2 hsub
  let pair : s →ₗ[ℂ] Module.Dual ℂ s := LinearMap.mk₂ ℂ
    (fun y w : s => ((w : Matrix (Fin N) (Fin N) ℂ) * (y : Matrix (Fin N) (Fin N) ℂ)).trace)
    (fun y y' w => by simp [mul_add]) (fun a y w => by simp)
    (fun y w w' => by simp [add_mul]) (fun a y w => by simp)
  have hpair : Function.Injective pair := (injective_iff_map_eq_zero pair).2 fun y hy => by
    have h : ((y : Matrix (Fin N) (Fin N) ℂ)ᴴ * y).trace = 0 :=
      LinearMap.congr_fun hy ⟨_, WittenVolume.conjTranspose_mem_span hu y.2⟩
    open scoped ComplexOrder in exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 h)
  have hsurj : Function.Surjective pair :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ) (V := s)).symm).1 hpair
  obtain ⟨y, hy⟩ := hsurj (LinearMap.mk
    ⟨fun w : s => ((w : Matrix _ _ ℂ) * derivMatrix ρ ξ).trace, fun w w' => by simp [add_mul]⟩
    fun a w => by simp)
  obtain ⟨η, hη⟩ := hs y.2
  set Z := derivMatrix ρ (ξ - η) with hZ
  have hZorth : ∀ w ∈ s, (w * Z).trace = 0 := fun w hw => by
    have h : (w * (y : Matrix _ _ ℂ)).trace = (w * derivMatrix ρ ξ).trace :=
      LinearMap.congr_fun hy ⟨w, hw⟩
    rw [hZ, map_sub, hη, mul_sub, trace_sub, h, sub_self]
  have hlie : ∀ x ∈ s, ∀ w ∈ s, x * w - w * x ∈ s := fun x hx w hw => by
    obtain ⟨θ, rfl⟩ := hs hx
    exact lie_derivMatrix_mem_span θ hw
  have hZX : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ρ), Z * X = X * Z := fun X hX => by
    have hXs : X ∈ s := Submodule.subset_span hX
    have h1 : Z * X - X * Z ∈ s := lie_derivMatrix_mem_span _ hXs
    have h2 := WittenVolume.conjTranspose_mem_span hu h1
    have h3 : ((Z * X - X * Z)ᴴ * (Z * X - X * Z)).trace = 0 := by
      have h := hZorth _ (hlie _ hXs _ h2)
      rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle _ Z X, ← trace_sub,
        ← sub_mul]
      exact h
    open scoped ComplexOrder in
      exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h3)
  have hZρ : ∀ g, Z * ρ g = ρ g * Z := by
    refine WittenVolume.forall_of_forall_exp hρ (P := fun g => Z * ρ g = ρ g * Z) (by simp)
      (fun a b ha hb => ?_) fun a X hX ha => ?_
    · rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
    · rw [ha]
      exact (WittenVolume.exp_mul_eq_mul_exp (hZX X hX).symm).symm
  have hZρ' : ∀ g, Zᴴ * ρ g = ρ g * Zᴴ := fun g => by
    have hinv : (ρ g⁻¹)ᴴ = ρ g := by
      have h : (ρ g⁻¹)ᴴ * ρ g⁻¹ = 1 := mem_unitaryGroup_iff'.1 (hu g⁻¹)
      exact left_inv_eq_right_inv h (by rw [← map_mul, inv_mul_cancel, map_one])
    have h := congrArg conjTranspose (hZρ g⁻¹)
    rw [conjTranspose_mul, conjTranspose_mul, hinv] at h
    exact h.symm
  have hA := trace_mul_derivMatrix_eq_zero hρ hinj (ξ - η) (H := Z + Zᴴ)
    (by rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm])
    fun g => by rw [add_mul, mul_add, hZρ g, hZρ' g]
  have hB := trace_mul_derivMatrix_eq_zero hρ hinj (ξ - η) (H := Complex.I • (Zᴴ - Z))
    (by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      simp [smul_sub, neg_add_eq_sub])
    fun g => by rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hZρ g, hZρ' g]
  rw [← hZ, mul_add, trace_add] at hA
  rw [← hZ, mul_smul_comm, trace_smul, smul_eq_mul, mul_eq_zero, mul_sub, trace_sub] at hB
  have h0 : (Zᴴ * Z).trace = 0 := by
    rw [trace_mul_comm]
    linear_combination hA / 2 + (hB.resolve_left Complex.I_ne_zero) / 2
  have hZ0 : Z = 0 := by
    open scoped ComplexOrder in exact trace_conjTranspose_mul_self_eq_zero_iff.1 h0
  rw [hZ, map_sub, sub_eq_zero, hη] at hZ0
  exact hZ0 ▸ y.2

end Compact

end LowDimensionalTopology.Complexification
