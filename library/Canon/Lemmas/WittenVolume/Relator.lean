/-
The product of the commutators on tuples of a matrix group and its derivative.
-/
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Canon.Lemmas.SymplecticVolume.CupMatrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The relator of a surface group and its derivative

For a group `G` embedded in a normed algebra by `ι`, the derivative at `0` of a perturbation of
an element, read on the right, obeys the rules of a crossed homomorphism.  At a tuple `x` the
derivative of the product of the commutators along `v ↦ (e (v i) x i)` is therefore the matrix
`SymplecticVolume.coboundary₁` of the adjoint matrices of the entries.

## Main definitions

* `WittenVolume.relator`: the product of the first commutators of a tuple.
* `WittenVolume.adMatrix`: the matrix of the adjoint action in a basis of the Lie algebra.

## Main statements

* `WittenVolume.hasRightDeriv_relator`: the derivative of the relator.
-/

open Matrix Filter Topology NormedSpace

namespace WittenVolume

variable {G : Type*} [Group G] {g : ℕ}

/-- The commutator of a handle of a tuple. -/
def handle (x : Fin g × Fin 2 → G) (i : Fin g) : G :=
  x (i, 0) * x (i, 1) * (x (i, 0))⁻¹ * (x (i, 1))⁻¹

/-- The product of the commutators of the first `k` handles of a tuple. -/
def relator (x : Fin g × Fin 2 → G) (k : ℕ) : G :=
  ((List.ofFn (handle x)).take k).prod

/-- The empty product of commutators is `1`. -/
theorem relator_zero (x : Fin g × Fin 2 → G) : relator x 0 = 1 := by
  simp [relator]

/-- The next product of commutators. -/
theorem relator_succ (x : Fin g × Fin 2 → G) (i : Fin g) :
    relator x (i + 1) = relator x i * handle x i := by
  rw [relator, relator, List.take_succ_eq_append_getElem (by simp), List.prod_append]
  simp

/-- Conjugating a tuple conjugates the relator. -/
theorem relator_conj (x : Fin g × Fin 2 → G) (p : G) (k : ℕ) :
    relator (fun j => p * x j * p⁻¹) k = p * relator x k * p⁻¹ := by
  have h : handle (fun j => p * x j * p⁻¹) = MulAut.conj p ∘ handle x := by
    funext i
    simp [handle, mul_assoc]
  rw [relator, relator, h, ← List.map_ofFn, ← List.map_take, ← map_list_prod, MulAut.conj_apply]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (ι : G →* 𝔸)

/-- Conjugation by an element of the group, on the algebra. -/
noncomputable def conjCLM (p : G) : 𝔸 →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.mul ℝ 𝔸 (ι p)).comp ((ContinuousLinearMap.mul ℝ 𝔸).flip (ι p⁻¹))

/-- The value of conjugation. -/
theorem conjCLM_apply (p : G) (X : 𝔸) : conjCLM ι p X = ι p * X * ι p⁻¹ := by
  simp [conjCLM, mul_assoc]

/-- The map `h` has at `0` the derivative `Φ` read on the right of `h 0`. -/
def HasRightDeriv (h : E → G) (Φ : E →L[ℝ] 𝔸) : Prop :=
  HasFDerivAt (fun v => ι (h v)) (((ContinuousLinearMap.mul ℝ 𝔸).flip (ι (h 0))).comp Φ) 0

variable {ι}

/-- The derivative of a constant is `0`. -/
theorem HasRightDeriv.const (p : G) : HasRightDeriv ι (fun _ : E => p) 0 := by
  simpa [HasRightDeriv] using hasFDerivAt_const (ι p) (0 : E)

/-- The derivative of a product is that of a crossed homomorphism. -/
theorem HasRightDeriv.mul {h k : E → G} {Φ Ψ : E →L[ℝ] 𝔸} (hh : HasRightDeriv ι h Φ)
    (hk : HasRightDeriv ι k Ψ) :
    HasRightDeriv ι (fun v => h v * k v) (Φ + (conjCLM ι (h 0)).comp Ψ) := by
  have h' := HasFDerivAt.mul' hh hk
  refine HasFDerivAt.congr_fderiv
    (h'.congr_of_eventuallyEq (Eventually.of_forall fun v => map_mul ι _ _)) ?_
  ext X
  have e : ι (h 0)⁻¹ * ι (h 0) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  simp [conjCLM_apply, map_mul, mul_assoc, ← mul_assoc (ι (h 0)⁻¹), e, add_comm]

/-- Derivatives read on the right are unique. -/
theorem HasRightDeriv.unique {h : E → G} {Φ Ψ : E →L[ℝ] 𝔸} (h₁ : HasRightDeriv ι h Φ)
    (h₂ : HasRightDeriv ι h Ψ) : Φ = Ψ := by
  ext X
  have h' := congrArg (fun L => L X * ι (h 0)⁻¹) (HasFDerivAt.unique h₁ h₂)
  simpa [mul_assoc, ← map_mul] using h'

/-- The derivative of an inverse. -/
theorem HasRightDeriv.inv [CompleteSpace 𝔸] {h : E → G} {Φ : E →L[ℝ] 𝔸}
    (hh : HasRightDeriv ι h Φ) :
    HasRightDeriv ι (fun v => (h v)⁻¹) (-(conjCLM ι (h 0)⁻¹).comp Φ) := by
  let u : 𝔸ˣ := Units.map ι (toUnits (h 0))
  have hu : (u : 𝔸) = ι (h 0) := rfl
  have hui : ((u⁻¹ : 𝔸ˣ) : 𝔸) = ι (h 0)⁻¹ := rfl
  have hd := (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u :
    HasFDerivAt Ring.inverse _ (ι (h 0))).comp (0 : E) hh
  refine HasFDerivAt.congr_fderiv (hd.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)) ?_
  · exact (Ring.inverse_unit (Units.map ι (toUnits (h v)))).symm
  · ext X
    simp [conjCLM_apply, hui, mul_assoc]

variable [FiniteDimensional ℝ 𝔸] {ν : Type*} [Fintype ν] [DecidableEq ν]
  {𝔤 : Submodule ℝ 𝔸}

omit [FiniteDimensional ℝ 𝔸] in
/-- The Lie algebra is stable under conjugation by the group. -/
theorem conjCLM_mem (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    [CompleteSpace 𝔸] (p : G) {X : 𝔸} (hX : X ∈ 𝔤) : conjCLM ι p X ∈ 𝔤 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [h𝔤] at hX ⊢
  intro t
  let u : 𝔸ˣ := Units.map ι (toUnits p)
  have : t • conjCLM ι p X = (u : 𝔸) * (t • X) * ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
    rw [conjCLM_apply]
    simp [u]
  rw [this, exp_units_conj]
  exact mul_mem (mul_mem ⟨p, rfl⟩ (hX t)) ⟨p⁻¹, rfl⟩

variable (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  (bs : Module.Basis ν ℝ 𝔤)

/-- The adjoint action of an element on the Lie algebra. -/
noncomputable def adLin [CompleteSpace 𝔸] (p : G) : 𝔤 →ₗ[ℝ] 𝔤 :=
  ((conjCLM ι p).toLinearMap.domRestrict 𝔤).codRestrict 𝔤 fun X => conjCLM_mem h𝔤 p X.2

/-- The matrix of the adjoint action in a basis of the Lie algebra. -/
noncomputable def adMatrix [CompleteSpace 𝔸] (p : G) : Matrix ν ν ℝ :=
  LinearMap.toMatrix bs bs (adLin h𝔤 p)

/-- The coordinates, as a continuous linear map to the algebra. -/
noncomputable def ofCoordCLM : (ν → ℝ) →L[ℝ] 𝔸 :=
  LinearMap.toContinuousLinearMap (𝔤.subtype ∘ₗ bs.equivFun.symm.toLinearMap)

omit [FiniteDimensional ℝ 𝔸] in
/-- Conjugation in coordinates is the adjoint matrix. -/
theorem conjCLM_ofCoord [CompleteSpace 𝔸] (p : G) (v : ν → ℝ) :
    conjCLM ι p (ofCoordCLM bs v) = ofCoordCLM bs (adMatrix h𝔤 bs p *ᵥ v) := by
  have h : bs.equivFun (adLin h𝔤 p (bs.equivFun.symm v)) = adMatrix h𝔤 bs p *ᵥ v := by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply bs.equivFun v]
    exact (LinearMap.toMatrix_mulVec_repr bs bs (adLin h𝔤 p) _).symm
  simp only [ofCoordCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [← h, LinearEquiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ 𝔸] in
/-- The adjoint matrices multiply. -/
theorem adMatrix_mul [CompleteSpace 𝔸] (p q : G) :
    adMatrix h𝔤 bs (p * q) = adMatrix h𝔤 bs p * adMatrix h𝔤 bs q := by
  rw [adMatrix, adMatrix, adMatrix, ← LinearMap.toMatrix_comp]
  congr 1
  refine LinearMap.ext fun X => Subtype.ext ?_
  show conjCLM ι (p * q) (X : 𝔸) = conjCLM ι p (conjCLM ι q (X : 𝔸))
  simp [conjCLM_apply, map_mul, mul_assoc]

omit [FiniteDimensional ℝ 𝔸] in
/-- The adjoint matrix of `1`. -/
theorem adMatrix_one [CompleteSpace 𝔸] : adMatrix h𝔤 bs 1 = 1 := by
  rw [adMatrix, show adLin h𝔤 (1 : G) = LinearMap.id from ?_, LinearMap.toMatrix_id]
  refine LinearMap.ext fun X => Subtype.ext ?_
  show conjCLM ι (1 : G) (X : 𝔸) = X
  simp [conjCLM_apply]

variable (hO : ∀ p, adMatrix h𝔤 bs p * (adMatrix h𝔤 bs p)ᵀ = 1)
include hO

/-- The adjoint matrix of an inverse is the transpose. -/
theorem adMatrix_inv [CompleteSpace 𝔸] (p : G) :
    adMatrix h𝔤 bs p⁻¹ = (adMatrix h𝔤 bs p)ᵀ := by
  have h : adMatrix h𝔤 bs p⁻¹ * adMatrix h𝔤 bs p = 1 := by
    rw [← adMatrix_mul, inv_mul_cancel, adMatrix_one]
  exact (left_inv_eq_right_inv h (hO p))

/-- The adjoint matrices of the prefixes of the relator are the prefixes of the adjoint
matrices. -/
theorem adMatrix_relator [CompleteSpace 𝔸] (x : Fin g × Fin 2 → G) {k : ℕ} (hk : k ≤ g) :
    adMatrix h𝔤 bs (relator x k) =
      SymplecticVolume.prefixProd (fun j => adMatrix h𝔤 bs (x j)) k := by
  induction k with
  | zero => rw [relator_zero, adMatrix_one, SymplecticVolume.prefixProd_zero]
  | succ k ih =>
    have hk' : k < g := hk
    rw [show k + 1 = ((⟨k, hk'⟩ : Fin g) : ℕ) + 1 from rfl, relator_succ,
      SymplecticVolume.prefixProd_succ, adMatrix_mul]
    congr 1
    · exact ih hk'.le
    · simp [handle, SymplecticVolume.handleComm, SymplecticVolume.handleConj, adMatrix_mul,
        adMatrix_inv h𝔤 bs hO]

/-- **The derivative of the relator.**  Along a family of tuples whose entries have right
derivatives at `0` with coordinates `D j`, the relator has the right derivative whose coordinates
are given by the matrix `SymplecticVolume.coboundary₁` of the adjoint matrices. -/
theorem hasRightDeriv_relator [CompleteSpace 𝔸] {h : Fin g × Fin 2 → E → G}
    (D : Fin g × Fin 2 → E →L[ℝ] (ν → ℝ))
    (hh : ∀ j, HasRightDeriv ι (h j) ((ofCoordCLM bs).comp (D j))) :
    ∃ Φ : E →L[ℝ] 𝔸, HasRightDeriv ι (fun v => relator (fun j => h j v) g) Φ ∧
      ∀ X, Φ X = ofCoordCLM bs (SymplecticVolume.coboundary₁
        (fun j => adMatrix h𝔤 bs (h j 0)) *ᵥ fun p => D p.1 X p.2) := by
  set a := fun j => adMatrix h𝔤 bs (h j 0) with ha
  have key : ∀ k ≤ g, ∃ Φ : E →L[ℝ] 𝔸, HasRightDeriv ι (fun v => relator (fun j => h j v) k) Φ ∧
      ∀ X, Φ X = ofCoordCLM bs (∑ i ∈ Finset.univ.filter fun i : Fin g => (i : ℕ) < k,
        ∑ y, (SymplecticVolume.prefixProd a i * SymplecticVolume.handleDeriv a i y) *ᵥ
          D (i, y) X) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, by simpa [relator_zero] using HasRightDeriv.const (1 : G), by simp⟩
    | succ k ih =>
      have hk' : k < g := hk
      obtain ⟨Φ, hΦ, hΦX⟩ := ih hk'.le
      set i : Fin g := ⟨k, hk'⟩
      have hH := (((hh (i, 0)).mul (hh (i, 1))).mul (hh (i, 0)).inv).mul (hh (i, 1)).inv
      refine ⟨_, (show (fun v => relator (fun j => h j v) (k + 1)) = fun v =>
        relator (fun j => h j v) k * handle (fun j => h j v) i from funext fun v =>
          relator_succ (fun j => h j v) i) ▸ hΦ.mul hH, fun X => ?_⟩
      rw [show (Finset.univ.filter fun j : Fin g => (j : ℕ) < k + 1) =
        insert i (Finset.univ.filter fun j : Fin g => (j : ℕ) < k) from ?_,
        Finset.sum_insert (by simp [i]), map_add]
      · rw [_root_.add_apply, hΦX, add_comm]
        congr 1
        simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
          _root_.neg_apply, conjCLM_ofCoord h𝔤 bs, ← map_add, ← map_neg,
          adMatrix_relator h𝔤 bs hO _ hk'.le, adMatrix_mul, adMatrix_inv h𝔤 bs hO]
        congr 1
        simp [SymplecticVolume.handleDeriv, SymplecticVolume.handleComm,
          SymplecticVolume.handleConj, a, i, Fin.sum_univ_two, mulVec_add, mulVec_neg,
          Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mul_assoc]
        abel
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
        omega
  obtain ⟨Φ, hΦ, hΦX⟩ := key g le_rfl
  refine ⟨Φ, hΦ, fun X => (hΦX X).trans (congrArg _ ?_)⟩
  funext c
  rw [Finset.filter_true_of_mem fun j _ => j.2]
  simp only [Finset.sum_apply, mulVec, dotProduct, SymplecticVolume.coboundary₁, of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

end WittenVolume
