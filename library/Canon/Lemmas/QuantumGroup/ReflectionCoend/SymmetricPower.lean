/-
The tensor powers of the vector representation of GL_N and the quantum plane.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.GlVector
import Canon.Lemmas.QuantumGroup.LusztigRep.Quotient
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEquivariant
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusVertexValues
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Plane

/-!
# The symmetric powers of the vector representation of `GL_N`

The quantum group of `GL_N` acts on the quantum plane through a homomorphism to the convolution
algebra.  The products of the vectors of a tensor in the plane are equivariant and keep the weight,
so the degrees of the quantum plane are quotients of the tensor powers of the vector representation.

* `QuantumGroup.ReflectionCoend.vectorPow`, `planeProduct`: the tensor powers and their products.
* `QuantumGroup.ReflectionCoend.symPower`, `symProj`: the symmetric powers and the projection.
-/

open CategoryTheory MonoidalCategory TensorProduct WithConv Coalgebra
open QuantumGroup.QuiverFrobenius QuantumGroup.ReductiveDatum FurtherNotions.ModuliAlgebra
open ChainFactorization

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace QuantumGroup.ReflectionCoend

variable (N : ℕ) (q : ℂˣ)

/-- The tensor powers of the vector representation of `GL_N`. -/
def vectorPow : ℕ → FreeLusztigRep (gl N) ℂ q
  | 0 => 𝟙_ _
  | n + 1 => glVector N q ⊗ vectorPow n

/-- The vectors of `ℂ ^ N` as elements of degree one of the quantum plane. -/
def planeVector : (Fin N → ℂ) →ₗ[ℂ] PlaneAlgebra q N :=
  Fintype.linearCombination ℂ fun a => planeGen q N 0 a.rev

/-- The product of the vectors of a tensor, in the quantum plane. -/
def planeProduct : ∀ n, (vectorPow N q n).obj.V →ₗ[ℂ] PlaneAlgebra q N
  | 0 => (Algebra.linearMap ℂ (PlaneAlgebra q N) : ℂ →ₗ[ℂ] PlaneAlgebra q N)
  | n + 1 => (LinearMap.mul' ℂ (PlaneAlgebra q N) ∘ₗ
      TensorProduct.map (planeVector N q) (planeProduct n) :
        (Fin N → ℂ) ⊗[ℂ] (vectorPow N q n).obj.V →ₗ[ℂ] PlaneAlgebra q N)

variable {N q}

/-- A basis vector is a generator of the quantum plane. -/
theorem planeVector_single (a : Fin N) :
    planeVector N q (Pi.single a 1) = planeGen q N 0 a.rev := by
  simp [planeVector, Fintype.linearCombination_apply_single]

/-- The product of a vector with a tensor. -/
theorem planeProduct_tmul (n : ℕ) (v : Fin N → ℂ) (w : (vectorPow N q n).obj.V) :
    planeProduct N q (n + 1) (v ⊗ₜ[ℂ] w : (Fin N → ℂ) ⊗[ℂ] (vectorPow N q n).obj.V) =
      planeVector N q v * planeProduct N q n w :=
  rfl

section Action

/-- The coefficients of the vector representation exchange with each other. -/
theorem exch_rowCoeff (A : Type*) [Ring A] [Algebra ℂ A] :
    Exch (rMat q N) (rMat q⁻¹ N) (rowCoeff A (vectorRep N q)) (colCoeff A (dualVectorRep N q))
      (rowCoeff A (vectorRep N q)) (colCoeff A (dualVectorRep N q)) := by
  have h := (isExchangeFamily_coeff (fun _ : Unit => N) q () A).exch_self ()
  rwa [vertexRep_self, dualVertexRep_self] at h

variable (N q) in
/-- The column of the generators of the quantum plane, as constants on the quantum group. -/
def planeColumn : Matrix (Fin N) (Fin 1)
    (WithConv (RestrictedUq (gl N).latticeDatum ℂ q →ₗ[ℂ] PlaneAlgebra q N)) :=
  Matrix.of fun a _ => constHom (planeGen q N 0 a.rev)

/-- The relations of the column of generators. -/
theorem planeColumn_exchange : rMat q N * legTwo N (planeColumn N q) * legOne (planeColumn N q) 1 =
    legOne (planeColumn N q) N * legTwo 1 (planeColumn N q) * rMat21 q 1 := by
  have hz : ∀ i j : Fin N, i < j → planeGen q N 0 j.rev * planeGen q N 0 i.rev =
      (q : ℂ) • (planeGen q N 0 i.rev * planeGen q N 0 j.rev) := fun i j hij =>
    isPlane_planeGen q _ _ (Fin.rev_lt_rev.2 hij)
  refine Matrix.ext fun ⟨i, j⟩ ⟨a, b⟩ => ?_
  obtain rfl := Fin.eq_zero a
  obtain rfl := Fin.eq_zero b
  have h21 : (rMat21 q 1 : Matrix _ _ (WithConv (RestrictedUq (gl N).latticeDatum ℂ q →ₗ[ℂ]
      PlaneAlgebra q N))) = (q : ℂ) • 1 := by
    rw [← rMat_one_eq q]
    exact Matrix.ext fun ⟨i, j⟩ ⟨a, b⟩ => by
      rw [Subsingleton.elim i j, Subsingleton.elim a b]
      rfl
  rw [Matrix.mul_assoc, rMat_mul_apply, legTwo_mul_legOne_apply, legTwo_mul_legOne_apply, h21,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, legOne_mul_legTwo_apply]
  simp only [planeColumn, Matrix.of_apply, ← map_mul, ← map_smul, ← map_add]
  congr 1
  rcases lt_trichotomy i j with h | rfl | h
  · simp [glRDiag, glROff, h.ne, h.not_gt, hz _ _ h]
  · simp [glRDiag, glROff]
  · have hq : (q : ℂ) * (q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ q.ne_zero
    simp only [glRDiag, glROff, h.ne', h, hz _ _ h, if_true, if_false, one_smul,
      Units.val_inv_eq_inv_val]
    linear_combination (norm := module) -hq • (planeGen q N 0 j.rev * planeGen q N 0 i.rev)

/-- The moved column of generators satisfies the relations of the quantum plane. -/
theorem isPlane_moved : IsPlane q (Matrix.of fun (_ : Fin 1) j =>
    (rowCoeff (PlaneAlgebra q N) (vectorRep N q) * planeColumn N q) j.rev 0) := fun j l hjl => by
  have h := exchange_gauge planeColumn_exchange (exch_rowCoeff (PlaneAlgebra q N)) (exch_one 1)
    (fun i j a b => ?_) (fun i j a b => commute_constHom_rowCoeff _ _ a b) fun i j a b => ?_
  · have h' := exch_same_col h (Fin.rev_lt_rev.2 hjl) 0
    rwa [Matrix.mul_one] at h'
  all_goals
    obtain rfl := Subsingleton.elim a b
    rw [Matrix.one_apply_eq]
    exact Commute.one_right _

/-- The action of the quantum group on the quantum plane, as a homomorphism to the convolution
algebra. -/
def planeAct : PlaneAlgebra q N →ₐ[ℂ]
    WithConv (RestrictedUq (gl N).latticeDatum ℂ q →ₗ[ℂ] PlaneAlgebra q N) :=
  planeLift _ isPlane_moved

/-- The action on the elements of degree one is the vector representation. -/
theorem planeAct_vector (v : Fin N → ℂ) (u : RestrictedUq (gl N).latticeDatum ℂ q) :
    (planeAct (planeVector N q v)).ofConv u = planeVector N q ((vectorRep N q u).mulVec v) := by
  have hgen (a : Fin N) : (planeAct (planeGen q N 0 a.rev)).ofConv u =
      ∑ l, vectorRep N q u l a • planeGen q N 0 l.rev := by
    rw [planeAct, planeLift_gen, Matrix.of_apply, Fin.rev_rev, Matrix.mul_apply, ofConv_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [rowCoeff_apply, planeColumn, Matrix.of_apply, formHom_mul_constHom]
    rfl
  simp only [planeVector, Fintype.linearCombination_apply, map_sum, map_smul, ofConv_sum,
    ofConv_smul, LinearMap.sum_apply, LinearMap.smul_apply, hgen, Matrix.mulVec, dotProduct,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The product of the vectors of a tensor is equivariant. -/
theorem planeAct_planeProduct (n : ℕ) (w : (vectorPow N q n).obj.V)
    (u : RestrictedUq (gl N).latticeDatum ℂ q) :
    (planeAct (planeProduct N q n w)).ofConv u =
      planeProduct N q n ((vectorPow N q n).obj.ρ u w) := by
  induction n generalizing u with
  | zero =>
    change (planeAct (algebraMap ℂ (PlaneAlgebra q N) w)).ofConv u =
      algebraMap ℂ _ ((LusztigRep.trivial (gl N) ℂ q).ρ u w)
    rw [AlgHom.commutes, trivial_rho_apply]
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  | succ n ih =>
    change (Fin N → ℂ) ⊗[ℂ] (vectorPow N q n).obj.V at w
    induction w with
    | zero => simp
    | add x y hx hy => simp only [map_add, ofConv_add, LinearMap.add_apply, hx, hy]
    | tmul v w =>
      have e := (LinearMap.congr_fun
        (tensorObj_rho_apply (glVectorObj N q) (vectorPow N q n).obj u) (v ⊗ₜ[ℂ] w)).trans
        (LinearMap.sum_apply _ _ _)
      rw [planeProduct_tmul, map_mul, (ℛ ℂ u).convMul_apply]
      refine .trans ?_ (congrArg (LinearMap.mul' ℂ (PlaneAlgebra q N) ∘ₗ
        TensorProduct.map (planeVector N q) (planeProduct N q n)) e).symm
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [planeAct_vector, ih]
      rfl

end Action

section Weight

variable (q) in
/-- The part of the quantum plane in which the vector `e_a` occurs `x a` times. -/
def planePart (x : Fin N → ℤ) : Submodule ℂ (PlaneAlgebra q N) :=
  (Finsupp.supported ℂ ℂ {m : Fin N → ℕ | ∀ a, (m a.rev : ℤ) = x a}).comap (planeCoord q)

/-- A generator raises the number of occurrences of its vector. -/
theorem gen_mul_mem_planePart (a : Fin N) {x : Fin N → ℤ} {f : PlaneAlgebra q N}
    (hf : f ∈ planePart q x) : planeGen q N 0 a.rev * f ∈ planePart q (Pi.single a 1 + x) := by
  rw [planePart, Submodule.mem_comap, Finsupp.supported_eq_span_single] at hf
  rw [planePart, Submodule.mem_comap, planeCoord_gen_mul]
  generalize planeCoord q f = g at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, hm, rfl⟩ := hg
    rw [planeOp_single]
    refine Finsupp.single_mem_supported _ _ fun b => ?_
    rw [Pi.add_apply, Pi.add_apply, ← hm b]
    by_cases h : b = a
    · subst h
      simp [add_comm]
    · simp [h]
  | zero => simp
  | add g g' _ _ hg hg' => rw [map_add]; exact add_mem hg hg'
  | smul c g _ hg => rw [map_smul]; exact Submodule.smul_mem _ c hg

/-- The product of the vectors of a tensor has the weight of the tensor. -/
theorem planeProduct_mem (n : ℕ) {x : Fin N → ℤ} {w : (vectorPow N q n).obj.V}
    (hw : w ∈ (vectorPow N q n).obj.weight x) : planeProduct N q n w ∈ planePart q x := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 0
    · subst h
      obtain ⟨c, hc⟩ : ∃ c : ℂ, planeProduct N q 0 w = c • (1 : PlaneAlgebra q N) :=
        ⟨w, Algebra.algebraMap_eq_smul_one (R := ℂ) _⟩
      rw [hc, planePart, Submodule.mem_comap, map_smul, planeCoord_one]
      exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ fun a => by simp)
    · have hw' : w ∈ singleDegree ℂ ℂ (0 : Fin N → ℤ) x := hw
      rw [singleDegree_of_ne _ _ h, Submodule.mem_bot] at hw'
      rw [hw', map_zero]
      exact zero_mem _
  | succ n ih =>
    refine Submodule.tensorGrading_induction (P := (glVectorObj N q).weight)
      (Q := (vectorPow N q n).obj.weight) (p := fun t => planeProduct N q (n + 1) t ∈ planePart q x)
      ?_ ?_ (fun _ _ h h' => ?_) (fun c _ h => ?_) hw
    · rw [map_zero]
      exact zero_mem _
    · rintro y z rfl v hv w hw
      change planeVector N q v * planeProduct N q n w ∈ _
      rw [planeVector, Fintype.linearCombination_apply, Finset.sum_mul]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [smul_mul_assoc]
      by_cases h : (Pi.single a 1 : Fin N → ℤ) = y
      · exact Submodule.smul_mem _ _ (h ▸ gen_mul_mem_planePart a (ih hw))
      · rw [hv a h, zero_smul]
        exact zero_mem _
    · rw [map_add]
      exact add_mem h h'
    · rw [map_smul]
      exact Submodule.smul_mem _ c h

/-- The product of a tensor of weight `x` has no monomial of another weight. -/
theorem planeCoord_planeProduct_eq_zero {n : ℕ} {x : Fin N → ℤ} {w : (vectorPow N q n).obj.V}
    (hw : w ∈ (vectorPow N q n).obj.weight x) {m : Fin N → ℕ} (hm : ¬ ∀ a, (m a.rev : ℤ) = x a) :
    planeCoord q (planeProduct N q n w) m = 0 := by
  by_contra h
  exact hm ((Finsupp.mem_supported ℂ _).1 (planeProduct_mem n hw) (Finsupp.mem_support_iff.2 h))

/-- The components of a tensor whose product is zero have the product zero. -/
theorem planeProduct_proj_eq_zero {n : ℕ} {w : (vectorPow N q n).obj.V}
    (hw : planeProduct N q n w = 0) (x : Fin N → ℤ) :
    planeProduct N q n ((vectorPow N q n).obj.proj x w) = 0 := by
  refine (planeEquiv q).injective (Finsupp.ext fun m => ?_)
  rw [planeEquiv_apply, map_zero, Finsupp.zero_apply]
  by_cases hm : ∀ a, (m a.rev : ℤ) = x a
  · have h : Finsupp.lapply m ∘ₗ planeCoord q ∘ₗ planeProduct N q n ∘ₗ
        (vectorPow N q n).obj.proj x = Finsupp.lapply m ∘ₗ planeCoord q ∘ₗ planeProduct N q n := by
      refine LusztigRep.linearMap_ext _ fun y v hv => ?_
      rcases eq_or_ne y x with rfl | hy
      · simp only [LinearMap.comp_apply, LusztigRep.proj_of_mem _ hv]
      · simp only [LinearMap.comp_apply, LusztigRep.proj_of_mem_of_ne _ hv hy, map_zero]
        exact (planeCoord_planeProduct_eq_zero hv fun h =>
          hy (funext fun a => (h a).symm.trans (hm a))).symm
    refine (LinearMap.congr_fun h w).trans ?_
    simp [hw]
  · exact planeCoord_planeProduct_eq_zero (LusztigRep.proj_mem _ x w) hm

end Weight

section Quotient

variable (N q)

/-- The symmetric power of the vector representation of `GL_N` in the quantum plane. -/
abbrev symPowerObj (n : ℕ) : LusztigRep (gl N) ℂ q :=
  (vectorPow N q n).obj.quotient (LinearMap.ker (planeProduct N q n))
    (fun a v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← planeAct_planeProduct, hv, map_zero]
      rfl)
    fun x v hv => planeProduct_proj_eq_zero hv x

/-- The symmetric power, with its finiteness. -/
abbrev symPower (n : ℕ) : FreeLusztigRep (gl N) ℂ q :=
  ⟨symPowerObj N q n,
    inferInstanceAs
      (Module.Finite ℂ ((vectorPow N q n).obj.V ⧸ LinearMap.ker (planeProduct N q n))),
    Module.Free.of_divisionRing ℂ
      ((vectorPow N q n).obj.V ⧸ LinearMap.ker (planeProduct N q n))⟩

/-- The projection to the symmetric power. -/
def symProj (n : ℕ) : vectorPow N q n ⟶ symPower N q n :=
  ObjectProperty.homMk ⟨(LinearMap.ker (planeProduct N q n)).mkQ, fun _ => rfl,
    fun _ v hv => ⟨v, hv, rfl⟩⟩

/-- The symmetric power as a part of the quantum plane. -/
def symProduct (n : ℕ) : (symPowerObj N q n).V →ₗ[ℂ] PlaneAlgebra q N :=
  (LinearMap.ker (planeProduct N q n)).liftQ (planeProduct N q n) le_rfl

/-- The symmetric power lies in the quantum plane. -/
theorem symProduct_injective (n : ℕ) : Function.Injective (symProduct N q n) :=
  LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)

end Quotient

end QuantumGroup.ReflectionCoend
