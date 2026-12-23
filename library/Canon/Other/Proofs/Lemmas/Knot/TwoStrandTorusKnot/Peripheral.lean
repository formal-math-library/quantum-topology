import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Group
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.JSJ
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The peripheral torus of `T(2, 2n + 1)`

For `n ≥ 1` the group of the complement has a central element other than `1` and is not
commutative, and the boundary torus of a tube is π₁-injective. Otherwise a power of the meridian
would be a power of the central class `α ^ 2`, of finite order in the representations
`α ↦ (X 1; -(1 + X²) -X)`, `β ↦ diag (ω, ω⁻¹)`, so the trace of the meridian would be constant in
`X`; but it differs at `X = i` and `X = -i`.

## Main results

* `Canon.TwoStrandTorusKnot.exists_central_nonabelian`
* `Canon.TwoStrandTorusKnot.injective_map_torusInCompl`
-/

noncomputable section

open Set Topology Function Filter
open scoped MatrixGroups Real

namespace Canon

/-- A matrix of determinant one and finite order has trace `a + a⁻¹` for a root of unity `a`. -/
theorem exists_trace_eq_of_pow_eq_one {M : SL(2, ℂ)} {k : ℕ} (h : M ^ k = 1) :
    ∃ a : ℂ, a ^ k = 1 ∧ M 0 0 + M 1 1 = a + a⁻¹ := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_eq_mul_self ((M 0 0 + M 1 1) ^ 2 - 4)
  set l : ℂ := (M 0 0 + M 1 1 + a) / 2 with hl
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  have hroot : l * l - (M 0 0 + M 1 1) * l + 1 = 0 := by
    rw [hl]; linear_combination (-1 / 4 : ℂ) * ha
  have hl0 : l ≠ 0 := fun h0 => by simp [h0] at hroot
  refine ⟨l, ?_, ?_⟩
  · obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2
      (show ((M : Matrix (Fin 2) (Fin 2) ℂ) - l • 1).det = 0 by
        rw [Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, mul_zero,
          sub_zero]
        linear_combination hdet + hroot)
    rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hMv
    have hpow : ∀ j : ℕ, ((M ^ j : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = l ^ j • v := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hMv,
          Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    have := hpow k
    rw [h, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact mul_right_cancel₀ hi (by simpa using (congrFun this i).symm)
  · field_simp
    linear_combination -hroot

namespace TwoStrandTorusKnot

open SphereThree Polynomial

variable {n : ℕ}

theorem standardTubeMap_I_mem (n : ℕ) :
    standardTubeMap (1, Complex.I) ∈ innerSet n ∩ outerSet n := by
  refine mem_inter_iff.2 ?_
  rw [knotForm_standardTubeMap, Complex.mem_slitPlane_iff]
  left
  simp only [Circle.coe_one, map_one, one_pow, mul_one, Complex.I_sq, mul_neg_one, neg_neg,
    Complex.ofReal_re, Complex.normSq_I]
  exact pow_pos (inv_pos.2 (Real.sqrt_pos.2 (by norm_num))) _

/-- A point where the two tori meet, on the torus of the knot. -/
def basePoint (n : ℕ) : Complement n :=
  ⟨standardTubeMap (1, Complex.I),
    innerSet_union_outerSet n ▸ Or.inl (standardTubeMap_I_mem n).1⟩

theorem basePoint_mem (n : ℕ) : (basePoint n).1 ∈ innerSet n ∩ outerSet n :=
  standardTubeMap_I_mem n

/-- The root of unity `exp (π i / 2b)` for `b = 2n + 1`. -/
def zeta (n : ℕ) : ℂ := Complex.exp (((π / (2 * (2 * n + 1)) : ℝ) : ℂ) * Complex.I)

theorem zeta_ne_zero (n : ℕ) : zeta n ≠ 0 := Complex.exp_ne_zero _

theorem zeta_pow (n : ℕ) : zeta n ^ (2 * n + 1) = Complex.I := by
  rw [zeta, ← Complex.exp_nat_mul, show ((2 * n + 1 : ℕ) : ℂ) *
    (((π / (2 * (2 * n + 1)) : ℝ) : ℂ) * Complex.I) = ((π / 2 : ℝ) : ℂ) * Complex.I by
      push_cast
      field_simp [show (2 * (n : ℂ) + 1) ≠ 0 by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)]]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem zeta_add_inv_ne_zero (hn : 1 ≤ n) : zeta n + (zeta n)⁻¹ ≠ 0 := by
  intro h
  have hcos : (0 : ℝ) < Real.cos (π / (2 * (2 * n + 1))) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_pos, div_pos Real.pi_pos (show (0 : ℝ) < 2 * (2 * n + 1) by positivity)]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
  have := congrArg Complex.re h
  rw [zeta, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.add_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.zero_re] at this
  linarith

/-- The matrix that `α` is sent to. -/
def innerMatrix : SL(2, ℂ[X]) :=
  ⟨!![X, 1; -(1 + X ^ 2), -X], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The matrix that `β` is sent to. -/
def outerMatrix (n : ℕ) : SL(2, ℂ[X]) :=
  ⟨!![C (zeta n ^ 2), 0; 0, C (zeta n ^ 2)⁻¹], by
    rw [Matrix.det_fin_two_of, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero n))]
    simp⟩

theorem matrix_relation (n : ℕ) : innerMatrix ^ 2 = outerMatrix n ^ (2 * n + 1) := by
  have hB : ∀ k : ℕ, ((outerMatrix n ^ k : SL(2, ℂ[X])) : Matrix (Fin 2) (Fin 2) ℂ[X]) =
      !![C ((zeta n ^ 2) ^ k), 0; 0, C ((zeta n ^ 2)⁻¹ ^ k)] := fun k => by
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      show _ * !![C (zeta n ^ 2), 0; 0, C (zeta n ^ 2)⁻¹] = _
      rw [Matrix.mul_fin_two]
      simp [pow_succ]
  have h2 : (zeta n ^ 2) ^ (2 * n + 1) = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow, Complex.I_sq]
  refine Subtype.ext ?_
  rw [hB, inv_pow, h2, pow_two, Matrix.SpecialLinearGroup.coe_mul]
  show !![X, 1; -(1 + X ^ 2), -X] * !![X, 1; -(1 + X ^ 2), -X] = _
  rw [Matrix.mul_fin_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [← sq]
  ring

theorem innerMatrix_pow_four : innerMatrix ^ 4 = 1 := by
  refine Subtype.ext ?_
  show _ = (1 : Matrix (Fin 2) (Fin 2) ℂ[X])
  rw [show innerMatrix ^ 4 = innerMatrix * innerMatrix * (innerMatrix * innerMatrix) by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc],
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  show !![X, 1; -(1 + X ^ 2), -X] * !![X, 1; -(1 + X ^ 2), -X] *
    (!![X, 1; -(1 + X ^ 2), -X] * !![X, 1; -(1 + X ^ 2), -X]) = _
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The degree of a class: `α ↦ 2n + 1`, `β ↦ 2`. -/
def degree (x : Complement n) : FundamentalGroup (Complement n) x →* Multiplicative ℤ :=
  toGroup (a := Multiplicative.ofAdd (2 * (n : ℤ) + 1)) (b := Multiplicative.ofAdd 2)
    (by rw [← ofAdd_nsmul, ← ofAdd_nsmul]; congr 1; simp; ring) x

/-- The one-parameter family of representations. -/
def matrixRep (x : Complement n) : FundamentalGroup (Complement n) x →* SL(2, ℂ[X]) :=
  toGroup (matrix_relation n) x

variable {x : Complement n} (hx : x.1 ∈ innerSet n ∩ outerSet n)

include hx in
/-- At `X = ± i` the representation is triangular and given by the degree. -/
theorem matrixRep_eval {c : ℂ} (hc : c = 1 ∨ c = -1) (g : FundamentalGroup (Complement n) x) :
    Matrix.SpecialLinearGroup.map (evalRingHom (c * Complex.I)) (matrixRep x g) 1 0 = 0 ∧
    Matrix.SpecialLinearGroup.map (evalRingHom (c * Complex.I)) (matrixRep x g) 0 0 =
      (c * zeta n) ^ (degree x g).toAdd := by
  have hx' := hx
  have hcz : c * zeta n ≠ 0 := mul_ne_zero (by rcases hc with rfl | rfl <;> norm_num)
    (zeta_ne_zero n)
  have hcb : c ^ (2 * n + 1) = c ∧ c ^ 2 = 1 := by
    rcases hc with rfl | rfl <;> simp [Odd.neg_pow (show Odd (2 * n + 1) from ⟨n, rfl⟩)]
  have hmap : ∀ (M : SL(2, ℂ[X])) i j,
      Matrix.SpecialLinearGroup.map (evalRingHom (c * Complex.I)) M i j =
        (M i j).eval (c * Complex.I) := fun _ _ _ => rfl
  have hg : g ∈ Subgroup.closure {innerGen hx', outerGen hx'} := by
    rw [closure_generators hx']; trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [matrixRep, degree, toGroup_innerGen, toGroup_innerGen, toAdd_ofAdd,
        show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by simp, zpow_natCast, mul_pow, zeta_pow,
        hcb.1]
      constructor
      · rw [hmap]
        simp [innerMatrix, mul_pow, hcb.2]
      · rw [hmap]
        simp [innerMatrix]
    · rw [matrixRep, degree, toGroup_outerGen, toGroup_outerGen, toAdd_ofAdd,
        zpow_ofNat, mul_pow, hcb.2, one_mul]
      constructor <;> rw [hmap] <;> simp [outerMatrix]
  | one =>
    simp only [map_one, toAdd_one, zpow_zero]
    exact ⟨rfl, rfl⟩
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, map_mul, toAdd_mul, zpow_add₀ hcz]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1,
      ha.2, hb.2]
    simp
  | inv a _ ha =>
    rw [map_inv, map_inv, map_inv, toAdd_inv, zpow_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    set A := Matrix.SpecialLinearGroup.map (evalRingHom (c * Complex.I)) (matrixRep x a)
    have hdet : A 0 0 * A 1 1 = 1 := by
      have := A.2
      rw [Matrix.det_fin_two, ha.1] at this
      simpa using this
    refine ⟨by simp [ha.1], ?_⟩
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [← ha.2]
    exact eq_inv_of_mul_eq_one_right hdet

include hx in
/-- No power of a class of degree `± 1` is a power of `α ^ 2`, apart from `1`. -/
theorem zpow_ne_zpow_of_natAbs_degree (hn : 1 ≤ n) {m : FundamentalGroup (Complement n) x}
    (hm : (degree x m).toAdd.natAbs = 1) {N k : ℤ} (hN : N ≠ 0) :
    m ^ N ≠ (innerGen hx ^ 2) ^ k := by
  intro h
  set R := matrixRep x m
  have hfin : R ^ (2 * N.natAbs) = 1 := by
    have h1 : R ^ (2 * N) = 1 := by
      rw [mul_comm, zpow_mul, ← map_zpow, h, map_zpow, map_pow, matrixRep, toGroup_innerGen _ hx,
        ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        show ((2 : ℕ) : ℤ) * (k * 2) = ((4 : ℕ) : ℤ) * k by push_cast; ring, zpow_mul, zpow_natCast,
        innerMatrix_pow_four, one_zpow]
    rcases Int.natAbs_eq N with e | e
    · rw [e, show (2 : ℤ) * (N.natAbs : ℤ) = ((2 * N.natAbs : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast] at h1
      exact h1
    · rw [e, show (2 : ℤ) * -(N.natAbs : ℤ) = -((2 * N.natAbs : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, inv_eq_one, zpow_natCast] at h1
      exact h1
  -- the trace takes finitely many values, so is constant
  set t : ℂ[X] := R 0 0 + R 1 1
  have hev : ∀ s : ℂ, t.eval s = Matrix.SpecialLinearGroup.map (evalRingHom s) R 0 0 +
      Matrix.SpecialLinearGroup.map (evalRingHom s) R 1 1 := fun s => by
    simp [t, Matrix.SpecialLinearGroup.map_apply_coe]
  have hrange : range (fun s => t.eval s) ⊆
      (fun a : ℂ => a + a⁻¹) '' {a | a ^ (2 * N.natAbs) = 1} := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨a, ha, hat⟩ := exists_trace_eq_of_pow_eq_one
      (M := Matrix.SpecialLinearGroup.map (evalRingHom s) R) (k := 2 * N.natAbs)
      (by rw [← map_pow, hfin, map_one])
    exact ⟨a, ha, hat.symm.trans (hev s).symm⟩
  have hfinite : (range fun s => t.eval s).Finite := by
    refine ((Set.Finite.subset (finite_setOfPred_isRoot (p := (X ^ (2 * N.natAbs) - C 1 : ℂ[X]))
      (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (by simpa using hN)) 1))
      fun a ha => ?_).image _).subset hrange
    simpa [IsRoot.def, sub_eq_zero] using ha
  have hconst : t.eval (1 * Complex.I) = t.eval ((-1) * Complex.I) := by
    by_contra hne
    refine (Set.infinite_univ (α := ℂ)).mono (fun w _ => ?_) hfinite
    have hd : (t - C w).degree ≠ 0 := fun h0 => hne (by
      have := congrArg (fun p : ℂ[X] => p + C w) (eq_C_of_degree_eq_zero h0)
      simp only [sub_add_cancel] at this
      rw [this]
      simp)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨s, by simpa [IsRoot.def, sub_eq_zero] using hs⟩
  -- but not at the triangular points
  have hval : ∀ c : ℂ, c = 1 ∨ c = -1 → t.eval (c * Complex.I) =
      c * zeta n + (c * zeta n)⁻¹ := fun c hc => by
    obtain ⟨h10, h00⟩ := matrixRep_eval hx hc m
    rw [hev]
    set M := Matrix.SpecialLinearGroup.map (evalRingHom (c * Complex.I)) R
    have hdet : M 0 0 * M 1 1 = 1 := by
      have := M.2
      rw [Matrix.det_fin_two, h10] at this
      simpa using this
    rw [eq_inv_of_mul_eq_one_right hdet, h00]
    rcases Int.natAbs_eq (degree x m).toAdd with e | e <;> rw [e, hm]
    · simp
    · simp [add_comm]
  rw [hval 1 (Or.inl rfl), hval (-1) (Or.inr rfl)] at hconst
  refine zeta_add_inv_ne_zero hn ?_
  simp only [one_mul, neg_mul, inv_neg] at hconst
  linear_combination hconst / 2

/-- The group has a central element other than `1` and two elements that do not commute. -/
theorem exists_central_nonabelian (hn : 1 ≤ n) :
    ∃ (x : Complement n) (z g h : FundamentalGroup (Complement n) x),
      z ≠ 1 ∧ Commute z g ∧ Commute z h ∧ ¬Commute g h := by
  have hx := basePoint_mem n
  refine ⟨basePoint n, innerGen hx ^ 2, innerGen hx, outerGen hx, fun h => ?_,
    Commute.pow_self _ _, ?_, fun h => ?_⟩
  · have := congrArg (fun g => (degree (basePoint n) g).toAdd) h
    simp only [map_pow, map_one, degree, toGroup_innerGen, toAdd_pow, toAdd_ofAdd, toAdd_one,
      nsmul_eq_mul] at this
    omega
  · rw [innerGen_sq hx]
    exact Commute.pow_self _ _
  · have h1 := congrArg Subtype.val (h.map (matrixRep (basePoint n))).eq
    simp only [matrixRep, toGroup_innerGen, toGroup_outerGen, Matrix.SpecialLinearGroup.coe_mul]
      at h1
    have h2 := congrFun (congrFun h1 0) 1
    simp [innerMatrix, outerMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h2
    have hz : zeta n ^ 2 = (zeta n ^ 2)⁻¹ := C_injective (by rw [map_pow]; exact h2.symm)
    have h4 : zeta n ^ 4 = 1 := by
      rw [show zeta n ^ 4 = zeta n ^ 2 * zeta n ^ 2 by ring]
      nth_rw 2 [hz]
      exact mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero n))
    rcases mul_eq_zero.1 (show (zeta n ^ 2 - 1) * (zeta n ^ 2 + 1) = 0 by
      linear_combination h4) with h2 | h2
    · have h3 : (zeta n ^ 2) ^ (2 * n + 1) = 1 := by rw [sub_eq_zero.1 h2, one_pow]
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow, Complex.I_sq] at h3
      norm_num at h3
    · refine zeta_add_inv_ne_zero hn ?_
      field_simp [zeta_ne_zero n]
      linear_combination h2

/-- The knot is kept by the circle action. -/
theorem weightedRotation_mem_knot_iff (u : Circle) (y : SphereThree) :
    weightedRotation (2 * n + 1 : ℕ) 2 u y ∈ knot n ↔ y ∈ knot n := by
  simp only [knot, outerWall, innerWall, Set.mem_inter_iff, Set.mem_ofPred_eq,
    knotForm_weightedRotation]
  simp [weightedRotation, Circle.norm_coe]

theorem continuous_weightedRotation (n : ℕ) :
    Continuous fun p : Circle × SphereThree => weightedRotation (2 * n + 1 : ℕ) 2 p.1 p.2 :=
  continuous_ofCoords
    ((continuous_subtype_val.comp (continuous_fst.pow 2)).mul
      (continuous_firstCoord.comp continuous_snd))
    ((continuous_subtype_val.comp ((continuous_zpow (G := Circle) _).comp continuous_fst)).mul
      (continuous_secondCoord.comp continuous_snd)) _

/-- The orbit of a point of the complement. -/
def orbit (y : Complement n) : C(Circle, Complement n) :=
  ⟨fun u => ⟨weightedRotation (2 * n + 1 : ℕ) 2 u y.1,
      fun h => y.2 ((weightedRotation_mem_knot_iff u y.1).1 h)⟩,
    ((continuous_weightedRotation n).comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩

theorem orbit_one (y : Complement n) : orbit y 1 = y := Subtype.ext (weightedRotation_one _ _)

include hx in
/-- The class of an orbit is `α ^ 2`. -/
theorem mapOfEq_orbit :
    FundamentalGroup.mapOfEq (orbit x) (orbit_one x)
      (FundamentalGroup.fromPath ⟦circlePath⟧) = innerGen hx ^ 2 := by
  let cA : C(↥(innerSet n ∩ outerSet n), innerSet n) :=
    ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let pA : Path (⟨x.1, hx.1⟩ : innerSet n) ⟨x.1, hx.1⟩ := (orbitLoop hx).map cA.continuous
  have hA : innerDegree _ (FundamentalGroup.fromPath (.mk pA)) = Multiplicative.ofAdd 2 := by
    refine circleDegreeHom_of_lift _ ⟨fun t => (firstCoord x.1).arg + 4 * π * t, by fun_prop⟩
      (fun t => ?_) (by simp; ring)
    show Circle.exp ((firstCoord x.1).arg + 4 * π * t) =
      circlePart (firstCoord (weightedRotation (2 * n + 1 : ℕ) 2 (Circle.exp (2 * π * t)) x.1))
    rw [weightedRotation, firstCoord_ofCoords, circlePart_circle_mul _ (firstCoord_ne_zero hx.1),
      Circle.exp_add, mul_comm, circlePart, ← Circle.exp_nsmul]
    congr 2
    rw [nsmul_eq_mul]; push_cast; ring
  have h := map_innerIncl hx (FundamentalGroup.fromPath (.mk pA))
  rw [hA, toAdd_ofAdd, zpow_ofNat] at h
  rw [← h, FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext rfl))

theorem isPathConnected_complement (n : ℕ) : IsPathConnected (knot n)ᶜ :=
  innerSet_union_outerSet n ▸ isPathConnected_innerSet.union isPathConnected_outerSet
    ⟨_, basePoint_mem n⟩

/-- The complement of the core of a tube about the knot, as that of the knot. -/
def ofTube {τ : SolidTorus → SphereThree} (hc : tubeCore τ = knot n) :
    C(↥(tubeCore τ)ᶜ, Complement n) :=
  ⟨inclusion (congrArg compl hc).le, continuous_inclusion _⟩

theorem bijective_map_ofTube {τ : SolidTorus → SphereThree} (hc : tubeCore τ = knot n)
    (q : ↥(tubeCore τ)ᶜ) : Bijective (FundamentalGroup.map (ofTube hc) q) := by
  let g : C(Complement n, ↥(tubeCore τ)ᶜ) :=
    ⟨inclusion (congrArg compl hc).ge, continuous_inclusion _⟩
  refine ⟨fundamentalGroup_map_injective_of_leftInverse g (ContinuousMap.ext fun _ => rfl) q,
    fun a => ⟨FundamentalGroup.map g _ a, ?_⟩⟩
  induction a using Quotient.inductionOn with | _ p
  rfl

/-- An orbit close to the knot is homotopic to a curve on the boundary torus of a tube. -/
theorem exists_homotopic_torus {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hc : tubeCore τ = knot n) :
    ∃ c : C(Circle, Torus), c 1 = 1 ∧ (orbit (basePoint n)).Homotopic
      ((ofTube hc).comp (hτ.torusInCompl.comp c)) := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  have hcore : ∀ q : Circle × ℂ, f q ∈ knot n ↔ q.2 = 0 := fun q => by
    rw [← hc]
    refine ⟨fun ⟨z, hz⟩ => ?_, fun h => ⟨q.1, (hτf _).trans (congrArg f (Prod.ext rfl h.symm))⟩⟩
    rw [comp_apply, hτf] at hz
    rw [← congrArg Prod.snd (hf.injective hz)]
    rfl
  -- a point whose orbit stays in the tube
  obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := f (1, 0))) (hf.isOpen_range.preimage (continuous_weightedRotation n))
    (by
      rintro ⟨v, y⟩ ⟨-, rfl : y = f (1, 0)⟩
      have h : weightedRotation (2 * n + 1 : ℕ) 2 v (f (1, 0)) ∈ tubeCore τ := by
        rw [hc, weightedRotation_mem_knot_iff]
        exact (hcore _).2 rfl
      obtain ⟨z, hz⟩ := h
      exact ⟨_, (hτf _).symm.trans hz⟩)
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.1
    (hw.preimage (hf.continuous.comp (continuous_const.prodMk Complex.continuous_ofReal) :
      Continuous fun s : ℝ => f (1, (s : ℂ)))) 0
    (show f (1, ((0 : ℝ) : ℂ)) ∈ w by simpa using hw0 rfl)
  let y : Complement n := ⟨f (1, ((s / 2 : ℝ) : ℂ)), fun h => by
    have := (hcore _).1 h
    rw [Complex.ofReal_eq_zero] at this
    linarith⟩
  have hy : ∀ v, (orbit y v).1 ∈ range f := fun v => by
    have h := huw (show (v, y.1) ∈ u ×ˢ w from ⟨hu (mem_univ v), hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hs)]
      linarith)⟩)
    exact h
  let co : C(Circle, Circle × ℂ) := ⟨fun v => hf.isEmbedding.toHomeomorph.symm ⟨_, hy v⟩,
    hf.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp (orbit y).continuous).subtype_mk _)⟩
  have hco : ∀ v, f (co v) = (orbit y v).1 := fun v =>
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hy v⟩)
  have hne : ∀ v, (co v).2 ≠ 0 := fun v h => (orbit y v).2 (hco v ▸ (hcore _).2 h)
  let c₀ : C(Circle, Torus) :=
    ⟨fun v => ((co v).1, ⟨(co v).2 / ‖(co v).2‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne v))])⟩),
      co.continuous.fst.prodMk ((co.continuous.snd.div
        (Complex.continuous_ofReal.comp co.continuous.snd.norm)
        fun v => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne v))).subtype_mk _)⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement n)
  let γ : Path (basePoint n) y := PathConnectedSpace.somePath _ _
  have h1 : (orbit (basePoint n)).Homotopic (orbit y) := ⟨{
    toFun := fun p => orbit (γ p.1) p.2
    continuous_toFun := ((continuous_weightedRotation n).comp (continuous_snd.prodMk
      (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)))).subtype_mk _
    map_zero_left := fun v => by simp
    map_one_left := fun v => by simp }⟩
  let sc : unitInterval × Circle → ℝ := fun p => (1 - p.1) + p.1 / ‖(co p.2).2‖
  have hsc : ∀ p, 0 < sc p := fun p => by
    have hr := norm_pos_iff.2 (hne p.2)
    rcases p.1.2.2.eq_or_lt with h | h
    · simp [sc, h, hr]
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (div_nonneg p.1.2.1 hr.le)
  have hscc : Continuous sc :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).div
        (co.continuous.comp continuous_snd).snd.norm fun p => norm_ne_zero_iff.2 (hne p.2))
  have hmem : ∀ p : unitInterval × Circle,
      f ((co p.2).1, (sc p : ℂ) * (co p.2).2) ∈ (knot n)ᶜ := fun p h =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (hsc p).ne') (hne p.2) ((hcore _).1 h)
  have h2 : (orbit y).Homotopic ((ofTube hc).comp (hτ.torusInCompl.comp c₀)) := ⟨{
    toFun := fun p => ⟨f ((co p.2).1, (sc p : ℂ) * (co p.2).2), hmem p⟩
    continuous_toFun := (hf.continuous.comp ((co.continuous.comp continuous_snd).fst.prodMk
      ((Complex.continuous_ofReal.comp hscc).mul
        (co.continuous.comp continuous_snd).snd))).subtype_mk _
    map_zero_left := fun v => Subtype.ext (by simp [sc, ← hco v])
    map_one_left := fun v => Subtype.ext (by
      show f _ = τ (SolidTorus.boundaryMap (c₀ v))
      rw [hτf]
      simp [sc, SolidTorus.boundaryMap, c₀, div_eq_inv_mul]) }⟩
  -- moved to the base point of the torus
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let δ : Path (1 : Torus) (c₀ 1)⁻¹ := PathConnectedSpace.somePath _ _
  refine ⟨⟨fun v => c₀ v * (c₀ 1)⁻¹, c₀.continuous.mul continuous_const⟩, mul_inv_cancel _,
    (h1.trans h2).trans ((ContinuousMap.Homotopic.refl (ofTube hc)).comp
      ((ContinuousMap.Homotopic.refl hτ.torusInCompl).comp ⟨{
        toFun := fun p => c₀ p.2 * δ p.1
        continuous_toFun := (c₀.continuous.comp continuous_snd).mul
          (δ.continuous.comp continuous_fst)
        map_zero_left := fun v => by simp
        map_one_left := fun v => by simp }⟩))⟩

/-- The boundary torus of a tube about the knot is π₁-injective. -/
theorem injective_map_torusInCompl (hn : 1 ≤ n) {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hc : tubeCore τ = knot n) (p : Torus) :
    Injective (FundamentalGroup.map hτ.torusInCompl p) := by
  suffices h : Injective (FundamentalGroup.map hτ.torusInCompl (1 : Torus)) by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    let δ : Path (1 : Torus) p⁻¹ := PathConnectedSpace.somePath _ _
    let L : C(Torus, Torus) := ⟨fun q => q * p⁻¹, by fun_prop⟩
    have hL : (L : C(Torus, Torus)) p = 1 := mul_inv_cancel p
    have hLinj := fundamentalGroup_map_injective_of_leftInverse (f := L)
      ⟨fun q => q * p, by fun_prop⟩
      (ContinuousMap.ext fun q => inv_mul_cancel_right q p) p
    refine fundamentalGroup_map_injective_of_homotopic (f := hτ.torusInCompl.comp L) ?_
      (fundamentalGroup_map_injective_comp (hL ▸ h) hLinj)
    have hid : L.Homotopic (ContinuousMap.id Torus) := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => q.2 * δ q.1
      continuous_toFun := continuous_snd.mul (δ.continuous.comp continuous_fst)
      map_zero_left := fun v => by simp
      map_one_left := fun v => by simp [L] }⟩
    exact (ContinuousMap.Homotopic.refl hτ.torusInCompl).comp hid
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hx := basePoint_mem n
  obtain ⟨c, hc1, hhom⟩ := exists_homotopic_torus hτ hc
  set e := ofTube hc
  let T : C(Torus, Complement n) := e.comp hτ.torusInCompl
  have hT1 : (e.comp (hτ.torusInCompl.comp c)) 1 = T 1 := by simp [T, hc1]
  obtain ⟨P, hP⟩ := exists_mulEquiv_of_homotopic hhom (x := (1 : Circle)) (orbit_one _) hT1
  set Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath P
  let TM : FundamentalGroup Torus 1 →* FundamentalGroup (Complement n) (T 1) :=
    FundamentalGroup.map T 1
  have hTM : ∀ g, FundamentalGroup.mapOfEq T rfl g = TM g := fun g =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  -- the central class is peripheral
  obtain ⟨i, j, hij⟩ := exists_eq_torusBaseClass
    (FundamentalGroup.mapOfEq c hc1 (FundamentalGroup.fromPath ⟦circlePath⟧))
  have hz : Φ (innerGen hx ^ 2) = TM (torusBaseClass i j) := by
    rw [← mapOfEq_orbit hx, hP, ← hij, ← hTM]
    exact (mapOfEq_comp T c hc1 rfl hT1 _).symm
  set D := (degree (basePoint n)).comp Φ.symm.toMonoidHom
  set m := TM (torusBaseClass 1 0)
  set l := TM (torusBaseClass 0 1)
  have hgen : ∀ a b : ℤ, TM (torusBaseClass a b) = m ^ a * l ^ b := fun a b => by
    rw [← map_zpow, ← map_zpow, ← map_mul, torusBaseClass_zpow, torusBaseClass_zpow,
      torusBaseClass_mul]
    simp
  -- the meridian has degree `± 1`
  have hu : (D m).toAdd.natAbs = 1 := by
    set k := (D m).toAdd.natAbs
    let q : Multiplicative ℤ →* Multiplicative (ZMod k) :=
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod k))
    have h1 := hτ.eq_one_of_meridian (EuclideanSpace ℝ (Fin 3))
      ((q.comp D).comp (FundamentalGroup.map e (hτ.torusInCompl (1, 1)))) (by
        show q (D _) = 1
        rw [show FundamentalGroup.map e (hτ.torusInCompl (1, 1)) (hτ.slopeLoopClass 1 0) = m
          from ?_]
        · show Multiplicative.ofAdd ((Multiplicative.toAdd (D m) : ℤ) : ZMod k) = 1
          rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ k).2 (Int.natAbs_dvd.2 dvd_rfl)]
          rfl
        show FundamentalGroup.map e _ (FundamentalGroup.mapOfEq hτ.torusInCompl rfl _) =
          FundamentalGroup.map T 1 _
        rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
        exact (fundamentalGroup_map_comp e hτ.torusInCompl _).symm)
    have hsurj : ∀ a : FundamentalGroup (Complement n) (basePoint n),
        ((degree (basePoint n) a).toAdd : ZMod k) = 0 := fun a => by
      obtain ⟨a', ha'⟩ := (bijective_map_ofTube hc (hτ.torusInCompl (1, 1))).2 (Φ a)
      have := DFunLike.congr_fun h1 a'
      have h2 : q (D (Φ a)) = 1 := ha' ▸ this
      simp only [D, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h2
      exact Multiplicative.ofAdd.injective h2
    have hb := hsurj (innerGen hx)
    have h2 := hsurj (outerGen hx)
    simp only [degree, toGroup_innerGen, toGroup_outerGen, toAdd_ofAdd,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hb h2
    have : (k : ℤ) ∣ 1 := by
      simpa using dvd_sub hb (dvd_mul_of_dvd_left h2 (n : ℤ))
    exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 this)
  refine fun g₁ g₂ hg => by_contra fun hne => ?_
  obtain ⟨a, b, hab⟩ := exists_eq_torusBaseClass (g₁ * g₂⁻¹)
  have hker : TM (g₁ * g₂⁻¹) = 1 := by
    show FundamentalGroup.map (e.comp hτ.torusInCompl) 1 _ = 1
    exact (fundamentalGroup_map_comp e hτ.torusInCompl _).trans
      ((congrArg _ (by rw [map_mul, map_inv, hg, mul_inv_cancel])).trans (map_one _))
  rw [hab, hgen] at hker
  have hdeg := congrArg (fun g => (D g).toAdd) hker
  simp only [map_mul, map_zpow, map_one, toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul] at hdeg
  have hbne : b ≠ 0 := fun hb0 => hne <| mul_inv_eq_one.1 <| by
    rw [hb0, zero_mul, add_zero, mul_eq_zero] at hdeg
    rw [hab, hdeg.resolve_right (by omega), hb0, torusBaseClass_zero]
  have hcomm : Commute m l := by
    refine Commute.map (f := TM) ?_
    rw [Commute, SemiconjBy, torusBaseClass_mul, torusBaseClass_mul, add_comm (1 : ℤ),
      add_comm (0 : ℤ)]
  have hzb : (m ^ i * l ^ j) ^ b = m ^ (i * b - a * j) := by
    rw [(hcomm.zpow_zpow i j).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm j b, zpow_mul l b j,
      show l ^ b = (m ^ a)⁻¹ from eq_inv_of_mul_eq_one_right hker, inv_zpow, ← zpow_mul,
      ← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
  rw [hgen] at hz
  rw [← hz, ← map_zpow] at hzb
  refine zpow_ne_zpow_of_natAbs_degree hx hn (m := Φ.symm m) (N := i * b - a * j) (k := b) hu ?_
    (Φ.injective (by rw [map_zpow, Φ.apply_symm_apply]; exact hzb.symm))
  intro hN
  rw [hN, zpow_zero] at hzb
  have h0 := congrArg (fun g => (degree (basePoint n) g).toAdd) (Φ.injective (hzb.trans
    (map_one Φ).symm))
  simp only [map_zpow, map_pow, map_one, degree, toGroup_innerGen, toAdd_zpow, toAdd_pow,
    toAdd_ofAdd, toAdd_one, smul_eq_mul, nsmul_eq_mul, mul_eq_zero] at h0
  omega

end TwoStrandTorusKnot

end Canon

end
