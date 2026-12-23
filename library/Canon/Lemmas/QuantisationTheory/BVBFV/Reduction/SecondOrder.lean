/-
Second derivatives along residual coordinates with constant coefficients.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Average
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HomotopyTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualDifferential

/-!
# Second derivatives along residual coordinates

For a matrix `c` on residual coordinates the operator is the combination of the second derivatives
with these coefficients.  Such operators commute with one another, with the boundary operator and
with substitutions up to the signs of their degrees; their commutators with the derivations by odd
linear fields on residual coordinates, such as the residual differential, are again such operators.

## Main definitions

* `QuantisationTheory.BVBFV.coordinatePoint`: the unit vector of a residual coordinate.
* `QuantisationTheory.BVBFV.secondOrder`: the operator.
* `QuantisationTheory.BVBFV.HasMatrix L A`: the field or substitution `L` acts by the matrix `A`.
* `QuantisationTheory.BVBFV.linearField A d`: the field of degree `d` with the matrix `A`.

## Main results

* `QuantisationTheory.BVBFV.secondOrder_derivation`: the commutator with a derivation.
* `QuantisationTheory.BVBFV.boundaryOperator_secondOrder`: it commutes with `Ω`.
* `QuantisationTheory.BVBFV.residualLaplacian_eq_secondOrder`: the Laplacian is one.
* `QuantisationTheory.BVBFV.comap_secondOrder`, `QuantisationTheory.BVBFV.comap_residualDifferential`:
  substitutions along matrices.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}

/-- The unit vector of a residual coordinate. -/
abbrev coordinatePoint (W : ResidualSpace P) (y : Bool × ι × W.Res) :
    (W.gaugeData.variables ι).Point :=
  ⟨Sum.inl y, (1 : ℝ)⟩

/-- The second derivative along residual coordinates with the coefficients `c`. -/
def secondOrder (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  fun l => ∑ y, ∑ z, c y z • F (coordinatePoint W y :: coordinatePoint W z :: l)

variable {c c' : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
  {F : List (W.gaugeData.variables ι).Point → StateRing}

theorem secondOrder_eq_sum (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    secondOrder c F = ∑ y, ∑ z, algebraMap ℝ StateRing (c y z) •
      insertion (coordinatePoint W z) (insertion (coordinatePoint W y) F) := by
  funext l
  simp only [secondOrder, Finset.sum_apply, Algebra.smul_def]
  rfl

theorem secondOrder_add (F G : List (W.gaugeData.variables ι).Point → StateRing) :
    secondOrder c (F + G) = secondOrder c F + secondOrder c G := by
  funext l
  simp only [secondOrder, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem secondOrder_smul (a : StateRing) (F : List (W.gaugeData.variables ι).Point → StateRing) :
    secondOrder c (a • F) = a • secondOrder c F := by
  funext l
  simp only [secondOrder, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]

theorem secondOrder_matrix_add (F : List (W.gaugeData.variables ι).Point → StateRing) :
    secondOrder (c + c') F = secondOrder c F + secondOrder c' F := by
  funext l
  simp only [secondOrder, Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem secondOrder_matrix_sub (F : List (W.gaugeData.variables ι).Point → StateRing) :
    secondOrder (c - c') F = secondOrder c F - secondOrder c' F := by
  funext l
  simp only [secondOrder, Pi.sub_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem secondOrder_matrix_smul (t : ℝ) (F : List (W.gaugeData.variables ι).Point → StateRing) :
    secondOrder (t • c) F = algebraMap ℝ StateRing t • secondOrder c F := by
  funext l
  simp only [secondOrder, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul,
    Finset.mul_sum, mul_assoc]

theorem secondOrder_mem (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    secondOrder c F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing := by
  rw [secondOrder_eq_sum]
  exact Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun z _ =>
    Submodule.smul_mem _ _ (insertion_mem (insertion_mem hF _) _)

omit [Fintype ι] in
/-- Two coordinates pass two others with the sign of their degrees. -/
theorem apply_two_two (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (a b u v : (W.gaugeData.variables ι).Point) (l : List (W.gaugeData.variables ι).Point) :
    F (a :: b :: u :: v :: l) = koszulSign StateRing
        ((W.gaugeData.variables ι).degree a.1 + (W.gaugeData.variables ι).degree b.1)
        ((W.gaugeData.variables ι).degree u.1 + (W.gaugeData.variables ι).degree v.1) *
      F (u :: v :: a :: b :: l) := by
  have h1 := fun (x y : (W.gaugeData.variables ι).Point) pre post =>
    hF.2.2 pre post x y
  rw [show F (a :: b :: u :: v :: l) =
      koszulSign StateRing ((W.gaugeData.variables ι).degree b.1)
        ((W.gaugeData.variables ι).degree u.1) * F (a :: u :: b :: v :: l) from h1 b u [a] (v :: l),
    show F (a :: u :: b :: v :: l) = koszulSign StateRing ((W.gaugeData.variables ι).degree a.1)
        ((W.gaugeData.variables ι).degree u.1) * F (u :: a :: b :: v :: l) from
      h1 a u [] (b :: v :: l),
    show F (u :: a :: b :: v :: l) = koszulSign StateRing ((W.gaugeData.variables ι).degree b.1)
        ((W.gaugeData.variables ι).degree v.1) * F (u :: a :: v :: b :: l) from h1 b v [u, a] l,
    show F (u :: a :: v :: b :: l) = koszulSign StateRing ((W.gaugeData.variables ι).degree a.1)
        ((W.gaugeData.variables ι).degree v.1) * F (u :: v :: a :: b :: l) from h1 a v [u] (b :: l)]
  simp only [koszulSign_add_left, koszulSign_add_right]
  ring

/-- **Second derivatives commute** with the sign of their degrees. -/
theorem secondOrder_comm (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) {d d' : ℤ}
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d → c y z = 0)
    (hc' : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d' → c' y z = 0) :
    secondOrder c (secondOrder c' F) =
      koszulSign StateRing d' d • secondOrder c' (secondOrder c F) := by
  funext l
  simp only [secondOrder, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun y' _ => (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans
      Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z' _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases h : coordinateDegree W.deg y + coordinateDegree W.deg z = d
  swap; · simp [hc y z h]
  by_cases h' : coordinateDegree W.deg y' + coordinateDegree W.deg z' = d'
  swap; · simp [hc' y' z' h']
  rw [apply_two_two hF (coordinatePoint W y') (coordinatePoint W z'),
    show (W.gaugeData.variables ι).degree (coordinatePoint W y').1 +
      (W.gaugeData.variables ι).degree (coordinatePoint W z').1 = d' from h',
    show (W.gaugeData.variables ι).degree (coordinatePoint W y).1 +
      (W.gaugeData.variables ι).degree (coordinatePoint W z).1 = d from h]
  simp only [Algebra.smul_def]
  ring

omit [Fintype ι] in
/-- A residual variable in front is a multiple of its unit vector. -/
theorem apply_coordinate_cons (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (y : Bool × ι × W.Res) (v : ℝ) (l : List (W.gaugeData.variables ι).Point) :
    F (⟨Sum.inl y, v⟩ :: l) = v • F (coordinatePoint W y :: l) := by
  have h := hF.2.1 [] l (Sum.inl y) v (1 : ℝ)
  simp only [List.nil_append] at h
  refine Eq.trans (congrArg (fun w : ℝ => F (⟨Sum.inl y, w⟩ :: l)) (mul_one v).symm) h

/-- The linear field or substitution `L` acts on residual coordinates by the matrix `A`. -/
def HasMatrix {s : ℤ} (L : GradedMap (W'.gaugeData.variables ι) (W.gaugeData.variables ι) s)
    (A : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) : Prop :=
  ∀ φ : (W.gaugeData.variables ι).Point → StateRing,
    (∀ y (v : ℝ), φ ⟨Sum.inl y, v⟩ = v • φ (coordinatePoint W y)) →
      ∀ x (v : ℝ), ((L.apply ⟨Sum.inl x, v⟩).map φ).sum = v • ∑ y, A x y • φ (coordinatePoint W y)

/-- The images of a residual coordinate at the head of a list. -/
theorem HasMatrix.sum_apply {s : ℤ}
    {L : GradedMap (W'.gaugeData.variables ι) (W.gaugeData.variables ι) s}
    {A : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ} (hL : HasMatrix L A)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (x : Bool × ι × W'.Res) (v : ℝ)
    (l : List (W.gaugeData.variables ι).Point) :
    ((L.apply ⟨Sum.inl x, v⟩).map fun y => F (y :: l)).sum =
      v • ∑ y, A x y • F (coordinatePoint W y :: l) :=
  hL (fun y => F (y :: l)) (fun y v => apply_coordinate_cons hF y v l) x v

/-- The images of a residual coordinate under the row of a matrix. -/
theorem sum_map_row {φ : (W.gaugeData.variables ι).Point → StateRing}
    (hφ : ∀ y (v : ℝ), φ ⟨Sum.inl y, v⟩ = v • φ (coordinatePoint W y))
    {s : Finset (Bool × ι × W.Res)} {a : Bool × ι × W.Res → ℝ} (ha : ∀ y ∉ s, a y = 0) (v : ℝ) :
    ((s.toList.map fun y => (⟨Sum.inl y, (a y • LinearMap.id (R := ℝ) (M := ℝ)) v⟩ :
      (W.gaugeData.variables ι).Point)).map φ).sum = v • ∑ y, a y • φ (coordinatePoint W y) := by
  rw [List.map_map, ← Finset.sum_subset (Finset.subset_univ s) fun y _ hy => by
    rw [ha y hy, zero_smul], Finset.smul_sum]
  refine (Finset.sum_map_toList _ _).trans (Finset.sum_congr rfl fun y _ => (hφ _ _).trans ?_)
  rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm, mul_smul]

/-- The linear field of degree `d` on residual coordinates with the matrix `A`. -/
def linearField (A : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (d : ℤ) :
    GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) d where
  components
    | Sum.inl y => (Finset.univ.filter fun z => coordinateDegree W.deg z =
        coordinateDegree W.deg y + d).toList.map fun z =>
          ⟨Sum.inl z, A y z • LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inr _ => []
  degree_eq
    | Sum.inl y, _, h => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hz)).2
    | Sum.inr _, _, h => absurd h List.not_mem_nil

/-- **The matrix of a linear field.** -/
theorem hasMatrix_linearField {A : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ} {d : ℤ}
    (hA : ∀ y z, coordinateDegree W.deg z ≠ coordinateDegree W.deg y + d → A y z = 0) :
    HasMatrix (linearField A d) A := fun φ hφ y v => by
  rw [show (linearField A d).apply (⟨Sum.inl y, v⟩ : (W.gaugeData.variables ι).Point) = _ from
    List.map_map]
  exact sum_map_row hφ (fun z hz => hA y z fun h => hz (by simp [h])) v

/-- **The matrix of the differential.** -/
theorem hasMatrix_residualDifferential :
    HasMatrix (residualDifferential W ι) (differentialMatrix W ι) := by
  intro φ hφ y v
  have hv : ∀ (t : ℝ) (z : Bool × ι × W.Res),
      φ ⟨Sum.inl z, (t • LinearMap.id (R := ℝ) (M := ℝ)) v⟩ =
        v • (t • φ (coordinatePoint W z)) := fun t z => by
    rw [hφ, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm t v, mul_smul]
  obtain ⟨_ | _, j, s⟩ := y
  all_goals
    simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def,
      Finset.sum_map_toList, differentialMatrix_apply,
      Fintype.sum_prod_type, Fintype.sum_bool]
    refine (Finset.sum_congr rfl fun r _ => hv _ _).trans ?_
    simp only [← Finset.smul_sum]
    refine congrArg (v • ·) ?_
    simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, if_false, zero_smul,
      Finset.sum_const_zero, zero_add, add_zero, ite_smul]
    rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun r _ => if_neg (Ne.symm hi))
      fun h => absurd (Finset.mem_univ _) h]
    simp only [if_true]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  · simp [W.differential_eq_zero r s fun h => hr h.symm]
  · simp [W.differential_eq_zero s r hr]

/-- A derivation commutes with second derivatives taken afterwards. -/
theorem derivation_secondOrder (F : List (W.gaugeData.variables ι).Point → StateRing) {s : ℤ}
    (L : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s)
    (l : List (W.gaugeData.variables ι).Point) :
    derivation L (secondOrder c F) l = ∑ y, ∑ z, c y z •
      derivation L (fun k => F (coordinatePoint W y :: coordinatePoint W z :: k)) l := by
  rw [show secondOrder c F = fun k => ∑ y, ∑ z, algebraMap ℝ StateRing (c y z) *
    F (coordinatePoint W y :: coordinatePoint W z :: k) from funext fun k => by
      simp only [secondOrder, Algebra.smul_def], derivation_finset_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [derivation_finset_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Algebra.smul_def]
  exact congrFun (derivation_smul L (algebraMap ℝ StateRing (c y z))
    (fun k => F (coordinatePoint W y :: coordinatePoint W z :: k))) l

/-- **The commutator with the derivation by an odd linear field.** -/
theorem secondOrder_derivation {s : ℤ} (hs : Odd s)
    {L : GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) s}
    {A : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ} (hL : HasMatrix L A)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    {d : ℤ} (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d → c y z = 0) :
    secondOrder c (derivation L F) = secondOrder (Aᵀ * c + parityMatrix W ι * c * A) F +
      koszulSign StateRing s d • derivation L (secondOrder c F) := by
  funext l
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivation_secondOrder, secondOrder_matrix_add,
    Pi.add_apply]
  let p := coordinatePoint W (ι := ι)
  have hD : ∀ y z, c y z • derivation L F (p y :: p z :: l) =
      (∑ w, (c y z * A y w) • F (p w :: p z :: l)) +
      (∑ w, ((((coordinateDegree W.deg y).negOnePow : ℤ) : ℝ) * (c y z * A z w)) •
        F (p y :: p w :: l)) +
      koszulSign StateRing s d * (c y z • derivation L
        (fun k => F (p y :: p z :: k)) l) := by
    intro y z
    by_cases h : coordinateDegree W.deg y + coordinateDegree W.deg z = d
    swap; · simp [hc y z h]
    rw [derivation_cons, derivation_cons, hL.sum_apply hF,
      hL.sum_apply (F := insertion (p y) F) (insertion_mem hF _), one_smul, one_smul]
    simp only [mul_add, smul_add, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · simp only [Finset.smul_sum, smul_smul]
      rfl
    · simp only [Algebra.smul_def, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [show koszulSign StateRing s ((W.gaugeData.variables ι).degree (p y).1) =
        algebraMap ℝ StateRing (((coordinateDegree W.deg y).negOnePow : ℤ) : ℝ) by
        rw [map_intCast, koszulSign, (Int.negOnePow_eq_iff _ _).2 ?_]
        rw [show s * (W.gaugeData.variables ι).degree (p y).1 - coordinateDegree W.deg y =
          (s - 1) * coordinateDegree W.deg y from (sub_one_mul _ _).symm]
        exact (hs.sub_odd odd_one).mul_right _]
      simp only [insertion, p]
      ring
    · rw [← mul_assoc, mul_smul_comm, ← koszulSign_add_right]
      exact congrArg (fun e => c y z • (koszulSign StateRing s e * _)) h
  rw [show secondOrder c (derivation L F) l = _ from
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hD y z]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · simp only [secondOrder, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by
      rw [mul_comm (c y z)]
  · simp only [secondOrder, Matrix.mul_apply, parityMatrix, Finset.sum_smul,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by rw [mul_assoc]

/-- **Second derivatives along residual coordinates commute with `Ω`** by their degrees. -/
theorem boundaryOperator_secondOrder (V : Interaction n P.M ι) (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) {d : ℤ}
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d → c y z = 0) :
    boundaryOperator V W.gaugeData P.boundaryOrientation (secondOrder c F) =
      koszulSign StateRing (-1) d •
        secondOrder c (boundaryOperator V W.gaugeData P.boundaryOrientation F) := by
  funext l
  refine PowerSeries.ext fun K => ?_
  let T := truncatedLinear V P.boundaryOrientation K W.gaugeData P.isClopen_aPart
  have hT : ∀ X k, AgreeUpTo K (boundaryOperator V W.gaugeData P.boundaryOrientation X k) (T X k) :=
    fun X k => agreeUpTo_boundaryOperator W.gaugeData P.isClopen_aPart V hn _ K X k
  rw [hT _ l K le_rfl, Pi.smul_apply, smul_eq_mul, secondOrder, Finset.mul_sum]
  simp only [Finset.mul_sum, secondOrder_eq_sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases h : coordinateDegree W.deg y + coordinateDegree W.deg z = d
  swap; · simp [hc y z h]
  have hpre := truncatedOperator_prefix (V := V) (oN := P.boundaryOrientation)
    (hA := P.isClopen_aPart) (K := K) hn [coordinatePoint W y, coordinatePoint W z]
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl) hF l
  rw [show (W.gaugeData.variables ι).listDegree [coordinatePoint W y, coordinatePoint W z] = d by
    rw [← h]
    simp [GradedSpace.listDegree]
    rfl] at hpre
  rw [Algebra.smul_def, ← mul_assoc]
  refine Eq.trans ?_ (AgreeUpTo.mul_left (hT F (coordinatePoint W y :: coordinatePoint W z :: l))
    (koszulSign StateRing (-1) d * algebraMap ℝ StateRing (c y z)) K le_rfl).symm
  refine congrArg (PowerSeries.coeff K) ?_
  rw [show T F (coordinatePoint W y :: coordinatePoint W z :: l) = koszulSign StateRing (-1) d *
      T (insertion (coordinatePoint W z) (insertion (coordinatePoint W y) F)) l from hpre,
    mul_comm (koszulSign StateRing (-1) d), ← mul_assoc,
    mul_assoc (algebraMap ℝ StateRing (c y z)) (koszulSign StateRing (-1) d), koszulSign_mul_self,
    mul_one]

/-- **The Laplacian is half the second derivative with the pairing.** -/
theorem residualLaplacian_eq_secondOrder
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    residualLaplacian W.gaugeData F =
      secondOrder ((2⁻¹ : ℝ) • pairingMatrix (ι := ι) n W.deg) F := by
  funext l
  let Φ : Bool × ι × W.Res → Bool × ι × W.Res → StateRing := fun y z =>
    F (coordinatePoint W y :: coordinatePoint W z :: l)
  have hΦ : ∀ i r, Φ (true, i, r) (false, i, r) = Φ (false, i, r) (true, i, r) := fun i r => by
    refine (hF.2.2 [] l (coordinatePoint W (true, i, r)) (coordinatePoint W (false, i, r))).trans ?_
    rw [koszulSign, Int.negOnePow_even]
    · simp [Φ]
    · show Even ((1 - (W.deg r : ℤ)) * ((W.deg r : ℤ) - 2))
      rw [show (1 - (W.deg r : ℤ)) * ((W.deg r : ℤ) - 2) =
        -(((W.deg r : ℤ) - 2) * ((W.deg r : ℤ) - 2 + 1)) by ring, even_neg]
      exact Int.even_mul_succ_self _
  have h := sum_pairingSign_smul n W.deg Φ hΦ
  rw [secondOrder_matrix_smul, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [Algebra.smul_def, pairingSign, koszulSign, koszulSign, map_intCast]
  rfl

section Substitution

variable {B : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ}
  (hB : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → B x y = 0)

/-- A substitution is additive over finite sums. -/
theorem comap_finset_sum {A B : GradedSpace.{0}} (S : GradedMap A B 0) {α : Type*} (s : Finset α)
    (f : α → List B.Point → StateRing) : comap S (∑ a ∈ s, f a) = ∑ a ∈ s, comap S (f a) :=
  map_sum (AddMonoidHom.mk' (comap S) (comap_add S)) _ _

include hB in
/-- **The matrix of a substitution.** -/
theorem hasMatrix_substitutionMap : HasMatrix (substitutionMap B) B := fun φ hφ x v => by
  rw [show (substitutionMap B).apply (⟨Sum.inl x, v⟩ : (W'.gaugeData.variables ι).Point) = _ from
    List.map_map]
  exact sum_map_row hφ (fun y hy => hB x y fun h => hy (by simp [h])) v

include hB in
/-- A residual coordinate in front of a substitution. -/
theorem comap_coordinate_cons
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (x : Bool × ι × W'.Res) (v : ℝ)
    (l : List (W'.gaugeData.variables ι).Point) :
    comap (substitutionMap B) F (⟨Sum.inl x, v⟩ :: l) =
      v • ∑ y, B x y • comap (substitutionMap B) (insertion (coordinatePoint W y) F) l := by
  rw [comap_cons]
  refine hasMatrix_substitutionMap hB (fun y => comap (substitutionMap B) (insertion y F) l)
    (fun y v => ?_) x v
  rw [show insertion (⟨Sum.inl y, v⟩ : (W.gaugeData.variables ι).Point) F =
      algebraMap ℝ StateRing v • insertion (coordinatePoint W y) F from funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, insertion, apply_coordinate_cons hF]
        rfl,
    comap_smul, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]

include hB in
/-- **A substitution carries the image of a tensor to the tensor.** -/
theorem comap_secondOrder
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (b : Matrix (Bool × ι × W'.Res) (Bool × ι × W'.Res) ℝ) :
    comap (substitutionMap B) (secondOrder ((Matrix.of B)ᵀ * b * Matrix.of B) F) =
      secondOrder b (comap (substitutionMap B) F) := by
  funext l
  let G : Bool × ι × W.Res → Bool × ι × W.Res → StateRing := fun y z =>
    comap (substitutionMap B)
      (insertion (coordinatePoint W z) (insertion (coordinatePoint W y) F)) l
  have hl : comap (substitutionMap B) (secondOrder
      ((Matrix.of B)ᵀ * b * Matrix.of B) F) l =
      ∑ y, ∑ z, ((Matrix.of B)ᵀ * b * Matrix.of B) y z • G y z := by
    rw [secondOrder_eq_sum]
    simp only [comap_finset_sum, comap_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Algebra.smul_def, G]
  have hr : ∀ x x', comap (substitutionMap B) F
      (coordinatePoint W' x :: coordinatePoint W' x' :: l) =
      ∑ y, ∑ z, (B x y * B x' z) • G y z := fun x x' => by
    rw [comap_coordinate_cons hB hF, one_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [comap_coordinate_cons hB (insertion_mem hF _), one_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ => smul_smul _ _ _
  rw [hl, sum_smul_congruence (Matrix.of B) b G, secondOrder]
  simp only [hr]
  rfl

include hB in
/-- **A substitution along a matrix that commutes with the differentials carries one to the
other.** -/
theorem comap_residualDifferential
    (hD : Matrix.of B * differentialMatrix W ι = differentialMatrix W' ι * Matrix.of B)
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    comap (substitutionMap B) (derivation (residualDifferential W ι) F) =
      derivation (residualDifferential W' ι) (comap (substitutionMap B) F) := by
  funext l
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    set S := substitutionMap (W := W) (W' := W') B
    obtain ⟨a | a, v⟩ := x
    swap
    · have hS : S.apply ⟨Sum.inr a, v⟩ = [⟨Sum.inr a, v⟩] := rfl
      rw [comap_cons, derivation_cons, hS, List.map_singleton, List.sum_singleton,
        show (residualDifferential W' ι).apply ⟨Sum.inr a, v⟩ = [] from rfl, List.map_nil,
        List.sum_nil, zero_add,
        show insertion (⟨Sum.inr a, v⟩ : (W'.gaugeData.variables ι).Point) (comap S F) =
          comap S (insertion ⟨Sum.inr a, v⟩ F) from funext fun k => by
            show comap S F (_ :: k) = _
            rw [comap_cons, hS, List.map_singleton, List.sum_singleton],
        show insertion (⟨Sum.inr a, v⟩ : (W.gaugeData.variables ι).Point)
            (derivation (residualDifferential W ι) F) =
          koszulSign StateRing (-1) ((W.gaugeData.variables ι).degree (Sum.inr a)) •
            derivation (residualDifferential W ι) (insertion ⟨Sum.inr a, v⟩ F) from
          funext fun k => by
            show derivation _ F (_ :: k) = _
            rw [derivation_cons, show (residualDifferential W ι).apply ⟨Sum.inr a, v⟩ = [] from rfl]
            simp,
        comap_smul, Pi.smul_apply, smul_eq_mul, ih (insertion_mem hF _)]
      rfl
    let G : Bool × ι × W.Res → StateRing := fun w =>
      comap S (insertion (coordinatePoint W w) F) l
    have hy : ∀ y, comap S (insertion (coordinatePoint W y)
        (derivation (residualDifferential W ι) F)) l =
        (∑ w, differentialMatrix W ι y w • G w) +
          koszulSign StateRing (-1) (coordinateDegree W.deg y) *
            derivation (residualDifferential W' ι)
              (comap S (insertion (coordinatePoint W y) F)) l := fun y => by
      rw [show insertion (coordinatePoint W y) (derivation (residualDifferential W ι) F) =
        (∑ w, algebraMap ℝ StateRing (differentialMatrix W ι y w) •
          insertion (coordinatePoint W w) F) +
        koszulSign StateRing (-1) (coordinateDegree W.deg y) •
          derivation (residualDifferential W ι) (insertion (coordinatePoint W y) F) from
        funext fun k => by
          show derivation _ F (_ :: k) = _
          rw [derivation_cons, hasMatrix_residualDifferential.sum_apply hF, one_smul, Pi.add_apply]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
          rfl,
        comap_add, Pi.add_apply, comap_finset_sum, comap_smul, Pi.smul_apply, smul_eq_mul,
        ih (insertion_mem hF _)]
      simp only [comap_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Algebra.smul_def, G]
    refine (comap_coordinate_cons hB (derivation_mem _ hF) a v l).trans ?_
    refine Eq.trans ?_ (derivation_cons _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun z : StateRing => z + _)
      (hasMatrix_residualDifferential.sum_apply (comap_mem S hF) a v l).symm)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, v₀ = v := ⟨v, rfl⟩
    subst hv₀
    refine (congrArg (fun z : StateRing => v₀ • z) (Finset.sum_congr rfl fun y _ =>
      congrArg (B a y • ·) (hy y))).trans ?_
    simp only [smul_add, Finset.sum_add_distrib]
    refine congrArg₂ (fun x y : StateRing => x + y) (congrArg (v₀ • ·) ?_) ?_
    · rw [Finset.sum_congr rfl fun z _ => congrArg (differentialMatrix W' ι a z • ·)
        ((comap_coordinate_cons hB hF z (1 : ℝ) l).trans (one_smul ℝ _))]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ Finset.sum_comm.symm
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_smul]
      refine Eq.trans (congrArg (· • G w) ?_) Finset.sum_smul
      have h := congrFun (congrFun hD a) w
      simp only [Matrix.mul_apply, Matrix.of_apply] at h
      exact h
    · rw [show insertion (⟨Sum.inl a, v₀⟩ : (W'.gaugeData.variables ι).Point) (comap S F) =
        fun k => ∑ y, algebraMap ℝ StateRing (v₀ * B a y) *
          comap S (insertion (coordinatePoint W y) F) k from funext fun k =>
          (comap_coordinate_cons hB hF a v₀ k).trans (Finset.smul_sum.trans
            (Finset.sum_congr rfl fun y _ => by rw [smul_smul, Algebra.smul_def])),
        derivation_finset_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show derivation (residualDifferential W' ι) (fun k => algebraMap ℝ StateRing
          (v₀ * B a y) * comap S (insertion (coordinatePoint W y) F) k) l =
        algebraMap ℝ StateRing (v₀ * B a y) *
          derivation (residualDifferential W' ι) (comap S (insertion (coordinatePoint W y) F)) l
        from
        congrFun (derivation_smul _ (algebraMap ℝ StateRing (v₀ * B a y))
          (comap S (insertion (coordinatePoint W y) F))) l, smul_smul, Algebra.smul_def]
      by_cases h : coordinateDegree W.deg y = coordinateDegree W'.deg a
      · rw [h]
        show _ = koszulSign StateRing (-1) (coordinateDegree W'.deg a) * _
        ring
      · simp [hB _ _ h]

end Substitution

end QuantisationTheory.BVBFV
