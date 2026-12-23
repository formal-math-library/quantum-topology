/-
Shears of residual coordinates change a solution of the master equation by an exact term.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterCombinations
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualShear.Coordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Average
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Shears of residual coordinates

A matrix `h` with `h h = 0` between the coordinates of one component that keeps the form degree
moves the `A`-coordinates by `h` and the `B`-coordinates by minus its transpose.  The linear field
of this shear is the bracket with a quadratic function with vanishing Laplacian, so it commutes
with the operator of the master equation, and the sheared solution differs from the solution by a
value of that operator.

## Main definitions

* `QuantisationTheory.BVBFV.shearMap`: the shear as a substitution.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_shear`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {G : GaugeData n P.M P.N}
  (h : Matrix G.Res G.Res ℝ)

/-- The matrix of the shear on the two kinds of coordinates. -/
def shearMatrix (b : Bool) : Matrix G.Res G.Res ℝ :=
  if b then h else -h.transpose

theorem shearMatrix_mul_self (hh : h * h = 0) (b : Bool) :
    shearMatrix h b * shearMatrix h b = 0 := by
  cases b
  · simp [shearMatrix, ← Matrix.transpose_mul, hh]
  · simpa [shearMatrix] using hh

theorem shearMatrix_eq_zero (hdeg : ∀ r u, G.deg r ≠ G.deg u → h r u = 0) (b : Bool)
    {r u : G.Res} (hru : G.deg r ≠ G.deg u) : shearMatrix h b r u = 0 := by
  cases b
  · simp [shearMatrix, hdeg u r (Ne.symm hru)]
  · simpa [shearMatrix] using hdeg r u hru

variable (ι) in
/-- The shear: a coordinate goes to itself and its images. -/
def shearMap : GradedMap (G.variables ι) (G.variables ι) 0 where
  components
    | Sum.inl (b, i, r) => ⟨Sum.inl (b, i, r), LinearMap.id (R := ℝ) (M := ℝ)⟩ ::
        (Finset.univ.filter fun u => G.deg u = G.deg r).toList.map fun u =>
          ⟨Sum.inl (b, i, u), shearMatrix h b r u • LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inr a => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms n P.N (bif a.1 then G.aPart else G.aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (b, i, r), _, hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact (add_zero _).symm
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
        have hd := (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2
        cases b
        · show (G.deg u : ℤ) - 2 = (G.deg r : ℤ) - 2 + 0
          omega
        · show 1 - (G.deg u : ℤ) = 1 - (G.deg r : ℤ) + 0
          omega
    | Sum.inr a, _, hc => by
      obtain rfl := List.mem_singleton.1 hc
      exact (add_zero _).symm

variable [Fintype ι]

/-- The derivation by the field of the shear. -/
def shearDerivation (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing :=
  ∑ y : Bool × ι × G.Res, ∑ u : G.Res, algebraMap ℝ StateRing (shearMatrix h y.1 y.2.2 u) •
    mul (coordinateFactor G y) (insertion (residualPoint G y.1 y.2.1 u) F)

/-- The derivative along the images of a variable under the field of the shear. -/
def shiftInsertion (x : (G.variables ι).Point) (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing :=
  ∑ y : Bool × ι × G.Res, ∑ u : G.Res,
    (coordinateFactor G y [x] * algebraMap ℝ StateRing (shearMatrix h y.1 y.2.2 u)) •
      insertion (residualPoint G y.1 y.2.1 u) F

/-- The quadratic function whose bracket is the field of the shear. -/
def shearFunction (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing :=
  ∑ i : ι, ∑ r : G.Res, ∑ u : G.Res,
    (-(koszulSign StateRing (-1) (G.deg r) *
        koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
        algebraMap ℝ StateRing (h r u))) •
      mul (coordinateFactor G (true, i, r)) (mul (coordinateFactor G (false, i, u)) F)

variable {h}

theorem shearDerivation_add (A B : List (G.variables ι).Point → StateRing) :
    shearDerivation h (A + B) = shearDerivation h A + shearDerivation h B := by
  have e : ∀ (z : (G.variables ι).Point),
      insertion z (A + B) = insertion z A + insertion z B := fun _ => rfl
  simp only [shearDerivation, e, mul_add', smul_add, Finset.sum_add_distrib]

theorem shearDerivation_smul (a : StateRing) (A : List (G.variables ι).Point → StateRing) :
    shearDerivation h (a • A) = a • shearDerivation h A := by
  have e : ∀ (z : (G.variables ι).Point), insertion z (a • A) = a • insertion z A := fun _ => rfl
  simp only [shearDerivation, e, mul_smul', Finset.smul_sum, smul_comm a]

theorem shearDerivation_sum {α : Type*} (s : Finset α)
    (f : α → List (G.variables ι).Point → StateRing) :
    shearDerivation h (∑ a ∈ s, f a) = ∑ a ∈ s, shearDerivation h (f a) :=
  map_sum (AddMonoidHom.mk' (shearDerivation h) shearDerivation_add) f s

omit [Fintype ι] in
theorem insertion_finset_sum {α : Type*} (s : Finset α) (x : (G.variables ι).Point)
    (f : α → List (G.variables ι).Point → StateRing) :
    insertion x (∑ a ∈ s, f a) = ∑ a ∈ s, insertion x (f a) := by
  funext l
  simp [insertion]

theorem shearDerivation_mem {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    shearDerivation h F ∈ formalFunctionals (G.variables ι) StateRing :=
  Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (mul_mem (coordinateFactor_mem y) (insertion_mem hF _))

theorem shearDerivation_nil (F : List (G.variables ι).Point → StateRing) :
    shearDerivation h F [] = 0 := by
  simp [shearDerivation, coordinateFactor_eq_zero (l := ([] : List (G.variables ι).Point))
    fun _ => by simp]

/-- The images of a coordinate. -/
theorem shiftInsertion_residualPoint (b : Bool) (i : ι) (u : G.Res)
    (F : List (G.variables ι).Point → StateRing) :
    shiftInsertion h (residualPoint G b i u) F = ∑ v : G.Res,
      algebraMap ℝ StateRing (shearMatrix h b u v) • insertion (residualPoint G b i v) F := by
  rw [shiftInsertion, Finset.sum_eq_single (b, i, u) (fun z _ hz => ?_)
    fun hm => absurd (Finset.mem_univ _) hm]
  · simp [coordinateFactor_residualPoint]
  · simp [coordinateFactor_residualPoint, Ne.symm hz]

variable (hdeg : ∀ r u, G.deg r ≠ G.deg u → h r u = 0)
include hdeg

omit [Fintype ι] in
/-- The images have the degree of the coordinate. -/
theorem degree_residualPoint_eq (b : Bool) (i : ι) {r u : G.Res}
    (hne : shearMatrix h b r u ≠ 0) :
    (G.variables ι).degree (residualPoint G b i u).1 =
      (G.variables ι).degree (Sum.inl (b, i, r)) := by
  have hd : G.deg u = G.deg r := by
    by_contra hd
    exact hne (shearMatrix_eq_zero h hdeg b (Ne.symm hd))
  cases b <;> show _ = _ <;> simp [residualPoint, GaugeData.variables, compositeSpace, hd]

/-- **A derivative past the derivation.** -/
theorem insertion_shearDerivation {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (x : (G.variables ι).Point) :
    insertion x (shearDerivation h F) =
      shiftInsertion h x F + shearDerivation h (insertion x F) := by
  have hlin : ∀ (a : StateRing) (A : List (G.variables ι).Point → StateRing),
      insertion x (a • A) = a • insertion x A := fun _ _ => rfl
  simp only [shearDerivation, shiftInsertion, insertion_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
  rw [hlin, insertion_mul_coordinateFactor, smul_add, smul_smul, mul_comm (coordinateFactor G y [x])]
  refine congrArg₂ (· + ·) rfl ?_
  by_cases hne : shearMatrix h y.1 y.2.2 u = 0
  · simp [hne]
  rw [insertion_insertion_comm hF _ x, mul_smul', smul_smul _ (koszulSign _ _ _)]
  have hd := degree_residualPoint_eq hdeg y.1 y.2.1 hne
  rw [hd, koszulSign_comm ((G.variables ι).degree (Sum.inl y)), smul_smul, mul_assoc]
  erw [koszulSign_mul_self, mul_one]

/-- **The images do not move again.** -/
theorem shiftInsertion_shearDerivation (hh : h * h = 0)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (x : (G.variables ι).Point) :
    shiftInsertion h x (shearDerivation h F) = shearDerivation h (shiftInsertion h x F) := by
  rw [shiftInsertion, shiftInsertion]
  simp only [shearDerivation_sum, shearDerivation_smul,
    insertion_shearDerivation hdeg hF, smul_add, Finset.sum_add_distrib]
  refine add_eq_right.2 (Finset.sum_eq_zero fun y _ => ?_)
  simp only [shiftInsertion_residualPoint, Finset.smul_sum, smul_smul, mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← map_sum]
  have hsq : ∑ u, shearMatrix h y.1 y.2.2 u * shearMatrix h y.1 u v = 0 := by
    have := congrFun (congrFun (shearMatrix_mul_self h hh y.1) y.2.2) v
    simpa [Matrix.mul_apply] using this
  rw [hsq, map_zero, mul_zero, zero_smul]

/-- Powers of the derivation past a derivative. -/
theorem insertion_iterate_shearDerivation (hh : h * h = 0) (j : ℕ)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (x : (G.variables ι).Point) :
    insertion x ((shearDerivation h)^[j + 1] F) =
      (shearDerivation h)^[j + 1] (insertion x F) +
        ((j + 1 : ℕ) : StateRing) • (shearDerivation h)^[j] (shiftInsertion h x F) := by
  induction j generalizing F with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one, one_smul]
    rw [insertion_shearDerivation hdeg hF, add_comm]
  | succ j ih =>
    rw [Function.iterate_succ_apply (shearDerivation h) (j + 1), ih (shearDerivation_mem hF),
      insertion_shearDerivation hdeg hF, shiftInsertion_shearDerivation hdeg hh hF]
    have hadd : ∀ (k : ℕ) (A B : List (G.variables ι).Point → StateRing),
        (shearDerivation h)^[k] (A + B) =
          (shearDerivation h)^[k] A + (shearDerivation h)^[k] B := fun k => by
      induction k with
      | zero => intro A B; rfl
      | succ k ihk => intro A B; simp only [Function.iterate_succ_apply, shearDerivation_add, ihk]
    rw [hadd, ← Function.iterate_succ_apply (shearDerivation h) (j + 1),
      ← Function.iterate_succ_apply (shearDerivation h) j]
    push_cast
    simp only [add_smul, one_smul]
    abel

/-- Beyond the length of a list the powers of the derivation vanish there. -/
theorem iterate_shearDerivation_eq_zero (hh : h * h = 0) (l : List (G.variables ι).Point) (j : ℕ)
    (hj : l.length < j) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    (shearDerivation h)^[j] F l = 0 := by
  induction l generalizing j F with
  | nil =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp at hj; omega⟩
    rw [Function.iterate_succ_apply', shearDerivation_nil]
  | cons x l ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp at hj; omega⟩
    have hlt : l.length < j := by simpa using hj
    have hs : shiftInsertion h x F ∈ formalFunctionals (G.variables ι) StateRing :=
      Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
        Submodule.smul_mem _ _ (insertion_mem hF _)
    show insertion x ((shearDerivation h)^[j + 1] F) l = 0
    rw [insertion_iterate_shearDerivation hdeg hh j hF, Pi.add_apply, Pi.smul_apply,
      ih (j + 1) (by omega) (insertion_mem hF x), ih j hlt hs, smul_zero, add_zero]

/-- **The shear is the exponential of the derivation.** -/
theorem comap_shearMap_eq_sum (hh : h * h = 0) (l : List (G.variables ι).Point) (N : ℕ)
    (hN : l.length < N) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    comap (shearMap ι h) F l = ∑ j ∈ Finset.range N,
      algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) * (shearDerivation h)^[j] F l := by
  induction l generalizing N F with
  | nil =>
    rw [comap_nil, Finset.sum_eq_single 0 (fun j _ hj => by
      rw [iterate_shearDerivation_eq_zero hdeg hh [] j (by simp; omega) hF, mul_zero])
      fun h0 => absurd (Finset.mem_range.2 hN) h0]
    simp
  | cons x l ih =>
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    have hlt : l.length < N := by simpa using hN
    have hs : shiftInsertion h x F ∈ formalFunctionals (G.variables ι) StateRing :=
      Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
        Submodule.smul_mem _ _ (insertion_mem hF _)
    have hmap : comap (shearMap ι h) F (x :: l) =
        comap (shearMap ι h) (insertion x F) l +
          comap (shearMap ι h) (shiftInsertion h x F) l := by
      have hcomap : ∀ {α : Type} [Fintype α] (f : α → List (G.variables ι).Point → StateRing),
          comap (shearMap ι h) (∑ a, f a) = ∑ a, comap (shearMap ι h) (f a) :=
        fun f => map_sum (AddMonoidHom.mk' (comap (shearMap ι h))
          (comap_add (shearMap ι h))) f _
      rw [comap_cons, shiftInsertion, hcomap, Finset.sum_apply]
      simp only [hcomap, comap_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      obtain ⟨⟨b, i, r⟩ | a, v⟩ := x
      · simp only [GradedMap.apply, shearMap, List.map_cons, List.map_map, List.sum_cons,
          Function.comp_def]
        refine congrArg₂ (· + ·) rfl ?_
        rw [Finset.sum_map_toList, Finset.sum_eq_single (b, i, r) (fun z _ hz => ?_)
          fun hm => absurd (Finset.mem_univ _) hm]
        · refine (Finset.sum_congr rfl fun u hu => ?_).trans
            (Finset.sum_filter_of_ne fun u _ hne => by_contra fun hd =>
              hne (by simp [shearMatrix_eq_zero h hdeg b (Ne.symm hd)]))
          have hval : coordinateFactor G (b, i, r) [(⟨Sum.inl (b, i, r), v⟩ :
              (G.variables ι).Point)] = algebraMap ℝ StateRing v := if_pos rfl
          have hins : insertion (⟨Sum.inl (b, i, u), shearMatrix h b r u * (show ℝ from v)⟩ :
              (G.variables ι).Point) F =
              algebraMap ℝ StateRing (shearMatrix h b r u * (show ℝ from v)) •
                insertion (residualPoint G b i u) F := funext fun k => by
            have h' := hF.2.1 [] k (Sum.inl (b, i, u)) (shearMatrix h b r u * (show ℝ from v))
              (1 : ℝ)
            rw [Algebra.smul_def] at h'
            refine Eq.trans ?_ h'
            exact congrArg (fun w : ℝ => F ((⟨Sum.inl (b, i, u), w⟩ :
              (G.variables ι).Point) :: k)) (mul_one _).symm
          refine ((congrFun (congrArg (comap (shearMap ι h)) hins) l).trans
            (congrFun (comap_smul _ _ _) l)).trans ?_
          rw [Pi.smul_apply, smul_eq_mul, hval, map_mul,
            mul_comm (algebraMap ℝ StateRing (shearMatrix h b r u))]
          rfl
        · refine Finset.sum_eq_zero fun u _ => ?_
          rw [coordinateFactor_eq_zero fun w e => hz ?_, zero_mul, zero_mul]
          exact (Sum.inl_injective (congrArg Sigma.fst (List.cons.inj e).1)).symm
      · have h0 : ∀ z : Bool × ι × G.Res,
            coordinateFactor G z [(⟨Sum.inr a, v⟩ : (G.variables ι).Point)] = 0 := fun z => rfl
        simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]
        show List.sum [_] = _
        rw [List.sum_singleton]
        rfl
    rw [hmap, ih (N + 1) (by omega) (insertion_mem hF x), ih N hlt hs, Finset.sum_range_succ' _ N,
      Finset.sum_range_succ' (fun j => _ * (shearDerivation h)^[j] F (x :: l)) N, add_right_comm,
      ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
    show _ = _ * insertion x ((shearDerivation h)^[j + 1] F) l
    rw [insertion_iterate_shearDerivation hdeg hh j hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, ← mul_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg (· * _) ?_)
    rw [← map_natCast (algebraMap ℝ StateRing), ← map_mul]
    refine congrArg _ ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp

omit hdeg

/-- **The master operator passes a derivative along a residual coordinate with its sign.** -/
theorem masterOperator_insertion_residualPoint (V : Interaction n P.M ι) (hA : IsClopen G.aPart)
    (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) P.N) (b : Bool) (i : ι) (r : G.Res)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    masterOperator V G oN (insertion (residualPoint G b i r) F) =
      koszulSign StateRing (-1) ((G.variables ι).degree (residualPoint G b i r).1) •
        insertion (residualPoint G b i r) (masterOperator V G oN F) := by
  set x := residualPoint G b i r
  have e : ∀ X, masterOperator V G oN X =
      constantCoefficient 1 2 • residualLaplacian G X + boundaryOperator V G oN X := fun _ => rfl
  have hΩ : boundaryOperator V G oN (insertion x F) =
      koszulSign StateRing (-1) ((G.variables ι).degree x.1) •
        insertion x (boundaryOperator V G oN F) := by
    funext l
    refine PowerSeries.ext fun K => ?_
    have hagree := agreeUpTo_boundaryOperator G hA V hn oN K
    rw [hagree (insertion x F) l K le_rfl, Pi.smul_apply, smul_eq_mul, insertion]
    refine Eq.trans ?_ ((hagree F (x :: l)).mul_left _ K le_rfl).symm
    refine congrArg (PowerSeries.coeff K) ?_
    have hp := truncatedOperator_prefix V oN hA K hn [x]
      (fun z hz => by obtain rfl := List.mem_singleton.1 hz; rfl) hF l
    simp only [List.singleton_append, GradedSpace.listDegree, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hp
    show truncatedOperator G V hA oN K (insertion x F) l =
      _ * truncatedOperator G V hA oN K F (x :: l)
    rw [hp, ← mul_assoc, koszulSign_mul_self, one_mul]
    rfl
  have hlin : ∀ (a : StateRing) (A B : List (G.variables ι).Point → StateRing),
      insertion x (a • A + B) = a • insertion x A + insertion x B := fun _ _ _ => rfl
  have hlin' : ∀ (z : (G.variables ι).Point) (a : StateRing)
      (A : List (G.variables ι).Point → StateRing),
      insertion z (a • A) = a • insertion z A := fun _ _ _ => rfl
  rw [e, e, hΩ, hlin, smul_add]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [residualLaplacian_eq_sum, residualLaplacian_eq_sum, insertion_finset_sum, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hlin', insertion_insertion_comm hF x (residualPoint G false p.1 p.2), hlin',
    insertion_insertion_comm (insertion_mem hF _) x (residualPoint G true p.1 p.2)]
  simp only [smul_smul]
  refine congrArg (· • _) ?_
  rw [show koszulSign StateRing (-1) ((G.variables ι).degree x.1) =
      koszulSign StateRing ((G.variables ι).degree x.1)
        ((G.variables ι).degree (residualPoint G false p.1 p.2).1) *
      koszulSign StateRing ((G.variables ι).degree x.1)
        ((G.variables ι).degree (residualPoint G true p.1 p.2).1) by
    rw [← koszulSign_add_right, degree_residualPoint_add, koszulSign_comm]]
  ring

omit [Fintype ι] in
/-- A coordinate and a conjugate one of the same degree commute. -/
theorem koszulSign_degree_residualPoint (b : Bool) (i j : ι) {r u : G.Res}
    (hd : G.deg u = G.deg r) :
    koszulSign StateRing ((G.variables ι).degree (residualPoint G b i r).1)
      ((G.variables ι).degree (residualPoint G (!b) j u).1) = 1 := by
  rw [koszulSign, Int.negOnePow_even]
  · simp
  · cases b
    · show Even (((G.deg r : ℤ) - 2) * (1 - (G.deg u : ℤ)))
      rw [hd, show ((G.deg r : ℤ) - 2) * (1 - (G.deg r : ℤ)) =
        -(((G.deg r : ℤ) - 2) * ((G.deg r : ℤ) - 2 + 1)) by ring, even_neg]
      exact Int.even_mul_succ_self _
    · show Even ((1 - (G.deg r : ℤ)) * ((G.deg u : ℤ) - 2))
      rw [hd, show (1 - (G.deg r : ℤ)) * ((G.deg r : ℤ) - 2) =
        -(((G.deg r : ℤ) - 2) * ((G.deg r : ℤ) - 2 + 1)) by ring, even_neg]
      exact Int.even_mul_succ_self _

/-- The master operator of a finite sum. -/
theorem masterOperator_sum (V : Interaction n P.M ι) (hA : IsClopen G.aPart) (hn : n ≠ 0)
    (oN : Manifold.Orientation (𝓡 n) P.N) {α : Type*} (s : Finset α)
    (f : α → List (G.variables ι).Point → StateRing) :
    masterOperator V G oN (∑ a ∈ s, f a) = ∑ a ∈ s, masterOperator V G oN (f a) := by
  refine map_sum (AddMonoidHom.mk' (masterOperator V G oN) fun X Y => ?_) f s
  funext l
  refine PowerSeries.ext fun K => ?_
  have hT : ∀ Z, PowerSeries.coeff K (boundaryOperator V G oN Z l) =
      PowerSeries.coeff K (truncatedLinear V oN K G hA Z l) :=
    fun Z => agreeUpTo_boundaryOperator G hA V hn oN K Z l K le_rfl
  simp only [masterOperator, Pi.add_apply, map_add, hT, residualLaplacian, mul_add,
    Finset.sum_add_distrib]
  abel

include hdeg

/-- **The derivation of the shear commutes with the master operator.** -/
theorem masterOperator_shearDerivation (V : Interaction n P.M ι) (hA : IsClopen G.aPart)
    (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) P.N)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    masterOperator V G oN (shearDerivation h F) = shearDerivation h (masterOperator V G oN F) := by
  have hterm : ∀ (y : Bool × ι × G.Res) (u : G.Res),
      masterOperator V G oN (algebraMap ℝ StateRing (shearMatrix h y.1 y.2.2 u) •
          mul (coordinateFactor G y) (insertion (residualPoint G y.1 y.2.1 u) F)) =
        algebraMap ℝ StateRing (shearMatrix h y.1 y.2.2 u) •
            mul (coordinateFactor G y)
              (insertion (residualPoint G y.1 y.2.1 u) (masterOperator V G oN F)) +
          (algebraMap ℝ StateRing (shearMatrix h y.1 y.2.2 u) * (constantCoefficient 1 2 *
              koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg y.2.2 : ℤ))))) •
            insertion (residualPoint G (!y.1) y.2.1 y.2.2)
              (insertion (residualPoint G y.1 y.2.1 u) F) := by
    intro y u
    rw [StateScaling.masterOperator_smul,
      masterOperator_mul_coordinateFactor V hA hn oN y (insertion_mem hF _),
      masterOperator_insertion_residualPoint V hA hn oN _ _ _ hF, mul_smul', smul_smul, smul_add,
      smul_smul, smul_smul]
    refine congrArg₂ (· + ·) ?_ rfl
    by_cases hne : shearMatrix h y.1 y.2.2 u = 0
    · simp [hne]
    rw [degree_residualPoint_eq hdeg y.1 y.2.1 hne, show ((y.1, y.2.1, y.2.2) : Bool × ι × G.Res) =
      y from rfl, koszulSign_mul_self, mul_one]
  rw [shearDerivation, masterOperator_sum V hA hn oN]
  simp only [masterOperator_sum V hA hn oN, hterm, Finset.sum_add_distrib]
  refine add_eq_left.2 ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm (f := fun r u => (algebraMap ℝ StateRing (shearMatrix h false r u) * _) • _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hd : G.deg u = G.deg r
  swap
  · simp [shearMatrix, hdeg r u (Ne.symm hd)]
  rw [show residualPoint G (!true) i r = residualPoint G false i r from rfl,
    show residualPoint G (!false) i u = residualPoint G true i u from rfl,
    insertion_insertion_comm hF (residualPoint G true i u) (residualPoint G false i r),
    show residualPoint G false i r = residualPoint G (!true) i r from rfl,
    koszulSign_degree_residualPoint true i i hd.symm, one_smul]
  simp [shearMatrix, hd]

omit [Fintype ι] in
/-- In every degree a square zero matrix has trace zero. -/
theorem sum_mul_diagonal_eq_zero (hh : h * h = 0) (f : ℕ → ℝ) :
    ∑ r, f (G.deg r) * h r r = 0 := by
  set D : Matrix G.Res G.Res ℝ := Matrix.diagonal fun r => f (G.deg r)
  have hcomm : D * h = h * D := by
    ext r u
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hd : G.deg r = G.deg u
    · rw [hd, mul_comm]
    · rw [hdeg r u hd, mul_zero, zero_mul]
  have hsq : (D * h) ^ 2 = 0 := by
    rw [pow_two, mul_assoc, ← mul_assoc h, ← hcomm, mul_assoc D, hh, mul_zero, mul_zero]
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hsq⟩).eq_zero
  simpa [Matrix.trace, D, Matrix.diagonal_mul] using ht

/-- **The function of the shear turns the master operator into its derivation.** -/
theorem masterOperator_shearFunction (hh : h * h = 0) (V : Interaction n P.M ι)
    (hA : IsClopen G.aPart) (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) P.N)
    {X : List (G.variables ι).Point → StateRing}
    (hX : X ∈ formalFunctionals (G.variables ι) StateRing) :
    masterOperator V G oN (shearFunction h X) =
      constantCoefficient 1 2 • shearDerivation h X -
        shearFunction h (masterOperator V G oN X) := by
  let κd : ℕ → StateRing := fun d => koszulSign StateRing (-1) d
  let sd : ℕ → StateRing := fun d => koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (d : ℤ)))
  let c : G.Res → G.Res → StateRing := fun r u =>
    -(κd (G.deg r) * sd (G.deg r) * algebraMap ℝ StateRing (h r u))
  let t : ι → G.Res → Bool × ι × G.Res := fun i r => (true, i, r)
  let f : ι → G.Res → Bool × ι × G.Res := fun i r => (false, i, r)
  have hterm : ∀ (i : ι) (r u : G.Res),
      masterOperator V G oN (c r u • mul (coordinateFactor G (t i r))
          (mul (coordinateFactor G (f i u)) X)) =
        -(c r u • mul (coordinateFactor G (t i r))
            (mul (coordinateFactor G (f i u)) (masterOperator V G oN X))) +
          constantCoefficient 1 2 • (algebraMap ℝ StateRing (h r u) •
            (mul (coordinateFactor G (t i r)) (insertion (residualPoint G true i u) X) -
              mul (coordinateFactor G (f i u)) (insertion (residualPoint G false i r) X)) -
            (if r = u then κd (G.deg r) * algebraMap ℝ StateRing (h r r) else 0) • X) := by
    intro i r u
    by_cases hne : h r u = 0
    · have hc : c r u = 0 := by simp [c, hne]
      rw [hc, hne, StateScaling.masterOperator_smul]
      simp only [zero_smul, map_zero, neg_zero, zero_add, zero_sub]
      by_cases hru : r = u
      · subst hru
        simp [hne]
      · simp [hru]
    have hd : G.deg u = G.deg r := by
      by_contra hd
      exact hne (hdeg r u (Ne.symm hd))
    have hdt : koszulSign StateRing (-1) ((G.variables ι).degree (Sum.inl (t i r))) =
        -κd (G.deg r) := by
      show koszulSign StateRing (-1) (1 - (G.deg r : ℤ)) = _
      rw [koszulSign, show (-1 : ℤ) * (1 - (G.deg r : ℤ)) = -1 * (G.deg r : ℤ) * -1 + -1 by ring,
        Int.negOnePow_add]
      simp [κd, koszulSign, Int.negOnePow_neg]
    have hdf : koszulSign StateRing (-1) ((G.variables ι).degree (Sum.inl (f i u))) =
        κd (G.deg r) := by
      show koszulSign StateRing (-1) ((G.deg u : ℤ) - 2) = _
      rw [hd]
      simp only [κd, koszulSign]
      congr 2
      rw [Int.negOnePow_eq_iff]
      exact ⟨1, by ring⟩
    have hff : koszulSign StateRing ((G.variables ι).degree (residualPoint G false i r).1)
        ((G.variables ι).degree (Sum.inl (f i u))) = κd (G.deg r) := by
      show koszulSign StateRing ((G.deg r : ℤ) - 2) ((G.deg u : ℤ) - 2) = _
      rw [hd]
      simp only [κd, koszulSign]
      congr 2
      rw [Int.negOnePow_eq_iff]
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self ((G.deg r : ℤ) - 2)
      exact ⟨k + 1, by linear_combination hk⟩
    have hval : coordinateFactor G (f i u) [residualPoint G false i r] =
        if r = u then 1 else 0 := by
      rw [coordinateFactor_residualPoint]
      simp [f]
    have hk : κd (G.deg r) * κd (G.deg r) = 1 := koszulSign_mul_self _ _
    have hs : sd (G.deg r) * sd (G.deg r) = 1 := koszulSign_mul_self _ _
    rw [StateScaling.masterOperator_smul,
      masterOperator_mul_coordinateFactor V hA hn oN (t i r)
        (mul_mem (coordinateFactor_mem _) hX),
      masterOperator_mul_coordinateFactor V hA hn oN (f i u) hX,
      show residualPoint G (!(t i r).1) (t i r).2.1 (t i r).2.2 = residualPoint G false i r from rfl,
      show residualPoint G (!(f i u).1) (f i u).2.1 (f i u).2.2 = residualPoint G true i u from rfl,
      insertion_mul_coordinateFactor, hdt, hdf, hff, hval, mul_add', mul_smul', mul_smul',
      show koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg (t i r).2.2 : ℤ))) = sd (G.deg r)
        from rfl,
      show koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg (f i u).2.2 : ℤ))) = sd (G.deg r)
        from by simp [f, sd, hd]]
    by_cases hru : r = u
    · subst hru
      simp only [if_pos, c]
      funext l
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination (κd (G.deg r) * sd (G.deg r) * algebraMap ℝ StateRing (h r r) *
          mul (coordinateFactor G (t i r)) (mul (coordinateFactor G (f i r)) (masterOperator V G oN X)) l +
        sd (G.deg r) * sd (G.deg r) * (algebraMap ℝ StateRing (h r r) * constantCoefficient 1 2 *
          (mul (coordinateFactor G (t i r)) (insertion (residualPoint G true i r) X) l -
            mul (coordinateFactor G (f i r)) (insertion (residualPoint G false i r) X) l))) * hk +
        (-(κd (G.deg r) * algebraMap ℝ StateRing (h r r) * constantCoefficient 1 2 * X l) +
          (algebraMap ℝ StateRing (h r r) * constantCoefficient 1 2 *
          (mul (coordinateFactor G (t i r)) (insertion (residualPoint G true i r) X) l -
            mul (coordinateFactor G (f i r)) (insertion (residualPoint G false i r) X) l))) * hs
    · simp only [hru, if_false, c]
      funext l
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination (κd (G.deg r) * sd (G.deg r) * algebraMap ℝ StateRing (h r u) *
          mul (coordinateFactor G (t i r)) (mul (coordinateFactor G (f i u)) (masterOperator V G oN X)) l +
        sd (G.deg r) * sd (G.deg r) * (algebraMap ℝ StateRing (h r u) * constantCoefficient 1 2 *
          (mul (coordinateFactor G (t i r)) (insertion (residualPoint G true i u) X) l -
            mul (coordinateFactor G (f i u)) (insertion (residualPoint G false i r) X) l))) * hk +
        ((algebraMap ℝ StateRing (h r u) * constantCoefficient 1 2 *
          (mul (coordinateFactor G (t i r)) (insertion (residualPoint G true i u) X) l -
            mul (coordinateFactor G (f i u)) (insertion (residualPoint G false i r) X) l))) * hs
  have htrace : ∑ i : ι, ∑ r : G.Res, ∑ u : G.Res,
      (if r = u then κd (G.deg r) * algebraMap ℝ StateRing (h r r) else 0) • X = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hd : ∀ d : ℕ, κd d = algebraMap ℝ StateRing (koszulSign ℝ (-1) d) := fun d => by
      simp [κd, koszulSign]
    simp only [hd, ← map_mul, ← map_sum,
      sum_mul_diagonal_eq_zero hdeg hh fun d => koszulSign ℝ (-1) d, map_zero, zero_smul]
  have hD : shearDerivation h X = ∑ i : ι, ∑ r : G.Res, ∑ u : G.Res,
      algebraMap ℝ StateRing (h r u) •
        (mul (coordinateFactor G (t i r)) (insertion (residualPoint G true i u) X) -
          mul (coordinateFactor G (f i u)) (insertion (residualPoint G false i r) X)) := by
    rw [shearDerivation]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]
    refine congrArg₂ (· + ·) (by simp [shearMatrix, t]) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp [shearMatrix, f, ← Finset.sum_neg_distrib]
  have hS : ∀ Y : List (G.variables ι).Point → StateRing, shearFunction h Y =
      ∑ i : ι, ∑ r : G.Res, ∑ u : G.Res, c r u • mul (coordinateFactor G (t i r))
        (mul (coordinateFactor G (f i u)) Y) := fun _ => rfl
  rw [hS X]
  simp only [masterOperator_sum V hA hn oN, hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.smul_sum]
  rw [← hS]
  simp only [Finset.sum_sub_distrib, htrace, sub_zero, ← hD]
  abel

omit hdeg [Fintype ι] in
/-- A product with a coordinate stays symmetric in the letters. -/
theorem isWordSymmetric_mul_coordinateFactor (y : Bool × ι × G.Res)
    {F : List (G.variables ι).Point → StateRing} (hF : IsWordSymmetric G F) :
    IsWordSymmetric G (mul (coordinateFactor G y) F) :=
  isWordSymmetric_splitSum (Φ := fun A B => coordinateFactor G y A * F B) (fun T pre post inA u v a b q α => by
      dsimp only
      rw [isResidualOnly_coordinateFactor y _ ⟨_, List.mem_append_right _ List.mem_cons_self,
          by simp [CompositeIndex.block?]⟩,
        isResidualOnly_coordinateFactor y _ ⟨_, List.mem_append_right _ List.mem_cons_self,
          by simp [CompositeIndex.block?]⟩]
      ring)
    fun S pre post inA u v a b q α => by
      dsimp only
      rw [hF pre post inA u v a b q α]
      ring

omit hdeg in
/-- The derivation of the shear keeps the symmetry in the letters. -/
theorem isWordSymmetric_shearDerivation {F : List (G.variables ι).Point → StateRing}
    (hF : IsWordSymmetric G F) : IsWordSymmetric G (shearDerivation h F) := by
  intro pre post inA u v a b q α
  simp only [shearDerivation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
  rw [isWordSymmetric_mul_coordinateFactor y
    (fun pre' post' => hF (residualPoint G y.1 y.2.1 r :: pre') post') pre post inA u v a b q α]
  ring

/-- **A shear changes a solution of the master equation by an exact term.** -/
theorem exists_primitive_shear (hh : h * h = 0) (V : Interaction n P.M ι)
    (hA : IsClopen G.aPart) (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) P.N)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (hF₀ : HasDegree 0 F)
    (hmaster : masterOperator V G oN F = 0) :
    ∃ ξ : List (G.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (G.variables ι) StateRing ∧ HasDegree (-1) ξ ∧
      (IsWordSymmetric G F → IsWordSymmetric G ξ) ∧
      masterOperator V G oN ξ = comap (shearMap ι h) F - F := by
  let a : ℕ → StateRing := fun j => algebraMap ℝ StateRing (((j + 1).factorial : ℝ)⁻¹)
  let D : ℕ → List (G.variables ι).Point → StateRing := fun j => (shearDerivation h)^[j] F
  let Φ : List (G.variables ι).Point → StateRing := fun l =>
    ∑ j ∈ Finset.range (l.length + 1), a j * D j l
  let ΦN : ℕ → List (G.variables ι).Point → StateRing := fun N =>
    ∑ j ∈ Finset.range N, a j • D j
  have hD : ∀ j, D j ∈ formalFunctionals (G.variables ι) StateRing := fun j => by
    induction j with
    | zero => exact hF
    | succ j ih =>
      simp only [D, Function.iterate_succ_apply']
      exact shearDerivation_mem ih
  have hN : ∀ (N : ℕ) l, l.length < N → ΦN N l = Φ l := fun N l hl => by
    simp only [ΦN, Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_subset (Finset.range_mono hl) fun j _ hj => ?_).symm
    rw [show D j l = 0 from iterate_shearDerivation_eq_zero hdeg hh l j
      (by simp only [Finset.mem_range, not_lt] at hj; omega) hF, mul_zero]
  have hΦN : ∀ N, ΦN N ∈ formalFunctionals (G.variables ι) StateRing := fun N =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hD j)
  have hlen : ∀ (pre post : List (G.variables ι).Point) (x : (G.variables ι).Point),
      (pre ++ x :: post).length < pre.length + post.length + 3 := fun pre post x => by
    simp only [List.length_append, List.length_cons]
    omega
  have hΦ : Φ ∈ formalFunctionals (G.variables ι) StateRing := by
    refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x z => ?_⟩
    · rw [← hN _ _ (hlen ..), ← hN _ _ (hlen ..), ← hN _ _ (hlen ..)]
      exact (hΦN _).1 pre post i v v'
    · rw [← hN _ _ (hlen ..), ← hN _ _ (hlen ..)]
      exact (hΦN _).2.1 pre post i c v
    · have hl : ∀ x z : (G.variables ι).Point,
          (pre ++ x :: z :: post).length < pre.length + post.length + 3 := fun x z => by
        simp only [List.length_append, List.length_cons]
        omega
      rw [← hN _ _ (hl x z), ← hN _ _ (hl z x)]
      exact (hΦN _).2.2 pre post x z
  have hMD : ∀ j, masterOperator V G oN (D j) = 0 := fun j => by
    induction j with
    | zero => exact hmaster
    | succ j ih =>
      simp only [D, Function.iterate_succ_apply']
      rw [masterOperator_shearDerivation hdeg V hA hn oN (hD j), ih]
      have hi : ∀ z : (G.variables ι).Point,
          insertion z (0 : List (G.variables ι).Point → StateRing) = 0 := fun _ => rfl
      simp only [shearDerivation, hi, mul_zero', smul_zero, Finset.sum_const_zero]
  have hMΦ : masterOperator V G oN Φ = 0 := by
    funext l
    refine PowerSeries.ext fun K => ?_
    obtain ⟨q, hq⟩ := hasCombinations_masterOperator (V := V) (G := G) oN hn hA K l
    let N := (q.map fun c => c.2.length).sum + 1
    have hq' : listKernelValue q Φ = listKernelValue q (ΦN N) :=
      listKernelValue_congr fun c hc => (hN N c.2 (Nat.lt_succ_of_le
        (List.le_sum_of_mem (List.mem_map_of_mem hc)))).symm
    rw [hq Φ K le_rfl, hq', ← hq (ΦN N) K le_rfl]
    simp only [ΦN, masterOperator_sum V hA hn oN, StateScaling.masterOperator_smul, hMD,
      smul_zero, Finset.sum_const_zero]
  have hDΦ : ∀ l, shearDerivation h Φ l =
      ∑ j ∈ Finset.range (l.length + 1), a j * D (j + 1) l := by
    intro l
    have hc : shearDerivation h Φ l = shearDerivation h (ΦN (l.length + 2)) l := by
      simp only [shearDerivation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ =>
        congrArg (_ * ·) (mul_congr_right _ l fun m hm => ?_)
      exact (hN _ _ (by simp only [List.length_cons]; omega)).symm
    rw [hc]
    simp only [ΦN, shearDerivation_sum, shearDerivation_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, D, ← Function.iterate_succ_apply']
    refine Finset.sum_range_succ _ (l.length + 1) |>.trans (add_eq_left.2 ?_)
    rw [iterate_shearDerivation_eq_zero hdeg hh l _ (by omega) hF, mul_zero]
  have hdegD : ∀ j, HasDegree 0 (D j) := fun j => by
    induction j with
    | zero => exact hF₀
    | succ j ih =>
      simp only [D, Function.iterate_succ_apply']
      intro l hl
      simp only [shearDerivation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases hne : shearMatrix h y.1 y.2.2 u = 0
      · simp [hne]
      have hins : HasDegree (-(G.variables ι).degree (Sum.inl y))
          (insertion (residualPoint G y.1 y.2.1 u) (D j)) := fun k hk =>
        ih _ (by
          rw [listDegree_cons, degree_residualPoint_eq hdeg y.1 y.2.1 hne,
            show ((y.1, y.2.1, y.2.2) : Bool × ι × G.Res) = y from rfl]
          intro h0
          exact hk (by omega))
      rw [(hasDegree_coordinateFactor y).mul hins l (by simpa using hl), mul_zero]
  have hdegΦ : HasDegree 0 Φ := fun l hl =>
    Finset.sum_eq_zero fun j _ => by rw [hdegD j l hl, mul_zero]
  refine ⟨constantCoefficient 1 (-2) • shearFunction h Φ, ?_, ?_, fun hw => ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun r _ =>
      Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (mul_mem (coordinateFactor_mem _)
        (mul_mem (coordinateFactor_mem _) hΦ)))
  · intro l hl
    simp only [shearFunction, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero
      fun u _ => ?_, mul_zero]
    by_cases hne : h r u = 0
    · simp [hne]
    rw [(hasDegree_coordinateFactor _).mul ((hasDegree_coordinateFactor _).mul hdegΦ) l ?_,
      mul_zero]
    have hd : G.deg r = G.deg u := by
      by_contra hd
      exact hne (hdeg r u hd)
    show _ ≠ (1 - (G.deg r : ℤ)) + (((G.deg u : ℤ) - 2) + 0)
    omega
  · have hΦw : IsWordSymmetric G Φ := by
      intro pre post inA u v b c q α
      have hDw : ∀ j, IsWordSymmetric G (D j) := fun j => by
        induction j with
        | zero => exact hw
        | succ j ih =>
          simp only [D, Function.iterate_succ_apply']
          exact isWordSymmetric_shearDerivation ih
      simp only [Φ, List.length_append, List.length_cons, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hDw j pre post inA u v b c q α]; ring
    intro pre post inA u v b c q α
    simp only [shearFunction, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun w _ => ?_
    rw [isWordSymmetric_mul_coordinateFactor _ (isWordSymmetric_mul_coordinateFactor _ hΦw)
      pre post inA u v b c q α]
    ring
  rw [StateScaling.masterOperator_smul, masterOperator_shearFunction hdeg hh V hA hn oN hΦ, hMΦ,
    show shearFunction h (0 : List (G.variables ι).Point → StateRing) = 0 by
      simp [shearFunction, mul_zero'], sub_zero, smul_smul, constantCoefficient_mul]
  funext l
  rw [one_mul, neg_add_cancel, constantCoefficient_one_zero, one_smul, hDΦ, Pi.sub_apply,
    comap_shearMap_eq_sum hdeg hh l (l.length + 2) (by omega) hF,
    Finset.sum_range_succ' _ (l.length + 1), Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
    one_mul, Function.iterate_zero, id_eq, add_sub_cancel_right]

end QuantisationTheory.BVBFV
