import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series over a commutative dg algebra

For a commutative dg algebra `R` the power series in one variable of degree zero with coefficients
in `R`, in each degree all series with coefficients of that degree, form a commutative dg algebra
with the differential of the coefficients.

## Main definitions

* `SatakeTheory.seriesAlgebra R`: the dg algebra of power series.
* `SatakeTheory.seriesEntry R l`: the coefficients.
* `SatakeTheory.seriesIncl R`: the map from `R` to it.
* `SatakeTheory.seriesVar R`: the variable, and `SatakeTheory.seriesShift R`: division by it.
-/

universe u v

open CategoryTheory PowerSeries CommDGAlgCat

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

section Coefficients

variable (R : DGAlgCat.{v} k)

/-- The series with coefficients of degree `n`. -/
def seriesDeg (n : ℤ) : Submodule k R.carrier⟦X⟧ where
  carrier := {p | ∀ l, coeff l p ∈ R.deg n}
  add_mem' hp hq l := by
    rw [map_add]
    exact add_mem (hp l) (hq l)
  zero_mem' l := by
    rw [map_zero]
    exact zero_mem _
  smul_mem' c p hp l := Submodule.smul_mem _ c (hp l)

variable {R} in
theorem mem_seriesDeg {n : ℤ} {p : R.carrier⟦X⟧} :
    p ∈ seriesDeg R n ↔ ∀ l, coeff l p ∈ R.deg n :=
  Iff.rfl

variable {R} in
theorem C_mem_seriesDeg {n : ℤ} {a : R.carrier} (ha : a ∈ R.deg n) :
    C a ∈ seriesDeg R n := fun l => by
  rw [coeff_C]
  split_ifs
  exacts [ha, zero_mem _]

theorem one_mem_seriesDeg : (1 : R.carrier⟦X⟧) ∈ seriesDeg R 0 := by
  rw [← map_one C]
  exact C_mem_seriesDeg (SetLike.one_mem_graded R.deg)

variable {R} in
theorem mul_mem_seriesDeg {m n : ℤ} {p q : R.carrier⟦X⟧} (hp : p ∈ seriesDeg R m)
    (hq : q ∈ seriesDeg R n) : p * q ∈ seriesDeg R (m + n) := fun l => by
  rw [coeff_mul]
  exact sum_mem fun i _ => SetLike.mul_mem_graded (hp i.1) (hq i.2)

/-- The series with coefficients of finitely many degrees. -/
def seriesSubalgebra : Subalgebra k R.carrier⟦X⟧ :=
  Submodule.toSubalgebra (⨆ n, seriesDeg R n)
    (Submodule.mem_iSup_of_mem 0 (one_mem_seriesDeg R)) fun p q hp hq => by
      refine (show (⨆ m, seriesDeg R m) * (⨆ n, seriesDeg R n) ≤ ⨆ l, seriesDeg R l from ?_)
        (Submodule.mul_mem_mul hp hq)
      rw [Submodule.iSup_mul]
      refine iSup_le fun m => ?_
      rw [Submodule.mul_iSup]
      exact iSup_le fun n => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mem_iSup_of_mem (m + n) (mul_mem_seriesDeg ha hb)

/-- A coefficient of a series. -/
def seriesCoeff (l : ℕ) : seriesSubalgebra R →ₗ[k] R.carrier where
  toFun p := coeff l p.1
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := rfl

variable {R} in
theorem seriesSubalgebra_ext {p q : seriesSubalgebra R}
    (h : ∀ l, seriesCoeff R l p = seriesCoeff R l q) : p = q :=
  Subtype.ext (PowerSeries.ext h)

/-- The homogeneous parts of the algebra of series. -/
def seriesGrading (n : ℤ) : Submodule k (seriesSubalgebra R) :=
  (seriesDeg R n).comap (seriesSubalgebra R).val.toLinearMap

theorem isInternal_seriesGrading : DirectSum.IsInternal (seriesGrading R) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun p hp hp' => seriesSubalgebra_ext fun l => ?_
    refine (Submodule.disjoint_def.1
      ((DirectSum.Decomposition.isInternal R.deg).submodule_iSupIndep n)) _ (hp l) ?_
    refine (show (⨆ j, ⨆ _ : j ≠ n, seriesGrading R j) ≤
      (⨆ j, ⨆ _ : j ≠ n, R.deg j).comap (seriesCoeff R l) from
        iSup₂_le fun j hj q hq => ?_) hp'
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hq l))
  · refine eq_top_iff.2 fun p _ => ?_
    obtain ⟨p, hp⟩ := p
    have h : (⨆ n, seriesDeg R n) ≤
        (⨆ n, seriesGrading R n).map (seriesSubalgebra R).val.toLinearMap :=
      iSup_le fun n q hq => ⟨⟨q, Submodule.mem_iSup_of_mem n hq⟩,
        Submodule.mem_iSup_of_mem n hq, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h hp
    exact hq

instance : GradedAlgebra (seriesGrading R) where
  one_mem := one_mem_seriesDeg R
  mul_mem _ _ _ _ hp hq := mul_mem_seriesDeg hp hq
  toDecomposition := (isInternal_seriesGrading R).chooseDecomposition

/-- The differential of the coefficients, on all series. -/
def coeffwiseD : R.carrier⟦X⟧ →ₗ[k] R.carrier⟦X⟧ where
  toFun p := PowerSeries.mk fun l => R.d (coeff l p)
  map_add' p q := PowerSeries.ext fun l => by simp
  map_smul' c p := PowerSeries.ext fun l => by
    show _ = c • coeff l (PowerSeries.mk fun l => R.d (coeff l p))
    rw [coeff_mk, coeff_mk]
    exact R.d.map_smul c (coeff l p)

theorem coeff_coeffwiseD (l : ℕ) (p : R.carrier⟦X⟧) :
    coeff l (coeffwiseD R p) = R.d (coeff l p) := by
  rw [show coeffwiseD R p = PowerSeries.mk fun l => R.d (coeff l p) from rfl, coeff_mk]

/-- The differential of the coefficients. -/
def seriesD : seriesSubalgebra R →ₗ[k] seriesSubalgebra R :=
  (coeffwiseD R).restrict fun p hp => by
    refine (show (⨆ n, seriesDeg R n) ≤ (⨆ n, seriesDeg R n).comap (coeffwiseD R) from
      iSup_le fun n q hq => Submodule.mem_iSup_of_mem (n - 1) fun l => ?_) hp
    rw [coeff_coeffwiseD]
    exact R.d_mem (hq l)

theorem seriesCoeff_seriesD (l : ℕ) (p : seriesSubalgebra R) :
    seriesCoeff R l (seriesD R p) = R.d (seriesCoeff R l p) :=
  coeff_coeffwiseD R l p.1

theorem seriesCoeff_mul (l : ℕ) (p q : seriesSubalgebra R) :
    seriesCoeff R l (p * q) =
      ∑ i ∈ Finset.antidiagonal l, seriesCoeff R i.1 p * seriesCoeff R i.2 q :=
  coeff_mul _ _ _

theorem seriesD_mem {n : ℤ} {p : seriesSubalgebra R} (hp : p ∈ seriesGrading R n) :
    seriesD R p ∈ seriesGrading R (n - 1) := fun l => by
  rw [show coeff l _ = _ from seriesCoeff_seriesD R l p]
  exact R.d_mem (hp l)

theorem seriesD_mul {m : ℤ} {p : seriesSubalgebra R} (q : seriesSubalgebra R)
    (hp : p ∈ seriesGrading R m) :
    seriesD R (p * q) = seriesD R p * q + (m.negOnePow : ℤ) • (p * seriesD R q) :=
  seriesSubalgebra_ext fun l => by
    rw [seriesCoeff_seriesD, map_add, map_zsmul, seriesCoeff_mul, seriesCoeff_mul,
      seriesCoeff_mul, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [seriesCoeff_seriesD, seriesCoeff_seriesD]
    exact R.d_mul _ (hp i.1)

end Coefficients

/-- The commutative dg algebra of power series with coefficients in a commutative dg algebra. -/
def seriesAlgebra (R : CommDGAlgCat.{v} k) : CommDGAlgCat.{v} k where
  obj :=
    { carrier := seriesSubalgebra R.obj
      deg := seriesGrading R.obj
      d := seriesD R.obj
      d_mem := seriesD_mem R.obj
      d_d := fun p => seriesSubalgebra_ext fun l => by
        rw [seriesCoeff_seriesD, seriesCoeff_seriesD, R.obj.d_d, map_zero]
      d_mul := seriesD_mul R.obj }
  property := fun {m n p q} hp hq => seriesSubalgebra_ext fun l => by
    have h := seriesCoeff_mul R.obj l q p
    rw [← Finset.Nat.sum_antidiagonal_swap] at h
    refine (seriesCoeff_mul R.obj l p q).trans (Eq.trans ?_
      ((congrArg (((m * n).negOnePow : ℤ) • ·) h).symm.trans
        (map_zsmul (seriesCoeff R.obj l) _ _).symm))
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => R.property (hp i.1) (hq i.2)

section Algebra

variable (R : CommDGAlgCat.{v} k)

/-- A coefficient of an element of the algebra of power series. -/
def seriesEntry (l : ℕ) : (seriesAlgebra R).obj.carrier →ₗ[k] R.obj.carrier :=
  seriesCoeff R.obj l

variable {R}

theorem seriesEntry_ext {p q : (seriesAlgebra R).obj.carrier}
    (h : ∀ l, seriesEntry R l p = seriesEntry R l q) : p = q :=
  seriesSubalgebra_ext h

theorem mem_deg_seriesAlgebra {n : ℤ} {p : (seriesAlgebra R).obj.carrier} :
    p ∈ (seriesAlgebra R).obj.deg n ↔ ∀ l, seriesEntry R l p ∈ R.obj.deg n :=
  Iff.rfl

/-- Homogeneous coefficients of one degree are those of a series. -/
theorem exists_series {n : ℤ} (c : ℕ → R.obj.carrier) (hc : ∀ l, c l ∈ R.obj.deg n) :
    ∃ p ∈ (seriesAlgebra R).obj.deg n, ∀ l, seriesEntry R l p = c l := by
  have h : PowerSeries.mk c ∈ seriesDeg R.obj n := fun l => by
    rw [coeff_mk]
    exact hc l
  exact ⟨⟨PowerSeries.mk c, Submodule.mem_iSup_of_mem n h⟩, h, fun l => coeff_mk l c⟩

theorem seriesEntry_d (l : ℕ) (p : (seriesAlgebra R).obj.carrier) :
    seriesEntry R l ((seriesAlgebra R).obj.d p) = R.obj.d (seriesEntry R l p) :=
  seriesCoeff_seriesD R.obj l p

theorem seriesEntry_mul (l : ℕ) (p q : (seriesAlgebra R).obj.carrier) :
    seriesEntry R l (p * q) =
      ∑ i ∈ Finset.antidiagonal l, seriesEntry R i.1 p * seriesEntry R i.2 q :=
  seriesCoeff_mul R.obj l p q

theorem C_mem_seriesSubalgebra (a : R.obj.carrier) : C a ∈ seriesSubalgebra R.obj := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | @homogeneous n a => exact Submodule.mem_iSup_of_mem n (C_mem_seriesDeg a.2)

variable (R) in
/-- The constant series. -/
def seriesIncl : R ⟶ seriesAlgebra R :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.codRestrict
        { (C : R.obj.carrier →+* R.obj.carrier⟦X⟧) with
          commutes' := fun _ => PowerSeries.algebraMap_apply.symm }
        (seriesSubalgebra R.obj) C_mem_seriesSubalgebra
      map_mem := C_mem_seriesDeg
      map_d := fun a => seriesEntry_ext fun l => by
        refine (coeff_C l (R.obj.d a)).trans (Eq.trans ?_ (seriesEntry_d l _).symm)
        refine Eq.trans ?_ (congrArg R.obj.d (coeff_C l a)).symm
        split_ifs
        exacts [rfl, (map_zero _).symm] }

theorem seriesEntry_zero_incl (a : R.obj.carrier) :
    seriesEntry R 0 ((seriesIncl R).hom.toAlgHom a) = a :=
  coeff_zero_C a

theorem seriesEntry_succ_incl (l : ℕ) (a : R.obj.carrier) :
    seriesEntry R (l + 1) ((seriesIncl R).hom.toAlgHom a) = 0 :=
  coeff_succ_C

theorem seriesEntry_incl_mul (l : ℕ) (a : R.obj.carrier) (p : (seriesAlgebra R).obj.carrier) :
    seriesEntry R l ((seriesIncl R).hom.toAlgHom a * p) = a * seriesEntry R l p :=
  coeff_C_mul l p.1 a

theorem seriesEntry_mul_incl (l : ℕ) (p : (seriesAlgebra R).obj.carrier) (a : R.obj.carrier) :
    seriesEntry R l (p * (seriesIncl R).hom.toAlgHom a) = seriesEntry R l p * a :=
  coeff_mul_C l p.1 a

theorem seriesEntry_twist (l : ℕ) (p : (seriesAlgebra R).obj.carrier) :
    seriesEntry R l (DerivedGeometry.Twist.twist (seriesAlgebra R).obj p) =
      DerivedGeometry.Twist.twist R.obj (seriesEntry R l p) := by
  induction p using DirectSum.Decomposition.inductionOn (seriesAlgebra R).obj.deg with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | @homogeneous n p =>
    rw [DerivedGeometry.Twist.twist_apply p.2, map_zsmul,
      DerivedGeometry.Twist.twist_apply (mem_deg_seriesAlgebra.1 p.2 l)]

variable (R) in
/-- The variable. -/
def seriesVar : zeroCycles (seriesAlgebra R) :=
  have h : (X : R.obj.carrier⟦X⟧) ∈ seriesDeg R.obj 0 := fun l => by
    rw [coeff_X]
    split_ifs
    exacts [SetLike.one_mem_graded R.obj.deg, zero_mem _]
  ⟨⟨X, Submodule.mem_iSup_of_mem 0 h⟩, h, seriesEntry_ext fun l => by
    refine (seriesEntry_d l _).trans ((congrArg R.obj.d (coeff_X l)).trans ?_)
    rw [map_zero]
    split_ifs
    exacts [DGAlgCat.d_unit _, map_zero _]⟩

theorem seriesEntry_zero_var_mul (p : (seriesAlgebra R).obj.carrier) :
    seriesEntry R 0 ((seriesVar R).1 * p) = 0 :=
  coeff_zero_X_mul p.1

theorem seriesEntry_succ_var_mul (l : ℕ) (p : (seriesAlgebra R).obj.carrier) :
    seriesEntry R (l + 1) ((seriesVar R).1 * p) = seriesEntry R l p :=
  coeff_succ_X_mul l p.1

variable (R) in
/-- Division by the variable: the coefficients move down by one. -/
def seriesShift : (seriesAlgebra R).obj.carrier →+ (seriesAlgebra R).obj.carrier :=
  let S : R.obj.carrier⟦X⟧ →ₗ[k] R.obj.carrier⟦X⟧ :=
    { toFun := fun p => PowerSeries.mk fun l => coeff (l + 1) p
      map_add' := fun p q => PowerSeries.ext fun l => by simp
      map_smul' := fun c p => PowerSeries.ext fun l => by
        rw [coeff_mk]
        exact congrArg (c • ·) (coeff_mk l fun l => coeff (l + 1) p).symm }
  (S.restrict (p := Subalgebra.toSubmodule (seriesSubalgebra R.obj))
    (q := Subalgebra.toSubmodule (seriesSubalgebra R.obj)) fun p hp => by
      refine (show (⨆ n, seriesDeg R.obj n) ≤ (⨆ n, seriesDeg R.obj n).comap S from
        iSup_le fun n q hq => Submodule.mem_iSup_of_mem n fun l => ?_) hp
      exact (coeff_mk l fun l => coeff (l + 1) q).symm ▸ hq (l + 1)).toAddMonoidHom

theorem seriesEntry_shift (l : ℕ) (p : (seriesAlgebra R).obj.carrier) :
    seriesEntry R l (seriesShift R p) = seriesEntry R (l + 1) p :=
  coeff_mk l fun l => coeff (l + 1) p.1

end Algebra

end SatakeTheory

end
