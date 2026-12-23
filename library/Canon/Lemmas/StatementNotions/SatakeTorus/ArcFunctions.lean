import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.Points
import Canon.Lemmas.StatementNotions.SatakeTorus.CrystalDescent
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Functions on the arc group of a torus that depend on reduced points alone

In characteristic zero a function on the arc group of a torus, natural in the algebra and taking
equal values along two maps of algebras that agree modulo nilpotents, is constant: along the path
`g(st)` its derivative in `s` vanishes, and so does that of its restriction to the torus along each
cocharacter.

## Main results

* `StatementNotions.SatakeTorus.eq_apply_one`: such a function is constant.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open scoped Polynomial

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k]

/-- Maps of algebras that differ by nilpotents agree on the reduced quotients. -/
theorem redMap_eq {R S : CommAlgCat.{u} k} (f f' : R ⟶ S)
    (h : ∀ x, IsNilpotent (f.hom x - f'.hom x)) : redMap f = redMap f' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq.2 (mem_nilradical.2 (h x))

/-- A dual number without constant term is nilpotent. -/
theorem isNilpotent_of_fst_eq_zero {A : Type*} [CommRing A] {x : DualNumber A}
    (h : TrivSqZeroExt.fst x = 0) : IsNilpotent x :=
  ⟨2, by rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, h, TrivSqZeroExt.inl_zero, zero_add, pow_two,
    TrivSqZeroExt.inr_mul_inr]⟩

variable {M : Type u} [AddCommGroup M]
  (P : ∀ R : CommAlgCat.{u} k, ArcGroup k (AddMonoidAlgebra k M) R → R)

/-- A function on the arcs is natural in the algebra. -/
def IsNaturalArcFunction : Prop :=
  ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S) (g : ArcGroup k (AddMonoidAlgebra k M) R),
    f.hom (P R g) = P S (pointsMap k _ (PowerSeries.mapAlgHom f.hom) g)

/-- A function on the arcs takes equal values along maps that agree on reduced quotients. -/
def IsReducedArcFunction : Prop :=
  ∀ ⦃R S : CommAlgCat.{u} k⦄ (f f' : R ⟶ S), redMap f = redMap f' →
    ∀ g : ArcGroup k (AddMonoidAlgebra k M) R, f.hom (P R g) = f'.hom (P R g)

section Path

variable (R : CommAlgCat.{u} k)

/-- The rescaling of a series by the variable of polynomials. -/
def pathSeries : PowerSeries R →ₐ[k] PowerSeries R[X] :=
  { (PowerSeries.rescale (Polynomial.X : R[X])).comp (PowerSeries.map Polynomial.C) with
    commutes' := fun c => PowerSeries.ext fun n => by
      change PowerSeries.coeff n (PowerSeries.rescale Polynomial.X
        (PowerSeries.map Polynomial.C (algebraMap k (PowerSeries R) c))) = _
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.algebraMap_apply,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, PowerSeries.coeff_C]
      split_ifs with hn
      · subst hn
        rw [pow_zero, one_mul]
        rfl
      · rw [map_zero, mul_zero] }

/-- The value of the variable. -/
abbrev evalHom (a : R) : CommAlgCat.of k R[X] ⟶ R :=
  CommAlgCat.ofHom ((Polynomial.aeval a).restrictScalars k)

theorem eval_pathSeries (a : R) (s : PowerSeries R) :
    PowerSeries.mapAlgHom (evalHom R a).hom (pathSeries R s) = PowerSeries.rescale a s := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, PowerSeries.coeff_rescale]
  change Polynomial.aeval a (PowerSeries.coeff n (PowerSeries.rescale Polynomial.X
    (PowerSeries.map Polynomial.C s))) = _
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C]
  rfl

/-- The polynomial in a dual variable. -/
def taylorHom : CommAlgCat.of k R[X] ⟶ CommAlgCat.of k (DualNumber R[X]) :=
  CommAlgCat.ofHom
    { toFun := fun p => TrivSqZeroExt.inl p + TrivSqZeroExt.inr (Polynomial.derivative p)
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun p q => by ext <;> simp
      map_mul' := fun p q => by
        ext <;> simp [Polynomial.derivative_mul]
        ring
      commutes' := fun c => by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl'] }

end Path

variable {P} [CharZero k] (hP : IsNaturalArcFunction P) (hr : IsReducedArcFunction P)

include hr in
/-- The function of a polynomial family of arcs is constant. -/
theorem eval_eq_eval (R : CommAlgCat.{u} k)
    (γ : ArcGroup k (AddMonoidAlgebra k M) (CommAlgCat.of k R[X])) (a b : R) :
    (evalHom R a).hom (P _ γ) = (evalHom R b).hom (P _ γ) := by
  set p : R[X] := P _ γ
  let i : CommAlgCat.of k R[X] ⟶ CommAlgCat.of k (DualNumber R[X]) :=
    CommAlgCat.ofHom ((TrivSqZeroExt.inlAlgHom k R[X] R[X]))
  have h := hr i (taylorHom R) (redMap_eq _ _ fun q => isNilpotent_of_fst_eq_zero (by
    simp [i, taylorHom])) γ
  have hd : Polynomial.derivative p = 0 := by
    have h' := congrArg TrivSqZeroExt.snd h
    simpa [i, taylorHom] using h'.symm
  obtain ⟨c, hc⟩ : ∃ c, p = Polynomial.C c := by
    refine ⟨p.coeff 0, Polynomial.ext fun n => ?_⟩
    cases n with
    | zero => rw [Polynomial.coeff_C_zero]
    | succ n =>
      rw [Polynomial.coeff_C_succ]
      have hn := congrArg (fun q => Polynomial.coeff q n) hd
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hn
      have hu : IsUnit ((n : R) + 1) := by
        have : algebraMap k R ((n : k) + 1) = (n : R) + 1 := by simp
        rw [← this]
        exact (Ne.isUnit (Nat.cast_add_one_ne_zero n)).map _
      exact hu.mul_left_eq_zero.1 hn
  change Polynomial.aeval a p = Polynomial.aeval b p
  rw [hc, Polynomial.aeval_C, Polynomial.aeval_C]

variable (R : CommAlgCat.{u} k)

/-- The constant series. -/
abbrev constSeries : (R : Type u) →ₐ[k] PowerSeries R := IsScalarTower.toAlgHom k R (PowerSeries R)

/-- The constant term of a series. -/
abbrev constantTerm : PowerSeries R →ₐ[k] (R : Type u) :=
  { (PowerSeries.constantCoeff : PowerSeries R →+* R) with
    commutes' := fun c => by
      rw [PowerSeries.algebraMap_apply]
      exact PowerSeries.constantCoeff_C _ }

include hP hr in
/-- The function is that of the constant terms. -/
theorem eq_apply_const (g : ArcGroup k (AddMonoidAlgebra k M) R) :
    P R g = P R (pointsMap k _ (constSeries R) (pointsMap k _ (constantTerm R) g)) := by
  have h := eval_eq_eval hr R (pointsMap k _ (pathSeries R) g) 1 0
  rw [hP, hP] at h
  refine Eq.trans ?_ (h.trans (congrArg (P R) ?_))
  · refine congrArg (P R) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_)))
    change g.val.ofConv x = PowerSeries.mapAlgHom (evalHom R 1).hom (pathSeries R (g.val.ofConv x))
    rw [eval_pathSeries, PowerSeries.rescale_one, RingHom.id_apply]
  · refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
    change PowerSeries.mapAlgHom (evalHom R 0).hom (pathSeries R (g.val.ofConv x)) =
      PowerSeries.C (PowerSeries.constantCoeff (g.val.ofConv x))
    rw [eval_pathSeries, PowerSeries.rescale_zero_apply]

variable [Module.Free ℤ M]

include hP hr in
/-- The function at the constant arcs is constant. -/
theorem exists_apply_constSeries_eq :
    ∃ c : k, ∀ (R : CommAlgCat.{u} k) (x : Points k (AddMonoidAlgebra k M) R),
      P R (pointsMap k _ (constSeries R) x) = algebraMap k R c := by
  let H : CommAlgCat.{u} k := CommAlgCat.of k (AddMonoidAlgebra k M)
  let p : AddMonoidAlgebra k M :=
    P H (pointsMap k _ (constSeries H) (universalPoint k (AddMonoidAlgebra k M)))
  have hnat : ∀ (R : CommAlgCat.{u} k) (x : Points k (AddMonoidAlgebra k M) R),
      P R (pointsMap k _ (constSeries R) x) = x.val.ofConv p := fun R x => by
    let f : H ⟶ R := CommAlgCat.ofHom x.val.ofConv
    change _ = f.hom (P H _)
    rw [hP]
    refine congrArg (P R) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y => ?_)))
    change PowerSeries.C (x.val.ofConv y) =
      PowerSeries.mapAlgHom f.hom (PowerSeries.C y)
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
    rfl
  have hsupp : ∀ χ : M, χ ≠ 0 → p.coeff χ = 0 := fun χ hχ => by
    let b := Module.Free.chooseBasis ℤ M
    obtain ⟨i, hi⟩ : ∃ i, b.repr χ i ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hχ (b.repr.injective (by ext i; simp [hh i]))
    let φ : M →+ k := (Int.castAddHom k).comp ((b.coord i).toAddMonoidHom)
    have hφ : φ χ ≠ 0 := Int.cast_ne_zero.2 hi
    let D : CommAlgCat.{u} k := CommAlgCat.of k (DualNumber (AddMonoidAlgebra k M))
    let F : Multiplicative M →* DualNumber (AddMonoidAlgebra k M) :=
      { toFun := fun a => TrivSqZeroExt.inl (AddMonoidAlgebra.single a.toAdd 1) +
          TrivSqZeroExt.inr (φ a.toAdd • AddMonoidAlgebra.single a.toAdd 1)
        map_one' := by ext <;> simp [AddMonoidAlgebra.one_def]
        map_mul' := fun a a' => by
          ext <;> simp [AddMonoidAlgebra.single_mul_single, add_smul, add_comm] }
    let f₀ : H ⟶ D := CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k _ _)
    let f₁ : H ⟶ D := CommAlgCat.ofHom (AddMonoidAlgebra.lift k _ M F)
    have hfst : ∀ x, TrivSqZeroExt.fst (f₁.hom x) = x ∧
        ∀ ξ, (TrivSqZeroExt.snd (f₁.hom x)).coeff ξ = φ ξ * (x : AddMonoidAlgebra k M).coeff ξ := by
      intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp [f₁]
      | add x x' hx hx' =>
        refine ⟨by rw [map_add, TrivSqZeroExt.fst_add, hx.1, hx'.1], fun ξ => ?_⟩
        rw [map_add, TrivSqZeroExt.snd_add]
        exact (congrArg₂ (· + ·) (hx.2 ξ) (hx'.2 ξ)).trans (by rw [← mul_add]; rfl)
      | single m r =>
        have e : f₁.hom (AddMonoidAlgebra.single m r) = r • F (Multiplicative.ofAdd m) :=
          AddMonoidAlgebra.lift_single F m r
        rw [e, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]
        refine ⟨?_, fun ξ => ?_⟩
        · change r • (AddMonoidAlgebra.single m (1 : k) + 0) = _
          simp
        · change (r • (0 + φ m • AddMonoidAlgebra.single m (1 : k))).coeff ξ = _
          rcases eq_or_ne m ξ with rfl | hm
          · simp [mul_comm]
          · simp [Finsupp.single_eq_of_ne (Ne.symm hm)]
    have h := hr f₀ f₁ (redMap_eq _ _ fun x => isNilpotent_of_fst_eq_zero (by
      change TrivSqZeroExt.fst (f₀.hom x - f₁.hom x) = 0
      rw [TrivSqZeroExt.fst_sub, (hfst x).1]
      exact sub_self _)) (pointsMap k _ (constSeries H) (universalPoint k (AddMonoidAlgebra k M)))
    have h' := congrArg (fun y => (TrivSqZeroExt.snd y).coeff χ) h
    have h'' : (0 : k) = φ χ * p.coeff χ := h'.trans ((hfst p).2 χ)
    exact (mul_eq_zero.1 h''.symm).resolve_left hφ
  refine ⟨p.coeff 0, fun R x => ?_⟩
  have hp : p = algebraMap k _ (p.coeff 0) := AddMonoidAlgebra.ext (Finsupp.ext fun χ => by
    rcases eq_or_ne χ 0 with rfl | h
    · simp
    · rw [hsupp χ h]
      simp [h])
  rw [hnat, hp, AlgHom.commutes, ← hp]

include hP hr in
/-- **A function on the arcs of a torus that depends on reduced points alone is constant.** -/
theorem eq_apply_one (g : ArcGroup k (AddMonoidAlgebra k M) R) : P R g = P R 1 := by
  obtain ⟨c, hc⟩ := exists_apply_constSeries_eq hP hr
  rw [eq_apply_const hP hr R g, hc, ← hc R 1, map_one]

end StatementNotions.SatakeTorus

end
