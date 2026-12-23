/-
Polynomial cohomology rings from Gysin sequences.
-/
import Canon.Lemmas.SingularCohomology.SphereTorusStep
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Polynomial cohomology rings from Gysin sequences

Classes of even degrees are central, so they define a homomorphism of a polynomial ring to the
cohomology ring.  If the cohomology of `S` is polynomial on the pull-backs of classes of `B`
along `f : S → B` and the sequence `0 → H^n(B) → H^(n + m)(B) → H^(n + m)(S) → 0` of the product
with a class `e` of even degree `m` and the pull-back is exact, then the cohomology of `B` is
polynomial on these classes and `e`.

## Main definitions

* `AlgebraicTopology.evenEval R w hw v`: the homomorphism of classes `v i` of even degrees `w i`.
* `AlgebraicTopology.quadraticPolynomialEquiv R`: the isomorphism of `R[h, t][X]/(X² - hX - t)`
  with `R[c, e]` that sends `h` to `c`, `t` to `-e (c - e)` and `X` to `c - e`.

## Main results

* `AlgebraicTopology.bijective_evenEval_option`: the cohomology of `B` is polynomial.
* `AlgebraicTopology.bijective_evenEval_isEmpty`: the start, an acyclic space.
* `AlgebraicTopology.of_evenEval_apply`: the degrees correspond to the weighted degrees.
* `AlgebraicTopology.exists_quadraticAlgEquiv`: the form `R[h, t][X]/(X² - hX - t)` of a
  polynomial cohomology ring on two classes of degree two.
-/

universe u w w'

open DirectSum MvPolynomial

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {σ : Type w'} (wt : σ → ℕ) (hwt : ∀ i, Even (wt i))

/-- The homomorphism from a polynomial ring to the cohomology ring given by classes of even
degree. -/
noncomputable def evenEval (v : ∀ i, singularCohomologyB R X R (wt i)) :
    MvPolynomial σ R →ₐ[R] ⨁ n, singularCohomologyB R X R n :=
  (Subalgebra.center R (⨁ n, singularCohomologyB R X R n)).val.comp
    (MvPolynomial.aeval fun i =>
      ⟨DirectSum.of (fun n => singularCohomologyB R X R n) (wt i) (v i),
        Subalgebra.mem_center_iff.2 fun b => (commute_of_even R (hwt i) (v i) b).eq.symm⟩)

variable {v : ∀ i, singularCohomologyB R X R (wt i)}

/-- The value on a variable. -/
theorem evenEval_X (i : σ) :
    evenEval R wt hwt v (MvPolynomial.X i) =
      DirectSum.of (fun n => singularCohomologyB R X R n) (wt i) (v i) := by
  simp [evenEval]

/-- The value on a monomial is homogeneous of its weight. -/
theorem exists_evenEval_monomial (d : σ →₀ ℕ) (r : R) :
    ∃ y, evenEval R wt hwt v (monomial d r) =
      DirectSum.of (fun n => singularCohomologyB R X R n) (Finsupp.weight wt d) y := by
  suffices h : ∃ y, evenEval R wt hwt v (monomial d 1) =
      DirectSum.of (fun n => singularCohomologyB R X R n) (Finsupp.weight wt d) y by
    obtain ⟨y, hy⟩ := h
    refine ⟨r • y, ?_⟩
    rw [DirectSum.of_smul, ← hy, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [monomial_zero', C_1, map_one, map_zero]
    exact ⟨_, rfl⟩
  | add a b ha hb =>
    obtain ⟨ya, ha⟩ := ha
    obtain ⟨yb, hb⟩ := hb
    rw [← one_mul (1 : R), ← monomial_mul, map_mul, ha, hb, DirectSum.of_mul_of, map_add]
    exact ⟨_, rfl⟩
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, evenEval_X, DirectSum.ofPow, Finsupp.weight_single]
    exact ⟨_, rfl⟩

/-- **The degrees.**  The component of degree `n` of a value is the value of the component of
weighted degree `n`. -/
theorem of_evenEval_apply (P : MvPolynomial σ R) (n : ℕ) :
    DirectSum.of (fun k => singularCohomologyB R X R k) n (evenEval R wt hwt v P n) =
      evenEval R wt hwt v (weightedHomogeneousComponent wt n P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    obtain ⟨y, hy⟩ := exists_evenEval_monomial R wt hwt (v := v) d r
    rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight wt d)
      (isWeightedHomogeneous_monomial wt d r rfl)]
    split_ifs with h
    · subst h
      rw [hy, DirectSum.of_eq_same]
    · rw [hy, DirectSum.of_eq_of_ne _ _ _ h, map_zero, map_zero]
  | add p q hp hq => rw [map_add, DirectSum.add_apply, map_add, map_add, map_add, hp, hq]

/-- The value of a weighted homogeneous polynomial is homogeneous. -/
theorem evenEval_eq_of {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsWeightedHomogeneous wt n) :
    evenEval R wt hwt v P =
      DirectSum.of (fun k => singularCohomologyB R X R k) n (evenEval R wt hwt v P n) := by
  rw [of_evenEval_apply, weightedHomogeneousComponent_of_mem (n := n) hP, if_pos rfl]

/-- The pull-back of the homomorphism is that of the pulled back classes. -/
theorem map_evenEval (f : C(Y, X)) (P : MvPolynomial σ R) :
    singularCohomologyRingMap R f (evenEval R wt hwt v P) =
      evenEval R wt hwt (fun i => singularCohomologyB.map R R (wt i) f (v i)) P := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (singularCohomologyRingMap R f).comp (evenEval R wt hwt v))
    (g := evenEval R wt hwt fun i => singularCohomologyB.map R R (wt i) f (v i)) fun i => ?_) P
  rw [AlgHom.comp_apply, evenEval_X, evenEval_X]
  exact singularCohomologyRingMap_of R f (wt i) (v i)

/-- Renaming the variables renames the classes. -/
theorem evenEval_rename {τ : Type*} (g : τ → σ) (P : MvPolynomial τ R) :
    evenEval R wt hwt v (rename g P) =
      evenEval R (wt ∘ g) (fun i => hwt (g i)) (fun i => v (g i)) P :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (evenEval R wt hwt v).comp (rename g))
    (g := evenEval R (wt ∘ g) (fun i => hwt (g i)) fun i => v (g i)) fun i => by
      rw [AlgHom.comp_apply, rename_X, evenEval_X, evenEval_X]
      rfl) P

/-- Polynomiality does not depend on the names of the variables. -/
theorem bijective_evenEval_comp_equiv {τ : Type*} (g : τ ≃ σ) :
    Function.Bijective (evenEval R (wt ∘ g) (fun i => hwt (g i)) fun i => v (g i)) ↔
      Function.Bijective (evenEval R wt hwt v) := by
  have h : (evenEval R (wt ∘ g) (fun i => hwt (g i)) (fun i => v (g i)) : _ → _) =
      evenEval R wt hwt v ∘ renameEquiv R g :=
    funext fun P => (evenEval_rename R wt hwt g P).symm
  rw [h, (renameEquiv R g).bijective.of_comp_iff]

/-- The component of degree zero of a scalar. -/
theorem algebraMap_eq_of (r : R) :
    algebraMap R (⨁ n, singularCohomologyB R X R n) r =
      DirectSum.of (fun n => singularCohomologyB R X R n) 0 (r • GradedMonoid.GOne.one) := by
  rw [Algebra.algebraMap_eq_smul_one, DirectSum.of_smul]
  rfl

/-- If the cohomology of `Y` is generated by pull-backs of classes of `X`, every pull-back is
onto. -/
theorem surjective_map_of_surjective_evenEval (f : C(Y, X))
    (hS : Function.Surjective
      (evenEval R wt hwt fun i => singularCohomologyB.map R R (wt i) f (v i))) (n : ℕ) :
    Function.Surjective (singularCohomologyB.map R R n f) := fun y => by
  obtain ⟨P, hP⟩ := hS (DirectSum.of (fun k => singularCohomologyB R Y R k) n y)
  exact ⟨evenEval R wt hwt v P n, by
    rw [← singularCohomologyRingMap_apply, map_evenEval, hP, DirectSum.of_eq_same]⟩

/-- An acyclic space has the polynomial ring on no classes. -/
theorem bijective_evenEval_isEmpty [IsEmpty σ]
    (h0 : Function.Bijective fun r : R =>
      r • (GradedMonoid.GOne.one : singularCohomologyB R X R 0))
    (hpos : ∀ n, 0 < n → Subsingleton (singularCohomologyB R X R n)) :
    Function.Bijective (evenEval R wt hwt v) := by
  have hC : ∀ r, evenEval R wt hwt v (C r) =
      DirectSum.of (fun n => singularCohomologyB R X R n) 0 (r • GradedMonoid.GOne.one) :=
    fun r => ((evenEval R wt hwt v).commutes r).trans (algebraMap_eq_of R r)
  refine ⟨fun P P' h => ?_, fun a => ?_⟩
  · obtain ⟨r, rfl⟩ := C_surjective σ P
    obtain ⟨r', rfl⟩ := C_surjective σ P'
    rw [hC, hC] at h
    exact congrArg C (h0.1 (DirectSum.of_injective 0 h))
  · obtain ⟨r, hr⟩ := h0.2 (a 0)
    refine ⟨C r, DFinsupp.ext fun n => ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [hC, DirectSum.of_eq_same]
      exact hr
    · exact (hpos n hn).elim _ _

section Step

variable {wt} {m : ℕ} (hm : Even m) {f : C(Y, X)} {e : singularCohomologyB R X R m}

variable
  (hlow : ∀ n, n < m → Function.Injective (singularCohomologyB.map R R n f))
  (hker : ∀ n (b : singularCohomologyB R X R (n + m)),
    singularCohomologyB.map R R (n + m) f b = 0 ↔
      ∃ a, cupProductB (LinearMap.mul R R) a e = b)
  (hinj : ∀ n, Function.Injective fun a : singularCohomologyB R X R n =>
    cupProductB (LinearMap.mul R R) a e)

include hker in
/-- The class `e` pulls back to zero. -/
theorem map_of_eq_zero :
    singularCohomologyRingMap R f (DirectSum.of (fun n => singularCohomologyB R X R n) m e) =
      0 := by
  rw [← one_mul (DirectSum.of (fun n => singularCohomologyB R X R n) m e), ← DirectSum.of_zero_one]
  refine (congrArg (singularCohomologyRingMap R f) (DirectSum.of_mul_of _ _)).trans ?_
  refine (singularCohomologyRingMap_of R f _ _).trans ?_
  exact (congrArg (DirectSum.of (fun n => singularCohomologyB R Y R n) (0 + m))
    ((hker 0 _).2 ⟨_, rfl⟩)).trans (map_zero _)

include hinj in
/-- The class `e` is not a zero divisor. -/
theorem eq_zero_of_mul_of_eq_zero {a : ⨁ n, singularCohomologyB R X R n}
    (h : a * DirectSum.of (fun n => singularCohomologyB R X R n) m e = 0) : a = 0 :=
  DFinsupp.ext fun n => hinj n <| by
    have hn := mul_of_apply_add e a n
    rw [h] at hn
    exact hn.symm.trans (LinearMap.map_zero₂ _ e).symm

include hlow hker hinj in
/-- **The step.**  If the cohomology of `S` is polynomial on pull-backs of classes of `B` and the
Gysin sequence of a class `e` of even positive degree is short exact, the cohomology of `B` is
polynomial on these classes and `e`. -/
theorem bijective_evenEval_option (hm0 : 0 < m)
    (hS : Function.Bijective
      (evenEval R wt hwt fun i => singularCohomologyB.map R R (wt i) f (v i))) :
    Function.Bijective (evenEval R (X := X) (σ := Option σ) (fun o => o.elim m wt)
      (fun o => Option.rec hm hwt o) (fun o => Option.rec e v o)) := by
  set Φ := evenEval R (X := X) (σ := Option σ) (fun o => o.elim m wt)
    (fun o => Option.rec hm hwt o) (fun o => Option.rec e v o)
  have hsome : ∀ P : MvPolynomial σ R, Φ (rename some P) = evenEval R wt hwt v P := fun P =>
    evenEval_rename R _ _ some P
  have hnone : Φ (MvPolynomial.X none) =
      DirectSum.of (fun n => singularCohomologyB R X R n) m e := evenEval_X R _ _ none
  have hrange : ∀ n (y : singularCohomologyB R X R n),
      DirectSum.of (fun k => singularCohomologyB R X R k) n y ∈ Φ.range := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y
      obtain ⟨P, hP⟩ := hS.2
        (DirectSum.of (fun k => singularCohomologyB R Y R k) n (singularCohomologyB.map R R n f y))
      set y' := y - evenEval R wt hwt v P n with hy'
      have hy : singularCohomologyB.map R R n f y' = 0 := by
        rw [hy', map_sub, sub_eq_zero, ← singularCohomologyRingMap_apply, map_evenEval, hP,
          DirectSum.of_eq_same]
      have hy'' : DirectSum.of (fun k => singularCohomologyB R X R k) n y' ∈ Φ.range := by
        rcases lt_or_ge n m with hn | hn
        · rw [(injective_iff_map_eq_zero _).1 (hlow n hn) _ hy, map_zero]
          exact zero_mem _
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
          obtain ⟨a, ha⟩ := (hker j y').1 hy
          rw [← ha]
          refine (DirectSum.of_mul_of (A := fun k => singularCohomologyB R X R k) a e) ▸ ?_
          exact mul_mem (ih j (by omega) a) ⟨_, hnone⟩
      have hPn : DirectSum.of (fun k => singularCohomologyB R X R k) n
          (evenEval R wt hwt v P n) ∈ Φ.range := by
        rw [of_evenEval_apply, ← hsome]
        exact ⟨_, rfl⟩
      have hadd := add_mem hy'' hPn
      rwa [← map_add, hy', sub_add_cancel] at hadd
  refine ⟨?_, fun a => ?_⟩
  · refine (injective_iff_map_eq_zero Φ).2 fun P hP => ?_
    obtain ⟨Q, rfl⟩ := (optionEquivLeft R σ).symm.surjective P
    suffices h : ∀ (i : ℕ) (Q : Polynomial (MvPolynomial σ R)),
        Φ ((optionEquivLeft R σ).symm Q) = 0 → Q.coeff i = 0 by
      rw [show Q = 0 from Polynomial.ext fun i => by rw [h i Q hP, Polynomial.coeff_zero],
        map_zero]
    clear hP Q
    have hC : ∀ p : MvPolynomial σ R,
        (optionEquivLeft R σ).symm (Polynomial.C p) = rename some p := fun p =>
      Polynomial.aevalTower_C _ _ _
    have h0 : ∀ Q : Polynomial (MvPolynomial σ R),
        Φ ((optionEquivLeft R σ).symm Q) = 0 → Q.coeff 0 = 0 := fun Q hQ => by
      refine (injective_iff_map_eq_zero _).1 hS.1 _ ?_
      rw [← Polynomial.X_mul_divX_add Q, map_add, map_mul, map_add, map_mul,
        optionEquivLeft_symm_X, hnone, hC, hsome] at hQ
      have h := congrArg (singularCohomologyRingMap R f) hQ
      rw [map_add, map_mul, map_of_eq_zero R hker, zero_mul, zero_add, map_zero,
        map_evenEval] at h
      exact h
    intro i
    induction i with
    | zero => exact h0
    | succ i ihi =>
      intro Q hQ
      rw [← Polynomial.coeff_divX]
      refine ihi _ ?_
      have hQ0 := h0 Q hQ
      rw [← Polynomial.X_mul_divX_add Q, hQ0, map_zero Polynomial.C, add_zero, map_mul, map_mul,
        optionEquivLeft_symm_X, hnone, (commute_of_even R hm e _).eq] at hQ
      exact eq_zero_of_mul_of_eq_zero R hinj hQ
  · have ha : a ∈ Φ.range := by
      induction a using DirectSum.induction_on with
      | zero => exact zero_mem _
      | of n y => exact hrange n y
      | add x y hx hy => exact add_mem hx hy
    exact ha

end Step

/-- The two classes of a pair, indexed by `Fin 2`. -/
def classPair {a b : ℕ} (x : singularCohomologyB R X R a) (y : singularCohomologyB R X R b) :
    ∀ i : Fin 2, singularCohomologyB R X R (![a, b] i)
  | 0 => x
  | 1 => y

/-- Two even degrees. -/
theorem even_pair {a b : ℕ} (ha : Even a) (hb : Even b) : ∀ i : Fin 2, Even (![a, b] i)
  | 0 => ha
  | 1 => hb

/-- The homomorphism of one class is evaluation at it. -/
theorem evenEval_unit {a : ℕ} (ha : Even a) (x : singularCohomologyB R X R a) :
    evenEval R (σ := Unit) (fun _ => a) (fun _ => ha) (fun _ => x) =
      (Polynomial.aeval (DirectSum.of (fun n => singularCohomologyB R X R n) a x)).comp
        (uniqueAlgEquiv R Unit).toAlgHom :=
  MvPolynomial.algHom_ext fun _ => by
    rw [evenEval_X]
    simp

/-- The homomorphism of one class is bijective exactly when evaluation at it is. -/
theorem bijective_evenEval_unit {a : ℕ} (ha : Even a) (x : singularCohomologyB R X R a) :
    Function.Bijective (evenEval R (σ := Unit) (fun _ => a) (fun _ => ha) (fun _ => x)) ↔
      Function.Bijective
        (Polynomial.aeval (R := R) (DirectSum.of (fun n => singularCohomologyB R X R n) a x)) := by
  rw [evenEval_unit, AlgHom.coe_comp]
  exact (uniqueAlgEquiv R Unit).bijective.of_comp_iff _

/-- **One class over an acyclic space.**  If the cohomology of `S` is `R` in degree `0` and the
Gysin sequence of a class `e` is short exact, the cohomology of `B` is polynomial on `e`. -/
theorem bijective_aeval_of_acyclic {m : ℕ} (hm : Even m) (hm0 : 0 < m) {f : C(Y, X)}
    {e : singularCohomologyB R X R m}
    (hlow : ∀ n, n < m → Function.Injective (singularCohomologyB.map R R n f))
    (hker : ∀ n (b : singularCohomologyB R X R (n + m)),
      singularCohomologyB.map R R (n + m) f b = 0 ↔
        ∃ a, cupProductB (LinearMap.mul R R) a e = b)
    (hinj : ∀ n, Function.Injective fun a : singularCohomologyB R X R n =>
      cupProductB (LinearMap.mul R R) a e)
    (h0 : Function.Bijective fun r : R =>
      r • (GradedMonoid.GOne.one : singularCohomologyB R Y R 0))
    (hpos : ∀ n, 0 < n → Subsingleton (singularCohomologyB R Y R n)) :
    Function.Bijective
      (Polynomial.aeval (R := R) (DirectSum.of (fun n => singularCohomologyB R X R n) m e)) := by
  have h := bijective_evenEval_option R (σ := Empty) (wt := fun i => i.elim) (fun i => i.elim)
    (v := fun i => i.elim) hm hlow hker hinj hm0 (bijective_evenEval_isEmpty R _ _ h0 hpos)
  let g : Unit ≃ Option Empty :=
    ⟨fun _ => none, fun _ => (), fun _ => rfl,
      fun o => match o with | none => rfl | some i => i.elim⟩
  have h' := (bijective_evenEval_comp_equiv R _ _ g).2 h
  rw [← bijective_evenEval_unit R hm]
  exact h'

/-- **Two classes.**  If the cohomology of `S` is polynomial on the pull-back of a class `c` and
the Gysin sequence of a class `e` is short exact, the cohomology of `B` is polynomial on `c` and
`e`. -/
theorem bijective_evenEval_pair {a m : ℕ} (ha : Even a) (hm : Even m) (hm0 : 0 < m)
    {f : C(Y, X)} {c : singularCohomologyB R X R a} {e : singularCohomologyB R X R m}
    (hlow : ∀ n, n < m → Function.Injective (singularCohomologyB.map R R n f))
    (hker : ∀ n (b : singularCohomologyB R X R (n + m)),
      singularCohomologyB.map R R (n + m) f b = 0 ↔
        ∃ x, cupProductB (LinearMap.mul R R) x e = b)
    (hinj : ∀ n, Function.Injective fun x : singularCohomologyB R X R n =>
      cupProductB (LinearMap.mul R R) x e)
    (hS : Function.Bijective (Polynomial.aeval (R := R)
      (DirectSum.of (fun n => singularCohomologyB R Y R n) a
        (singularCohomologyB.map R R a f c)))) :
    Function.Bijective (evenEval R ![a, m] (even_pair ha hm) (classPair R c e)) := by
  have h := bijective_evenEval_option R (σ := Unit) (wt := fun _ => a) (fun _ => ha)
    (v := fun _ => c) hm hlow hker hinj hm0 ((bijective_evenEval_unit R ha _).2 hS)
  let g : Fin 2 ≃ Option Unit :=
    ⟨![some (), none], fun o => o.elim 1 fun _ => 0, fun i => by fin_cases i <;> rfl,
      fun o => by rcases o with _ | ⟨⟩ <;> rfl⟩
  let w : Option Unit → ℕ := fun o => o.elim m fun _ => a
  let hw : ∀ o, Even (w o) := fun o => Option.rec hm (fun _ => ha) o
  let x : ∀ o, singularCohomologyB R X R (w o) := fun o => Option.rec e (fun _ => c) o
  have key : evenEval R ![a, m] (even_pair ha hm) (classPair R c e) =
      evenEval R (w ∘ g) (fun i => hw (g i)) (fun i => x (g i)) :=
    MvPolynomial.algHom_ext fun i => by
      rw [evenEval_X, evenEval_X]
      fin_cases i <;> rfl
  rw [key]
  exact (bijective_evenEval_comp_equiv R w hw g).2 h

section Quadratic

/-- `h ↦ c` and `t ↦ -e (c - e)`. -/
noncomputable def parametersHom : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![MvPolynomial.X 0, -(MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1))]

/-- The homomorphism `R[h, t][X]/(X² - hX - t) → R[c, e]` with `X ↦ c - e`. -/
noncomputable def quadraticPolynomialHom :
    QuadraticAlgebra (MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (MvPolynomial.X 0) →ₐ[R]
      MvPolynomial (Fin 2) R where
  toFun a := parametersHom R a.re +
    (MvPolynomial.X 0 - MvPolynomial.X 1) * parametersHom R a.im
  map_one' := by
    change parametersHom R 1 + (MvPolynomial.X 0 - MvPolynomial.X 1) * parametersHom R 0 = 1
    rw [map_one, map_zero, mul_zero, add_zero]
  map_zero' := by simp
  map_add' a b := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul]
    simp only [parametersHom, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  commutes' r := by
    change parametersHom R (algebraMap R (MvPolynomial (Fin 2) R) r) +
      (MvPolynomial.X 0 - MvPolynomial.X 1) * parametersHom R 0 = _
    rw [AlgHom.commutes, map_zero, mul_zero, add_zero]

/-- The value of `quadraticPolynomialHom` at `r + s X`. -/
theorem quadraticPolynomialHom_apply
    (a : QuadraticAlgebra (MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (MvPolynomial.X 0)) :
    quadraticPolynomialHom R a = parametersHom R a.re +
      (MvPolynomial.X 0 - MvPolynomial.X 1) * parametersHom R a.im :=
  rfl

/-- The inverse homomorphism, `c ↦ h`, `e ↦ h - X`. -/
noncomputable def polynomialQuadraticHom :
    MvPolynomial (Fin 2) R →ₐ[R]
      QuadraticAlgebra (MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (MvPolynomial.X 0) :=
  aeval ![⟨MvPolynomial.X 0, 0⟩, ⟨MvPolynomial.X 0, -1⟩]

/-- The inverse on the images of the parameters. -/
theorem polynomialQuadraticHom_parametersHom (P : MvPolynomial (Fin 2) R) :
    polynomialQuadraticHom R (parametersHom R P) = ⟨P, 0⟩ := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (polynomialQuadraticHom R).comp (parametersHom R))
    (g := IsScalarTower.toAlgHom R (MvPolynomial (Fin 2) R)
      (QuadraticAlgebra (MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (MvPolynomial.X 0)))
    fun i => ?_) P
  fin_cases i <;> ext <;>
    simp [polynomialQuadraticHom, parametersHom, QuadraticAlgebra.algebraMap_eq]

/-- **The algebra `R[h, t][X]/(X² - hX - t)` is the polynomial ring `R[c, e]`**, by `h ↦ c`,
`t ↦ -e (c - e)` and `X ↦ c - e`. -/
noncomputable def quadraticPolynomialEquiv :
    QuadraticAlgebra (MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (MvPolynomial.X 0) ≃ₐ[R]
      MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (quadraticPolynomialHom R) (polynomialQuadraticHom R)
    (MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, polynomialQuadraticHom, aeval_X]
      fin_cases i
      · rw [quadraticPolynomialHom_apply]
        change parametersHom R (MvPolynomial.X 0) +
          (MvPolynomial.X 0 - MvPolynomial.X 1) * parametersHom R 0 = MvPolynomial.X 0
        rw [parametersHom, aeval_X, map_zero, mul_zero, add_zero]
        rfl
      · rw [quadraticPolynomialHom_apply]
        change parametersHom R (MvPolynomial.X 0) +
          (MvPolynomial.X 0 - MvPolynomial.X 1) * parametersHom R (-1) = MvPolynomial.X 1
        rw [map_neg, map_one, parametersHom, aeval_X]
        change MvPolynomial.X 0 + (MvPolynomial.X 0 - MvPolynomial.X 1) * -1 = _
        ring)
    (AlgHom.ext fun a => by
      have h0 : polynomialQuadraticHom R (MvPolynomial.X 0) = ⟨MvPolynomial.X 0, 0⟩ := by
        rw [polynomialQuadraticHom, aeval_X]
        rfl
      have h1 : polynomialQuadraticHom R (MvPolynomial.X 1) = ⟨MvPolynomial.X 0, -1⟩ := by
        rw [polynomialQuadraticHom, aeval_X]
        rfl
      rw [AlgHom.comp_apply, quadraticPolynomialHom_apply, AlgHom.id_apply, map_add, map_mul,
        map_sub, polynomialQuadraticHom_parametersHom,
        polynomialQuadraticHom_parametersHom, h0, h1]
      ext <;> simp)

/-- The value of `quadraticPolynomialEquiv` at `r + s X`. -/
theorem quadraticPolynomialEquiv_apply
    (a : QuadraticAlgebra (MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (MvPolynomial.X 0)) :
    quadraticPolynomialEquiv R a = parametersHom R a.re +
      (MvPolynomial.X 0 - MvPolynomial.X 1) * parametersHom R a.im := by
  rw [← quadraticPolynomialHom_apply]
  rfl

variable {R}

/-- The product with a class of degree `d` has no components below `d`. -/
theorem of_mul_apply_of_lt {d : ℕ} (z : singularCohomologyB R X R d)
    (b : ⨁ n, singularCohomologyB R X R n) {k : ℕ} (hk : k < d) :
    (b * DirectSum.of (fun n => singularCohomologyB R X R n) d z) k = 0 := by
  induction b using DirectSum.induction_on with
  | zero => simp
  | of j c => rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
  | add a c ha hc => simp [add_mul, ha, hc]

/-- **The quadratic form of a polynomial cohomology ring on two classes of degree two.**  With
`q = c - e` and the parameters `h ↦ c`, `t ↦ -(e ⌣ q)`, the cohomology ring is
`R[h, t][X]/(X² - hX - t)` with `X ↦ q`, and the component of degree `k` of the image of
`r + s X` is the image of the components of degrees `k` of `r` and `k - 2` of `s` for the
degrees `2` of `h` and `4` of `t`. -/
theorem exists_quadraticAlgEquiv {c e q : singularCohomologyB R X R 2} (hq : q = c - e)
    (hB : Function.Bijective
      (evenEval R ![2, 2] (even_pair even_two even_two) (classPair R c e))) :
    ∃ Φ : QuadraticAlgebra (MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (MvPolynomial.X 0) ≃ₐ[R]
        ⨁ n, singularCohomologyB R X R n,
      (∀ a, Φ a = evenEval R ![2, 4] (even_pair even_two ⟨2, rfl⟩)
          (classPair R c (-(cupProductB (LinearMap.mul R R) e q))) a.re +
        evenEval R ![2, 4] (even_pair even_two ⟨2, rfl⟩)
          (classPair R c (-(cupProductB (LinearMap.mul R R) e q))) a.im *
            DirectSum.of (fun n => singularCohomologyB R X R n) 2 q) ∧
      ∀ a k, Φ.symm (DirectSum.of (fun n => singularCohomologyB R X R n) k (Φ a k)) =
        ⟨weightedHomogeneousComponent ![2, 4] k a.re,
          if 2 ≤ k then weightedHomogeneousComponent ![2, 4] (k - 2) a.im else 0⟩ := by
  set V := evenEval R ![2, 2] (even_pair even_two even_two) (classPair R c e)
  set ψ := evenEval R ![2, 4] (even_pair even_two ⟨2, rfl⟩)
    (classPair R c (-(cupProductB (LinearMap.mul R R) e q)))
  have hX : V (MvPolynomial.X 0 - MvPolynomial.X 1) =
      DirectSum.of (fun n => singularCohomologyB R X R n) 2 q := by
    rw [map_sub, evenEval_X, evenEval_X, hq]
    exact (map_sub (DirectSum.of (fun n => singularCohomologyB R X R n) 2) c e).symm
  have hψ : ∀ P, V (parametersHom R P) = ψ P := fun P =>
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := V.comp (parametersHom R)) (g := ψ)
      fun i => by
      fin_cases i
      · simp [parametersHom, V, ψ, evenEval_X]
        rfl
      · simp only [AlgHom.comp_apply, parametersHom, aeval_X]
        change V (-(MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1))) = _
        rw [map_neg, map_mul, hX, evenEval_X, evenEval_X]
        exact (congrArg Neg.neg (DirectSum.of_mul_of _ _)).trans (map_neg _ _).symm) P
  have happly : ∀ a, ((quadraticPolynomialEquiv R).trans (AlgEquiv.ofBijective V hB)) a =
      ψ a.re + ψ a.im * DirectSum.of (fun n => singularCohomologyB R X R n) 2 q := fun a => by
    rw [AlgEquiv.trans_apply, AlgEquiv.ofBijective_apply, quadraticPolynomialEquiv_apply, map_add,
      map_mul, hψ, hψ, hX, (commute_of_even R even_two q _).eq]
  refine ⟨(quadraticPolynomialEquiv R).trans (AlgEquiv.ofBijective V hB), happly, fun a k => ?_⟩
  rw [AlgEquiv.symm_apply_eq, happly, happly, DirectSum.add_apply, map_add, of_evenEval_apply]
  refine congrArg₂ (· + ·) rfl ?_
  change _ = ψ (if 2 ≤ k then weightedHomogeneousComponent ![2, 4] (k - 2) a.im else 0) * _
  rcases lt_or_ge k 2 with hk | hk
  · rw [of_mul_apply_of_lt q _ hk, map_zero, if_neg (by omega), map_zero, zero_mul]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [mul_of_apply_add, if_pos hk, Nat.add_sub_cancel, ← of_evenEval_apply]
    exact (DirectSum.of_mul_of (A := fun n => singularCohomologyB R X R n) _ _).symm

end Quadratic

end AlgebraicTopology
