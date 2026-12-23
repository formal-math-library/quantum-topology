/-
The coefficient groups of periodic singular cohomology.
-/
import Canon.Models.FurtherNotions.PeriodicCohomology.Coefficients

/-!
# The coefficients of periodic singular cohomology

Let `R` be a commutative ring split by weights, and let `A` be the periodic cohomology theory whose
group `Aⁿ(X, Y)` is the product of the groups `Hⁿ⁺²ᵏ(X, Y; R_k)`, where `R_k` is the part of `R` of
weight `k`.  Its groups of a point vanish in odd degrees, and its group of degree `-2k` is `R_k`.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights.theory`: the theory `A`.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.coefficient`: the map from `Aⁿ(pt)` to `R`.  It is
  injective and multiplicative, and its image for `n = -2k` is `R_k`
  (`coefficient_injective`, `coefficient_mul`, `part_coefficient`, `exists_coefficient`).
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.isEven`: `A` is even.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.isPeriodic_iff`: `A` is periodic exactly if `R` has
  a unit of weight `1` whose inverse has weight `-1`.
* `ComplementaryLemmas.PeriodicCohomology.isPeriodic_trivial`: the theory `∏ Hⁿ⁺²ᵏ(X, Y; R)` is periodic.
-/

universe u

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularCohomology SingularCup

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

variable {R : Type u} [CommRing R]

/-- The value of a class of degree zero at a simplex. -/
def relValue (X : TopCat.{u}) (𝒜 : Set (Set X)) (σ : (TopCat.toSSet.obj X) _⦋0⦌) :
    relativeSingularCohomology R R X 𝒜 0 →ₗ[R] R :=
  Submodule.liftQ _ ((LinearMap.proj σ).comp (Submodule.subtype _))
    fun _ hz => congrFun ((Submodule.mem_bot R).1 hz) σ

/-- The value of a class of degree zero at a point. -/
def value (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋0⦌) :
    (cohomology R (ModuleCat.of R R) 0).obj (op (incl.obj X)) →+ R :=
  (relValue (R := R) X {absSet X} σ).toAddMonoidHom.comp (pairEquiv R (incl.obj X) 0).toAddMonoidHom

/-- The value at a point of the image of a class under an additive map of the coefficients. -/
theorem value_coefficientMap (f : R →+ R) (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋0⦌)
    (x : (cohomology R (ModuleCat.of R R) 0).obj (op (incl.obj X))) :
    value X σ (coefficientMap f 0 (incl.obj X) x) = f (value X σ x) := by
  refine (congrArg (relValue (R := R) X {absSet X} σ) (pairEquiv_coefficientMap f 0 _ x)).trans ?_
  change relValue (R := R) X {absSet X} σ (relMap f X {absSet X} 0 _) =
    f (relValue (R := R) X {absSet X} σ (pairEquiv R (incl.obj X) 0 x))
  generalize pairEquiv R (incl.obj X) 0 x = y
  induction y using Submodule.Quotient.induction_on with | _ z => ?_
  rfl

/-- The value of the unit is `1`. -/
theorem value_one (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋0⦌) :
    value X σ (oneZ R X) = 1 :=
  congrArg (relValue (R := R) X {absSet X} σ) (absEquiv_oneZ R X)

/-- The value of a product is the product of the values. -/
theorem value_mul (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋0⦌) (h : (0 : ℤ) + 0 = 0)
    (x y : (cohomology R (ModuleCat.of R R) 0).obj (op (incl.obj X))) :
    value X σ (mulZ R X h x y) = value X σ x * value X σ y := by
  refine (congrArg (relValue (R := R) X {absSet X} σ)
    (pairEquiv_relCupZ R (incl.obj X) 0 0 h x y)).trans ?_
  change relValue (R := R) X {absSet X} σ
      (cupRel R _ _ _ 0 0 (pairEquiv R (incl.obj X) 0 x) (pairEquiv R (incl.obj X) 0 y)) =
    relValue (R := R) X {absSet X} σ (pairEquiv R (incl.obj X) 0 x) *
      relValue (R := R) X {absSet X} σ (pairEquiv R (incl.obj X) 0 y)
  generalize pairEquiv R (incl.obj X) 0 x = x'
  generalize pairEquiv R (incl.obj X) 0 y = y'
  induction x' using Submodule.Quotient.induction_on with | _ z => ?_
  induction y' using Submodule.Quotient.induction_on with | _ w => ?_
  have e : (TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 0 le_rfl).op σ = σ := by
    have h : SimplexCategory.subinterval 0 0 le_rfl = 𝟙 ⦋0⦌ := by
      ext i
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [h, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact congrArg₂ (fun a b => z.1 a * w.1 b) e e

/-- A point has only one vertex. -/
instance subsingleton_point :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋0⦌) :=
  have : Subsingleton C(stdSimplex ℝ (Fin 1), TopCat.of PUnit.{u + 1}) :=
    ⟨fun _ _ => ContinuousMap.ext fun _ => rfl⟩
  (TopCat.toSSetObjEquiv (TopCat.of PUnit.{u + 1}) (op ⦋0⦌)).subsingleton

/-- The vertex of a point. -/
def vertex : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of PUnit.{u + 1}) (op ⦋0⦌)).symm (.const _ PUnit.unit)

/-- A class of the point is determined by its value. -/
theorem value_injective (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋0⦌) :
    Function.Injective (value (R := R) (TopCat.of PUnit) σ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  apply (pairEquiv R (incl.obj (TopCat.of PUnit)) 0).injective
  rw [map_zero]
  change relValue (R := R) _ _ σ (pairEquiv R (incl.obj (TopCat.of PUnit)) 0 x) = 0 at hx
  revert hx
  generalize pairEquiv R (incl.obj (TopCat.of PUnit)) 0 x = y
  induction y using Submodule.Quotient.induction_on with | _ z => ?_
  intro hz
  exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_bot R).2 (funext fun τ =>
    (congrArg z.1 (Subsingleton.elim (α := (TopCat.toSSet.obj (TopCat.of PUnit)) _⦋0⦌) τ σ)).trans
      hz))

/-- Every element of the ring of coefficients is the value of a class of the point. -/
theorem exists_value (r : R) : ∃ x, value (R := R) (TopCat.of PUnit.{u + 1}) vertex x = r :=
  ⟨coefficientMap (AddMonoidHom.mulLeft r) 0 _ (oneZ R _), by
    rw [value_coefficientMap, value_one]
    exact mul_one r⟩

namespace RingWeights

variable (p : RingWeights R)

/-- Periodic singular cohomology with coefficients in a ring with weights. -/
def theory : MultiplicativeCohomologyTheory.{u} :=
  p.toWeights.periodic fun _ hn S =>
    subsingleton_cohomology_of_neg R (ModuleCat.of R R) hn (op (incl.obj S))

/-- The element of the ring given by a class of the point. -/
def coefficient (n : ℤ) : (incl.op ⋙ p.theory.A n).obj (op (TopCat.of PUnit.{u + 1})) →+ R where
  toFun x := value (TopCat.of PUnit.{u + 1}) vertex (p.toWeights.coord (n := n) x 0)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

/-- A class of the point is determined by its element of the ring. -/
theorem coefficient_injective (n : ℤ) : Function.Injective (p.coefficient n) := by
  intro x y h
  refine p.toWeights.functor_ext fun a => ?_
  match a with
  | 0 => exact value_injective vertex h
  | a + 1 =>
    exact (subsingleton_coeff R (ModuleCat.of R R) ((a + 1 : ℕ) : ℤ) (by omega)).elim _ _

/-- The unit is given by `1`. -/
theorem coefficient_one : p.coefficient 0 (p.theory.one _) = 1 :=
  value_one _ _

/-- Products of classes are given by products in the ring. -/
theorem coefficient_mul {n m k : ℤ} (h : n + m = k) (x y) :
    p.coefficient k (p.theory.mul _ h x y) = p.coefficient n x * p.coefficient m y := by
  have e : p.toWeights.coord (p.toWeights.mul (TopCat.of PUnit.{u + 1}) h x y) 0 =
      mulZ R _ (show ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by simp)
        (p.toWeights.coord (n := n) x 0) (p.toWeights.coord (n := m) y 0) :=
    (Weights.mulFamily_zero _ _).trans
      (congrArg (fun g => g (p.toWeights.coord (n := n) x 0) (p.toWeights.coord (n := m) y 0))
        (Weights.mulAt_eq (c := 0) (by simp)))
  exact (congrArg (value (TopCat.of PUnit.{u + 1}) vertex) e).trans (value_mul _ _ _ _ _)

/-- The part of degree zero that enters `Aⁿ` for `n = -2k`. -/
theorem half_eq {n k : ℤ} (h : n + 2 * k = 0) (P : TopPair.{u}) :
    p.toWeights.half (((0 : ℕ) : ℤ) - n) 0 P = coefficientMap (p.part k) 0 P := by
  rw [Weights.half, if_pos ⟨k, by push_cast; omega⟩,
    show (((0 : ℕ) : ℤ) - n) / 2 = k by push_cast; omega]
  rfl

/-- The classes of the point of degree `-2k` are given by the elements of weight `k`. -/
theorem part_coefficient {n k : ℤ} (h : n + 2 * k = 0) (x) :
    p.part k (p.coefficient n x) = p.coefficient n x := by
  have h' := p.toWeights.half_coord (n := n) x 0
  rw [p.half_eq h] at h'
  exact (value_coefficientMap (p.part k) _ _ _).symm.trans (congrArg (value _ vertex) h')

/-- Every element of weight `k` comes from a class of degree `-2k`. -/
theorem exists_coefficient {n k : ℤ} (h : n + 2 * k = 0) (r : R) (hr : p.part k r = r) :
    ∃ x, p.coefficient n x = r := by
  obtain ⟨x, hx⟩ := exists_value r
  refine ⟨p.toWeights.family n _ (fun a => match a with
    | 0 => x
    | _ + 1 => 0) fun a => ?_, hx⟩
  match a with
  | 0 =>
    apply value_injective vertex
    rw [p.half_eq h]
    exact (value_coefficientMap (p.part k) _ _ _).trans (by rw [hx, hr])
  | a + 1 => exact map_zero _

/-- The theory is even. -/
theorem isEven : p.theory.IsEven := fun i hi => ⟨fun x y => p.toWeights.functor_ext fun a => by
  match a with
  | 0 =>
    have h : ¬Even (((0 : ℕ) : ℤ) - i) := by
      rw [Nat.cast_zero, zero_sub, even_neg, Int.not_even_iff_odd]
      exact hi
    exact (p.toWeights.coord_eq_zero x 0 h).trans (p.toWeights.coord_eq_zero y 0 h).symm
  | a + 1 =>
    exact (subsingleton_coeff R (ModuleCat.of R R) ((a + 1 : ℕ) : ℤ) (by omega)).elim _ _⟩

/-- The theory is periodic exactly if the ring has a unit of weight `1` whose inverse has weight
`-1`. -/
theorem isPeriodic_iff : p.theory.IsPeriodic ↔
    ∃ r s : R, p.part 1 r = r ∧ p.part (-1) s = s ∧ r * s = 1 := by
  constructor
  · rintro ⟨b, c, h, -⟩
    refine ⟨p.coefficient (-2) b, p.coefficient 2 c,
      p.part_coefficient (n := -2) (k := 1) (by norm_num) b,
      p.part_coefficient (n := 2) (k := -1) (by norm_num) c, ?_⟩
    rw [← p.coefficient_one, ← h]
    exact (p.coefficient_mul (by norm_num) b c).symm
  · rintro ⟨r, s, hr, hs, h⟩
    obtain ⟨b, hb⟩ := p.exists_coefficient (n := -2) (k := 1) (by norm_num) r hr
    obtain ⟨c, hc⟩ := p.exists_coefficient (n := 2) (k := -1) (by norm_num) s hs
    refine ⟨b, c, p.coefficient_injective 0 ?_, p.coefficient_injective 0 ?_⟩
    · exact (p.coefficient_mul (by norm_num) b c).trans
        ((congrArg₂ (· * ·) hb hc).trans (h.trans p.coefficient_one.symm))
    · exact (p.coefficient_mul (by norm_num) c b).trans
        ((congrArg₂ (· * ·) hc hb).trans (((mul_comm s r).trans h).trans p.coefficient_one.symm))

end RingWeights

variable (R) in
/-- The splitting in which every element has every weight. -/
def RingWeights.trivial : RingWeights R where
  part _ := AddMonoidHom.id R
  part_mul _ _ _ _ := rfl
  part_one := rfl

variable (R) in
/-- The theory `∏ Hⁿ⁺²ᵏ(X, Y; R)` is periodic. -/
theorem isPeriodic_trivial : (RingWeights.trivial R).theory.IsPeriodic :=
  (RingWeights.isPeriodic_iff _).2 ⟨1, 1, rfl, rfl, mul_one 1⟩

end ComplementaryLemmas.PeriodicCohomology
