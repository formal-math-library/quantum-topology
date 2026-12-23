import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.UnitCoordinates

/-!
# Additive functions of the points close to the unit

The points of a commutative group scheme close to `1` with values in a `ℚ`-algebra form a monoid,
functorial in the algebra.  The linear part of a coordinate at the unit is an additive natural
function of them with nilpotent values, the coordinate itself to first order.

## Main definitions

* `AlgebraicGeometry.closeUnit`: the monoid of points close to `1`.
* `AlgebraicGeometry.pullClose`: its functoriality.
* `AlgebraicGeometry.UnitChart.linearPart`: the linear part of a coordinate.

## Main results

* `AlgebraicGeometry.UnitChart.linearPart_mul`: additivity.
* `AlgebraicGeometry.UnitChart.map_linearPart`: naturality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DeRhamCrystal
open scoped MonObj

namespace SatakeTheory.RankOne

/-- The linear coefficient of a sequence with values in an ideal lies in the ideal. -/
theorem linearCoefficient_mem {T : Type u} [CommRing T] [Algebra ℚ T] {F : ℕ → T} {I : Ideal T}
    (hF : IsPolynomialSequence F) (h : ∀ n, F n ∈ I) : linearCoefficient F ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_linearCoefficient _ hF,
    show (fun n => Ideal.Quotient.mk I (F n)) = fun _ => 0 from
      funext fun n => Ideal.Quotient.eq_zero_iff_mem.2 (h n),
    linearCoefficient_const]

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

variable {k : Type u} [CommRing k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']

variable (A T) in
/-- The points with values in `T` close to `1`. -/
abbrev closeUnit : Submonoid ((Spec (.of T)).asOver (Spec (.of k)) ⟶ A) :=
  congruenceUnit A (nilradical T)

/-- The points of `closeUnit` are close to `1`. -/
theorem isClose_closeUnit (t : closeUnit A T) : IsClose t.1 1 :=
  isClose_one_of_mem_congruenceUnit le_rfl t.2

/-- Points close to `1` are those of `closeUnit`. -/
theorem mem_closeUnit {t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (ht : IsClose t 1) :
    t ∈ closeUnit A T :=
  Eq.trans ht (MonObj.comp_one _)

/-- The image of a point close to `1` under a map of algebras. -/
def pullClose (φ : T →ₐ[k] T') : closeUnit A T →* closeUnit A T' where
  toFun t := ⟨algHomEquivSpec φ ≫ t.1,
    mem_closeUnit (by simpa only [MonObj.comp_one] using (isClose_closeUnit t).comp φ)⟩
  map_one' := Subtype.ext (MonObj.comp_one _)
  map_mul' _ _ := Subtype.ext (MonObj.comp_mul _ _ _)

/-- The inclusion of the points that are `1` modulo a nilpotent ideal. -/
def inclusionClose {I : Ideal T} (hI : IsNilpotent I) : congruenceUnit A I →* closeUnit A T :=
  Submonoid.inclusion fun _ ht =>
    mem_closeUnit (isClose_one_of_mem_congruenceUnit (le_nilradical_of_isNilpotent hI) ht)

namespace UnitChart

variable {B : Type u} [CommRing B] [Algebra k B] (χ : UnitChart A B)

/-- The linear part of a coordinate at a point close to `1`. -/
def linearPart (a : B) (t : closeUnit A T) : T :=
  linearCoefficient fun n => χ.coord (t ^ n).1 (isClose_closeUnit _) a

/-- Coordinates of images are images of coordinates. -/
theorem coord_pullClose (φ : T →ₐ[k] T') (t : closeUnit A T) :
    χ.coord (pullClose φ t).1 (isClose_closeUnit _) = φ.comp (χ.coord t.1 (isClose_closeUnit t)) :=
  χ.coord_comp φ _ _ _

variable [IsCommMonObj A] [IsNoetherianRing B] [Algebra ℚ T] [Algebra ℚ T']

omit [IsNoetherianRing B] [Algebra ℚ T] in
/-- On the points that are `1` modulo a nilpotent ideal it is the linear part of the coordinates. -/
theorem linearPart_inclusionClose {I : Ideal T} (hI : IsNilpotent I) (a : B)
    (t : congruenceUnit A I) :
    χ.linearPart a (inclusionClose hI t) = (χ.coordinates hI).linearPart a t := by
  refine congrArg linearCoefficient (funext fun n => ?_)
  refine DFunLike.congr_fun (χ.coord_eq _ (Eq.trans (χ.coord_map (t ^ n).1
    (isClose_one_of_mem_congruenceUnit (le_nilradical_of_isNilpotent hI) (t ^ n).2)) ?_)) a
  rw [← map_pow]
  exact (Submonoid.coe_inclusion _ (t ^ n)).symm

/-- A coordinate along the powers is polynomial in the exponent. -/
theorem isPolynomialSequence_coord (a : B) (ha : χ.unit a = 0) (t : closeUnit A T) :
    IsPolynomialSequence fun n => χ.coord (t ^ n).1 (isClose_closeUnit _) a := by
  obtain ⟨I, hI, htI, -⟩ := χ.exists_congruenceUnit (isClose_closeUnit t) (isClose_closeUnit t)
  obtain ⟨P, hP⟩ := (χ.coordinates hI).isPolynomialSequence_coord_pow hI ha ⟨t.1, htI⟩
  refine ⟨P, fun n => (hP n).trans (DFunLike.congr_fun (χ.coord_eq _ (Eq.trans (χ.coord_map
    ((t ^ n : closeUnit A T)).1 (isClose_closeUnit _)) ?_)) a)⟩
  rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]

/-- **Linear parts are additive.** -/
theorem linearPart_mul {a : B} (ha : χ.unit a = 0) (s t : closeUnit A T) :
    χ.linearPart a (s * t) = χ.linearPart a s + χ.linearPart a t := by
  obtain ⟨I, hI, hs, ht⟩ := χ.exists_congruenceUnit (isClose_closeUnit s) (isClose_closeUnit t)
  rw [show s = inclusionClose hI ⟨s.1, hs⟩ from rfl, show t = inclusionClose hI ⟨t.1, ht⟩ from rfl,
    ← map_mul, χ.linearPart_inclusionClose hI, χ.linearPart_inclusionClose hI,
    χ.linearPart_inclusionClose hI]
  exact (χ.coordinates hI).linearPart_mul hI ha _ _

/-- The linear part at `1` vanishes. -/
theorem linearPart_one {a : B} (ha : χ.unit a = 0) : χ.linearPart a (1 : closeUnit A T) = 0 := by
  have e := χ.linearPart_mul ha (1 : closeUnit A T) 1
  rw [one_mul] at e
  exact left_eq_add.1 e

/-- Linear parts are nilpotent. -/
theorem isNilpotent_linearPart {a : B} (ha : χ.unit a = 0) (t : closeUnit A T) :
    IsNilpotent (χ.linearPart a t) :=
  mem_nilradical.1 (linearCoefficient_mem (χ.isPolynomialSequence_coord a ha t) fun n =>
    χ.coord_mem _ (t ^ n).2 ha)

/-- **Linear parts are natural.** -/
theorem map_linearPart (φ : T →ₐ[k] T') {a : B} (ha : χ.unit a = 0) (t : closeUnit A T) :
    φ (χ.linearPart a t) = χ.linearPart a (pullClose φ t) := by
  refine (map_linearCoefficient φ.toRingHom (χ.isPolynomialSequence_coord a ha t)).trans ?_
  refine congrArg linearCoefficient (funext fun n => ?_)
  simp only [← map_pow (pullClose φ), coord_pullClose]
  rfl

omit [IsNoetherianRing B] in
/-- **To first order the linear part is the coordinate.** -/
theorem linearPart_eq_coord {a : B} (ha : χ.unit a = 0) (t : closeUnit A T) {I : Ideal T}
    (hI : I * I = ⊥) (ht : t.1 ∈ congruenceUnit A I) :
    χ.linearPart a t = χ.coord t.1 (isClose_closeUnit t) a := by
  have hI' : IsNilpotent I := ⟨2, by rw [pow_two, hI]; rfl⟩
  rw [show t = inclusionClose hI' ⟨t.1, ht⟩ from rfl, χ.linearPart_inclusionClose hI']
  exact (χ.coordinates hI').linearPart_eq_coord ha _ hI

end UnitChart

end SatakeTheory.RankOne.AlgebraicGeometry

end
