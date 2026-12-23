import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.CloseUnits

/-!
# Tangent frames at the unit of a group scheme

A tangent frame in a chart around the unit is a finite family of tangent vectors, as points with
values in the dual numbers, with dual coordinates: every function of the chart is its value at the
unit plus the combination of the coordinates by its derivatives, up to the square of the ideal of
the unit.

## Main definitions

* `LanglandsSpectral.dualNumberMap`: dual numbers are functorial in the algebra.
* `LanglandsSpectral.TangentFrame`: the frames.
* `LanglandsSpectral.TangentFrame.point`: the tangent vectors as points close to `1`.

## Main results

* `LanglandsSpectral.TangentFrame.linearPart_sub_unit`: linear parts are combinations of those of
  the coordinates.
* `LanglandsSpectral.TangentFrame.linearPart_point`: they are dual to the tangent vectors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DeRhamCrystal AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open scoped MonObj DualNumber

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

section DualNumbers

variable {k : Type u} [CommRing k] {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
  [Algebra k T']

/-- Dual numbers are functorial in the algebra. -/
def dualNumberMap (φ : T →ₐ[k] T') : T[ε] →ₐ[k] T'[ε] :=
  DualNumber.lift ⟨((TrivSqZeroExt.inlAlgHom k T' T').comp φ, ε),
    DualNumber.eps_mul_eps, fun _ => DualNumber.commute_eps_left _⟩

/-- The constant term of the extended map. -/
@[simp]
theorem fst_dualNumberMap (φ : T →ₐ[k] T') (x : T[ε]) :
    TrivSqZeroExt.fst (dualNumberMap φ x) = φ (TrivSqZeroExt.fst x) := by
  simp [dualNumberMap, DualNumber.lift_apply_apply]

/-- The linear term of the extended map. -/
@[simp]
theorem snd_dualNumberMap (φ : T →ₐ[k] T') (x : T[ε]) :
    TrivSqZeroExt.snd (dualNumberMap φ x) = φ (TrivSqZeroExt.snd x) := by
  simp [dualNumberMap, DualNumber.lift_apply_apply]

variable (k T) in
/-- The ideal of the dual numbers without constant term. -/
abbrev dualIdeal : Ideal T[ε] :=
  RingHom.ker (TrivSqZeroExt.fstHom k T T)

/-- Its square is zero. -/
theorem dualIdeal_mul_self : dualIdeal k T * dualIdeal k T = ⊥ :=
  le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy => by
    rw [Ideal.mem_bot]
    exact TrivSqZeroExt.ext (by simp [show TrivSqZeroExt.fst x = 0 from hx])
      (by simp [show TrivSqZeroExt.fst x = 0 from hx, show TrivSqZeroExt.fst y = 0 from hy]))

/-- It is nilpotent. -/
theorem isNilpotent_dualIdeal : IsNilpotent (dualIdeal k T) :=
  ⟨2, (sq (dualIdeal k T)).trans (dualIdeal_mul_self.trans Ideal.zero_eq_bot.symm)⟩

end DualNumbers

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {B : Type u} [CommRing B] [Algebra k B]

/-- A **tangent frame** in a chart around the unit. -/
structure TangentFrame (χ : UnitChart A B) (n : ℕ) where
  /-- The coordinates. -/
  coordinate : Fin n → B
  /-- They vanish at the unit. -/
  unit_coordinate : ∀ j, χ.unit (coordinate j) = 0
  /-- The tangent vectors. -/
  tangent : Fin n → B →ₐ[k] k[ε]
  /-- They are based at the unit. -/
  fst_tangent : ∀ i b, TrivSqZeroExt.fst (tangent i b) = χ.unit b
  /-- They are dual to the coordinates. -/
  snd_tangent_coordinate : ∀ i j, TrivSqZeroExt.snd (tangent i (coordinate j)) =
    if i = j then 1 else 0
  /-- The coordinates generate to first order. -/
  sub_mem : ∀ b : B, b - algebraMap k B (χ.unit b) -
      ∑ j, TrivSqZeroExt.snd (tangent j b) • coordinate j ∈ RingHom.ker χ.unit ^ 2

namespace TangentFrame

variable {χ : UnitChart A B} {n : ℕ} (F : TangentFrame χ n)

/-- A tangent vector with values in an algebra, as a map of algebras. -/
def hom (i : Fin n) (T : Type u) [CommRing T] [Algebra k T] : B →ₐ[k] T[ε] :=
  (dualNumberMap (Algebra.ofId k T)).comp (F.tangent i)

/-- A tangent vector with values in an algebra has the unit as constant term. -/
theorem fst_hom (i : Fin n) (T : Type u) [CommRing T] [Algebra k T] (b : B) :
    TrivSqZeroExt.fst (F.hom i T b) = algebraMap k T (χ.unit b) := by
  simp [hom, F.fst_tangent, Algebra.ofId_apply]

/-- The linear term of a tangent vector with values in an algebra. -/
theorem snd_hom (i : Fin n) (T : Type u) [CommRing T] [Algebra k T] (b : B) :
    TrivSqZeroExt.snd (F.hom i T b) = algebraMap k T (TrivSqZeroExt.snd (F.tangent i b)) := by
  simp [hom, Algebra.ofId_apply]

variable (T : Type u) [CommRing T] [Algebra k T]

/-- The coordinates of a tangent vector lie in the ideal of `ε`. -/
theorem hom_mem (i : Fin n) {b : B} (hb : χ.unit b = 0) : F.hom i T b ∈ dualIdeal k T := by
  rw [RingHom.mem_ker]
  simp [F.fst_hom, hb]

/-- A tangent vector as a point close to `1`. -/
def point (i : Fin n) : closeUnit A T[ε] :=
  ⟨algHomEquivSpec (F.hom i T) ≫ χ.map, χ.mem_congruenceUnit_of_coord fun _ hb =>
    le_nilradical_of_isNilpotent isNilpotent_dualIdeal (F.hom_mem T i hb)⟩

/-- It is `1` modulo `ε`. -/
theorem point_mem (i : Fin n) : (F.point T i).1 ∈ congruenceUnit A (dualIdeal k T) :=
  χ.mem_congruenceUnit_of_coord fun _ hb => F.hom_mem T i hb

/-- Its coordinates. -/
theorem coord_point (i : Fin n) (h) : χ.coord (F.point T i).1 h = F.hom i T :=
  χ.coord_eq h rfl

/-- It vanishes at `ε = 0`. -/
theorem pullClose_fst_point (i : Fin n) :
    pullClose (TrivSqZeroExt.fstHom k T T) (F.point T i) = 1 := by
  refine Subtype.ext ((algHomEquivSpec_comp_assoc _ _ χ.map).symm.trans ?_)
  rw [show (TrivSqZeroExt.fstHom k T T).comp (F.hom i T) = (Algebra.ofId k T).comp χ.unit from
    AlgHom.ext fun b => F.fst_hom i T b]
  exact χ.one_eq.symm

variable {T} {T' : Type u} [CommRing T'] [Algebra k T']

/-- It is natural in the algebra. -/
theorem pullClose_point (φ : T →ₐ[k] T') (i : Fin n) :
    pullClose (dualNumberMap φ) (F.point T i) = F.point T' i := by
  refine Subtype.ext ((algHomEquivSpec_comp_assoc _ _ χ.map).symm.trans ?_)
  exact congrArg (algHomEquivSpec · ≫ χ.map) (AlgHom.ext fun b =>
    TrivSqZeroExt.ext (by simp [F.fst_hom]) (by simp [F.snd_hom]))

variable [IsCommMonObj A] [IsNoetherianRing B] [Algebra ℚ T']

/-- The linear part of a product of functions vanishing at the unit is zero. -/
theorem linearPart_eq_zero_of_mem_sq {a : B} (ha : a ∈ RingHom.ker χ.unit ^ 2)
    (t : closeUnit A T') : χ.linearPart a t = 0 := by
  rw [pow_two] at ha
  have hc : ∀ n (x y : B), χ.coord (t ^ n).1 (isClose_closeUnit _) (x * y) =
      χ.coord (t ^ n).1 (isClose_closeUnit _) x * χ.coord (t ^ n).1 (isClose_closeUnit _) y :=
    fun n x y => map_mul _ x y
  suffices h : IsPolynomialSequence (fun n => χ.coord (t ^ n).1 (isClose_closeUnit _) a) ∧
      χ.linearPart a t = 0 from h.2
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · have hx' := χ.isPolynomialSequence_coord x hx t
    have hy' := χ.isPolynomialSequence_coord y hy t
    unfold UnitChart.linearPart
    simp only [hc]
    refine ⟨hx'.mul hy', linearCoefficient_mul_eq_zero hx' hy' ?_ ?_⟩
    · rw [χ.coord_of_eq_one (by simp [pow_zero]) _, AlgHom.comp_apply,
        show χ.unit x = 0 from hx, map_zero]
    · rw [χ.coord_of_eq_one (by simp [pow_zero]) _, AlgHom.comp_apply,
        show χ.unit y = 0 from hy, map_zero]
  · unfold UnitChart.linearPart at hx hy ⊢
    simp only [map_add]
    exact ⟨hx.1.add hy.1, by rw [linearCoefficient_add hx.1 hy.1, hx.2, hy.2, add_zero]⟩

/-- **Linear parts are combinations of those of the coordinates.** -/
theorem linearPart_sub_unit (b : B) (t : closeUnit A T') :
    χ.linearPart (b - algebraMap k B (χ.unit b)) t =
      ∑ j, algebraMap k T' (TrivSqZeroExt.snd (F.tangent j b)) *
        χ.linearPart (F.coordinate j) t := by
  let r := b - algebraMap k B (χ.unit b) -
    ∑ j, TrivSqZeroExt.snd (F.tangent j b) • F.coordinate j
  have hr : χ.unit r = 0 := Ideal.pow_le_self two_ne_zero (F.sub_mem b)
  have hz := fun j => χ.isPolynomialSequence_coord _ (F.unit_coordinate j) t
  have e : (fun n => χ.coord (t ^ n).1 (isClose_closeUnit _) (b - algebraMap k B (χ.unit b))) =
      fun n => χ.coord (t ^ n).1 (isClose_closeUnit _) r +
        ∑ j, algebraMap k T' (TrivSqZeroExt.snd (F.tangent j b)) *
          χ.coord (t ^ n).1 (isClose_closeUnit _) (F.coordinate j) := funext fun n => by
    simp [r, map_sum, Algebra.smul_def]
  have h0 := linearPart_eq_zero_of_mem_sq (χ := χ) (F.sub_mem b) t
  unfold UnitChart.linearPart at h0 ⊢
  rw [e, linearCoefficient_add (χ.isPolynomialSequence_coord r hr t)
      (.sum _ fun j _ => (hz j).const_mul _),
    h0, zero_add, linearCoefficient_sum _ fun j _ => (hz j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => linearCoefficient_const_mul _ (hz j)

omit [IsNoetherianRing B] in
/-- **The linear parts of the coordinates are dual to the tangent vectors.** -/
theorem linearPart_point [Algebra ℚ T] [Algebra ℚ T[ε]] (i j : Fin n) :
    χ.linearPart (F.coordinate j) (F.point T i) =
      if i = j then (ε : T[ε]) else 0 := by
  have h := F.point_mem T i
  refine (χ.linearPart_eq_coord (F.unit_coordinate j) (F.point T i) (I := dualIdeal k T)
    (dualIdeal_mul_self (k := k) (T := T)) h).trans ?_
  rw [F.coord_point]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [F.fst_hom, F.unit_coordinate, map_zero]
    by_cases h : i = j <;> simp [h]
  · rw [F.snd_hom, F.snd_tangent_coordinate]
    by_cases h : i = j <;> simp [h]

end TangentFrame

end SatakeTheory.RankOne.LanglandsSpectral

end
