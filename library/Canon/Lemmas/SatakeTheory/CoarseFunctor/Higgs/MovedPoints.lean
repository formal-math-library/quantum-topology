import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Codirection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCoverMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SmallPoints

/-!
# A point of a curve that moves, and the disc around it

A point of a curve moves in the direction of a coordinate.  The series in the coordinate less its
value at the point change by `f (t) ↦ f (t + a ε)`.

## Main definitions

* `SatakeTheory.CoarseFunctor.moveSeries`, `SatakeTheory.CoarseFunctor.moveLaurent`: series in a
  coordinate that moves.

## Main results

* `SatakeTheory.CoarseFunctor.exists_movedPoint`: the point moves.
* `SatakeTheory.CoarseFunctor.exists_movedCover`: the disc around it moves.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open LanglandsStatement
open LanglandsStatement.PuncturedDiscData (testHom_comp testHom_id)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

section Series

variable {R : CommAlgCat.{u} k} (a : R)

/-- **Power series in a coordinate that moves**: `f (t) ↦ f (t + a ε)`. -/
def moveSeries : CommAlgCat.of k (R : Type u)⟦X⟧ ⟶ CommAlgCat.of k (dual R : Type u)⟦X⟧ :=
  flowFor (CommAlgCat.ofHom (PowerSeries.mapAlgHom (dualι R).hom))
    (e := PowerSeries.C (R := (dual R : Type u)) DualNumber.eps)
    (by rw [← map_mul, DualNumber.eps_mul_eps, map_zero])
    (PowerSeries.C (R := (R : Type u)) a • PowerSeries.derivationT k R)

variable (R) in
theorem laurentConst_eps_mul_eps : (laurentConst (dual R)).hom DualNumber.eps *
    (laurentConst (dual R)).hom DualNumber.eps = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- **Laurent series in a coordinate that moves**: `f (t) ↦ f (t + a ε)`. -/
def moveLaurent : CommAlgCat.of k (R : Type u)⸨X⸩ ⟶ CommAlgCat.of k (dual R : Type u)⸨X⸩ :=
  flowFor (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι R).hom))
    (laurentConst_eps_mul_eps R) ((laurentConst R).hom a • LaurentSeries.derivationT k R)

/-- They are compatible. -/
theorem moveLaurent_comp :
    CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k R) ≫ moveLaurent a =
      moveSeries a ≫ CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k (dual R)) := by
  refine comp_flowFor _ _ _ (CommAlgCat.hom_ext (ofPowerSeriesAlgHom_mapAlgHom k (dualι R))) rfl
    fun x ↦ ?_
  refine Eq.trans ?_ (map_mul (LaurentSeries.ofPowerSeriesAlgHom k R) (PowerSeries.C a) _).symm
  exact congrArg (LaurentSeries.ofPowerSeriesAlgHom k R (PowerSeries.C a) * ·)
    (LaurentSeries.derivative_coe x)

/-- The first order of the motion. -/
theorem moveSeries_apply (f : (R : Type u)⟦X⟧) : (moveSeries a).hom f =
    PowerSeries.map (dualι R).hom.toRingHom f + PowerSeries.C (TrivSqZeroExt.inr a : DualNumber R) *
      PowerSeries.map (dualι R).hom.toRingHom (PowerSeries.derivative R f) := by
  have h : (dualι R).hom a * DualNumber.eps = TrivSqZeroExt.inr a :=
    TrivSqZeroExt.ext (by simp) (by simp)
  refine (flowFor_apply (A := CommAlgCat.of k (R : Type u)⟦X⟧) _ _ _ f).trans
    (congrArg (_ + ·) ?_)
  refine (congrArg (· * _) (map_mul (PowerSeries.mapAlgHom (dualι R).hom) (PowerSeries.C a)
    (PowerSeries.derivative R f))).trans ?_
  rw [← h, map_mul, mul_right_comm]
  exact congrArg₂ (· * ·) (congrArg (· * _) ((PowerSeries.mapAlgHom_apply _ _).trans
    (PowerSeries.map_C _ a))) (PowerSeries.mapAlgHom_apply _ _)

/-- The parameters do not move. -/
theorem moveSeries_C (c : R) :
    (moveSeries a).hom (PowerSeries.C c) = PowerSeries.C ((dualι R).hom c) := by
  rw [moveSeries_apply]
  simp

/-- The coordinate moves. -/
theorem moveSeries_X : (moveSeries a).hom (PowerSeries.X : (R : Type u)⟦X⟧) =
    PowerSeries.X + PowerSeries.C (TrivSqZeroExt.inr a : DualNumber R) := by
  rw [moveSeries_apply]
  simp

/-- The constants do not move. -/
theorem laurentConst_comp_moveLaurent :
    laurentConst R ≫ moveLaurent a = dualι R ≫ laurentConst (dual R) :=
  CommAlgCat.hom_ext (AlgHom.ext fun c ↦ (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
    (moveLaurent_comp a)) (PowerSeries.C c)).trans
      (congrArg (LaurentSeries.ofPowerSeriesAlgHom k (dual R)) (moveSeries_C a c)))

/-- The constants are natural in the parameters. -/
theorem laurentConst_comp_mapCoeffAlgHom {R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    laurentConst R ≫ CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom φ.hom) =
      φ ≫ laurentConst R' :=
  CommAlgCat.hom_ext (AlgHom.ext fun c ↦ (AlgHom.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k φ)
    (PowerSeries.C c)).trans (congrArg (LaurentSeries.ofPowerSeriesAlgHom k R')
      ((PowerSeries.mapAlgHom_apply _ _).trans (PowerSeries.map_C _ c))))

variable (R) in
theorem mapCoeffAlgHom_eps : (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualπ R).hom)).hom
    ((laurentConst (dual R)).hom DualNumber.eps) = 0 :=
  (congrArg (fun f ↦ f.hom DualNumber.eps) (laurentConst_comp_mapCoeffAlgHom (dualπ R))).trans
    (map_zero (laurentConst R).hom)

theorem moveLaurent_comp_eq : moveLaurent a ≫
    CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualπ R).hom) = 𝟙 _ := by
  have hc : CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι R).hom) ≫
      CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualπ R).hom) =
        𝟙 (CommAlgCat.of k (R : Type u)⸨X⸩) :=
    CommAlgCat.hom_ext (AlgHom.ext fun x ↦ HahnSeries.ext (funext fun n ↦ rfl))
  exact flowFor_comp_eq _ _ _ hc (mapCoeffAlgHom_eps R)

/-- The motion is the identity on the closed fibre. -/
theorem puncturedDiscOverMap_moveLaurent :
    puncturedDiscOverMap (dualπ R) ≫ testHom (moveLaurent a) = 𝟙 _ :=
  (testHom_comp _ (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualπ R).hom))).symm.trans
    ((congrArg testHom (moveLaurent_comp_eq a)).trans (testHom_id _))

end Series

variable {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (a : R)

include hV hs in
/-- **A point moves** in the direction `a` of the coordinate. -/
theorem exists_movedPoint : ∃ (x' : testScheme (dual R) ⟶ X) (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V),
    testHom (dualπ R) ≫ x' = x ∧
      (∀ b, (dualπ R).hom (curveValue x' hx' b) = curveValue x hx b) ∧
        curveValue x' hx' s = (dualι R).hom (curveValue x hx s) + TrivSqZeroExt.inr a := by
  let p : CommAlgCat.of k (R : Type u)⟦X⟧ ⟶ dual R := moveSeries a ≫
    CommAlgCat.ofHom { PowerSeries.constantCoeff (R := (dual R : Type u)) with
      commutes' := fun c ↦ PowerSeries.constantCoeff_C _ }
  let x' := testHom p ≫ discPoint hx hV hs
  have hx' : ⊤ ≤ x'.left ⁻¹ᵁ V := fun q _ ↦ le_preimage_discPoint hx hV hs
    (trivial : (testHom p).left q ∈
      (⊤ : (testScheme (CommAlgCat.of k (R : Type u)⟦X⟧)).left.Opens))
  have hv (b) : p.hom (curveValue _ (le_preimage_discPoint hx hV hs) b) = curveValue x' hx' b :=
    map_curveValue rfl _ hx' b
  have hp (f : (R : Type u)⟦X⟧) : p.hom f = (dualι R).hom (PowerSeries.constantCoeff f) +
      TrivSqZeroExt.inr a *
        (dualι R).hom (PowerSeries.constantCoeff (PowerSeries.derivative R f)) := by
    refine (congrArg PowerSeries.constantCoeff (moveSeries_apply a f)).trans ?_
    rw [map_add, map_mul, PowerSeries.constantCoeff_C]
    rfl
  have h (b) : (dualπ R).hom (curveValue x' hx' b) = curveValue x hx b := by
    rw [← hv, hp, constantCoeff_curveValue_discPoint]
    simp
  refine ⟨x', hx', ?_, h, ?_⟩
  · refine eq_of_curveValue hV (fun q _ ↦ hx' (trivial : (testHom (dualπ R)).left q ∈
      (⊤ : (testScheme (dual R)).left.Opens))) hx fun b ↦ ?_
    exact (map_curveValue (q := x') rfl hx' _ b).symm.trans (h b)
  · rw [← hv, hp, constantCoeff_curveValue_discPoint, curveValue_discPoint_coordinate]
    simp

/-- **The disc around a point moves with the point.** -/
theorem exists_movedCover : ∃ (x' : testScheme (dual R) ⟶ X) (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V)
    (f : DiscCover.Hom (X ◁ testHom (dualι R)) (pointCover hx' hV hs) (pointCover hx hV hs))
    (i : DiscCover.Hom (X ◁ testHom (dualπ R)) (pointCover hx hV hs) (pointCover hx' hV hs)),
    testHom (dualπ R) ≫ x' = x ∧ f.punctured = testHom (moveLaurent a) ∧
      i.disc = discOverMap (dualπ R) ∧ i.punctured = puncturedDiscOverMap (dualπ R) := by
  obtain ⟨x', hx', hx₀, hv, hc⟩ := exists_movedPoint hV hs hx a
  have h₁ (b) : curveValue x' hx' b - (dualι R).hom (curveValue x hx b) ∈
      RingHom.ker (dualπ R).hom :=
    RingHom.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (hv b)))
  have h₂ : PowerSeries.C ((dualι R).hom (curveValue x hx s)) + (moveSeries a).hom PowerSeries.X =
      PowerSeries.C (curveValue x' hx' s) + PowerSeries.X := by
    rw [hc, moveSeries_X, map_add, add_right_comm, ← add_assoc]
  have h₃ (b) : curveValue x hx b - (dualπ R).hom (curveValue x' hx' b) ∈ (⊥ : Ideal R) := by
    rw [hv, sub_self]
    exact zero_mem _
  have h₄ (c) : PowerSeries.mapAlgHom (dualπ R).hom (PowerSeries.C c) =
      PowerSeries.C ((dualπ R).hom c) :=
    (PowerSeries.mapAlgHom_apply _ _).trans (PowerSeries.map_C _ c)
  have h₅ : PowerSeries.C ((dualπ R).hom (curveValue x' hx' s)) +
      PowerSeries.mapAlgHom (dualπ R).hom PowerSeries.X =
        PowerSeries.C (curveValue x hx s) + PowerSeries.X := by
    rw [hv, PowerSeries.mapAlgHom_apply, PowerSeries.map_X]
  obtain ⟨f, -, hf⟩ := exists_pointCover_hom hV hs hx hx' (dualι R)
    ⟨2, TrivSqZeroExt.kerIdeal_sq R R⟩ h₁ (moveSeries a).hom (moveLaurent a).hom
    (congrArg CommAlgCat.Hom.hom (moveLaurent_comp a)) (moveSeries_C a) h₂
  obtain ⟨i, hi, hi'⟩ := exists_pointCover_hom hV hs hx' hx (dualπ R) ⟨1, pow_one _⟩ h₃
    (PowerSeries.mapAlgHom (dualπ R).hom) (LaurentSeries.mapCoeffAlgHom (dualπ R).hom)
    (ofPowerSeriesAlgHom_mapAlgHom k (dualπ R)) h₄ h₅
  exact ⟨x', hx', f, i, hx₀, hf, hi, hi'⟩

end SatakeTheory.CoarseFunctor
