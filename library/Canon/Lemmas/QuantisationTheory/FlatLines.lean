/-
The flat sections of the projectivised Verlinde bundle and the lines of one fibre.
-/
import Canon.Lemmas.QuantumRep.RightAngledHexagon
import Canon.Lemmas.QuantumRep.RightAngledHexagonCover
import Canon.Lemmas.QuantumRep.SUnRankOne
import Canon.QuantumRep.SUn.MappingClassRep
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Flat sections and the lines of one fibre

A flat section of the projectivised Verlinde bundle gives a line in the fibre over every point of
Teichmüller space.  When the flat families pass through every vector this map is onto the lines of
a fibre, and it is injective when families that are proportional at one point are proportional
everywhere.  For `n = 1` both hold, so that on the model of `SU(1)` in genus two there is exactly
one flat section at the first level.

## Main results

* `QuantisationTheory.FlatLines.exists_isValueAt`: a flat section through every non-zero vector.
* `QuantisationTheory.FlatLines.bijective_line`: the flat sections are the lines of a fibre.
* `QuantisationTheory.FlatLines.bijective_line_rankOne`: this holds for the group `SU(1)`.
* `QuantisationTheory.FlatLines.nonempty_unique_rankOne`: the model has exactly one flat section.
-/

noncomputable section

namespace QuantisationTheory.FlatLines

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
  {hu : Q.IsProjectiveHitchinConnection k u}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Where the connection has flat sections, one passes through every non-zero vector. -/
theorem exists_isValueAt (hflat : Q.HasFlatSections k u hu.toIsHitchinOperator)
    (hh : IsTeichmullerPoint h) {v : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hv : v ∈ Q.verlindeFibre k h hh) (hne : v ≠ 0) :
    ∃ x : Q.FlatProjectiveSection k u hu, Q.IsValueAt k u hu h x v :=
  let ⟨T, hT, e⟩ := hflat h hh v hv hne
  ⟨Quotient.mk _ ⟨T, hT⟩, ⟨T, hT⟩, rfl, e⟩

/-- The line in the fibre over `h` of a flat section. -/
def line (hh : IsTeichmullerPoint h) :
    Q.FlatProjectiveSection k u hu → ℙ ℂ (Q.verlindeFibre k h hh) :=
  Quotient.lift (fun T => Projectivization.mk ℂ ⟨T.1 h, (T.2.1 h hh).1⟩
    fun e => (T.2.1 h hh).2 (congrArg Subtype.val e)) fun T T' e => by
      obtain ⟨a, ha⟩ := e h hh
      exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, Subtype.ext ha.symm⟩).symm

/-- The line of a flat section is spanned by each of its values. -/
theorem line_eq_of_isValueAt (hh : IsTeichmullerPoint h) {x : Q.FlatProjectiveSection k u hu}
    {v : Q.verlindeFibre k h hh} (hv : v ≠ 0) (hx : Q.IsValueAt k u hu h x v.1) :
    line hh x = Projectivization.mk ℂ v hv := by
  obtain ⟨T, rfl, e⟩ := hx
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, Subtype.ext (by simp [e])⟩

/-- Where flat families pass through every vector and are proportional everywhere as soon as they
are at `h`, the flat sections are the lines of the fibre over `h`. -/
theorem bijective_line (hflat : Q.HasFlatSections k u hu.toIsHitchinOperator)
    (hh : IsTeichmullerPoint h)
    (hprop : ∀ T T', Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
      Q.IsCovariantConstant k u hu.toIsHitchinOperator T' → (∃ a : ℂ, T' h = a • T h) →
        ∀ h', IsTeichmullerPoint h' → ∃ a : ℂ, T' h' = a • T h') :
    Function.Bijective (line hh : Q.FlatProjectiveSection k u hu → _) := by
  constructor
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ T T' =>
      intro e
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 e.symm
      exact Quotient.sound (hprop T.1 T'.1 T.2 T'.2 ⟨a, (congrArg Subtype.val ha).symm⟩)
  · refine Projectivization.ind fun v hv => ?_
    obtain ⟨x, hx⟩ := exists_isValueAt hflat hh v.2 fun e => hv (Subtype.ext e)
    exact ⟨x, line_eq_of_isValueAt hh hv hx⟩

/-- For `n = 1` the flat sections are the lines of each fibre, at every level and in every
genus. -/
theorem bijective_line_rankOne {g : ℕ} {d : ZMod 1} (Q : QuantumModuli g 1 d) (k : ℕ+)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    Function.Bijective (line hh : Q.FlatProjectiveSection k (RankOne.zeroOperator Q)
      (RankOne.isProjectiveHitchinConnection_zero Q k) → _) :=
  bijective_line (RankOne.hasFlatSections_zero Q k) hh fun _ _ hT hT' _ h' hh' =>
    let ⟨a, _, ha⟩ := RankOne.exists_eq_smul Q (hT.1 h' hh').1.1 (hT'.1 h' hh').1.1
      (hT.1 h' hh').2 (hT'.1 h' hh').2
    ⟨a, ha⟩

/-- On the model of `SU(1)` in genus two there is exactly one flat section at the first level:
Teichmüller space has the point of the right-angled hexagons, where the fibre is a line. -/
theorem nonempty_unique_rankOne :
    IsTeichmullerPoint Hexagon.extensionRep ∧
      Nonempty (Unique (RankOne.quantumModuli.FlatProjectiveSection 1
        (RankOne.zeroOperator RankOne.quantumModuli)
        (RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli 1))) := by
  have hh : IsTeichmullerPoint (g := 2) Hexagon.extensionRep :=
    ⟨Hexagon.extensionRep_centre, Hexagon.extensionRep_comap_center,
      Hexagon.discreteTopology_range_extensionRep,
      (mul_pos two_pos Real.pi_pos).trans Hexagon.extensionArea_bounds.1⟩
  refine ⟨hh, ?_⟩
  have hne : (fun r : RankOne.overIrreducible => (starRingEnd ℂ) (RankOne.coordinate r)) ≠ 0 :=
    fun e => (map_ne_zero (starRingEnd ℂ)).2 (Circle.coe_ne_zero 1)
      (congrFun e ⟨1, RankOne.mem_overIrreducible 1⟩)
  obtain ⟨x, -⟩ := exists_isValueAt
    (hu := RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli 1)
    (RankOne.hasFlatSections_zero _ 1) hh (RankOne.conjCoordinate_mem_verlindeFibre _ hh) hne
  have : Subsingleton (RankOne.quantumModuli.FlatProjectiveSection 1
      (RankOne.zeroOperator RankOne.quantumModuli)
      (RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli 1)) := by
    constructor
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ T T' =>
      exact Quotient.sound fun h' hh' =>
        let ⟨a, _, ha⟩ := RankOne.exists_eq_smul _ (T.2.1 h' hh').1.1 (T'.2.1 h' hh').1.1
          (T.2.1 h' hh').2 (T'.2.1 h' hh').2
        ⟨a, ha⟩
  exact ⟨uniqueOfSubsingleton x⟩

end QuantisationTheory.FlatLines

end
