/-
Closed cochains on the surface of a pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

/-!
# Exact surfaces

A value mod 2 for every side of the surface of a pattern is closed when it sums to zero round
every polygon. When every closed one is the change of values at the points, the points less the
sides plus the polygons are at least one, so a connected surface of this kind with boundary is a
disc.

## Main definitions

* `PatternedComplex.Pattern.halfValue`: the value of a side given to one of its ends.
* `PatternedComplex.Pattern.IsClosedCochain`, `PatternedComplex.Pattern.IsExact`.

## Main results

* `PatternedComplex.Pattern.IsExact.one_le_eulerChar`.
* `PatternedComplex.Pattern.IsExact.isDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} (P : C.Pattern)

/-- A number for a point, the same from both glued regions. -/
noncomputable def pointKey (p : Point P.count) : ℕ :=
  min (Finite.equivFin _ p).1 (Finite.equivFin _ (P.gluePoint p)).1

/-- The two sides of a glued point have one number. -/
theorem pointKey_gluePoint (p : Point P.count) : P.pointKey (P.gluePoint p) = P.pointKey p := by
  rw [pointKey, P.gluePoint_gluePoint, min_comm]
  rfl

/-- The two ends of an arc have different numbers. -/
theorem pointKey_arc_ne (p : Point P.count) : P.pointKey (P.arc p) ≠ P.pointKey p := by
  intro e
  have h₀ := P.arc_ne p
  have h₂ := P.isBorderedSurface.ne₀₂ p
  have hinj : ∀ {x y : Point P.count}, (Finite.equivFin _ x).1 = (Finite.equivFin _ y).1 → x = y :=
    fun h => (Finite.equivFin _).injective (Fin.ext h)
  simp only [pointKey] at e
  rcases min_choice (Finite.equivFin _ (P.arc p)).1
    (Finite.equivFin _ (P.gluePoint (P.arc p))).1 with h | h <;>
  rcases min_choice (Finite.equivFin _ p).1 (Finite.equivFin _ (P.gluePoint p)).1 with h' | h' <;>
  rw [h, h'] at e
  · exact h₀ (hinj e)
  · exact h₂ (hinj e)
  · refine h₂ ?_
    rw [← P.gluePoint_gluePoint (P.arc p), hinj e]
  · exact h₀ (P.gluePoint.injective (hinj e))

/-- The value of a side, given to one of its ends and zero at the other. -/
noncomputable def halfValue (z : Point P.count → ZMod 2) (p : Point P.count) : ZMod 2 :=
  if P.pointKey p < P.pointKey (P.arc p) then z p else 0

/-- The values at the two ends of a side add up to the value of the side. -/
theorem halfValue_add_arc {z : Point P.count → ZMod 2} (hz : ∀ p, z (P.arc p) = z p)
    (p : Point P.count) : P.halfValue z p + P.halfValue z (P.arc p) = z p := by
  rcases lt_or_gt_of_ne (P.pointKey_arc_ne p) with h | h
  · rw [halfValue, halfValue, if_neg h.not_gt, P.arc_arc, if_pos h, zero_add, hz]
  · rw [halfValue, halfValue, if_pos h, P.arc_arc, if_neg h.not_gt, add_zero]

/-- Both glued regions give the value to the same end. -/
theorem halfValue_gluePoint {z : Point P.count → ZMod 2} (hz : ∀ p, z (P.gluePoint p) = z p)
    (p : Point P.count) : P.halfValue z (P.gluePoint p) = P.halfValue z p := by
  simp only [halfValue, P.pointKey_gluePoint, P.arc_gluePoint, hz]

open Classical in
/-- A cochain on the sides with sum zero round every polygon. -/
structure IsClosedCochain (z : Point P.count → ZMod 2) : Prop where
  /-- The two ends of a side see one value. -/
  arc : ∀ p, z (P.arc p) = z p
  /-- Both sides of a side see one value. -/
  glue : ∀ p, z (P.gluePoint p) = z p
  /-- The values round a polygon add up to zero. -/
  polygon : ∀ p, ∑ q with circleSetoid P.arc P.flipPoint p q, P.halfValue z q = 0

/-- Against values constant round the polygons a closed cochain gives zero. -/
theorem IsClosedCochain.sum_mul_eq_zero {z : Point P.count → ZMod 2} (hz : P.IsClosedCochain z)
    {m : Point P.count → ZMod 2} (harc : ∀ p, m (P.arc p) = m p)
    (hflip : ∀ p, m (P.flipPoint p) = m p) : ∑ p, m p * P.halfValue z p = 0 := by
  classical
  let π : Point P.count → Quotient (circleSetoid P.arc P.flipPoint) := fun p => ⟦p⟧
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_eq_zero fun q _ => ?_
  induction q using Quotient.ind with
  | _ p =>
    have hm : ∀ x, circleSetoid P.arc P.flipPoint p x → m x = m p := fun x hx =>
      (circleSetoid_le (r := Setoid.ker m) (fun y => (harc y).symm) (fun y => (hflip y).symm)
        hx).symm
    rw [show (Finset.univ.filter fun i => π i = ⟦p⟧) =
        Finset.univ.filter fun i => circleSetoid P.arc P.flipPoint p i from
      Finset.filter_congr fun i _ => ⟨fun h => Setoid.symm' _ (Quotient.exact h),
        fun h => (Quotient.sound h).symm⟩,
      Finset.sum_congr rfl fun x hx => by rw [hm x (Finset.mem_filter.1 hx).2],
      ← Finset.mul_sum, hz.polygon, mul_zero]

/-- Every closed cochain on the sides is the change of values at the points. -/
def IsExact : Prop :=
  ∀ z, P.IsClosedCochain z → ∃ G : Point P.count → ZMod 2,
    (∀ p, G (P.flipPoint p) = G p) ∧ (∀ p, G (P.gluePoint p) = G p) ∧
      ∀ p, z p = G p + G (P.arc p)

/-- **An exact surface has Euler characteristic at least one.** -/
theorem IsExact.one_le_eulerChar {P : C.Pattern} (h : P.IsExact) (p₀ : Point P.count) :
    1 ≤ P.eulerChar := by
  classical
  let sV := circleSetoid P.flipPoint P.gluePoint
  let sE := circleSetoid P.arc P.gluePoint
  let sF := circleSetoid P.arc P.flipPoint
  have : Fintype (Quotient sV) := Fintype.ofFinite _
  have : Fintype (Quotient sE) := Fintype.ofFinite _
  have : Fintype (Quotient sF) := Fintype.ofFinite _
  let δ₀ : (Quotient sV → ZMod 2) →ₗ[ZMod 2] (Point P.count → ZMod 2) :=
    { toFun := fun g p => g ⟦p⟧ + g ⟦P.arc p⟧
      map_add' := fun g g' => funext fun p => add_add_add_comm _ _ _ _
      map_smul' := fun a g => funext fun p => (mul_add a _ _).symm }
  let δ₁ : (Quotient sE → ZMod 2) →ₗ[ZMod 2] (Quotient sF → ZMod 2) :=
    { toFun := fun z q => ∑ p with (⟦p⟧ : Quotient sF) = q,
        if P.pointKey p < P.pointKey (P.arc p) then z ⟦p⟧ else 0
      map_add' := fun z z' => funext fun q => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by split <;> simp
      map_smul' := fun a z => funext fun q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite,
          mul_zero] }
  let ι : (Quotient sE → ZMod 2) →ₗ[ZMod 2] (Point P.count → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun p => ⟦p⟧
  have hι : Function.Injective ι := fun z z' e => funext fun q => by
    induction q using Quotient.ind with
    | _ p => exact congrFun e p
  have hclosed : ∀ z ∈ LinearMap.ker δ₁, P.IsClosedCochain (ι z) := fun z hz =>
    { arc := fun p => congrArg z (Quotient.sound (circleSetoid_left _ _ p)).symm
      glue := fun p => congrArg z (Quotient.sound (circleSetoid_right _ _ p)).symm
      polygon := fun p => by
        refine Eq.trans ?_ (congrFun (LinearMap.mem_ker.1 hz) ⟦p⟧)
        exact Finset.sum_congr (Finset.filter_congr fun i _ =>
          ⟨fun h => (Quotient.sound h).symm, fun h => Setoid.symm' _ (Quotient.exact h)⟩)
          fun i _ => rfl }
  have hle : (LinearMap.ker δ₁).map ι ≤ LinearMap.range δ₀ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨G, hf, hg, hG⟩ := h _ (hclosed z hz)
    exact ⟨Quotient.lift G fun a b e => circleSetoid_le (r := Setoid.ker G)
      (fun x => (hf x).symm) (fun x => (hg x).symm) e, funext fun p => (hG p).symm⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker δ₁
  have h₀ := LinearMap.finrank_range_add_finrank_ker δ₀
  have hker : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker δ₀) := by
    have hmem : (fun _ => 1 : Quotient sV → ZMod 2) ∈ LinearMap.ker δ₀ :=
      LinearMap.mem_ker.2 (funext fun p => CharTwo.add_self_eq_zero _)
    have : Nontrivial (LinearMap.ker δ₀) :=
      ⟨⟨⟨_, hmem⟩, 0, fun e => one_ne_zero (congrFun (congrArg Subtype.val e) ⟦p₀⟧)⟩⟩
    exact Module.finrank_pos
  have hdim := Submodule.finrank_mono hle
  rw [← ((LinearMap.ker δ₁).equivMapOfInjective ι hι).finrank_eq] at hdim
  have hrange := Submodule.finrank_le (LinearMap.range δ₁)
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₀ h₁ hrange
  simp only [Pattern.eulerChar, numCircles]
  dsimp only [sV, sE, sF] at *
  omega

/-- **A connected exact surface with boundary is a disc.** -/
theorem IsExact.isDisc {P : C.Pattern} (h : P.IsExact) (hc : P.IsConnected)
    (hb : ∃ p : Point P.count, C.kind p.1 = .lake) : P.IsDisc := by
  obtain ⟨p₀, hp₀⟩ := hb
  refine ⟨hc, le_antisymm ?_ (h.one_le_eulerChar p₀), p₀, hp₀⟩
  refine P.isBorderedSurface.eulerChar_le_one ?_ (φ₀ := p₀)
    (P.gluePoint_eq_self (by rw [hp₀]; decide))
  intro p q
  induction hc p q with
  | rel a b hab =>
    rcases hab with rfl | rfl | rfl
    · exact flagSetoid_apply₀ _ _ _ a
    · exact flagSetoid_apply₁ _ _ _ a
    · exact flagSetoid_apply₂ _ _ _ a
  | refl a => exact Setoid.refl' _ a
  | symm a b _ ih => exact Setoid.symm' _ ih
  | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
