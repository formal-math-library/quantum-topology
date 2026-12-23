/-
The types of the curves of copies.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierVector
import Canon.Lemmas.NormalSurfaces.Knottedness.NormalCarrier

/-!
# Types of copies

A copy of a curve has the type of the curve. So the copies of the curves of a normal surface are
normal, and when they make the surface again they are as many in each type as the curves. In a
normal surface the points of one type on a dart are neighbours, as they are copies of one curve of
its carrier.

## Main results

* `PatternedComplex.Carrier.mem_curveType_blow`: the type of a copy.
* `PatternedComplex.Pattern.IsNormal.blow_self`: copies of curves of a normal surface are normal.
* `PatternedComplex.Pattern.sum_sameType`: copies making the surface again keep every type.
* `PatternedComplex.Pattern.IsNormal.curveType_between`: a type is one stretch of each dart.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Carrier

variable {R : C.Carrier} {w : Point R.count → ℕ}

/-- **The type of a copy** is that of its curve. -/
theorem mem_curveType_blow (h : R.SolvesMatching w) {q : Point R.count} (c : Fin (w q))
    {z : Fin C.size × Fin C.size} :
    z ∈ (blow h).curveType (R.copyPoint w ⟨q, c⟩) ↔
      ∃ r, circleSetoid R.arc R.flipPoint q r ∧ (r.1, (R.arc r).1) = z := by
  classical
  simp only [Pattern.curveType, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨⟨r, b⟩, rfl⟩ := (R.copyPoint w).surjective u
    refine ⟨r, curve_of_sameCurve_copyPoint h hu, ?_⟩
    rw [blow_arc_copyPoint, copyPoint_fst, copyPoint_fst]
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨b, hb⟩ := exists_sameCurve_copyPoint h hr c
    refine ⟨_, hb, ?_⟩
    rw [blow_arc_copyPoint, copyPoint_fst, copyPoint_fst]

end Carrier

namespace Pattern

variable {P : C.Pattern}

/-- The crossed edges are the first darts of the type. -/
theorem mem_curveDarts_iff {p : Point P.count} {d : Fin C.size} :
    d ∈ P.curveDarts p ↔ ∃ z ∈ P.curveType p, z.1 = d := by
  classical
  simp only [curveDarts, curveType, Crosses, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  refine ⟨fun ⟨i, hi⟩ => ⟨_, ⟨⟨d, i⟩, hi, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨z, ⟨⟨e, i⟩, hi, rfl⟩, rfl⟩
  exact ⟨i, hi⟩

variable {hA : IsArcSystem P.arc} {μ : Point P.count → ℕ}

/-- A copy of a curve of the pattern has its type. -/
theorem curveType_blow_self (hμ : (P.selfCarrier hA).SolvesMatching μ) (q : Point P.count)
    (c : Fin (μ q)) :
    (Carrier.blow hμ).curveType ((P.selfCarrier hA).copyPoint μ ⟨q, c⟩) = P.curveType q := by
  classical
  ext z
  rw [Carrier.mem_curveType_blow hμ (q := q) c]
  simp only [curveType, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- **Copies of the curves of a normal surface are normal.** -/
theorem IsNormal.blow_self (h : P.IsNormal) (hμ : (P.selfCarrier hA).SolvesMatching μ) :
    (Carrier.blow hμ).IsNormal where
  edge_once :=
    Carrier.IsEdgeOnce.blow (R := P.selfCarrier hA) (fun _ _ hpq hd => h.eq_of_sameCurve hpq hd) hμ
  isNormalCrossing u := by
    obtain ⟨⟨p, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint μ).surjective u
    convert h.isNormalCrossing p using 1
    ext d
    exact mem_curveDarts_iff.trans
      ((iff_of_eq (by simp only [curveType_blow_self hμ p c])).trans mem_curveDarts_iff.symm)

open Classical in
/-- **Copies making the surface again keep every type.** -/
theorem sum_sameType {hμ : (P.selfCarrier hA).SolvesMatching μ} (he : Carrier.blow hμ = P)
    (d : Fin C.size) (T : Finset (Fin C.size × Fin C.size)) :
    ∑ i : Fin (P.count d) with P.curveType ⟨d, i⟩ = T, ((μ ⟨d, i⟩ : ℤ) - 1) = 0 := by
  have hcard := congrArg (fun Q : C.Pattern =>
    (Finset.univ.filter fun k : Fin (Q.count d) => Q.curveType ⟨d, k⟩ = T).card) he
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_const, nsmul_eq_mul, mul_one, sub_eq_zero,
    Nat.cast_inj]
  refine Eq.trans ?_ hcard
  refine Eq.trans (by simp : _ = ((Finset.univ.filter fun i => P.curveType ⟨d, i⟩ = T).sigma
    fun i => (Finset.univ : Finset (Fin (μ ⟨d, i⟩)))).card) ?_
  refine Finset.card_equiv (finSigmaFinEquiv (n := fun i => μ ⟨d, i⟩)) fun z => ?_
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  exact Eq.congr_left (curveType_blow_self hμ ⟨d, z.1⟩ z.2).symm

/-- **The points of one type on a dart of a normal surface are neighbours.** -/
theorem IsNormal.curveType_between (h : P.IsNormal) {d : Fin C.size} {i j k : Fin (P.count d)}
    (hij : i ≤ j) (hjk : j ≤ k) (ht : P.curveType ⟨d, i⟩ = P.curveType ⟨d, k⟩) :
    P.curveType ⟨d, j⟩ = P.curveType ⟨d, i⟩ := by
  classical
  set R := Pattern.carrier h
  have hx := solvesMatching_carrierWeight h
  set x := carrierWeight h
  -- as many types as curves of the carrier
  have hnum : ∀ Q : C.Pattern, Q = P →
      R.count d ≤ (Finset.univ.image fun k : Fin (Q.count d) => Q.curveType ⟨d, k⟩).card := by
    rintro Q rfl
    refine le_of_eq_of_le (Fintype.card_fin _).symm (Finset.card_le_card_of_injOn
      (fun a => Q.curveType (oldPoint Q.OnChosenCurve ⟨d, a⟩)) (fun a _ => ?_) fun a _ b _ e => ?_)
    · obtain ⟨i, hi⟩ : ∃ i : Fin (Q.count d), oldPoint Q.OnChosenCurve ⟨d, a⟩ = ⟨d, i⟩ :=
        ⟨_, rfl⟩
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, congrArg Q.curveType hi.symm⟩
    · exact eq_of_heq (Sigma.mk.inj (oldPoint_injective _
        (h.eq_of_onChosenCurve (keep_oldPoint _ ⟨d, a⟩) (keep_oldPoint _ ⟨d, b⟩) rfl e))).2
  suffices hmain : ∀ Q : C.Pattern, Q = Carrier.blow hx → ∀ i j k : Fin (Q.count d), i ≤ j → j ≤ k →
      Q.curveType ⟨d, i⟩ = Q.curveType ⟨d, k⟩ → Q.curveType ⟨d, j⟩ = Q.curveType ⟨d, i⟩ from
    hmain P h.blow_carrier.symm i j k hij hjk ht
  rintro Q rfl i j k hij hjk ht
  let own : Fin ((Carrier.blow hx).count d) → Fin (R.count d) := fun u =>
    ((finSigmaFinEquiv (n := fun a => x ⟨d, a⟩)).symm u).1
  let type : Fin (R.count d) → Finset (Fin C.size × Fin C.size) := fun a =>
    (Carrier.blow hx).curveType (R.copyPoint x ⟨⟨d, a⟩, ⟨0, carrierWeight_pos h ⟨d, a⟩⟩⟩)
  have htype : ∀ u, (Carrier.blow hx).curveType ⟨d, u⟩ = type (own u) := fun u => by
    obtain ⟨⟨a, c⟩, rfl⟩ := (finSigmaFinEquiv (n := fun a => x ⟨d, a⟩)).surjective u
    simp only [own, type, Equiv.symm_apply_apply]
    ext z
    exact (Carrier.mem_curveType_blow hx (q := ⟨d, a⟩) c).trans
      (Carrier.mem_curveType_blow hx (q := ⟨d, a⟩) _).symm
  -- so the types tell the curves of the carrier apart
  have hinj : Set.InjOn type (Finset.univ : Finset (Fin (R.count d))) := by
    refine Finset.card_image_iff.1 (le_antisymm Finset.card_image_le ?_)
    rw [Finset.card_fin]
    refine (hnum _ h.blow_carrier).trans (Finset.card_le_card fun T hT => ?_)
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    exact Finset.mem_image.2 ⟨own u, Finset.mem_univ _, (htype u).symm⟩
  rw [htype, htype] at ht
  have hown := hinj (Finset.mem_univ _) (Finset.mem_univ _) ht
  have hmono : ∀ u v, u ≤ v → own u ≤ own v := fun u v huv => by
    obtain ⟨⟨a, c⟩, rfl⟩ := (finSigmaFinEquiv (n := fun a => x ⟨d, a⟩)).surjective u
    obtain ⟨⟨b, c'⟩, rfl⟩ := (finSigmaFinEquiv (n := fun a => x ⟨d, a⟩)).surjective v
    simp only [own, Equiv.symm_apply_apply]
    refine not_lt.1 fun hba => ?_
    have := R.copyPoint_lt x (p := ⟨d, b⟩) (q := ⟨d, a⟩) rfl hba c' c
    exact absurd (Fin.le_def.1 huv) (not_le.2 this)
  rw [htype, htype, le_antisymm ((hmono j k hjk).trans hown.ge) (hmono i j hij)]

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
