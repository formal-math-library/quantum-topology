/-
The shift of copies along a curve.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Exchange

/-!
# Shifts along curves

When copies of the curves of a normal surface make the surface again, the shift of a point only
comes from its own type, as every other type lies wholly on one side of it. The arcs of one type
between two darts are nested, so the shift changes its sign along an arc, up to the copies of the
point, as it does along edges.

## Main results

* `PatternedComplex.Pattern.excess_eq_sum_sameType`: the shift within the type.
* `PatternedComplex.Pattern.excess_arc`: the shift at the other end of an arc.
* `PatternedComplex.Pattern.curveType_eq_of_val_eq`: where the copies go.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {hA : IsArcSystem P.arc} {μ : Point P.count → ℕ}
  {hμ : (P.selfCarrier hA).SolvesMatching μ}

open Classical in
/-- The shift of a point is that within its type. -/
theorem excess_eq_sum_sameType (h : P.IsNormal) (he : Carrier.blow hμ = P) (p : Point P.count) :
    P.excess μ p = ∑ q : Point P.count with
      q.1 = p.1 ∧ P.curveType q = P.curveType p ∧ q.2.1 < p.2.1, ((μ q : ℤ) - 1) := by
  obtain ⟨d, i⟩ := p
  have hset : (Finset.univ.filter fun q : Point P.count =>
      q.1 = d ∧ P.curveType q = P.curveType ⟨d, i⟩ ∧ q.2.1 < i.1) =
      (Finset.univ.filter fun j : Fin (P.count d) =>
        j < i ∧ P.curveType ⟨d, j⟩ = P.curveType ⟨d, i⟩).map (Function.Embedding.sigmaMk d) := by
    ext ⟨e, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, ht, hj⟩
      exact ⟨j, ⟨hj, ht⟩, rfl⟩
    · rintro ⟨k, ⟨hk, ht⟩, e'⟩
      obtain ⟨rfl, hkj⟩ := Sigma.ext_iff.1 e'
      obtain rfl := eq_of_heq hkj
      exact ⟨rfl, ht, hk⟩
  rw [hset, Finset.sum_map]
  show _ = ∑ j : Fin (P.count d) with j < i ∧ P.curveType ⟨d, j⟩ = P.curveType ⟨d, i⟩,
    ((μ ⟨d, j⟩ : ℤ) - 1)
  rw [excess, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j => j < i)
    (fun j => P.curveType ⟨d, j⟩ = P.curveType ⟨d, i⟩), Finset.filter_filter, Finset.filter_filter,
    P.sum_eq_zero_of_whole_types he (Finset.univ.filter fun j => j < i ∧
      ¬ P.curveType ⟨d, j⟩ = P.curveType ⟨d, i⟩), add_zero]
  intro j k e hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  refine ⟨lt_of_not_ge fun hk => hj.2 ?_, fun e' => hj.2 (e.trans e')⟩
  exact (h.curveType_between hj.1.le hk e).symm

/-- **The shift changes its sign along an arc**, up to the copies of the point. -/
theorem excess_arc (h : P.IsNormal) (he : Carrier.blow hμ = P) (p : Point P.count) :
    P.excess μ (P.arc p) + P.excess μ p + ((μ p : ℤ) - 1) = 0 := by
  classical
  set T := P.curveType p with hT
  let F : (Point P.count → Prop) → Finset (Point P.count) := fun c => Finset.univ.filter fun q =>
    q.1 = p.1 ∧ P.curveType q = T ∧ c q
  -- the type above the point runs to the type below its other end
  have hflip : P.excess μ (P.arc p) = ∑ q ∈ F fun q => p.2.1 < q.2.1, ((μ q : ℤ) - 1) := by
    rw [excess_eq_sum_sameType h he, ← curveType_eq (P.sameCurve_arc p)]
    refine (Finset.sum_bij' (fun q _ => P.arc q) (fun q _ => P.arc q) (fun q hq => ?_)
      (fun q hq => ?_) (fun q _ => P.arc_arc q) (fun q _ => P.arc_arc q) fun q _ => ?_).symm
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hd := h.fst_arc_eq hq.2.1 hq.1
      refine ⟨hd, (curveType_eq (P.sameCurve_arc q)).symm.trans hq.2.1, ?_⟩
      obtain ⟨d, i⟩ := p
      obtain ⟨e, j⟩ := q
      obtain rfl : e = d := hq.1
      exact h.isArcSystem.index_lt (i := i) (j := j) hq.2.2 hd.symm
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hd := h.fst_arc_eq (q := P.arc p)
        (hq.2.1.trans (curveType_eq (P.sameCurve_arc p))) hq.1
      rw [P.arc_arc] at hd
      refine ⟨hd, (curveType_eq (P.sameCurve_arc q)).symm.trans hq.2.1, ?_⟩
      have key : ∀ a b : Point P.count, a.1 = b.1 → a.2.1 < b.2.1 →
          (P.arc a).1 = (P.arc b).1 → (P.arc b).2.1 < (P.arc a).2.1 := by
        rintro ⟨d, i⟩ ⟨e, j⟩ (rfl : d = e) hij hd'
        exact h.isArcSystem.index_lt (i := i) (j := j) hij hd'
      have := key q (P.arc p) hq.1 hq.2.2 (hd.trans (congrArg Sigma.fst (P.arc_arc p)).symm)
      rwa [P.arc_arc] at this
    · exact congrArg (fun n : ℕ => (n : ℤ) - 1) (hμ.arc q).symm
  have htot : ∑ q ∈ F fun _ => True, ((μ q : ℤ) - 1) = 0 := by
    obtain ⟨d, i⟩ := p
    rw [show F (fun _ => True) = (Finset.univ.filter fun j : Fin (P.count d) =>
      P.curveType ⟨d, j⟩ = T).map (Function.Embedding.sigmaMk d) from ?_, Finset.sum_map]
    · exact sum_sameType he d T
    · ext ⟨e, j⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, ht⟩
        exact ⟨j, ht, rfl⟩
      · rintro ⟨k, hk, e'⟩
        obtain ⟨rfl, hkj⟩ := Sigma.ext_iff.1 e'
        obtain rfl := eq_of_heq hkj
        exact ⟨rfl, hk⟩
  rw [← Finset.sum_filter_add_sum_filter_not (F fun _ => True) (fun q => q.2.1 < p.2.1),
    ← Finset.sum_filter_add_sum_filter_not
      ((F fun _ => True).filter fun q => ¬ q.2.1 < p.2.1) (fun q => p.2.1 < q.2.1)] at htot
  have hb : (F fun _ => True).filter (fun q => q.2.1 < p.2.1) = F fun q => q.2.1 < p.2.1 := by
    ext q
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, and_true, and_assoc]
  have ha : ((F fun _ => True).filter fun q => ¬ q.2.1 < p.2.1).filter
      (fun q => p.2.1 < q.2.1) = F fun q => p.2.1 < q.2.1 := by
    ext q
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    refine ⟨fun ⟨⟨⟨a, b⟩, _⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨⟨a, b⟩, by omega⟩, c⟩⟩
  have hm : ((F fun _ => True).filter fun q => ¬ q.2.1 < p.2.1).filter
      (fun q => ¬ p.2.1 < q.2.1) = {p} := by
    ext q
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_singleton]
    refine ⟨fun ⟨⟨⟨a, _⟩, b⟩, c⟩ => Point.ext_val a (by omega), ?_⟩
    rintro rfl
    exact ⟨⟨⟨rfl, rfl⟩, lt_irrefl _⟩, lt_irrefl _⟩
  rw [hb, ha, hm, Finset.sum_singleton] at htot
  have hp : P.excess μ p = ∑ q ∈ F fun q => q.2.1 < p.2.1, ((μ q : ℤ) - 1) := by
    rw [excess_eq_sum_sameType h he p]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp [F, hT]
  linarith

/-- **Where the copies go**: the shifted position of a copy has the type of its point. -/
theorem curveType_eq_of_val_eq (he : Carrier.blow hμ = P) {p : Point P.count} {c : ℕ}
    (hc : c < μ p) {k : Fin (P.count p.1)} (hk : (k : ℤ) = p.2.1 + P.excess μ p + c) :
    P.curveType ⟨p.1, k⟩ = P.curveType p := by
  have hval : ((P.selfCarrier hA).copyPoint μ ⟨p, ⟨c, hc⟩⟩).2.1 = k.1 := by
    have h1 := P.excess_eq hA μ p
    have h2 : ((P.selfCarrier hA).copyPoint μ ⟨p, ⟨c, hc⟩⟩).2.1 =
        (P.selfCarrier hA).copyStart μ p + c := (P.selfCarrier hA).copyPoint_val μ p ⟨c, hc⟩
    omega
  refine Eq.trans ?_ (curveType_blow_self hμ p ⟨c, hc⟩)
  suffices ∀ (Q : C.Pattern) (u : Point Q.count), Q = P → u.1 = p.1 → u.2.1 = k.1 →
      P.curveType ⟨p.1, k⟩ = Q.curveType u from
    this _ _ he ((P.selfCarrier hA).copyPoint_fst μ p ⟨c, hc⟩) hval
  rintro Q ⟨d, j⟩ rfl (rfl : d = p.1) hj
  exact congrArg Q.curveType (Point.ext_val rfl hj.symm)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
