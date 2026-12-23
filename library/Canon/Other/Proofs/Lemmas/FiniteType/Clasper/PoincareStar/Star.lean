import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PoincareStar.Twist
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLink
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The star with twisted leaves

A node with three straight edges along the axes to three leaves, whose charts carry one twist, so
that the leaves bound discs in space and are framed `±1`. Its glued chart along each half of an
edge is a turn of space, after the twist at a leaf.

## Main definitions

* `Canon.PoincareStar.twistedStar`: the clasper;
* `Canon.PoincareStar.halfMap`: its glued charts.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon.PoincareStar

open Clasper ClasperModels
open UnknotTube (V)

/-- The chart of a constituent of the twisted star. -/
def twistedChart : Fin 4 → V → V :=
  Fin.cons (starChart 0) fun j => starChart j.succ ∘ twist (1 : ℤ)

theorem twistedChart_succ (j : Fin 3) (p : V) :
    twistedChart j.succ p = starChart j.succ (twist (1 : ℤ) p) := by simp [twistedChart]

theorem abs_log_le {x K : ℝ} (hK : 0 < K) (h₁ : K⁻¹ ≤ x) (h₂ : x ≤ K) : |Real.log x| ≤ Real.log K :=
    by
  have hx : 0 < x := (inv_pos.2 hK).trans_le h₁
  refine abs_le.2 ⟨?_, Real.log_le_log hx h₂⟩
  rw [← Real.log_inv]
  exact Real.log_le_log (inv_pos.2 hK) h₁

/-- The twist carries a leaf's box to a point beyond the box or fixes it, and stays narrow. -/
theorem twist_region {q : V} (hq : q ∈ Constituent.leaf.region) :
    (twist (1 : ℤ) q = q ∨ twist (1 : ℤ) q 0 < 0) ∧ |twist (1 : ℤ) q 1| < 4 ∧
      |twist (1 : ℤ) q 2| < 12 ∧ twist (1 : ℤ) q 0 ≤ 6 := by
  obtain ⟨⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩, hr⟩ := hq
  by_cases h : 0 ≤ q 0 ∨ -q 0 ≤ 4 * |q 1|
  · rw [twist_eq_self 1 h]
    exact ⟨.inl rfl, by rw [abs_lt]; constructor <;> linarith,
      by rw [abs_lt]; constructor <;> linarith, by linarith⟩
  obtain ⟨ha, hb⟩ := not_or.1 h
  rw [not_le] at ha hb
  change 1 / 4 ≤ q 0 ^ 2 + q 1 ^ 2 at hr
  rw [twist, if_pos ha]
  obtain ⟨hn, -, hu, -⟩ := twistFormula_coords (1 : ℤ) q
  refine ⟨.inr hn, ?_⟩
  set t := q 1 / q 0 with ht
  have ht' : |t| < 1 / 4 := by
    rw [ht, abs_div, abs_of_neg ha, div_lt_iff₀ (by linarith)]; linarith
  have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg t, sq_abs t]
  have hH := hairAt_le (t := t) (by linarith)
  have hH' := neg_three_half_le_hairAt t
  have hq1 : q 1 ^ 2 ≤ q 0 ^ 2 / 16 := by nlinarith [sq_abs (q 1), abs_nonneg (q 1)]
  have hq0 : q 0 ≤ -2 / 5 := le_of_not_gt fun h => by
    have := sq_le_sq' (a := q 0) (b := 2 / 5) (by linarith) (by linarith)
    linarith
  have hlog : |planeU q| ≤ Real.log (15 / 4) := by
    refine abs_log_le (by norm_num) ?_ ?_
    · rw [← ht, le_div_iff_of_neg (hairAt_neg _)]; linarith
    · rw [← ht, div_le_iff_of_neg (hairAt_neg _)]; linarith
  have hl : Real.log (15 / 4) ≤ 11 / 4 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hv : |q 2 / 3| ≤ 2 / 3 := by rw [abs_le]; constructor <;> linarith
  have hsum : ∀ {s c : ℝ}, |s| ≤ 1 → |c| ≤ 1 →
      |planeU q * c + q 2 / 3 * s| ≤ |planeU q| + 2 / 3 := fun {s c} hs hc => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (planeU q), abs_nonneg (q 2 / 3), abs_nonneg s, abs_nonneg c]
  set θ := ((1 : ℤ) : ℝ) * twistAngle t with hθ
  simp only [twistFormula, ← ht, ← hθ]
  simp
  have he : Real.exp (planeU q * Real.cos θ - q 2 / 3 * Real.sin θ) ≤ 15 / 4 * 2 := by
    have h₁ : Real.exp (2 / 3) ≤ 2 := by
      calc Real.exp (2 / 3) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
        _ = 2 := Real.exp_log two_pos
    have h₂ := hsum (s := -Real.sin θ) (c := Real.cos θ) (by simpa using Real.abs_sin_le_one θ)
      (Real.abs_cos_le_one θ)
    calc _ ≤ Real.exp (Real.log (15 / 4) + 2 / 3) :=
          Real.exp_le_exp.2 (by linarith [(abs_le.1 h₂).2])
      _ ≤ _ := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
          linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_neg (hairAt_neg _)]
    have := mul_le_mul (show -hairAt t ≤ 3 / 2 by linarith) he (Real.exp_pos _).le (by norm_num)
    have := mul_le_mul ht'.le this
      (mul_nonneg (by linarith [hairAt_neg t]) (Real.exp_pos _).le) (by norm_num)
    linarith
  · have := hsum (s := Real.cos θ) (c := Real.sin θ) (Real.abs_cos_le_one θ)
      (Real.abs_sin_le_one θ)
    linarith
  · nlinarith [hairAt_neg t, Real.exp_pos (planeU q * Real.cos θ - q 2 / 3 * Real.sin θ)]

/-- The region of a twisted leaf is far out along its axis and near it. -/
theorem coord_of_mem_twisted {j : Fin 3} {p : V}
    (hp : p ∈ twistedChart j.succ '' Constituent.leaf.region) :
    14 ≤ p j ∧ ∀ i, i ≠ j → |p i| < 12 := by
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨-, h1, h2, h0⟩ := twist_region hq
  rw [twistedChart_succ, starChart_succ]
  rw [abs_lt] at h1 h2
  fin_cases j <;> simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two, abs_lt, Fin.forall_fin_succ] <;>
    grind

/-- The clasper with a node and three leaves of one twist. -/
def twistedStar : GraphClasper (standardOrientation 3) where
  numConstituents := 4
  numEdges := 3
  kind := starKind fun _ => .leaf
  endEquiv := starEnds (fun _ => .leaf) (by simp)
  constituentChart := twistedChart
  edgeChart := starEdge
  constituentChart_isPositiveEmbeddingOn v := by
    cases v using Fin.cases with
    | zero =>
      exact threeLeaves.constituentChart_isPositiveEmbeddingOn (0 : Fin 4)
    | succ j =>
      have h := isPositiveEmbeddingOn_twist 1
      rw [show twistedChart j.succ = starChart j.succ ∘ twist (1 : ℤ) by simp [twistedChart],
        show starKind (fun _ => Constituent.leaf) j.succ = .leaf by simp [starKind]]
      obtain ⟨L, hL, hdet⟩ : ∃ L : V ≃L[ℝ] V, L = starLinear j.succ ∧
          0 < Matrix.det (Matrix.of fun i k => L (EuclideanSpace.single k 1) i) :=
        ⟨_, rfl, by
          simp only [starLinear, Fin.cons_succ]
          exact det_comp_pos (det_nodeTurn_pos j)
            (by simp [Matrix.det_fin_three, ClasperCharts.flipLinear_apply])⟩
      have hg := isPositiveEmbeddingOn_affine isOpen_univ
        ((Fin.cons 0 fun j => nodeTurn j !₂[20, 0, 0] : Fin 4 → V) j.succ) L hdet
      subst hL
      exact h.comp (Constituent.isOpen_chartDomain _)
        (hg.1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding)
        (contMDiffOn_univ.1 hg.2.1) fun p => hg.preservesOrientationAt (mem_univ p)
  edgeChart_isPositiveEmbeddingOn j := threeLeaves.edgeChart_isPositiveEmbeddingOn j
  constituents_disjoint v w hvw := by
    refine Set.disjoint_left.2 fun p hv hw => ?_
    cases v using Fin.cases with
    | zero =>
      cases w using Fin.cases with
      | zero => exact hvw rfl
      | succ j =>
        obtain ⟨q, hq, rfl⟩ := hv
        have h := coord_of_mem_twisted (show _ ∈ twistedChart j.succ '' Constituent.leaf.region by
          simpa [starKind] using hw)
        simp [twistedChart, starChart_zero] at h
        linarith [(abs_le_two_of_mem_node_region hq j).1.2, h.1]
    | succ i =>
      have h := coord_of_mem_twisted (show p ∈ twistedChart i.succ '' Constituent.leaf.region by
        simpa [starKind] using hv)
      cases w using Fin.cases with
      | zero =>
        obtain ⟨q, hq, rfl⟩ := hw
        simp [twistedChart, starChart_zero] at h
        linarith [(abs_le_two_of_mem_node_region hq i).1.2, h.1]
      | succ j =>
        have h' := coord_of_mem_twisted (show p ∈ twistedChart j.succ '' Constituent.leaf.region by
          simpa [starKind] using hw)
        have := abs_lt.1 (h'.2 i fun e => hvw (congrArg Fin.succ e))
        linarith [h.1]
  edges_disjoint := threeLeaves.edges_disjoint
  joined := by
    rintro ⟨v, j⟩
    refine ⟨true, fun p hp => ?_⟩
    cases v using Fin.cases with
    | zero =>
      simp only [starEnds, Equiv.coe_fn_mk, Fin.cases_zero, twistedChart, Fin.cons_zero,
        starChart_zero, starEdge_apply]
      show nodeTurn _ p = _
      congr 1
      ext i; fin_cases i <;> simp [edgeTurn, joinMap]
    | succ v =>
      simp only [starEnds, Equiv.coe_fn_mk, Fin.cases_succ, twistedChart_succ,
        turn_eq_self (show starKind (fun _ => Constituent.leaf) v.succ ≠ .node by simp [starKind]),
        twist_eq_self 1 (p := p) (.inl (by linarith [hp.1.1])), starChart_succ, starEdge_apply]
      congr 1
      ext i; fin_cases i <;> simp [edgeTurn, joinMap]; ring
  inter_subset := by
    rintro v e p ⟨hv, he⟩
    cases v using Fin.cases with
    | zero =>
      exact threeLeaves.inter_subset (0 : Fin 4) e ⟨hv, he⟩
    | succ v =>
      obtain ⟨h4, h16, hle⟩ := coord_of_mem_edge he
      have hv' : p ∈ twistedChart v.succ '' Constituent.leaf.region := by
        simpa [starKind] using hv
      obtain ⟨h14, -⟩ := coord_of_mem_twisted hv'
      obtain rfl : v = e := by
        by_contra h
        linarith [(abs_le.1 (hle v h)).2]
      obtain ⟨q, hq, rfl⟩ := hv'
      have hq' : twist (1 : ℤ) q = q := by
        refine (twist_region hq).1.resolve_right fun hn => ?_
        rw [twistedChart_succ, starChart_succ] at h16
        simp only [Int.cast_one] at hn h16
        fin_cases v <;> simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two] at h16 hn <;> linarith
      refine mem_iUnion₂.2 ⟨⟨0, by simp [starKind, Constituent.numEnds]⟩, by simp [starEnds], q,
        ⟨q, ⟨⟨?_, hq.1.1.2⟩, hq.1.2.1, hq.1.2.2⟩,
          turn_eq_self (by simp [starKind]) _ q⟩, rfl⟩
      rw [twistedChart_succ, hq', starChart_succ] at h16
      fin_cases v <;> simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two] at h16 <;> linarith

/-- The twisted star is connected and allowable, with one node. -/
theorem twistedStar_degreeOne :
    twistedStar.IsConnected ∧ twistedStar.IsAllowable ∧ twistedStar.numNodes = 1 := by
  have hc : ∀ v w : Fin 4, twistedStar.InSameComponent v w := fun v w =>
    star_component (fun _ => .leaf) (by simp) v w
  refine ⟨⟨four_pos, hc⟩, ⟨?_, fun v => ⟨(0 : Fin 4), hc v _, rfl⟩⟩, ?_⟩
  · intro (v : Fin 4)
    show starKind _ v ≠ _
    cases v using Fin.cases <;> simp [starKind]
  · show Nat.card {v : Fin 4 // starKind (fun _ => Constituent.leaf) v = .node} = 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl

/-- The chart along a half of an edge. -/
def halfMap (i : Fin 3 × Bool) (p : V) : V :=
  bif i.2 then starChart i.1.succ (twist (1 : ℤ) p) else nodeTurn i.1 p

/-- The glued charts of the twisted star. -/
theorem halfChart_eq (i : Fin 3 × Bool) : twistedStar.halfChart i = halfMap i := by
  obtain ⟨j, b⟩ := i
  -- at both ends of the edge the band is turned back in the same way
  have hedge : ∀ p : V, starEdge j (edgeTurn b (joinMap true p)) =
      bif b then starChart j.succ p else nodeTurn j p := fun p => by
    cases b <;> simp only [cond_true, cond_false, starEdge_apply, starChart_succ] <;> congr 1 <;>
      ext i <;> fin_cases i <;> simp [edgeTurn, joinMap]
    ring
  have hnear : ∀ p : V, twistedStar.nearChart (j, b) p = halfMap (j, b) p := fun p => by
    show twistedChart _ (Constituent.turn _ _ p) = _
    cases b
    · show twistedChart 0 (nodeTurn j p) = _
      simp [twistedChart, halfMap, starChart_zero]
    · show twistedChart j.succ ((starKind (fun _ => Constituent.leaf) j.succ).turn _ p) = _
      exact (congrArg (twistedChart j.succ) (turn_eq_self (show starKind
        (fun _ => Constituent.leaf) j.succ ≠ .node by simp [starKind]) _ p)).trans
          (by simp [twistedChart, halfMap])
  have hfix : ∀ p : V, 4 ≤ p 0 →
      halfMap (j, b) p = starEdge j (edgeTurn b (joinMap true p)) := fun p hp => by
    rw [hedge]
    cases b <;> simp only [halfMap, cond_true, cond_false]
    rw [twist_eq_self 1 (.inl (by linarith))]
  have hrev : twistedStar.reversal (j, b) = true := by
    let q : V := !₂[5, 1, 0]
    have hq : q ∈ joint := by simp [q, joint]; norm_num
    have h := twistedStar.nearChart_eq_farChart (j, b) hq
    rw [hnear, hfix q (by simp [q]; norm_num)] at h
    have h' := (twistedStar.edgeChart_isPositiveEmbeddingOn j).injOn (mem_univ _) (mem_univ _) h
    have := congrArg (fun v : V => v 1) (edgeTurn_injective b h')
    revert this
    cases twistedStar.reversal (j, b) <;> simp [joinMap, q]
    norm_num
  funext p
  unfold GraphClasper.halfChart
  split_ifs with h
  · exact hnear p
  · show starEdge j (edgeTurn b (joinMap (twistedStar.reversal (j, b)) p)) = _
    rw [hrev, hfix p (by linarith)]

end Canon.PoincareStar
