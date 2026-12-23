/-
A triangulated product of a theta graph and a circle, with a representation of Klein's four group.
-/
import Canon.Lemmas.Covering.CircleWinding
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Triangulation.TwistedBoundary
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousOn

/-!
# The theta graph times the circle

The graph has the poles `0`, `1` and the arcs `0 — 1`, `0 — 2 — 1`, `0 — 3 — 1`; the circle is
the boundary of a triangle.  The vertex `(y, i)` has the number `3 y + i`, and the faces are the
chains in the product order inside the squares of an edge of the graph and an edge of the
circle.  Two maps to the circle wind once around the second and around the third arc; through
them the fundamental group maps onto the four group of the half turns about three orthogonal
axes.

* `ThetaCircle.complex`, `ThetaCircle.triangulation`: the complex and its realisation.
* `ThetaCircle.fourGroupHom`: the representation to `PSL(2, ℂ)`.
* `ThetaCircle.exists_phases`: its values on the loops of the edges.
-/

noncomputable section

open scoped MatrixGroups unitInterval
open Set

namespace ThetaCircle

/-- The condition on a set of vertices to be a face. -/
abbrev IsFace (s : Finset (Fin 12)) : Prop :=
  s.Nonempty ∧ (s.image fun v : Fin 12 => (v : ℕ) / 3) ∈
    ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}} : Finset (Finset ℕ)) ∧
  (s.image fun v : Fin 12 => (v : ℕ) % 3).card ≤ 2 ∧
    ∀ v ∈ s, ∀ w ∈ s, v < w → (v : ℕ) % 3 ≤ (w : ℕ) % 3

theorem isFace_of_subset {s t : Finset (Fin 12)} (hs : IsFace s) (hts : t ⊆ s)
    (ht : t.Nonempty) : IsFace t := by
  obtain ⟨-, hy, hc, hm⟩ := hs
  refine ⟨ht, ?_, le_trans (Finset.card_le_card (Finset.image_subset_image hts)) hc,
    fun v hv w hw => hm v (hts hv) w (hts hw)⟩
  have key : ∀ A ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}} :
      Finset (Finset ℕ)), ∀ B ∈ A.powerset, B ≠ ∅ →
        B ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}} :
          Finset (Finset ℕ)) := by decide
  exact key _ hy _ (Finset.mem_powerset.2 (Finset.image_subset_image hts)) (ht.image _).ne_empty

/-- The product of the theta graph and the boundary of a triangle. -/
def complex : AbstractSimplicialComplex (Fin 12) where
  faces := {s | IsFace s}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => isFace_of_subset hs hts ht⟩
  singleton_mem v := by
    show IsFace {v}
    revert v
    decide

/-- Its realisation. -/
abbrev Space : Type := ↥complex.stdRealization

/-- The triangulation of the realisation. -/
abbrev triangulation : TriangulationB Space :=
  complex.toTriangulationB

/-- The vertex with the number `0`. -/
abbrev base : Space := complex.vertex 0

/-- The height of a vertex over the middle vertex `k` of an arc. -/
def atMiddle (k : ℕ) (v : Fin 12) : ℝ :=
  if (v : ℕ) / 3 = k then 1 else 0

/-- The weight of a point at the vertex `y` of the graph. -/
def weight (k : ℕ) (p : Fin 12 → ℝ) : ℝ :=
  ∑ v, atMiddle k v * p v

theorem continuous_weight (k : ℕ) : Continuous fun p : Space => weight k p := by
  unfold weight
  exact continuous_finsetSum _ fun v _ =>
    continuous_const.mul ((continuous_apply v).comp continuous_subtype_val)

/-- Away from the vertex `1` the weight at `k` is halved, elsewhere it is halved and negated. -/
def turnLift (k : ℕ) (p : Fin 12 → ℝ) : ℝ :=
  if weight 1 p = 0 then weight k p / 2 else -(weight k p / 2)

/-- The weight at a vertex of the graph lies between zero and one. -/
theorem weight_nonneg (k : ℕ) (p : Space) : 0 ≤ weight k p :=
  Finset.sum_nonneg fun v _ => mul_nonneg (by unfold atMiddle; split_ifs <;> norm_num)
    ((complex.realization_subset_stdSimplex p.2).1 v)

/-- A point whose graph vertices avoid `y` has no weight there. -/
theorem weight_eq_zero {k : ℕ} {p : Fin 12 → ℝ} {s : Finset (Fin 12)}
    (hp : p ∈ AbstractSimplicialComplex.closedFace s) (h : ∀ v ∈ s, (v : ℕ) / 3 ≠ k) :
    weight k p = 0 :=
  Finset.sum_eq_zero fun v _ => by
    by_cases hv : v ∈ s
    · simp [atMiddle, h v hv]
    · rw [hp.2 v hv, mul_zero]

/-- When the weight at `1` vanishes or that at `0` does, the two branches agree modulo one. -/
theorem coe_branch_eq {k : ℕ} (hk : k = 2 ∨ k = 3) (p : Space) (h0 : weight 0 p = 0)
    (h1 : weight 1 p = 0) :
    ((weight k p / 2 : ℝ) : UnitAddCircle) = ((-(weight k p / 2) : ℝ) : UnitAddCircle) := by
  obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 p.2
  have hsum : weight 0 p + weight 1 p + weight 2 p + weight 3 p = 1 := by
    rw [weight, weight, weight, weight, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← hps.1.2]
    exact Finset.sum_congr rfl fun v _ => by
      fin_cases v <;> simp [atMiddle]
  have hy := hs.2.1
  have h23 : weight 2 p = 0 ∨ weight 3 p = 0 := by
    by_contra hne
    push Not at hne
    have hex : ∀ j, weight j p ≠ 0 → j ∈ s.image fun v : Fin 12 => (v : ℕ) / 3 := fun j hj => by
      by_contra hmem
      exact hj (weight_eq_zero hps fun v hv e => hmem (Finset.mem_image.2 ⟨v, hv, e⟩))
    have key : ∀ A ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}} :
        Finset (Finset ℕ)), 2 ∈ A → 3 ∈ A → False := by decide
    exact key _ hy (hex 2 hne.1) (hex 3 hne.2)
  have hw : weight k p = 0 ∨ weight k p = 1 := by
    rcases hk with rfl | rfl <;> rcases h23 with h | h <;>
      first
        | exact Or.inl h
        | exact Or.inr (by linarith)
  rcases hw with h | h <;> rw [h]
  · simp
  · rw [show -((1 : ℝ) / 2) = 1 / 2 - 1 by norm_num, AddCircle.coe_sub, AddCircle.coe_period,
      sub_zero]

/-- Either the weight at `1` or that at `0` vanishes, or both of the middle vertices are free. -/
theorem weight_mul_eq_zero {k : ℕ} (hk : k = 2 ∨ k = 3) (p : Space) :
    weight 1 p = 0 ∨ weight 0 p = 0 ∨ weight k p = 0 := by
  obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 p.2
  by_contra hne
  push Not at hne
  have hex : ∀ j, weight j p ≠ 0 → j ∈ s.image fun v : Fin 12 => (v : ℕ) / 3 := fun j hj => by
    by_contra hmem
    exact hj (weight_eq_zero hps fun v hv e => hmem (Finset.mem_image.2 ⟨v, hv, e⟩))
  have key : ∀ A ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}} :
      Finset (Finset ℕ)), 0 ∈ A → 1 ∈ A → ¬(2 ∈ A ∨ 3 ∈ A) := by decide
  have hkmem := hex k hne.2.2
  refine key _ hs.2.1 (hex 0 hne.2.1) (hex 1 hne.1) ?_
  rcases hk with rfl | rfl
  exacts [Or.inl hkmem, Or.inr hkmem]

/-- The map to the circle that winds once around the arc through the middle vertex `k`. -/
def turnMap (k : ℕ) (hk : k = 2 ∨ k = 3) : C(Space, UnitAddCircle) where
  toFun p := (turnLift k p : UnitAddCircle)
  continuous_toFun := by
    have hA : IsClosed {p : Space | weight 1 p = 0} :=
      isClosed_eq (continuous_weight 1) continuous_const
    have hB : IsClosed {p : Space | weight 0 p = 0 ∨ weight k p = 0} :=
      (isClosed_eq (continuous_weight 0) continuous_const).union
        (isClosed_eq (continuous_weight k) continuous_const)
    have hplus : Continuous fun p : Space => ((weight k p / 2 : ℝ) : UnitAddCircle) :=
      (AddCircle.continuous_mk' 1).comp ((continuous_weight k).div_const 2)
    have hminus : Continuous fun p : Space => ((-(weight k p / 2) : ℝ) : UnitAddCircle) :=
      (AddCircle.continuous_mk' 1).comp ((continuous_weight k).div_const 2).neg
    rw [← continuousOn_univ]
    have hcover : (univ : Set Space) =
        {p : Space | weight 1 p = 0} ∪ {p : Space | weight 0 p = 0 ∨ weight k p = 0} :=
      (eq_univ_of_forall fun p => weight_mul_eq_zero hk p).symm
    rw [hcover]
    refine (hplus.continuousOn.congr fun p hp => ?_).union_of_isClosed
      (hminus.continuousOn.congr fun p hp => ?_) hA hB
    · simp only [turnLift]
      rw [if_pos (show weight 1 (p : Fin 12 → ℝ) = 0 from hp)]
    · simp only [turnLift]
      split_ifs with h
      · rcases hp with h0 | hk0
        · exact coe_branch_eq hk p h0 h
        · rw [hk0]
          simp
      · rfl

/-- Along an edge the map lifts linearly. -/
theorem exists_edge_lift {k : ℕ} (hk : k = 2 ∨ k = 3) {v w : Fin 12}
    (h : {v, w} ∈ triangulation.complex.faces) :
    ∃ (a b : ℝ) (P : Path a b), (∀ t, ((P t : ℝ) : UnitAddCircle) =
        turnMap k hk (triangulation.edgePath h t)) ∧
      b - a - (atMiddle k w / 2 - atMiddle k v / 2) =
        (if (v : ℕ) / 3 = 1 ∨ (w : ℕ) / 3 = 1 then -(atMiddle k w - atMiddle k v) else 0) := by
  set s : ℝ := if (v : ℕ) / 3 = 1 ∨ (w : ℕ) / 3 = 1 then -1 else 1 with hs
  refine ⟨s * (atMiddle k v / 2), s * (atMiddle k w / 2),
    { toFun := fun t => (1 - (t : ℝ)) * (s * (atMiddle k v / 2)) +
        (t : ℝ) * (s * (atMiddle k w / 2))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }, fun t => ?_, ?_⟩
  · set p := triangulation.edgePath h t
    have hval : ∀ j, weight j (p : Fin 12 → ℝ) =
        (1 - (t : ℝ)) * atMiddle j v + (t : ℝ) * atMiddle j w := fun j => by
      show weight j ((1 - (t : ℝ)) • (complex.vertex v : Fin 12 → ℝ) +
        (t : ℝ) • (complex.vertex w : Fin 12 → ℝ)) = _
      simp only [weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        AbstractSimplicialComplex.coe_vertex, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun b _ hb => by simp [hb]]
        simp [mul_comm]
      · rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) fun b _ hb => by simp [hb]]
        simp [mul_comm]
    show (((1 - (t : ℝ)) * (s * (atMiddle k v / 2)) + (t : ℝ) * (s * (atMiddle k w / 2)) : ℝ) :
      UnitAddCircle) = ((turnLift k (p : Fin 12 → ℝ) : ℝ) : UnitAddCircle)
    have e : (1 - (t : ℝ)) * (s * (atMiddle k v / 2)) + (t : ℝ) * (s * (atMiddle k w / 2)) =
        s * (weight k (p : Fin 12 → ℝ) / 2) := by rw [hval]; ring
    rw [e, turnLift]
    by_cases hc : (v : ℕ) / 3 = 1 ∨ (w : ℕ) / 3 = 1
    · rw [hs, if_pos hc, neg_one_mul]
      split_ifs with h1
      · have h0 : weight 0 (p : Fin 12 → ℝ) = 0 ∨ weight k (p : Fin 12 → ℝ) = 0 := by
          have hy := h.2.1
          by_contra hne
          push Not at hne
          rw [hval] at hne h1
          rcases hc with hv | hw
          · have ht : (1 - (t : ℝ)) + (t : ℝ) * atMiddle 1 w = 0 := by
              simpa [atMiddle, hv] using h1
            have ht' : (t : ℝ) = 1 := by
              have : 0 ≤ (t : ℝ) * atMiddle 1 w :=
                mul_nonneg t.2.1 (by unfold atMiddle; split_ifs <;> norm_num)
              linarith [t.2.2]
            rw [hval] at hne
            simp [ht', atMiddle] at hne
            omega
          · have ht : (1 - (t : ℝ)) * atMiddle 1 v + (t : ℝ) = 0 := by
              simpa [atMiddle, hw] using h1
            have ht' : (t : ℝ) = 0 := by
              have : 0 ≤ (1 - (t : ℝ)) * atMiddle 1 v :=
                mul_nonneg (sub_nonneg.2 t.2.2) (by unfold atMiddle; split_ifs <;> norm_num)
              linarith [t.2.1]
            rw [hval] at hne
            simp [ht', atMiddle] at hne
            omega
        rcases h0 with h0 | hk0
        · exact (coe_branch_eq hk p h0 h1).symm
        · simp [hk0]
      · rfl
    · rw [hs, if_neg hc, one_mul, if_pos]
      push Not at hc
      rw [hval]
      simp [atMiddle, hc.1, hc.2]
  · rw [hs]
    split_ifs <;> ring

/-- The matrices of the half turns about two orthogonal axes. -/
def halfTurn (b : Bool) : SL(2, ℂ) :=
  if b then ⟨!![0, Complex.I; Complex.I, 0], by simp [Matrix.det_fin_two_of]⟩
  else ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two_of]⟩

theorem halfTurn_commute :
    Commute (halfTurn false : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (halfTurn true : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  show (_ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = _
  have e : halfTurn true * halfTurn false = -(halfTurn false * halfTurn true) := by
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [halfTurn, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, e, mul_neg,
    inv_mul_cancel]
  exact Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by simp, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]⟩

theorem turnMap_base {k : ℕ} (hk : k = 2 ∨ k = 3) : turnMap k hk base = 0 := by
  show ((turnLift k _ : ℝ) : UnitAddCircle) = 0
  have : weight k (base : Fin 12 → ℝ) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · rcases hk with rfl | rfl <;> simp [atMiddle]
    · simp [base, AbstractSimplicialComplex.coe_vertex, hv]
  simp [turnLift, this]

/-- The representation that sends the two turns to half turns about orthogonal axes. -/
def fourGroupHom : FundamentalGroup Space base →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  MonoidHom.mk' (fun g =>
    (halfTurn false : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^
        Multiplicative.toAdd (UnitAddCircle.windingAlong _ (turnMap_base (Or.inl rfl)) g) *
      (halfTurn true : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^
        Multiplicative.toAdd (UnitAddCircle.windingAlong _ (turnMap_base (Or.inr rfl)) g))
    fun a b => by
      simp only [map_mul, toAdd_mul, zpow_add, mul_assoc]
      rw [← mul_assoc ((halfTurn false : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^
          Multiplicative.toAdd (UnitAddCircle.windingAlong _ (turnMap_base (Or.inl rfl)) b)),
        (halfTurn_commute.zpow_zpow _ _).eq, mul_assoc]

/-- The winding of the loop of an edge, in terms of a phase at each vertex. -/
theorem exists_phase {k : ℕ} (hk : k = 2 ∨ k = 3)
    (γ : ∀ x, Path.Homotopic.Quotient base x) :
    ∃ n : Fin 12 → ℤ, ∀ v w : Fin 12, {v, w} ∈ triangulation.complex.faces →
      Multiplicative.toAdd (UnitAddCircle.windingAlong _ (turnMap_base hk)
          (triangulation.edgeLoop γ v w)) =
        n v - n w + (if (v : ℕ) / 3 = 1 ∨ (w : ℕ) / 3 = 1 then
          (if (v : ℕ) / 3 = k then 1 else 0) - (if (w : ℕ) / 3 = k then 1 else 0) else 0) := by
  set f := turnMap k hk
  have hrep : ∀ v : Fin 12, ∃ (m : ℤ) (L : Path base (triangulation.vertex v))
      (P : Path (0 : ℝ) (atMiddle k v / 2 + m)),
      Path.Homotopic.Quotient.mk L = γ (triangulation.vertex v) ∧
        ∀ t, ((P t : ℝ) : UnitAddCircle) = f (L t) := fun v => by
    obtain ⟨L, hL⟩ := Quotient.exists_rep (γ (triangulation.vertex v))
    obtain ⟨b, P, hP⟩ := UnitAddCircle.exists_lift (L.map f.continuous) (a := 0)
      (by simp [f, turnMap_base hk])
    have hb : (b : UnitAddCircle) = ((atMiddle k v / 2 : ℝ) : UnitAddCircle) := by
      rw [← P.target, hP 1, Path.target]
      show ((turnLift k _ : ℝ) : UnitAddCircle) = _
      have hw : ∀ j, weight j (triangulation.vertex v : Fin 12 → ℝ) = atMiddle j v := fun j => by
        show weight j (complex.vertex v : Fin 12 → ℝ) = _
        rw [weight, Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
        · simp [AbstractSimplicialComplex.coe_vertex]
        · intro b _ hb
          simp [AbstractSimplicialComplex.coe_vertex, hb]
      simp only [turnLift, hw]
      split_ifs with h
      · rfl
      · have : (v : ℕ) / 3 = 1 := by
          by_contra hne
          simp [atMiddle, hne] at h
        rcases hk with rfl | rfl <;> simp [atMiddle, this]
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hb)
    exact ⟨m, L, P.cast rfl (by rw [zsmul_eq_mul, mul_one] at hm; linarith), hL, hP⟩
  choose n L P hL hP using hrep
  refine ⟨n, fun v w h => ?_⟩
  obtain ⟨a, b, E, hE, hd⟩ := exists_edge_lift hk h
  set r : ℤ := if (v : ℕ) / 3 = 1 ∨ (w : ℕ) / 3 = 1 then
    (if (v : ℕ) / 3 = k then 1 else 0) - (if (w : ℕ) / 3 = k then 1 else 0) else 0 with hr
  have hd' : b - a - (atMiddle k w / 2 - atMiddle k v / 2) = r := by
    rw [hd, hr]
    unfold atMiddle
    split_ifs <;> simp
  -- the translations that join the three lifts are integers
  have ha : ∀ t, ((E t + (atMiddle k v / 2 + n v - a) : ℝ) : UnitAddCircle) = f
      (triangulation.edgePath h t) := fun t => by
    have hstart : ((atMiddle k v / 2 + n v : ℝ) : UnitAddCircle) = ((a : ℝ) : UnitAddCircle) := by
      rw [← (P v).target, hP v 1, ← E.source, hE 0, (L v).target, Path.source]
    rw [AddCircle.coe_add, hE, AddCircle.coe_sub, hstart, sub_self, add_zero]
  rw [TriangulationB.edgeLoop, dif_pos h, ← hL v, ← hL w]
  rw [show FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk (L v)).trans
      (Path.Homotopic.Quotient.mk (triangulation.edgePath h))).trans
        (Path.Homotopic.Quotient.mk (L w)).symm) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((L v).trans (triangulation.edgePath h)).trans (L w).symm)) from rfl]
  refine congrArg Multiplicative.toAdd (UnitAddCircle.windingAlong_of_lift f (turnMap_base hk) _
    (m := n v - n w + r) (b := (n v - n w + r : ℤ)) rfl
    (((P v).trans ((E.map (f := fun x => x + (atMiddle k v / 2 + n v - a))
      (continuous_add_const _)).cast (by ring) rfl)).trans
        (((P w).symm.map (f := fun x => x + (n v - n w + r : ℤ))
          (continuous_add_const _)).cast (by push_cast; linarith) (by simp)))
    fun t => ?_)
  simp only [Path.trans_apply]
  split_ifs
  · exact hP v _
  · exact ha _
  · show (((P w).symm _ + ((n v - n w + r : ℤ) : ℝ) : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add, show (((n v - n w + r : ℤ) : ℝ) : UnitAddCircle) = 0 from
      (QuotientAddGroup.eq_zero_iff _).2 ⟨_, zsmul_one _⟩, add_zero]
    exact hP w _

end ThetaCircle

end
