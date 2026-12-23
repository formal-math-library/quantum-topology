import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CWComplex
import Canon.Topology.PiecewiseLinear.PolytopeDecomposition

/-!
# Finite cell decompositions

Finitely many cells with characteristic maps that partition a Hausdorff space decompose it, and so
do the cells of a cylinder over a closed union of cells.
-/

open Set Function Topology Metric

universe u

namespace Supplements

/-- Finitely many disjoint cells decompose their union if the boundary of each consists of points of
smaller cells. -/
theorem exists_decomposition {X I : Type u} [TopologicalSpace X] [T2Space X] [Finite I]
    (n : I → ℕ) (e : I → Set X) (hd : Pairwise (Disjoint on e))
    (hφ : ∀ i, ∃ φ : (Fin (n i) → ℝ) → X, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (ball 0 1) ∧
      φ '' ball 0 1 = e i ∧ ∀ x ∈ sphere (0 : Fin (n i) → ℝ) 1, ∃ k, n k < n i ∧ φ x ∈ e k)
    {S : Set X} (hS : ⋃ i, e i = S) :
    ∃ D : CellDecomposition S, D.cells = range fun i => (n i, Subtype.val ⁻¹' e i) := by
  have hψ : ∀ k (i : {i // n i = k}), ∃ ψ : (Fin k → ℝ) → S, ContinuousOn ψ (closedBall 0 1) ∧
      InjOn ψ (ball 0 1) ∧ ψ '' ball 0 1 = Subtype.val ⁻¹' e i ∧
        ∀ x ∈ sphere (0 : Fin k → ℝ) 1, ∃ j, n j < k ∧ (ψ x : X) ∈ e j := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨φ, hc, hi, hb, hs⟩ := hφ i
    have hm : ∀ x ∈ closedBall (0 : Fin (n i) → ℝ) 1, φ x ∈ S := fun x hx => by
      rw [← hS]
      rcases (mem_closedBall.1 hx).lt_or_eq with h | h
      · exact mem_iUnion_of_mem i (hb ▸ mem_image_of_mem φ h)
      · obtain ⟨k, -, hk⟩ := hs x h
        exact mem_iUnion_of_mem k hk
    classical
    let ψ : (Fin (n i) → ℝ) → S := fun x =>
      if h : φ x ∈ S then ⟨φ x, h⟩ else ⟨φ 0, hm 0 (mem_closedBall_self zero_le_one)⟩
    have hψ : ∀ x ∈ closedBall (0 : Fin (n i) → ℝ) 1, (ψ x : X) = φ x := fun x hx => by
      simp only [ψ, dif_pos (hm x hx)]
    have hψ' : ∀ x ∈ ball (0 : Fin (n i) → ℝ) 1, (ψ x : X) = φ x := fun x hx =>
      hψ x (ball_subset_closedBall hx)
    refine ⟨ψ, IsEmbedding.subtypeVal.continuousOn_iff.2 (hc.congr hψ), fun x hx y hy h => ?_, ?_,
      fun x hx => ?_⟩
    · exact hi hx hy (by rw [← hψ' x hx, ← hψ' y hy, h])
    · ext y
      rw [mem_preimage, ← hb]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hψ' x hx).symm⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, Subtype.ext ((hψ' x hx).trans h)⟩
    · rw [hψ x (sphere_subset_closedBall hx)]
      exact hs x hx
  choose ψ hc hi hb hs using hψ
  have hm : ∀ k (i : {i // n i = k}), ∀ x ∈ ball (0 : Fin k → ℝ) 1, (ψ k i x : X) ∈ e i :=
    fun k i x hx => (hb k i).subset (mem_image_of_mem _ hx)
  have hu : ∀ {x i j}, x ∈ e i → x ∈ e j → i = j := fun {x i j} hi hj =>
    by_contra fun h => disjoint_left.1 (hd h) hi hj
  have hcl : ∀ (x : S) i, x.1 ∈ e i → x ∈ ψ (n i) ⟨i, rfl⟩ '' closedBall 0 1 := fun x i h =>
    image_mono ball_subset_closedBall ((hb _ ⟨i, rfl⟩).symm.subset h)
  have hfin : ∀ᶠ k in Filter.atTop, IsEmpty {i // n i = k} := by
    obtain ⟨m, hm⟩ := (finite_range n).bddAbove
    filter_upwards [Filter.eventually_gt_atTop m] with k hk
    exact ⟨fun i => (hm ⟨i.1, i.2⟩).not_gt hk⟩
  let D : CellDecomposition S := CWComplex.mkFinite univ (fun k => {i // n i = k})
    (fun k i => (hi k i).toPartialEquiv (ψ k i) (ball 0 1)) hfin (fun _ => inferInstance)
    (fun _ _ => rfl) hc (fun k i => ?_) ?_ (fun k i x hx => ?_) ?_
  · refine ⟨D, ?_⟩
    ext ⟨k, s⟩
    constructor
    · rintro ⟨i, h⟩
      exact ⟨i.1, Prod.ext i.2 ((hb _ i).symm.trans h)⟩
    · rintro ⟨i, h⟩
      cases h
      exact ⟨⟨i, rfl⟩, hb _ ⟨i, rfl⟩⟩
  · refine StatementNotions.KhovanovFlow.continuousOn_invFunOn (isCompact_closedBall 0 1)
      ball_subset_closedBall (hc k i) (hi k i) fun a ha b hb h => ?_
    by_contra hb'
    obtain ⟨j, hj, hbj⟩ := hs k i b (le_antisymm hb (not_lt.1 hb'))
    exact hj.ne (hu hbj (h ▸ hm k i a ha) ▸ i.2)
  · rintro ⟨k, i⟩ - ⟨l, j⟩ - h
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 : (ψ l j y : X) = ψ k i x := congrArg Subtype.val hxy
    obtain ⟨i, rfl⟩ := i
    obtain ⟨j, rfl⟩ := j
    obtain rfl := hu (hm _ _ x hx) (h1 ▸ hm _ _ y hy)
    exact h rfl
  · obtain ⟨j, hj, hx⟩ := hs k i x hx
    exact mem_iUnion₂_of_mem hj (mem_iUnion_of_mem ⟨j, rfl⟩ (hcl _ j hx))
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.symm.subset x.2)
    exact mem_iUnion₂_of_mem (i := n i) (j := ⟨i, rfl⟩) (hcl x i hi)

/-- The cylinder over a cell is a cell. -/
theorem exists_cylinder_map {C : Type*} [TopologicalSpace C] {n : ℕ} {φ : (Fin n → ℝ) → C}
    (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (ball 0 1)) :
    ∃ ψ : (Fin (n + 1) → ℝ) → C × unitInterval, ContinuousOn ψ (closedBall 0 1) ∧
      InjOn ψ (ball 0 1) ∧ ψ '' ball 0 1 = (φ '' ball 0 1) ×ˢ Ioo 0 1 ∧
        ∀ x ∈ sphere (0 : Fin (n + 1) → ℝ) 1, (ψ x).1 ∈ φ '' sphere 0 1 ∨
          (ψ x).1 ∈ φ '' ball 0 1 ∧ ((ψ x).2 = 0 ∨ (ψ x).2 = 1) := by
  have hb : ∀ x : Fin (n + 1) → ℝ, x ∈ ball 0 1 ↔ |x 0| < 1 ∧ Fin.tail x ∈ ball 0 1 := fun x => by
    simp [pi_norm_lt_iff, Fin.forall_fin_succ, Fin.tail]
  have hcb : ∀ x : Fin (n + 1) → ℝ, x ∈ closedBall 0 1 ↔
      |x 0| ≤ 1 ∧ Fin.tail x ∈ closedBall 0 1 := fun x => by
    simp [pi_norm_le_iff_of_nonneg, Fin.forall_fin_succ, Fin.tail]
  let p : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one ((t + 1) / 2)
  have hp : ∀ t, |t| ≤ 1 → (p t : ℝ) = (t + 1) / 2 := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [abs_le.1 ht], by linarith [abs_le.1 ht]⟩)
  have hpc : Continuous p := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun x => (φ (Fin.tail x), p (x 0)), ?_, fun x hx y hy h => ?_, ?_, fun x hx => ?_⟩
  · exact (hc.comp (f := Fin.tail) (by unfold Fin.tail; fun_prop)
      fun x hx => ((hcb x).1 hx).2).prodMk (hpc.comp (continuous_apply 0)).continuousOn
  · have hx := (hb x).1 hx
    have hy := (hb y).1 hy
    have h0 := congrArg (fun q => (q.2 : ℝ)) h
    simp only [hp _ hx.1.le, hp _ hy.1.le] at h0
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hi hx.2 hy.2 (congrArg Prod.fst h),
      show x 0 = y 0 by linarith]
  · ext ⟨z, t⟩
    constructor
    · rintro ⟨x, hx, h⟩
      cases h
      have hx := (hb x).1 hx
      refine ⟨mem_image_of_mem φ hx.2, ?_⟩
      have h0 := abs_lt.1 hx.1
      rw [mem_Ioo, ← unitInterval.coe_pos, ← unitInterval.coe_lt_one, hp _ hx.1.le]
      constructor <;> linarith
    · rintro ⟨⟨y, hy, rfl⟩, ht⟩
      have ht := And.intro (unitInterval.coe_pos.2 ht.1) (unitInterval.coe_lt_one.2 ht.2)
      have h0 : |2 * (t : ℝ) - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      refine ⟨Fin.cons (2 * (t : ℝ) - 1) y, (hb _).2 ⟨h0, hy⟩, Prod.ext rfl (Subtype.ext ?_)⟩
      exact (hp _ h0.le).trans (by simp)
  · have hx' := (hcb x).1 (sphere_subset_closedBall hx)
    by_cases h : Fin.tail x ∈ ball 0 1
    · refine .inr ⟨mem_image_of_mem φ h, ?_⟩
      have h0 : |x 0| = 1 := hx'.1.eq_of_not_lt fun h0 =>
        ((hb x).2 ⟨h0, h⟩).ne (mem_sphere.1 hx)
      rcases (abs_eq zero_le_one).1 h0 with h0 | h0
      · exact .inr (Subtype.ext ((hp _ hx'.1).trans (by simp [h0])))
      · exact .inl (Subtype.ext ((hp _ hx'.1).trans (by simp [h0])))
    · exact .inl (mem_image_of_mem φ (le_antisymm hx'.2 (not_lt.1 h)))

/-- The cylinder over a closed union of cells, on top of the whole space. -/
theorem exists_decomposition_cylinder {C I : Type u} [TopologicalSpace C] [T2Space C] [Finite I]
    (n : I → ℕ) (e : I → Set C) (hd : Pairwise (Disjoint on e)) (hu : ⋃ i, e i = univ)
    (hφ : ∀ i, ∃ φ : (Fin (n i) → ℝ) → C, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (ball 0 1) ∧
      φ '' ball 0 1 = e i ∧ ∀ x ∈ sphere (0 : Fin (n i) → ℝ) 1, ∃ k, n k < n i ∧ φ x ∈ e k)
    {A : Set C} (J : Set I) (hA : A = ⋃ i ∈ J, e i) (hAc : IsClosed A) :
    ∃ D : CellDecomposition {x : C × unitInterval // x.2 = 0 ∨ x.1 ∈ A}, D.cells =
      (⋃ i, {(n i, {x | x.1.1 ∈ e i ∧ x.1.2 ∈ ({0} : Set unitInterval)})}) ∪
        ⋃ i ∈ J, {(n i + 1, {x | x.1.1 ∈ e i ∧ x.1.2 ∈ Ioo (0 : unitInterval) 1}),
          (n i, {x | x.1.1 ∈ e i ∧ x.1.2 ∈ ({1} : Set unitInterval)})} := by
  have hu' : ∀ {x i j}, x ∈ e i → x ∈ e j → i = j := fun {x i j} hi hj =>
    by_contra fun h => disjoint_left.1 (hd h) hi hj
  let N : I ⊕ J ⊕ J → ℕ := Sum.elim n (Sum.elim (fun i => n i + 1) fun i => n i)
  let E : I ⊕ J ⊕ J → Set (C × unitInterval) := Sum.elim (fun i => e i ×ˢ {0})
    (Sum.elim (fun i => e i ×ˢ Ioo 0 1) fun i => e i ×ˢ {1})
  have hdE : Pairwise (Disjoint on E) := by
    refine fun a b hab => disjoint_left.2 fun x ha hb => hab ?_
    rcases a with i | i | i <;> rcases b with j | j | j
    · exact congrArg _ (hu' ha.1 hb.1)
    · exact absurd ha.2 hb.2.1.ne'
    · exact absurd (ha.2.symm.trans hb.2) zero_ne_one
    · exact absurd hb.2 ha.2.1.ne'
    · exact congrArg _ (congrArg _ (Subtype.ext (hu' ha.1 hb.1)))
    · exact absurd hb.2 ha.2.2.ne
    · exact absurd (hb.2.symm.trans ha.2) zero_ne_one
    · exact absurd ha.2 hb.2.2.ne
    · exact congrArg _ (congrArg _ (Subtype.ext (hu' ha.1 hb.1)))
  have hE : ∀ (q : C × unitInterval) (k : J), q.1 ∈ e k → q.2 = 0 ∨ q.2 = 1 →
      ∃ b, N b ≤ n k ∧ q ∈ E b := by
    rintro q k hk (h | h)
    · exact ⟨.inl k, le_rfl, hk, h⟩
    · exact ⟨.inr (.inr k), le_rfl, hk, h⟩
  have hE' : ∀ (q : C × unitInterval) (k : J), q.1 ∈ e k → ∃ b, N b ≤ n k + 1 ∧ q ∈ E b := by
    intro q k hk
    by_cases h : q.2 = 0 ∨ q.2 = 1
    · exact (hE q k hk h).imp fun b hb => ⟨hb.1.trans (Nat.le_succ _), hb.2⟩
    · rw [not_or, ← Ne, ← Ne, ← unitInterval.pos_iff_ne_zero, ← unitInterval.lt_one_iff_ne_one] at h
      exact ⟨.inr (.inl k), le_rfl, hk, h⟩
  have hφE : ∀ a, ∃ φ : (Fin (N a) → ℝ) → C × unitInterval, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (ball 0 1) ∧ φ '' ball 0 1 = E a ∧
        ∀ x ∈ sphere (0 : Fin (N a) → ℝ) 1, ∃ b, N b < N a ∧ φ x ∈ E b := by
    have hconst : ∀ {k} {φ : (Fin k → ℝ) → C} {s : Set C} (t : unitInterval),
        ContinuousOn φ (closedBall 0 1) → InjOn φ (ball 0 1) → φ '' ball 0 1 = s →
        ContinuousOn (fun x => (φ x, t)) (closedBall 0 1) ∧ InjOn (fun x => (φ x, t)) (ball 0 1) ∧
          (fun x => (φ x, t)) '' ball 0 1 = s ×ˢ {t} := by
      rintro k φ _ t hc hi rfl
      exact ⟨hc.prodMk continuousOn_const, fun x hx y hy h => hi hx hy (congrArg Prod.fst h),
        by rw [prod_singleton, image_image]⟩
    have hJ : ∀ (i : J), ∃ φ : (Fin (n i) → ℝ) → C, ContinuousOn φ (closedBall 0 1) ∧
        InjOn φ (ball 0 1) ∧ φ '' ball 0 1 = e i ∧
          ∀ x ∈ sphere (0 : Fin (n i) → ℝ) 1, ∃ k : J, n k < n i ∧ φ x ∈ e k := by
      intro i
      obtain ⟨φ, hc, hi, hb, hs⟩ := hφ i
      refine ⟨φ, hc, hi, hb, fun x hx => ?_⟩
      have hx' : x ∈ closure (ball 0 1) := by
        rw [closure_ball 0 one_ne_zero]
        exact sphere_subset_closedBall hx
      have hA' : φ x ∈ A := hAc.closure_subset_iff.2
        (hb.subset.trans (hA.symm.subset.trans' (subset_iUnion₂_of_subset i.1 i.2 subset_rfl)))
        (((hc x (sphere_subset_closedBall hx)).mono ball_subset_closedBall).mem_closure_image hx')
      obtain ⟨k, hk, hkx⟩ := hs x hx
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 (hA.subset hA')
      exact ⟨⟨k, hu' hkx hjx ▸ hj⟩, hk, hkx⟩
    rintro (i | i | i)
    · obtain ⟨φ, hc, hi, hb, hs⟩ := hφ i
      obtain ⟨hc, hi, hb⟩ := hconst 0 hc hi hb
      refine ⟨_, hc, hi, hb, fun x hx => ?_⟩
      obtain ⟨k, hk, hkx⟩ := hs x hx
      exact ⟨.inl k, hk, hkx, rfl⟩
    · obtain ⟨φ, hc, hi, hb, hs⟩ := hJ i
      obtain ⟨ψ, hψc, hψi, hψb, hψs⟩ := exists_cylinder_map hc hi
      refine ⟨ψ, hψc, hψi, hψb.trans (by rw [hb]; rfl), fun x hx => ?_⟩
      rcases hψs x hx with ⟨y, hy, h⟩ | ⟨h, h'⟩
      · obtain ⟨k, hk, hkx⟩ := hs y hy
        obtain ⟨b, hb, hbx⟩ := hE' (ψ x) k (h ▸ hkx)
        exact ⟨b, hb.trans_lt (Nat.succ_lt_succ hk), hbx⟩
      · obtain ⟨b, hb, hbx⟩ := hE (ψ x) i (hb ▸ h) h'
        exact ⟨b, Nat.lt_succ_of_le hb, hbx⟩
    · obtain ⟨φ, hc, hi, hb, hs⟩ := hJ i
      obtain ⟨hc, hi, hb⟩ := hconst 1 hc hi hb
      refine ⟨_, hc, hi, hb, fun x hx => ?_⟩
      obtain ⟨k, hk, hkx⟩ := hs x hx
      exact ⟨.inr (.inr k), hk, hkx, rfl⟩
  have hS : ⋃ a, E a = {x | x.2 = 0 ∨ x.1 ∈ A} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i | i | i, h⟩
      · exact .inl h.2
      all_goals exact .inr (hA.symm.subset (mem_iUnion₂_of_mem i.2 h.1))
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hu.symm.subset (mem_univ x.1))
        exact ⟨.inl i, hi, h⟩
      · obtain ⟨i, hi, hix⟩ := mem_iUnion₂.1 (hA.subset h)
        exact (hE' x ⟨i, hi⟩ hix).imp fun b hb => hb.2
  obtain ⟨D, hD⟩ := exists_decomposition N E hdE hφE hS
  refine ⟨D, hD.trans ?_⟩
  ext p
  simp only [N, E, mem_range, mem_union, mem_iUnion, mem_singleton_iff, mem_insert_iff,
    Sum.exists, Sum.elim_inl, Sum.elim_inr, SetCoe.exists, exists_prop, eq_comm (a := p),
    and_or_left, exists_or]
  rfl

end Supplements
