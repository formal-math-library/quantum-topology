/-
A design from a way to split every node.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignTree.Split

/-!
# Designs from a splitting step

If every good piece can be split, for all gaps in the middle thirds of its interval, into good
pieces of the next stage, and good pieces of late stages are small, then a good piece which is the
whole space is the root of a design, with gaps as short as wanted and staggered.

* `TopologicalFour.Skyscraper.DesignTree.exists_design_of_step`.
-/

open Set Function Metric

namespace TopologicalFour.Skyscraper.DesignTree

universe v w

variable {V : Type v} [TopologicalSpace V] {X : Type w} [MetricSpace X]

theorem IsSplit.comp_equiv {B : Set V} {p : Piece V X} {ι κ : Type*} {pat : ι → V → V}
    {l r : ι → ℝ} {c : ι → Bool → Piece V X} (h : IsSplit B p pat l r c) (e : κ ≃ ι) :
    IsSplit B p (fun k => pat (e k)) (fun k => l (e k)) (fun k => r (e k)) fun k => c (e k) where
  lo_bottom _ := h.lo_bottom _
  hi_bottom _ := h.hi_bottom _
  lo_top _ := h.lo_top _
  hi_top _ := h.hi_top _
  beyond_subset := h.beyond_subset.trans
    (union_subset_union_right _ (e.surjective.iUnion_comp fun i => (c i true).region).symm.subset)
  subset_beyond _ := h.subset_beyond _
  region_subset _ := h.region_subset _
  attach _ := h.attach _
  attach_core _ := h.attach_core _
  collar_child _ := h.collar_child _
  top_inter_band _ := h.top_inter_band _
  bottom_inter_band _ := h.bottom_inter_band _
  top_inter_core _ := h.top_inter_core _
  bottom_inter_core _ := h.bottom_inter_core _
  disjoint_region _ _ b b' hne := h.disjoint_region _ _ b b' (e.injective.ne hne)
  bottom_inter_top _ := h.bottom_inter_top _
  frontier_region _ := h.frontier_region _

/-- A stage in the recursion: the pieces of the nodes and the ends of the gaps cut so far. -/
structure DesignStage (Good : Piece V X → Prop) where
  /-- The nodes of the stage. -/
  Index : Type
  /-- There are finitely many nodes. -/
  finite : Finite Index
  /-- The piece of a node. -/
  piece : Index → Piece V X
  /-- The pieces are good. -/
  good : ∀ v, Good (piece v)
  /-- The ends of the gaps cut so far. -/
  used : Set ℝ
  /-- There are finitely many ends. -/
  finite_used : used.Finite

/-- A good piece which is the whole space is the root of a design when good pieces split. -/
theorem exists_design_of_step {B : Set V} (hB : IsClosed B) (hBd : Dense Bᶜ)
    (Good : ℕ → Piece V X → Prop)
    (Shape : ∀ (_ : ℕ) (_ : Piece V X) {ι : Type}, (ι → V → V) → Prop)
    (hsound : ∀ n p, Good n p → p.IsSound ∧ p.lo < p.hi)
    {p₀ : Piece V X} (h₀ : Good 0 p₀) (huniv : p₀.region = univ)
    (hsmall : ∀ δ > 0, ∃ N, ∀ n, N ≤ n → ∀ p, Good n p → diam p.region ≤ δ)
    (hstep : ∀ n p, Good n p → ∃ (ι : Type) (_ : Finite ι) (pat : ι → V → V),
      (∀ k, Continuous (pat k) ∧ Injective (pat k) ∧ (∀ q, pat k q ∉ B) ∧ IsOpen (pat k '' Bᶜ)) ∧
      (Pairwise fun k k' => Disjoint (range (pat k)) (range (pat k'))) ∧ Shape n p pat ∧
      ∀ l r : ι → ℝ, (∀ k, (2 * p.lo + p.hi) / 3 ≤ l k ∧ l k < r k ∧
          r k ≤ (p.lo + 2 * p.hi) / 3) →
        ∃ c : ι → Bool → Piece V X, IsSplit B p pat l r c ∧ ∀ k b, Good (n + 1) (c k b))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ (T : DesignTree.{0} V) (D : T.Design X) (P : ∀ n, T.Node n → Piece V X),
      T.boundary = B ∧ T.a = p₀.lo ∧ T.b = p₀.hi ∧ IsGapChoice T.par T.a T.b T.l T.r ε ∧
      (∀ v, P 0 v = p₀) ∧
      (∀ n v, Good n (P n v) ∧ D.collar n v = (P n v).collar ∧ D.core n v = (P n v).core ∧
        D.region n v = (P n v).region) ∧
      (∀ n v, IsSplit B (P n v) (fun k : {k // T.par n k = v} => T.pat n k.1)
        (fun k => T.l n k.1) (fun k => T.r n k.1) fun k b => P (n + 1) (T.child k.1 b)) ∧
      ∀ n v, ∃ (ι : Type) (pat : ι → V → V) (e : {k // T.par n k = v} ≃ ι),
        Shape n (P n v) pat ∧ ∀ k, T.pat n k.1 = pat (e k) := by
  classical
  choose ι hιfin pat hpat hdisj hshape hc using hstep
  -- the tori, gaps and children of one stage
  have hnext : ∀ n (s : DesignStage (Good n)), ∃ g : (Σ v, ι n (s.piece v) (s.good v)) → ℝ × ℝ,
      ∀ k, (g k).1 < (g k).2 ∧
        (2 * (s.piece k.1).lo + (s.piece k.1).hi) / 3 ≤ (g k).1 ∧
        (g k).2 ≤ ((s.piece k.1).lo + 2 * (s.piece k.1).hi) / 3 ∧ (g k).2 - (g k).1 ≤ ε n ∧
        Disjoint (Icc (g k).1 (g k).2) s.used ∧
        ∀ j, k ≠ j → Disjoint (Icc (g k).1 (g k).2) (Icc (g j).1 (g j).2) := fun n s => by
    have := s.finite
    have := fun v => hιfin n (s.piece v) (s.good v)
    exact exists_gaps (fun k : Σ v, ι n (s.piece v) (s.good v) =>
      ((s.piece k.1).lo, (s.piece k.1).hi)) (fun k => (hsound n _ (s.good k.1)).2) s.finite_used
      (hε n)
  choose g hg using hnext
  have hcn : ∀ n (s : DesignStage (Good n)) (v : s.Index),
      ∃ c : ι n (s.piece v) (s.good v) → Bool → Piece V X,
        IsSplit B (s.piece v) (pat n (s.piece v) (s.good v)) (fun k => (g n s ⟨v, k⟩).1)
          (fun k => (g n s ⟨v, k⟩).2) c ∧ ∀ k b, Good (n + 1) (c k b) := fun n s v =>
    hc n _ (s.good v) _ _ fun k => ⟨(hg n s ⟨v, k⟩).2.1, (hg n s ⟨v, k⟩).1,
      (hg n s ⟨v, k⟩).2.2.1⟩
  choose c hsplit hgood using hcn
  let next : ∀ n, DesignStage (Good n) → DesignStage (Good (n + 1)) := fun n s =>
    { Index := (Σ v, ι n (s.piece v) (s.good v)) × Bool
      finite := by
        have := s.finite
        have := fun v => hιfin n (s.piece v) (s.good v)
        infer_instance
      piece := fun u => c n s u.1.1 u.1.2 u.2
      good := fun u => hgood n s _ _ _
      used := s.used ∪ (range (fun k => (g n s k).1) ∪ range fun k => (g n s k).2)
      finite_used := by
        have := s.finite
        have := fun v => hιfin n (s.piece v) (s.good v)
        exact s.finite_used.union ((finite_range _).union (finite_range _)) }
  let st : ∀ n, DesignStage (Good n) := fun n =>
    Nat.rec (motive := fun n => DesignStage (Good n))
      ⟨PUnit, inferInstance, fun _ => p₀, fun _ => h₀, ∅, finite_empty⟩ next n
  let S : ℕ → Type := fun n => Σ v, ι n ((st n).piece v) ((st n).good v)
  let toIdx : ∀ n, DesignNode S n → (st n).Index := fun n =>
    match n with
    | 0 => fun x => x
    | _ + 1 => fun x => x
  let ofIdx : ∀ n, (st n).Index → DesignNode S n := fun n =>
    match n with
    | 0 => fun x => x
    | _ + 1 => fun x => x
  have to_of : ∀ n v, toIdx n (ofIdx n v) = v := fun n => by cases n <;> exact fun _ => rfl
  have of_to : ∀ n v, ofIdx n (toIdx n v) = v := fun n => by cases n <;> exact fun _ => rfl
  let par : ∀ n, S n → DesignNode S n := fun n k => ofIdx n k.1
  let L : ∀ n, S n → ℝ := fun n k => (g n (st n) k).1
  let R : ∀ n, S n → ℝ := fun n k => (g n (st n) k).2
  let P : ∀ n, DesignNode S n → Piece V X := fun n v => (st n).piece (toIdx n v)
  have hiv : ∀ n v, nodeInterval par p₀.lo p₀.hi L R n v = ((P n v).lo, (P n v).hi) := by
    intro n
    induction n with
    | zero => exact fun v => rfl
    | succ n ih =>
      rintro ⟨⟨i, j⟩, _ | _⟩
      · rw [(nodeInterval_succ par _ _ L R n ⟨i, j⟩).1, ih]
        exact Prod.ext ((congrArg (fun u => ((st n).piece u).lo) (to_of n i)).trans
          ((hsplit n (st n) i).lo_bottom j).symm) ((hsplit n (st n) i).hi_bottom j).symm
      · rw [(nodeInterval_succ par _ _ L R n ⟨i, j⟩).2, ih]
        exact Prod.ext ((hsplit n (st n) i).lo_top j).symm
          ((congrArg (fun u => ((st n).piece u).hi) (to_of n i)).trans
            ((hsplit n (st n) i).hi_top j).symm)
  have hlo : ∀ n k, nodeInterval par p₀.lo p₀.hi L R n (par n k) =
      (((st n).piece k.1).lo, ((st n).piece k.1).hi) := fun n k => by
    rw [hiv]
    simp only [P, par, to_of]
  have hused : ∀ m n, m < n → ∀ j, L m j ∈ (st n).used ∧ R m j ∈ (st n).used := by
    intro m n hmn
    induction hmn with
    | refl => exact fun j => ⟨Or.inr (Or.inl ⟨j, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)⟩
    | step _ ih => exact fun j => ⟨Or.inl (ih j).1, Or.inl (ih j).2⟩
  let T : DesignTree.{0} V :=
    { S := S
      finite := fun n => by
        have := (st n).finite
        have := fun v => hιfin n _ ((st n).good v)
        infer_instance
      par := par
      a := p₀.lo
      b := p₀.hi
      l := L
      r := R
      lt := (hsound 0 p₀ h₀).2
      fst_lt_l := fun n k => by
        rw [hlo]
        have h₁ := (hsound n _ ((st n).good k.1)).2
        have h₂ := (hg n (st n) k).2.1
        dsimp only [L]
        linarith
      l_lt_r := fun n k => (hg n (st n) k).1
      r_lt_snd := fun n k => by
        rw [hlo]
        have h₁ := (hsound n _ ((st n).good k.1)).2
        have h₂ := (hg n (st n) k).2.2.1
        dsimp only [R]
        linarith
      boundary := B
      isClosed_boundary := hB
      dense_compl := hBd
      pat := fun n k => pat n _ ((st n).good k.1) k.2
      continuous_pat := fun n k => (hpat n _ _ k.2).1
      injective_pat := fun n k => (hpat n _ _ k.2).2.1
      pat_notMem := fun n k => (hpat n _ _ k.2).2.2.1
      disjoint_pat := by
        rintro n ⟨i, j⟩ ⟨i', j'⟩ hne hp
        obtain rfl : i = i' := by rw [← to_of n i, ← to_of n i']; exact congrArg _ hp
        exact hdisj n _ _ fun h : j = j' => hne (congrArg (Sigma.mk i) h)
      isOpen_pat := fun n k => (hpat n _ _ k.2).2.2.2 }
  let e : ∀ n v, {k // T.par n k = v} ≃ ι n (P n v) ((st n).good (toIdx n v)) := fun n v =>
    (Equiv.subtypeEquivRight fun k : S n => show ofIdx n k.1 = v ↔ k.1 = toIdx n v from
      ⟨fun h => by rw [← h, to_of], fun h => by rw [h, of_to]⟩).trans
      (Equiv.sigmaSubtype (toIdx n v))
  have he : ∀ n v (k : {k // T.par n k = v}),
      (⟨toIdx n v, e n v k⟩ : S n) = k.1 := fun n v k => by
    obtain ⟨⟨i, j⟩, hk⟩ := k
    obtain rfl : i = toIdx n v := by rw [← hk]; exact (to_of n i).symm
    rfl
  have hspl : ∀ n v, IsSplit B (P n v) (fun k : {k // T.par n k = v} => T.pat n k.1)
      (fun k => T.l n k.1) (fun k => T.r n k.1) fun k b => P (n + 1) (T.child k.1 b) := fun n v =>
    by
      have h := (hsplit n (st n) (toIdx n v)).comp_equiv (e n v)
      convert h using 2 with k k k k b <;>
        · conv_lhs => rw [← he n v k]
  refine ⟨T, T.designOfSplits P (fun n v => (hsound n _ ((st n).good _)).1) hiv
    (fun _ => huniv) hspl fun δ hδ => ?_, P, rfl, rfl, rfl, ?_, fun _ => rfl,
    fun n v => ⟨(st n).good _, rfl, rfl, rfl⟩, hspl, fun n v => ⟨_, _, e n v,
      hshape n _ ((st n).good (toIdx n v)), fun k => ?_⟩⟩
  · obtain ⟨N, hN⟩ := hsmall δ hδ
    exact ⟨N, fun n hn v => hN n hn _ ((st n).good _)⟩
  · exact ⟨T.l_lt_r, fun n k => by rw [hlo]; exact (hg n (st n) k).2.1,
      fun n k => by rw [hlo]; exact (hg n (st n) k).2.2.1, fun n k => (hg n _ k).2.2.2.1,
      fun n k => (hg n _ k).2.2.2.2.2,
      fun m n h j k hm => disjoint_left.1 (hg n _ k).2.2.2.2.1 hm (hused m n h j).1,
      fun m n h j k hm => disjoint_left.1 (hg n _ k).2.2.2.2.1 hm (hused m n h j).2⟩
  · conv_lhs => rw [← he n v k]

end TopologicalFour.Skyscraper.DesignTree
