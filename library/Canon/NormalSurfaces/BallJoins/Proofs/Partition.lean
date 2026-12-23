/-
Balls filled in over a partition of the sphere by circles.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.PartitionCut

/-!
# Filling a partitioned sphere

The sphere of a ball is covered by finitely many connected closed sets which meet one another in
disjoint circles only, and are the closures of their points off the circles.  Then the ball is
divided by one disc on each circle into one ball for each set.

## Main results

* `NormalSurfaces.CirclePartition.exists_filling`: the division.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X ι κ : Type*} [TopologicalSpace X]

/-- The discs `Δ k` and the balls `B i` divide `W` according to a partition of its sphere. -/
structure IsFilling (W R : Set X) (s : Finset ι) (U : ι → Set X) (c : Finset κ)
    (Γ : κ → Set X) (Δ : κ → Set X) (B : ι → Set X) : Prop where
  /-- A disc on each circle. -/
  disc : ∀ k ∈ c, IsBallPair (EuclideanSpace ℝ (Fin 2)) (Δ k) (Γ k)
  /-- A disc meets the sphere in its circle. -/
  disc_inter : ∀ k ∈ c, Δ k ∩ R = Γ k
  /-- The discs are in the ball. -/
  disc_subset : ∀ k ∈ c, Δ k ⊆ W
  /-- The discs are disjoint. -/
  disc_disjoint : (c : Set κ).PairwiseDisjoint Δ
  /-- The balls, with exact spheres. -/
  ball : ∀ i ∈ s, IsBallPair (EuclideanSpace ℝ (Fin 3)) (B i)
    (U i ∪ ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), Δ k)
  /-- The spheres lie in the balls. -/
  sphere_subset : ∀ i ∈ s, U i ∪ ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), Δ k ⊆ B i
  /-- A ball meets the sphere in its set. -/
  ball_inter : ∀ i ∈ s, B i ∩ R = U i
  /-- The balls lie in the ball. -/
  ball_subset : ∀ i ∈ s, B i ⊆ W
  /-- The balls cover. -/
  cover : W ⊆ ⋃ i ∈ s, B i
  /-- Two balls meet in the discs between them. -/
  inter : (s : Set ι).Pairwise fun i j =>
    B i ∩ B j = ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ⋃ (_ : Γ k ⊆ U j), Δ k
  /-- Two sets share one circle at most. -/
  single : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k ∈ c, ∀ l ∈ c,
    Γ k ⊆ U i → Γ k ⊆ U j → Γ l ⊆ U i → Γ l ⊆ U j → k = l

variable [T2Space X]

omit [T2Space X] in
/-- A filling of one side of a circle, seen in the whole ball. -/
private theorem IsFilling.side [DecidableEq ι] {W R : Set X} {s : Finset ι}
    {U : ι → Set X} {c : Finset κ} {Γ : κ → Set X} (h : CirclePartition W R s U c Γ)
    {k₀ : κ} (hk₀ : k₀ ∈ c) {D Δ W₁ : Set X} (hΔR : Δ ∩ R = Γ k₀) (hW₁R : W₁ ∩ R = D)
    {a b : ι} (ha : a ∈ s) (hΓa : Γ k₀ ⊆ U a)
    (hmeet : ∀ l ∈ s, (Γ k₀ ∩ U l).Nonempty → l = a ∨ l = b)
    {s₁ : Finset ι} {c₁ : Finset κ} (hb₁ : b ∉ s₁) (hs₁ : ∀ l ∈ s₁, l ∈ s ∧ U l ⊆ D)
    (hc₁ : ∀ k, k ∈ c₁ ↔ k ∈ c ∧ k ≠ k₀ ∧ Γ k ⊆ D) {Δ₁ ΔF : κ → Set X} {B₁ : ι → Set X}
    (F : IsFilling W₁ (D ∪ Δ) s₁ (fun l => if l = a then U a ∪ Δ else U l) c₁ Γ Δ₁ B₁)
    (hF₀ : ΔF k₀ = Δ) (hF₁ : ∀ k ∈ c₁, ΔF k = Δ₁ k) {i : ι} (hi : i ∈ s₁) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (B₁ i) (U i ∪ ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ΔF k) ∧
      U i ∪ (⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ΔF k) ⊆ B₁ i ∧ B₁ i ∩ R = U i ∧
      B₁ i ∩ Δ = (if i = a then Δ else ∅) ∧
      ∀ j ∈ s₁, i ≠ j →
        B₁ i ∩ B₁ j = ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ⋃ (_ : Γ k ⊆ U j), ΔF k := by
  have honR : ∀ l ∈ s₁, U l ⊆ R := fun l hl => (h.subset l (hs₁ l hl).1).trans inter_subset_right
  have hiff : ∀ k ∈ c₁, ∀ l, (Γ k ⊆ if l = a then U a ∪ Δ else U l) ↔ Γ k ⊆ U l := fun k hk l => by
    obtain ⟨hkc, hkne, hkD⟩ := (hc₁ k).1 hk
    split_ifs with e
    · subst e
      refine ⟨fun hsub x hx => (hsub hx).resolve_right fun hxΔ => ?_,
        fun hsub => hsub.trans subset_union_left⟩
      exact disjoint_left.1 (h.disjoint hkc hk₀ hkne) hx
        (hΔR.subset ⟨hxΔ, (hW₁R.superset (hkD hx)).2⟩)
    · exact Iff.rfl
  -- a circle at a set on this side is the old one or one of this side
  have hat : ∀ k ∈ c, ∀ l ∈ s₁, Γ k ⊆ U l → k ≠ k₀ → k ∈ c₁ := fun k hk l hl hsub hne' =>
    (hc₁ k).2 ⟨hk, hne', hsub.trans (hs₁ l hl).2⟩
  have hold : ∀ l ∈ s₁, Γ k₀ ⊆ U l → l = a := fun l hl hsub => by
    obtain ⟨x, hx⟩ := h.circle_nonempty hk₀
    exact (hmeet l (hs₁ l hl).1 ⟨x, hx, hsub hx⟩).resolve_right fun e => hb₁ (e ▸ hl)
  have hrim : (U i ∪ ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ΔF k) =
      (if i = a then U a ∪ Δ else U i) ∪
        ⋃ k ∈ c₁, ⋃ (_ : Γ k ⊆ if i = a then U a ∪ Δ else U i), Δ₁ k := by
    refine subset_antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
    · refine subset_union_of_subset_left ?_ _
      split_ifs with e
      exacts [e ▸ subset_union_left, subset_rfl]
    · simp only [iUnion_subset_iff]
      intro k hk hsub x hx
      rcases eq_or_ne k k₀ with rfl | hne'
      · refine .inl ?_
        rw [if_pos (hold i hi hsub)]
        exact .inr (hF₀ ▸ hx)
      · have hk₁ := hat k hk i hi hsub hne'
        exact .inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk₁, mem_iUnion.2
          ⟨(hiff k hk₁ i).2 hsub, hF₁ k hk₁ ▸ hx⟩⟩⟩)
    · split_ifs with e
      · exact union_subset (e ▸ subset_union_left) fun x hx => .inr (mem_iUnion.2 ⟨k₀,
          mem_iUnion.2 ⟨hk₀, mem_iUnion.2 ⟨e ▸ hΓa, hF₀.symm ▸ hx⟩⟩⟩)
      · exact subset_union_left
    · simp only [iUnion_subset_iff]
      intro k hk hsub x hx
      exact .inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨((hc₁ k).1 hk).1, mem_iUnion.2
        ⟨(hiff k hk i).1 hsub, (hF₁ k hk).symm ▸ hx⟩⟩⟩)
  refine ⟨hrim ▸ F.ball i hi, hrim ▸ F.sphere_subset i hi, ?_, ?_, fun j hj hij => ?_⟩
  · refine subset_antisymm (fun x hx => ?_) fun x hx => ⟨F.sphere_subset i hi (.inl ?_),
      honR i hi hx⟩
    · have hxU := (F.ball_inter i hi).subset
        ⟨hx.1, .inl (hW₁R.subset ⟨F.ball_subset i hi hx.1, hx.2⟩)⟩
      split_ifs at hxU with e
      · exact e ▸ hxU.elim id fun hxΔ => hΓa (hΔR.subset ⟨hxΔ, hx.2⟩)
      · exact hxU
    · split_ifs with e
      exacts [.inl (e ▸ hx), hx]
  · ext x
    constructor
    · rintro ⟨hxB, hxΔ⟩
      have hxU := (F.ball_inter i hi).subset ⟨hxB, .inr hxΔ⟩
      split_ifs at hxU ⊢ with e
      · exact hxΔ
      · exact (e ((hmeet i (hs₁ i hi).1 ⟨x, hΔR.subset ⟨hxΔ, honR i hi hxU⟩, hxU⟩).resolve_right
          fun e' => hb₁ (e' ▸ hi))).elim
    · split_ifs with e
      · exact fun hxΔ => ⟨((F.ball_inter i hi).superset (by rw [if_pos e]; exact .inr hxΔ)).1, hxΔ⟩
      · exact fun hx => hx.elim
  · refine (F.inter hi hj hij).trans (subset_antisymm ?_ ?_) <;>
      simp only [iUnion_subset_iff]
    · intro k hk h1 h2 x hx
      exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨((hc₁ k).1 hk).1, mem_iUnion.2
        ⟨(hiff k hk i).1 h1, mem_iUnion.2 ⟨(hiff k hk j).1 h2, (hF₁ k hk).symm ▸ hx⟩⟩⟩⟩
    · intro k hk h1 h2 x hx
      rcases eq_or_ne k k₀ with rfl | hne'
      · exact absurd ((hold i hi h1).trans (hold j hj h2).symm) hij
      have hk₁ := hat k hk i hi h1 hne'
      exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk₁, mem_iUnion.2
        ⟨(hiff k hk₁ i).2 h1, mem_iUnion.2 ⟨(hiff k hk₁ j).2 h2, hF₁ k hk₁ ▸ hx⟩⟩⟩⟩

omit [T2Space X] in
/-- A ball with no circles on its sphere fills itself. -/
private theorem CirclePartition.exists_filling_empty {W R : Set X}
    (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) W R) {s : Finset ι} {U : ι → Set X}
    {Γ : κ → Set X} (h : CirclePartition W R s U (∅ : Finset κ) Γ) :
    ∃ (Δ : κ → Set X) (B : ι → Set X), IsFilling W R s U (∅ : Finset κ) Γ Δ B := by
  classical
  have hconn : IsConnected (W ∩ R) := isConnected_rim (by simp [← Module.finrank_eq_rank]) hW
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h.cover hx)
  have hd : ∀ {p q}, p ∈ s → q ∈ s → p ≠ q → Disjoint (U p) (U q) := fun hp hq hpq =>
    disjoint_iff_inter_eq_empty.2 (subset_empty_iff.1 (by simpa using h.inter hp hq hpq))
  have hall : W ∩ R ⊆ U i := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hconn.isPreconnected (U i) _
      (h.isClosed i hi) ((s.erase i).finite_toSet.isClosed_biUnion fun l hl => h.isClosed l
        (Finset.mem_of_mem_erase hl)) (fun y hy => ?_) (eq_empty_of_forall_notMem fun y hy => ?_))
      |>.resolve_right fun hsub => ?_
    · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (h.cover hy)
      by_cases hli : l = i
      exacts [.inl (hli ▸ hyl), .inr (mem_iUnion₂.2 ⟨l, Finset.mem_erase.2 ⟨hli, hl⟩, hyl⟩)]
    · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy.2.2
      exact disjoint_left.1 (hd (Finset.mem_of_mem_erase hl) hi (Finset.ne_of_mem_erase hl))
        hyl hy.2.1
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (hsub hx)
      exact disjoint_left.1 (hd (Finset.mem_of_mem_erase hl) hi (Finset.ne_of_mem_erase hl))
        hxl hxi
  have huniq : ∀ j ∈ s, j = i := fun j hj => by_contra fun hji => by
    obtain ⟨y, hy⟩ := (h.isConnected j hj).nonempty
    exact disjoint_left.1 (hd hj hi hji) hy (hall (h.subset j hj hy))
  have hU : U i = W ∩ R := (h.subset i hi).antisymm hall
  refine ⟨fun _ => ∅, fun _ => W, by simp, by simp, by simp, by simp, fun j hj => ?_,
    fun j hj => by simpa using (h.subset j hj).trans inter_subset_left,
    fun j hj => by rw [huniq j hj, hU],
    fun j _ => subset_rfl, fun y hy => mem_iUnion₂.2 ⟨i, hi, hy⟩,
    fun j hj l hl hjl => absurd ((huniq j hj).trans (huniq l hl).symm) hjl, by simp⟩
  rw [huniq j hj, hU]
  obtain ⟨a, ha⟩ := hW
  exact ⟨a, fun y => by simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
    union_empty, mem_inter_iff, y.2, true_and]; exact ha y⟩

open Classical in
omit [T2Space X] in
/-- Each set is on one side of a cut. -/
private theorem CircleCut.mem_or_mem {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} {k₀ : κ} (P : CircleCut W R s U c Γ k₀) :
    ∀ i ∈ s, i ∈ s.filter (fun l => U l ⊆ P.D) ∨ i ∈ s.filter fun l => U l ⊆ P.D' :=
  fun i hi => (P.sides i hi).imp (fun h' => Finset.mem_filter.2 ⟨hi, h'⟩)
    fun h' => Finset.mem_filter.2 ⟨hi, h'⟩

open Classical in
omit [T2Space X] in
/-- After a cut two sets still share one circle at most. -/
private theorem CircleCut.single {W R : Set X} {s : Finset ι} {U : ι → Set X} {c : Finset κ}
    {Γ : κ → Set X} {k₀ : κ} (h : CirclePartition W R s U c Γ) (P : CircleCut W R s U c Γ k₀)
    {Δ₁ Δ₂ : κ → Set X} {B₁ B₂ : ι → Set X}
    (F₁ : IsFilling P.W₁ (P.D ∪ P.Δ) (s.filter fun l => U l ⊆ P.D)
      (fun l => if l = P.a then U P.a ∪ P.Δ else U l) (c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D)
      Γ Δ₁ B₁)
    (F₂ : IsFilling P.W₂ (P.D' ∪ P.Δ) (s.filter fun l => U l ⊆ P.D')
      (fun l => if l = P.b then U P.b ∪ P.Δ else U l) (c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D')
      Γ Δ₂ B₂)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {k l : κ} (hk : k ∈ c) (hl : l ∈ c)
    (hki : Γ k ⊆ U i) (hkj : Γ k ⊆ U j) (hli : Γ l ⊆ U i) (hlj : Γ l ⊆ U j) : k = l := by
  have hs : ∀ i ∈ s, i ∈ s.filter (fun l => U l ⊆ P.D) ∨ i ∈ s.filter fun l => U l ⊆ P.D' :=
    P.mem_or_mem
  have hnotboth : ∀ {i}, i ∈ s.filter (fun l => U l ⊆ P.D) →
      i ∉ s.filter fun l => U l ⊆ P.D' := fun hi hi' =>
    h.not_subset_and_subset P.mem P.inter_subset (Finset.mem_filter.1 hi).1
      (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2
  have ha₁ : P.a ∈ s.filter fun l => U l ⊆ P.D := Finset.mem_filter.2 ⟨P.a_mem, P.a_side⟩
  have hb₂ : P.b ∈ s.filter fun l => U l ⊆ P.D' := Finset.mem_filter.2 ⟨P.b_mem, P.b_side⟩
  obtain ⟨x, hx⟩ := h.circle_nonempty P.mem
  -- two sets of one side do not share the old circle; across it they share no other
  have hne₁ : ∀ {m p q}, p ∈ s.filter (fun l => U l ⊆ P.D) → q ∈ s.filter (fun l => U l ⊆ P.D) →
      p ≠ q → Γ m ⊆ U p → Γ m ⊆ U q → m ≠ k₀ := by
    intro m p q hp hq hpq h1 h2 hm
    rw [hm] at h1 h2
    have hne : ∀ {r}, r ∈ s.filter (fun l => U l ⊆ P.D) → Γ k₀ ⊆ U r → r = P.a :=
        fun {r} hr hsub =>
      (P.meet r (Finset.mem_filter.1 hr).1 ⟨x, hx, hsub hx⟩).resolve_right
        fun e => hnotboth hr (e ▸ hb₂)
    exact hpq ((hne hp h1).trans (hne hq h2).symm)
  have hne₂ : ∀ {m p q}, p ∈ s.filter (fun l => U l ⊆ P.D') → q ∈ s.filter (fun l => U l ⊆ P.D') →
      p ≠ q → Γ m ⊆ U p → Γ m ⊆ U q → m ≠ k₀ := by
    intro m p q hp hq hpq h1 h2 hm
    rw [hm] at h1 h2
    have hne : ∀ {r}, r ∈ s.filter (fun l => U l ⊆ P.D') → Γ k₀ ⊆ U r → r = P.b :=
        fun {r} hr hsub =>
      (P.meet r (Finset.mem_filter.1 hr).1 ⟨x, hx, hsub hx⟩).resolve_left
        fun e => hnotboth (e ▸ ha₁) hr
    exact hpq ((hne hp h1).trans (hne hq h2).symm)
  rcases hs i hi with hi' | hi' <;> rcases hs j hj with hj' | hj'
  · have hm : ∀ m ∈ c, Γ m ⊆ U i → Γ m ⊆ U j →
        m ∈ c.filter (fun k => k ≠ k₀ ∧ Γ k ⊆ P.D) := fun m hm h1 h2 =>
      Finset.mem_filter.2 ⟨hm, hne₁ hi' hj' hij h1 h2, h1.trans (Finset.mem_filter.1 hi').2⟩
    refine F₁.single i hi' j hj' hij k (hm k hk hki hkj) l (hm l hl hli hlj) ?_ ?_ ?_ ?_ <;>
      split_ifs with e <;>
        first | assumption | (subst e; exact Subset.trans ‹_› subset_union_left)
  · have hm : ∀ m ∈ c, Γ m ⊆ U i → Γ m ⊆ U j → m = k₀ := fun m hm h1 h2 =>
      by_contra fun hne =>
      P.not_both_circle h hm hne ⟨h1.trans (Finset.mem_filter.1 hi').2,
        h2.trans (Finset.mem_filter.1 hj').2⟩
    exact (hm k hk hki hkj).trans (hm l hl hli hlj).symm
  · have hm : ∀ m ∈ c, Γ m ⊆ U i → Γ m ⊆ U j → m = k₀ := fun m hm h1 h2 =>
      by_contra fun hne =>
      P.not_both_circle h hm hne ⟨h2.trans (Finset.mem_filter.1 hj').2,
        h1.trans (Finset.mem_filter.1 hi').2⟩
    exact (hm k hk hki hkj).trans (hm l hl hli hlj).symm
  · have hm : ∀ m ∈ c, Γ m ⊆ U i → Γ m ⊆ U j →
        m ∈ c.filter (fun k => k ≠ k₀ ∧ Γ k ⊆ P.D') := fun m hm h1 h2 =>
      Finset.mem_filter.2 ⟨hm, hne₂ hi' hj' hij h1 h2, h1.trans (Finset.mem_filter.1 hi').2⟩
    refine F₂.single i hi' j hj' hij k (hm k hk hki hkj) l (hm l hl hli hlj) ?_ ?_ ?_ ?_ <;>
      split_ifs with e <;>
        first | assumption | (subst e; exact Subset.trans ‹_› subset_union_left)

open Classical in
omit [T2Space X] in
/-- The discs of fillings of the two sides and the cutting disc are discs on the circles, inside
the ball and disjoint. -/
private theorem CircleCut.merge_discs {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} {k₀ : κ} (h : CirclePartition W R s U c Γ)
    (P : CircleCut W R s U c Γ k₀) {Δ₁ Δ₂ ΔF : κ → Set X} {B₁ B₂ : ι → Set X}
    {s₁ s₂ : Finset ι} {U₁ U₂ : ι → Set X} {c₁ c₂ : Finset κ}
    (hc₁ : ∀ k ∈ c₁, k ∈ c ∧ k ≠ k₀ ∧ Γ k ⊆ P.D) (hc₂ : ∀ k ∈ c₂, k ∈ c ∧ k ≠ k₀ ∧ Γ k ⊆ P.D')
    (F₁ : IsFilling P.W₁ (P.D ∪ P.Δ) s₁ U₁ c₁ Γ Δ₁ B₁)
    (F₂ : IsFilling P.W₂ (P.D' ∪ P.Δ) s₂ U₂ c₂ Γ Δ₂ B₂)
    (hck : ∀ k ∈ c, k = k₀ ∨ k ∈ c₁ ∨ k ∈ c₂) (hF₀ : ΔF k₀ = P.Δ)
    (hF₁ : ∀ k ∈ c₁, ΔF k = Δ₁ k) (hF₂ : ∀ k ∈ c₂, ΔF k = Δ₂ k) :
    (∀ k ∈ c, IsBallPair (EuclideanSpace ℝ (Fin 2)) (ΔF k) (Γ k)) ∧
      (∀ k ∈ c, ΔF k ∩ R = Γ k) ∧ (∀ k ∈ c, ΔF k ⊆ W) ∧ (c : Set κ).PairwiseDisjoint ΔF := by
  -- a smaller disc is off the new one
  have hoff₁ : ∀ k ∈ c₁, Disjoint (Δ₁ k) P.Δ := fun k hk => disjoint_left.2 fun x hx hxΔ => by
    have hxk := (F₁.disc_inter k hk).subset ⟨hx, .inr hxΔ⟩
    obtain ⟨hkc, hne, hkf⟩ := hc₁ k hk
    exact disjoint_left.1 (h.disjoint hkc P.mem hne) hxk
      (P.disc_inter.subset ⟨hxΔ, (P.first_inter.superset (hkf hxk)).2⟩)
  have hoff₂ : ∀ k ∈ c₂, Disjoint (Δ₂ k) P.Δ := fun k hk => disjoint_left.2 fun x hx hxΔ => by
    have hxk := (F₂.disc_inter k hk).subset ⟨hx, .inr hxΔ⟩
    obtain ⟨hkc, hne, hkg⟩ := hc₂ k hk
    exact disjoint_left.1 (h.disjoint hkc P.mem hne) hxk
      (P.disc_inter.subset ⟨hxΔ, (P.second_inter.superset (hkg hxk)).2⟩)
  have hoff₁₂ : ∀ k ∈ c₁, ∀ l ∈ c₂, Disjoint (Δ₁ k) (Δ₂ l) := fun k hk l hl =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (hoff₁ k hk) hx
      (P.balls_inter.subset ⟨F₁.disc_subset k hk hx, F₂.disc_subset l hl hx'⟩)
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk l hl hkl => ?_⟩
  · rcases hck k hk with rfl | h' | h'
    exacts [hF₀.symm ▸ P.isBallPair_disc, hF₁ k h' ▸ F₁.disc k h', hF₂ k h' ▸ F₂.disc k h']
  · rcases hck k hk with rfl | h' | h'
    · rw [hF₀, P.disc_inter]
    · rw [hF₁ k h']
      refine subset_antisymm (fun x hx => (F₁.disc_inter k h').subset
        ⟨hx.1, .inl (P.first_inter.subset ⟨F₁.disc_subset k h' hx.1, hx.2⟩)⟩) fun x hx => ?_
      exact ⟨((F₁.disc_inter k h').superset hx).1,
        (P.first_inter.superset ((hc₁ k h').2.2 hx)).2⟩
    · rw [hF₂ k h']
      refine subset_antisymm (fun x hx => (F₂.disc_inter k h').subset
        ⟨hx.1, .inl (P.second_inter.subset ⟨F₂.disc_subset k h' hx.1, hx.2⟩)⟩) fun x hx => ?_
      exact ⟨((F₂.disc_inter k h').superset hx).1,
        (P.second_inter.superset ((hc₂ k h').2.2 hx)).2⟩
  · rw [← P.balls_union]
    rcases hck k hk with rfl | h' | h'
    · exact hF₀.symm ▸ (P.balls_inter ▸ inter_subset_left).trans subset_union_left
    · exact hF₁ k h' ▸ (F₁.disc_subset k h').trans subset_union_left
    · exact hF₂ k h' ▸ (F₂.disc_subset k h').trans subset_union_right
  · show Disjoint (ΔF k) (ΔF l)
    rcases hck k hk with rfl | h' | h' <;> rcases hck l hl with rfl | h'' | h''
    · exact absurd rfl hkl
    · rw [hF₀, hF₁ l h'']; exact (hoff₁ l h'').symm
    · rw [hF₀, hF₂ l h'']; exact (hoff₂ l h'').symm
    · rw [hF₀, hF₁ k h']; exact hoff₁ k h'
    · rw [hF₁ k h', hF₁ l h'']; exact F₁.disc_disjoint h' h'' hkl
    · rw [hF₁ k h', hF₂ l h'']; exact hoff₁₂ k h' l h''
    · rw [hF₀, hF₂ k h']; exact hoff₂ k h'
    · rw [hF₂ k h', hF₁ l h'']; exact (hoff₁₂ l h'' k h').symm
    · rw [hF₂ k h', hF₂ l h'']; exact F₂.disc_disjoint h' h'' hkl

open Classical in
omit [T2Space X] in
/-- Balls of fillings of the two sides meet in the cutting disc if their sets have its circle. -/
private theorem CircleCut.inter_across {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} {k₀ : κ} (h : CirclePartition W R s U c Γ)
    (P : CircleCut W R s U c Γ k₀) {ΔF : κ → Set X} {i j : ι} {Bi Bj : Set X}
    (hF₀ : ΔF k₀ = P.Δ) (hi : i ∈ s) (hj : j ∈ s) (hiD : U i ⊆ P.D) (hjD : U j ⊆ P.D')
    (hBi : Bi ⊆ P.W₁) (hBj : Bj ⊆ P.W₂) (hΔi : Bi ∩ P.Δ = if i = P.a then P.Δ else ∅)
    (hΔj : Bj ∩ P.Δ = if j = P.b then P.Δ else ∅) :
    Bi ∩ Bj = ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ⋃ (_ : Γ k ⊆ U j), ΔF k := by
  refine subset_antisymm (fun x hx => ?_) ?_
  · have hxΔ : x ∈ P.Δ := P.balls_inter.subset ⟨hBi hx.1, hBj hx.2⟩
    have h1 := hΔi.subset ⟨hx.1, hxΔ⟩
    have h2 := hΔj.subset ⟨hx.2, hxΔ⟩
    split_ifs at h1 h2 with e e'
    · exact mem_iUnion.2 ⟨k₀, mem_iUnion.2 ⟨P.mem, mem_iUnion.2 ⟨e ▸ P.subset_a,
        mem_iUnion.2 ⟨e' ▸ P.subset_b, hF₀.symm ▸ hxΔ⟩⟩⟩⟩
    all_goals first | exact h1.elim | exact h2.elim
  · simp only [iUnion_subset_iff]
    intro k hk h1 h2 x hx
    obtain rfl : k = k₀ := by_contra fun hne =>
      P.not_both_circle h hk hne ⟨h1.trans hiD, h2.trans hjD⟩
    obtain ⟨y, hy⟩ := h.circle_nonempty hk
    obtain rfl : i = P.a := (P.meet i hi ⟨y, hy, h1 hy⟩).resolve_right
      fun e => h.not_subset_and_subset hk P.inter_subset hi hiD (e ▸ P.b_side)
    obtain rfl : j = P.b := (P.meet j hj ⟨y, hy, h2 hy⟩).resolve_left
      fun e => h.not_subset_and_subset hk P.inter_subset hj (e ▸ P.a_side) hjD
    rw [hF₀] at hx
    exact ⟨(hΔi.superset (by rwa [if_pos rfl])).1, (hΔj.superset (by rwa [if_pos rfl])).1⟩

open Classical in
omit [T2Space X] in
/-- Fillings of both sides of a cut make a filling of the ball. -/
private theorem CircleCut.exists_filling {W R : Set X} {s : Finset ι} {U : ι → Set X}
    {c : Finset κ} {Γ : κ → Set X} {k₀ : κ}
    (h : CirclePartition W R s U c Γ) (P : CircleCut W R s U c Γ k₀)
    {Δ₁ Δ₂ : κ → Set X} {B₁ B₂ : ι → Set X}
    (F₁ : IsFilling P.W₁ (P.D ∪ P.Δ) (s.filter fun l => U l ⊆ P.D)
      (fun l => if l = P.a then U P.a ∪ P.Δ else U l) (c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D)
      Γ Δ₁ B₁)
    (F₂ : IsFilling P.W₂ (P.D' ∪ P.Δ) (s.filter fun l => U l ⊆ P.D')
      (fun l => if l = P.b then U P.b ∪ P.Δ else U l) (c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D')
      Γ Δ₂ B₂) :
    ∃ (Δ : κ → Set X) (B : ι → Set X), IsFilling W R s U c Γ Δ B := by
  set s₁ := s.filter fun l => U l ⊆ P.D
  set s₂ := s.filter fun l => U l ⊆ P.D'
  set c₁ := c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D
  set c₂ := c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D'
  -- merge the two fillings
  let ΔF : κ → Set X := fun k => if k = k₀ then P.Δ else if k ∈ c₁ then Δ₁ k else Δ₂ k
  let BF : ι → Set X := fun i => if i ∈ s₁ then B₁ i else B₂ i
  have hnotboth : ∀ i ∈ s₁, i ∉ s₂ := fun i hi hi' =>
    h.not_subset_and_subset P.mem P.inter_subset (Finset.mem_filter.1 hi).1
      (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2
  have ha₁ : P.a ∈ s₁ := Finset.mem_filter.2 ⟨P.a_mem, P.a_side⟩
  have hb₂ : P.b ∈ s₂ := Finset.mem_filter.2 ⟨P.b_mem, P.b_side⟩
  have hF₀ : ΔF k₀ = P.Δ := if_pos rfl
  have hF₁ : ∀ k ∈ c₁, ΔF k = Δ₁ k := fun k hk =>
    (if_neg (Finset.mem_filter.1 hk).2.1).trans (if_pos hk)
  have hF₂ : ∀ k ∈ c₂, ΔF k = Δ₂ k := fun k hk => by
    obtain ⟨hkc, hne, hkg⟩ := Finset.mem_filter.1 hk
    exact (if_neg hne).trans (if_neg fun hk' =>
      P.not_both_circle h hkc hne ⟨(Finset.mem_filter.1 hk').2.2, hkg⟩)
  have S₁ : ∀ {i}, i ∈ s₁ → _ := fun {i} hi => IsFilling.side h P.mem P.disc_inter P.first_inter
    P.a_mem P.subset_a P.meet (fun hb' => hnotboth P.b hb' hb₂) (fun l hl => Finset.mem_filter.1 hl)
    (fun k => Finset.mem_filter) F₁ hF₀ hF₁ hi
  have S₂ : ∀ {i}, i ∈ s₂ → _ := fun {i} hi => IsFilling.side h P.mem P.disc_inter P.second_inter
    P.b_mem P.subset_b (fun l hl hx => (P.meet l hl hx).symm) (hnotboth P.a ha₁)
    (fun l hl => Finset.mem_filter.1 hl) (fun k => Finset.mem_filter) F₂ hF₀ hF₂ hi
  have hB₁ : ∀ {i}, i ∈ s₁ → BF i = B₁ i := fun hi => if_pos hi
  have hB₂ : ∀ {i}, i ∈ s₂ → BF i = B₂ i := fun hi => if_neg fun hi' => hnotboth _ hi' hi
  have hs : ∀ i ∈ s, i ∈ s₁ ∨ i ∈ s₂ := P.mem_or_mem
  have hck : ∀ k ∈ c, k = k₀ ∨ k ∈ c₁ ∨ k ∈ c₂ := fun k hk => by
    rcases eq_or_ne k k₀ with e | hne
    · exact .inl e
    · obtain ⟨i, hi, -, -, -, hki, -⟩ := h.two k hk
      exact .inr ((P.sides i hi).imp (fun h' => Finset.mem_filter.2 ⟨hk, hne, hki.trans h'⟩)
        fun h' => Finset.mem_filter.2 ⟨hk, hne, hki.trans h'⟩)
  obtain ⟨hdisc, hdiscR, hdiscW, hdiscd⟩ := P.merge_discs h
    (fun k hk => Finset.mem_filter.1 hk) (fun k hk => Finset.mem_filter.1 hk) F₁ F₂ hck hF₀ hF₁ hF₂
  have hcross : ∀ i ∈ s₁, ∀ j ∈ s₂, BF i ∩ BF j =
      ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ⋃ (_ : Γ k ⊆ U j), ΔF k := fun i hi j hj => by
    obtain ⟨hiS, hiD⟩ := Finset.mem_filter.1 hi
    obtain ⟨hjS, hjD⟩ := Finset.mem_filter.1 hj
    rw [hB₁ hi, hB₂ hj]
    exact P.inter_across h hF₀ hiS hjS hiD hjD (F₁.ball_subset i hi) (F₂.ball_subset j hj)
      (S₁ hi).2.2.2.1 (S₂ hj).2.2.2.1
  refine ⟨ΔF, BF, hdisc, hdiscR, hdiscW, hdiscd,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun x hx => ?_,
    fun i hi j hj hij => ?_, fun i hi j hj hij k hk l hl hki hkj hli hlj => ?_⟩
  · rcases hs i hi with h' | h'
    exacts [hB₁ h' ▸ (S₁ h').1, hB₂ h' ▸ (S₂ h').1]
  · rcases hs i hi with h' | h'
    exacts [hB₁ h' ▸ (S₁ h').2.1, hB₂ h' ▸ (S₂ h').2.1]
  · rcases hs i hi with h' | h'
    exacts [hB₁ h' ▸ (S₁ h').2.2.1, hB₂ h' ▸ (S₂ h').2.2.1]
  · rw [← P.balls_union]
    rcases hs i hi with h' | h'
    exacts [hB₁ h' ▸ (F₁.ball_subset i h').trans subset_union_left,
      hB₂ h' ▸ (F₂.ball_subset i h').trans subset_union_right]
  · rcases P.balls_union.superset hx with hx | hx
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (F₁.cover hx)
      exact mem_iUnion₂.2 ⟨i, (Finset.mem_filter.1 hi).1, (hB₁ hi).symm ▸ hxi⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (F₂.cover hx)
      exact mem_iUnion₂.2 ⟨i, (Finset.mem_filter.1 hi).1, (hB₂ hi).symm ▸ hxi⟩
  · show BF i ∩ BF j = ⋃ k ∈ c, ⋃ (_ : Γ k ⊆ U i), ⋃ (_ : Γ k ⊆ U j), ΔF k
    rcases hs i hi with h' | h' <;> rcases hs j hj with h'' | h''
    · rw [hB₁ h', hB₁ h'']; exact (S₁ h').2.2.2.2 j h'' hij
    · exact hcross i h' j h''
    · rw [inter_comm, hcross j h'' i h']
      exact iUnion_congr fun k => iUnion_congr fun _ => iUnion_comm _
    · rw [hB₂ h', hB₂ h'']; exact (S₂ h').2.2.2.2 j h'' hij
  · exact P.single h F₁ F₂ hi hj hij hk hl hki hkj hli hlj

/-- A ball whose sphere is partitioned along circles is divided by discs on the circles into one
ball for each part. -/
theorem CirclePartition.exists_filling {W R : Set X}
    (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) W R)
    {s : Finset ι} {U : ι → Set X} {c : Finset κ} {Γ : κ → Set X}
    (h : CirclePartition W R s U c Γ) :
    ∃ (Δ : κ → Set X) (B : ι → Set X), IsFilling W R s U c Γ Δ B := by
  classical
  induction c using Finset.strongInduction generalizing W R s U with
  | _ c ih =>
  rcases c.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · exact h.exists_filling_empty hW
  obtain ⟨P⟩ := h.nonempty_circleCut hW hk₀
  have hW₁R := P.first_inter
  have hW₂R := P.second_inter
  have h₁ := h.side hk₀ P.inter_subset (fun y hy => P.union_eq.subset (.inl hy)) P.disc_inter
    P.isBallPair_disc.isClosed P.isBallPair_disc.isConnected
    (P.balls_inter ▸ inter_subset_left) (hW₁R ▸ inter_subset_left) P.a_mem P.ne P.subset_a P.b_side
    P.a_side P.meet P.sides (s₁ := s.filter fun l => U l ⊆ P.D)
    (c₁ := c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D)
    (fun l => Finset.mem_filter) (fun k => Finset.mem_filter)
  have h₂ := h.side hk₀ (inter_comm _ _ ▸ P.inter_subset)
    (fun y hy => P.union_eq.subset (.inr hy)) P.disc_inter
    P.isBallPair_disc.isClosed P.isBallPair_disc.isConnected
    (P.balls_inter ▸ inter_subset_right) (hW₂R ▸ inter_subset_left) P.b_mem P.ne.symm P.subset_b
    P.a_side P.b_side (fun l hl hx => (P.meet l hl hx).symm) (fun l hl => (P.sides l hl).symm)
    (s₁ := s.filter fun l => U l ⊆ P.D') (c₁ := c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ P.D')
    (fun l => Finset.mem_filter) (fun k => Finset.mem_filter)
  have hlt : ∀ {D : Set X}, (c.filter fun k => k ≠ k₀ ∧ Γ k ⊆ D) ⊂ c := fun {D} =>
    Finset.filter_ssubset.2 ⟨k₀, hk₀, fun hk => hk.1 rfl⟩
  obtain ⟨Δ₁, B₁, F₁⟩ := ih _ hlt P.isBallPair_first h₁
  obtain ⟨Δ₂, B₂, F₂⟩ := ih _ hlt P.isBallPair_second h₂
  exact P.exists_filling h F₁ F₂

end NormalSurfaces
