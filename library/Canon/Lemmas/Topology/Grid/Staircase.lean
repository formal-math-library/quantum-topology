/-
Staircases of a grid map whose cells retract onto their ends.
-/
import Canon.Lemmas.Topology.Grid.Basic

/-!
# Staircases in a space over the grid

If each cell of a map to the plane retracts onto its lower and onto its upper end, every staircase
is a retract of the whole space: the retraction is extended over the cells above it in the order of
their values, each through its lower end, and downwards through the upper ends.  So the staircases
of such a map are as connected as the space.

## Main definitions

* `Topology.Grid.HasRetractingEnds`: every cell retracts onto both of its ends.

## Main results

* `Topology.Grid.HasRetractingEnds.isRetractOf_staircase`
-/

open Set Filter Topology

namespace Topology.Grid

variable {X : Type*} [TopologicalSpace X] (τ : C(X, ℝ × ℝ))

/-- Every cell retracts onto its lower end and onto its upper end. -/
def HasRetractingEnds : Prop :=
  ∀ i x, τ x ∈ square i → (cell τ i x ∩ τ ⁻¹' lowerSides i).IsRetractOf (cell τ i x) ∧
    (cell τ i x ∩ τ ⁻¹' upperSides i).IsRetractOf (cell τ i x)

/-- The staircase with the points over the squares of the first `m` values from `c` on. -/
private def stage (p q : ℕ) (c : ℤ) (m : ℕ) : Set X :=
  staircase τ p q c ∪ ⋃ i ∈ {i | c ≤ value p q i ∧ value p q i < c + m}, τ ⁻¹' square i

variable {τ} {p q : ℕ} {c : ℤ} [∀ i, LocallyConnectedSpace (τ ⁻¹' square i)]

omit [∀ i, LocallyConnectedSpace (τ ⁻¹' square i)] in
/-- The lower sides of a cell lie in the stage of its value. -/
private theorem lowerSides_subset_stage (hp : 0 < p) (hq : 0 < q) {m : ℕ} {i : ℤ × ℤ}
    (hi : value p q i = c + m) : τ ⁻¹' lowerSides i ⊆ stage τ p q c m := by
  rintro y ⟨⟨⟨a, b⟩, a', b'⟩, hside⟩
  have key : ∀ j : ℤ × ℤ, value p q j < value p q i → τ y ∈ square j → y ∈ stage τ p q c m := by
    intro j hj hy
    rcases le_or_gt c (value p q j) with h | h
    · exact .inr (mem_biUnion (⟨h, hi ▸ hj⟩ : j ∈ {k | c ≤ value p q k ∧ _}) hy)
    · exact .inl ⟨mem_biUnion (x := i) (by show c ≤ _; omega) ⟨⟨a, b⟩, a', b'⟩, mem_biUnion h hy⟩
  rcases hside with h | h
  · refine key (i.1 - 1, i.2) (by unfold value; push_cast; nlinarith) ⟨⟨?_, ?_⟩, a', b'⟩ <;>
      push_cast <;> linarith
  · refine key (i.1, i.2 - 1) (by unfold value; push_cast; nlinarith) ⟨⟨a, b⟩, ?_, ?_⟩ <;>
      push_cast <;> linarith

omit [∀ i, LocallyConnectedSpace (τ ⁻¹' square i)] in
/-- A stage meets a cell of its value only in the lower sides. -/
private theorem stage_inter_subset_lowerSides (hp : 0 < p) (hq : 0 < q) {m : ℕ} {i : ℤ × ℤ}
    (hi : value p q i = c + m) : stage τ p q c m ∩ τ ⁻¹' square i ⊆ τ ⁻¹' lowerSides i := by
  rintro y ⟨hy | hy, hyi⟩
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy.2
    replace hj : value p q j < c := hj
    exact mem_lowerSides_of_value_le hp hq (by rintro rfl; omega) (by omega) hyi hyj
  · obtain ⟨j, ⟨hj₀, hj₁⟩, hyj⟩ := mem_iUnion₂.1 hy
    exact mem_lowerSides_of_value_le hp hq (by rintro rfl; omega) (by omega) hyi hyj

omit [∀ i, LocallyConnectedSpace (τ ⁻¹' square i)] in
/-- The stages increase. -/
private theorem stage_mono {m n : ℕ} (h : m ≤ n) : stage τ p q c m ⊆ stage τ p q c n :=
  union_subset_union_right _ (biUnion_subset_biUnion_left fun i hi =>
    ⟨hi.1, hi.2.trans_le (by omega)⟩)

/-- A map of a stage into the staircase extends over the next stage. -/
private theorem exists_extend_stage (hp : 0 < p) (hq : 0 < q) (h : HasRetractingEnds τ) (m : ℕ)
    (g : X → X) (hg : ContinuousOn g (stage τ p q c m))
    (hgK : MapsTo g (stage τ p q c m) (staircase τ p q c)) :
    ∃ g' : X → X, EqOn g' g (stage τ p q c m) ∧ ContinuousOn g' (stage τ p q c (m + 1)) ∧
      MapsTo g' (stage τ p q c (m + 1)) (staircase τ p q c) := by
  classical
  -- one retraction for each cell
  have hret : ∀ (i : ℤ × ℤ) (R : Set X), ∃ r : X → X, (∃ x, τ x ∈ square i ∧ cell τ i x = R) →
      ContinuousOn r R ∧ MapsTo r R (R ∩ τ ⁻¹' lowerSides i) ∧
        EqOn r id (R ∩ τ ⁻¹' lowerSides i) := by
    intro i R
    by_cases hR : ∃ x, τ x ∈ square i ∧ cell τ i x = R
    · obtain ⟨x, hx, rfl⟩ := hR
      obtain ⟨-, r, hr⟩ := (h i x hx).1
      exact ⟨r, fun _ => hr⟩
    · exact ⟨id, fun h' => absurd h' hR⟩
  choose r hr using hret
  let g' : X → X := fun x => if x ∈ stage τ p q c m then g x else
    if hx : ∃ i, value p q i = c + m ∧ τ x ∈ square i then g (r hx.choose (cell τ hx.choose x) x)
    else x
  have hcell : ∀ i x, value p q i = c + m → τ x ∈ square i →
      g' x = g (r i (cell τ i x) x) ∧ r i (cell τ i x) x ∈ stage τ p q c m := by
    intro i x hi hx
    obtain ⟨-, hmaps, hfix⟩ := hr i (cell τ i x) ⟨x, hx, rfl⟩
    refine ⟨?_, lowerSides_subset_stage hp hq hi (hmaps (mem_cell τ hx)).2⟩
    by_cases hxm : x ∈ stage τ p q c m
    · rw [hfix ⟨mem_cell τ hx, stage_inter_subset_lowerSides hp hq hi ⟨hxm, hx⟩⟩]
      exact if_pos hxm
    · have hex : ∃ j, value p q j = c + m ∧ τ x ∈ square j := ⟨i, hi, hx⟩
      have hji : hex.choose = i := by
        by_contra hne
        exact hxm (lowerSides_subset_stage hp hq hi (mem_lowerSides_of_value_le hp hq
          (Ne.symm hne) (by rw [hi, hex.choose_spec.1]) hx hex.choose_spec.2))
      show (if _ then _ else _) = _
      rw [if_neg hxm, dif_pos hex, hji]
  have hstep : stage τ p q c (m + 1) =
      stage τ p q c m ∪ ⋃ i : {i // value p q i = c + m}, τ ⁻¹' square i.1 := by
    refine subset_antisymm ?_ (union_subset (stage_mono (Nat.le_succ m)) ?_)
    · rintro x (hx | hx)
      · exact .inl (.inl hx)
      · obtain ⟨i, ⟨hi₀, hi₁⟩, hxi⟩ := mem_iUnion₂.1 hx
        rcases lt_or_ge (value p q i) (c + m) with hlt | hge
        · exact .inl (.inr (mem_biUnion (⟨hi₀, hlt⟩ : i ∈ {j | c ≤ value p q j ∧ _}) hxi))
        · exact .inr (mem_iUnion.2 ⟨⟨i, by push_cast at hi₁; omega⟩, hxi⟩)
    · exact iUnion_subset fun i x hx => .inr (mem_biUnion (x := i.1)
        (⟨by omega, by have := i.2; push_cast; omega⟩) hx)
  refine ⟨g', fun x hx => if_pos hx, ?_, fun x hx => ?_⟩
  · have hclosed : IsClosed (stage τ p q c m) := by
      rw [stage, biUnion_eq_iUnion]
      exact (isClosed_staircase τ p q c).union
        (((locallyFinite_preimage_square τ).comp_injective Subtype.val_injective).isClosed_iUnion
          fun i => (isClosed_square _).preimage τ.continuous)
    have hlf := (locallyFinite_preimage_square τ).comp_injective
      (Subtype.val_injective (p := fun i => value p q i = c + m))
    rw [hstep]
    refine (hg.congr fun x hx => if_pos hx).union_of_isClosed ?_ hclosed
      (hlf.isClosed_iUnion fun i => (isClosed_square _).preimage τ.continuous)
    refine hlf.continuousOn_iUnion (fun i => (isClosed_square _).preimage τ.continuous) fun i =>
      continuousOn_preimage_square τ fun x hx => ?_
    obtain ⟨hcont, hmaps, -⟩ := hr i.1 (cell τ i.1 x) ⟨x, hx, rfl⟩
    refine (hg.comp hcont fun y hy => lowerSides_subset_stage hp hq i.2 (hmaps hy).2).congr
      fun y hy => ?_
    show g' y = g (r i.1 (cell τ i.1 x) y)
    rw [(hcell i.1 y i.2 (cell_subset τ i.1 x hy)).1, cell_eq τ hy]
  · rw [hstep] at hx
    rcases hx with hx | hx
    · rw [show g' x = g x from if_pos hx]
      exact hgK hx
    · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      obtain ⟨he, hmem⟩ := hcell i.1 x i.2 hxi
      exact he ▸ hgK hmem

/-- Above the staircase the space retracts onto it. -/
private theorem isRetractOf_upperRegion (hp : 0 < p) (hq : 0 < q) (h : HasRetractingEnds τ) :
    (staircase τ p q c).IsRetractOf (upperRegion τ p q c) := by
  classical
  choose next hnext using exists_extend_stage (c := c) hp hq h
  -- the maps of the stages
  let S : ℕ → Type _ := fun m => {g : X → X //
    ContinuousOn g (stage τ p q c m) ∧ MapsTo g (stage τ p q c m) (staircase τ p q c)}
  have h0 : stage τ p q c 0 = staircase τ p q c := by
    refine union_eq_left.2 (iUnion₂_subset fun i hi => ?_)
    obtain ⟨hi₀, hi₁⟩ := hi
    push_cast at hi₁
    omega
  let g : ∀ m, S m := fun m => Nat.rec
    (⟨id, continuousOn_id, by rw [h0]; exact mapsTo_id _⟩)
    (fun m gm => ⟨next m gm.1 gm.2.1 gm.2.2, (hnext m gm.1 gm.2.1 gm.2.2).2⟩) m
  have hagree : ∀ m n, m ≤ n → EqOn (g n).1 (g m).1 (stage τ p q c m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact eqOn_refl _ _
    | succ n hmn ih =>
      exact ((hnext n (g n).1 (g n).2.1 (g n).2.2).1.mono (stage_mono hmn)).trans ih
  let idx : X → ℕ := fun x => (value p q (⌊(τ x).1⌋, ⌊(τ x).2⌋) - c).toNat + p + q + 1
  -- a point over a square of value at least `c` lies in the stage of its index
  have hidx : ∀ i x, c ≤ value p q i → τ x ∈ square i → x ∈ stage τ p q c (idx x) := by
    intro i x hi hx
    refine .inr (mem_biUnion (⟨hi, ?_⟩ : i ∈ {j | c ≤ value p q j ∧ _}) hx)
    obtain ⟨⟨-, h1⟩, -, h2⟩ := abs_sub_le_one (mem_square_floor (τ x)) hx
    simp only [idx, value] at h1 h2 ⊢
    push_cast
    nlinarith [Int.self_le_toNat ((p : ℤ) * ⌊(τ x).1⌋ + q * ⌊(τ x).2⌋ - c)]
  refine ⟨inter_subset_left, fun x => (g (idx x)).1 x, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [upperRegion, biUnion_eq_iUnion]
    refine ((locallyFinite_preimage_square τ).comp_injective
      Subtype.val_injective).continuousOn_iUnion
      (fun i => (isClosed_square _).preimage τ.continuous) fun i => ?_
    let M : ℕ := (value p q i.1 - c).toNat + 1
    have hM : τ ⁻¹' square i.1 ⊆ stage τ p q c M := fun x hx => .inr <| mem_biUnion
      (x := i.1) (⟨i.2, (by
        have := Int.self_le_toNat (value p q i.1 - c)
        simp only [M]
        push_cast
        omega)⟩) hx
    refine ((g M).2.1.mono hM).congr fun x hx => ?_
    show (g (idx x)).1 x = (g M).1 x
    rcases le_total M (idx x) with hle | hle
    · exact hagree M _ hle (hM hx)
    · exact (hagree _ M hle (hidx i.1 x i.2 hx)).symm
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    exact (g (idx x)).2.2 (hidx i x hi hxi)
  · exact hagree 0 _ (Nat.zero_le _) (h0.symm ▸ hx)

/-- **Staircases of a map with retracting ends are retracts of the space.** -/
theorem HasRetractingEnds.isRetractOf_staircase (hp : 0 < p) (hq : 0 < q)
    (h : HasRetractingEnds τ) : (staircase τ p q c).IsRetractOf univ := by
  classical
  -- the opposite map
  let σ : C(X, ℝ × ℝ) := ⟨fun x => -τ x, τ.continuous.neg⟩
  let flip : ℤ × ℤ → ℤ × ℤ := fun i => (-i.1 - 1, -i.2 - 1)
  have hflip : ∀ i, flip (flip i) = i := fun i => by ext <;> simp [flip]
  have hsq : ∀ i, σ ⁻¹' square i = τ ⁻¹' square (flip i) := fun i => by
    ext x
    simp only [σ, flip, square, mem_preimage, mem_prod, mem_Icc, ContinuousMap.coe_mk,
      Prod.fst_neg, Prod.snd_neg]
    push_cast
    constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hside : ∀ i, σ ⁻¹' lowerSides i = τ ⁻¹' upperSides (flip i) ∧
      σ ⁻¹' upperSides i = τ ⁻¹' lowerSides (flip i) := fun i => by
    constructor <;>
    · ext x
      refine Iff.and (by rw [← mem_preimage, hsq]; rfl) ?_
      simp only [σ, flip, mem_ofPred_eq, ContinuousMap.coe_mk, Prod.fst_neg, Prod.snd_neg]
      push_cast
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have : ∀ i, LocallyConnectedSpace (σ ⁻¹' square i) := fun i => by
    rw [hsq i]
    infer_instance
  have hσ : HasRetractingEnds σ := fun i x hx => by
    have hxτ : x ∈ τ ⁻¹' square (flip i) := hsq i ▸ hx
    have hc : cell σ i x = cell τ (flip i) x := by rw [cell, cell, hsq i]
    rw [hc, (hside i).1, (hside i).2]
    exact (h (flip i) x hxτ).symm
  have hval : ∀ i, value p q (flip i) = -value p q i - p - q := fun i => by
    simp [value, flip]; ring
  have hU : upperRegion σ p q (-c - p - q + 1) = lowerRegion τ p q c := by
    refine subset_antisymm (iUnion₂_subset fun i hi => ?_) (iUnion₂_subset fun i hi => ?_)
    · rw [hsq i]
      exact subset_biUnion_of_mem (u := fun j => τ ⁻¹' square j)
        (show value p q (flip i) < c by
          rw [hval]; change -c - (p : ℤ) - q + 1 ≤ _ at hi; omega)
    · rw [show τ ⁻¹' square i = σ ⁻¹' square (flip i) by rw [hsq, hflip]]
      exact subset_biUnion_of_mem (u := fun j => σ ⁻¹' square j)
        (show -c - (p : ℤ) - q + 1 ≤ value p q (flip i) by
          rw [hval]; change value p q i < c at hi; omega)
  have hL : lowerRegion σ p q (-c - p - q + 1) = upperRegion τ p q c := by
    refine subset_antisymm (iUnion₂_subset fun i hi => ?_) (iUnion₂_subset fun i hi => ?_)
    · rw [hsq i]
      exact subset_biUnion_of_mem (u := fun j => τ ⁻¹' square j)
        (show c ≤ value p q (flip i) by
          rw [hval]; change value p q i < -c - (p : ℤ) - q + 1 at hi; omega)
    · rw [show τ ⁻¹' square i = σ ⁻¹' square (flip i) by rw [hsq, hflip]]
      exact subset_biUnion_of_mem (u := fun j => σ ⁻¹' square j)
        (show value p q (flip i) < -c - (p : ℤ) - q + 1 by
          rw [hval]; change c ≤ value p q i at hi; omega)
  have hK : staircase σ p q (-c - p - q + 1) = staircase τ p q c := by
    rw [staircase, staircase, hU, hL, inter_comm]
  obtain ⟨-, u, hu, huK, hufix⟩ := isRetractOf_upperRegion (c := c) hp hq h
  obtain ⟨-, d, hd, hdK, hdfix⟩ :=
    isRetractOf_upperRegion (c := -c - (p : ℤ) - q + 1) hp hq hσ
  rw [hU] at hd hdK
  rw [hK] at hdK hdfix
  refine ⟨subset_univ _, (upperRegion τ p q c).piecewise u d, ?_, fun x _ => ?_, fun x hx => ?_⟩
  · rw [← upperRegion_union_lowerRegion τ p q c]
    refine (hu.congr fun x hx => piecewise_eq_of_mem _ _ _ hx).union_of_isClosed
      (hd.congr fun x hx => ?_) (isClosed_upperRegion τ p q c) (isClosed_lowerRegion τ p q c)
    by_cases hxu : x ∈ upperRegion τ p q c
    · rw [piecewise_eq_of_mem _ _ _ hxu, hufix ⟨hxu, hx⟩, hdfix ⟨hxu, hx⟩]
    · exact piecewise_eq_of_notMem _ _ _ hxu
  · by_cases hxu : x ∈ upperRegion τ p q c
    · rw [piecewise_eq_of_mem _ _ _ hxu]
      exact huK hxu
    · rw [piecewise_eq_of_notMem _ _ _ hxu]
      exact hdK ((upperRegion_union_lowerRegion τ p q c ▸ mem_univ x).resolve_left hxu)
  · rw [piecewise_eq_of_mem _ _ _ hx.1]
    exact hufix hx

end Topology.Grid
