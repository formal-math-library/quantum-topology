/-
The cells of the first stage are small and none of them is a prism.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.StagePotential
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.ConnectedBoundary
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.CornerValue

/-!
# The first stage is small

A cell of the first stage is a truncated tetrahedron, some of whose twelve long darts got three
darts each beside them: its weight is at most 108. Its four hexagons keep six edges, so it is no
prism, as a prism has only two regions with other than four edges. So the first stage is small and
its potential is linear in the number of tetrahedra.

## Main results

* `IsStageData.isSmallStage_start`, `IsStageData.stagePotential_start_le`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles TruncatedTetrahedron Stage

namespace TruncatedTetrahedron

/-- A hexagon has not four edges. -/
theorem iterate_next_four_ne : ∀ (x : Dart) (a : Fin 4), region x = .hexagon a →
    (⇑(rot * flip))^[4] x ≠ x := by
  decide +kernel

/-- There are twelve darts along the edges of a tetrahedron. -/
theorem card_long : (Finset.univ.filter fun x : Dart => x.2.1 = x.2.2).card = 12 := by
  decide +kernel

/-- Beside a short dart of a hexagon lies a triangle. -/
theorem exists_triangle_flip : ∀ (x : Dart) (a : Fin 4), region x = .hexagon a → x.2.1 ≠ x.2.2 →
    ∃ b, region (flip x) = .triangle b := by
  decide +kernel

end TruncatedTetrahedron

namespace PatternedComplex

variable {C : PatternedComplex}

/-- In a prism a dart of a region with other than four edges is a dart of an end. -/
theorem IsPrism.rot_mem_of_next_ne {d u : Fin C.size} {V : Finset (Fin C.size)}
    (hV : IsPrism d V) (hu : u ∈ cellDarts d) (hne : C.next (C.next (C.next (C.next u))) ≠ u) :
    C.rot u ∈ V := by
  have h₂ : C.rot (C.rot u) ∉ V := fun hm => hne <| by
    have h := congrArg C.next (hV.rim _ (hV.flip_mem _ hm))
    simpa only [next_flip_rot_rot] using h
  obtain ⟨e, he, hev⟩ := hV.exists_end_atTail hu
  rcases he with rfl | rfl | rfl
  · exact hev
  · exact absurd hev h₂
  · exact absurd (hV.rim u (by rwa [C.rot_rot_rot] at hev)) hne

open scoped Classical in
/-- Small cells make the potential linear in the number of core cells. -/
theorem stagePotential_le_card_mul (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) :
    C.stagePotential ≤ C.coreCells.card * potentialBase ^ (256 ^ 6) := by
  rw [stagePotential, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d hd =>
    Nat.pow_le_pow_right ((Nat.le_succ 1).trans two_le_potentialBase) ?_
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := card_le_weight (cellDarts d)
  have := card_coreGluedDarts_le d
  have := hw d (Finset.mem_filter.1 hd).2.1
  simp only [cellRank, complexity, censusCode]
  omega

end PatternedComplex

namespace IsStageData

open PatternedComplex

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- The tetrahedron of a dart after truncation. -/
def tetraOf (u : (stage v h).TruncDart (boundaryBridge v)) : Fin n :=
  (dartEquiv n (truncOrigin u)).1

/-- Darts of one cell come from one tetrahedron. -/
theorem tetraOf_eq_of_cellSetoid {u w : (stage v h).TruncDart (boundaryBridge v)}
    (huw : h.start.cellSetoid (truncEquiv (C := stage v h) (boundaryBridge v) u)
      (truncEquiv (C := stage v h) (boundaryBridge v) w)) : h.tetraOf u = h.tetraOf w := by
  have hrot : ∀ x : Fin (n * 36), (dartEquiv n (turn n x)).1 = (dartEquiv n x).1 := fun x => by
    simp [dartEquiv_lift]
  have hrev : ∀ x : Fin (n * 36), (dartEquiv n (reverse n x)).1 = (dartEquiv n x).1 := fun x => by
    simp [dartEquiv_lift]
  have hflip : ∀ z, h.tetraOf (truncFlip z) = h.tetraOf z := by
    rintro (d | e | e | e)
    · revert d
      show ∀ d : Fin (n * 36), _
      intro d
      by_cases hd : boundaryBridge v d = true
      · simp only [truncFlip, dif_pos hd]
        rfl
      · simp only [truncFlip, dif_neg hd]
        exact hrev d
    all_goals rfl
  have hnext : ∀ z, h.tetraOf (truncNext (isTruncatable_boundaryBridge h) z) = h.tetraOf z := by
    rintro (d | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩)
    · revert d
      show ∀ d : Fin (n * 36), _
      intro d
      by_cases hd : boundaryBridge v (turn n (turn n (reverse n d))) = true
      · rw [show truncNext (isTruncatable_boundaryBridge h) (TruncDart.old (C := stage v h) d) =
          .back ⟨turn n (turn n (reverse n d)), hd⟩ from dif_pos hd]
        exact (hrot _).trans ((hrot _).trans (hrev d))
      · rw [show truncNext (isTruncatable_boundaryBridge h) (TruncDart.old (C := stage v h) d) =
          .old (turn n (reverse n d)) from dif_neg hd]
        exact (hrot _).trans (hrev d)
    · rfl
    · exact hrev e
    · exact (hrot _).trans (hrot e)
  let g : Fin h.start.size → Fin n := fun x =>
    h.tetraOf ((truncEquiv (C := stage v h) (boundaryBridge v)).symm x)
  have key : g (truncEquiv (C := stage v h) (boundaryBridge v) u) =
      g (truncEquiv (C := stage v h) (boundaryBridge v) w) := by
    refine circleSetoid_le (r := Setoid.ker g) (fun x => ?_) (fun x => ?_) huw <;>
      obtain ⟨z, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective x
    · show g _ = g (h.start.rot _)
      rw [show h.start.rot (truncEquiv _ z) = _ from truncate_rot _ z]
      simp only [g, symm_apply_apply, hnext, hflip]
    · show g _ = g (h.start.flip _)
      rw [show h.start.flip (truncEquiv _ z) = _ from truncate_flip _ z]
      simp only [g, symm_apply_apply, hflip]
  simpa only [g, symm_apply_apply] using key

/-- The dart of the truncated tetrahedron from which a dart comes, and its place beside it. -/
def localDart : (stage v h).TruncDart (boundaryBridge v) → Dart ⊕ Dart × Fin 3
  | .old d => .inl (dartEquiv n d).2
  | .side e => .inr ((dartEquiv n e.1).2, 0)
  | .across e => .inr ((dartEquiv n e.1).2, 1)
  | .back e => .inr ((dartEquiv n e.1).2, 2)

/-- A dart is known by its tetrahedron and its place there. -/
theorem eq_of_localDart {u w : (stage v h).TruncDart (boundaryBridge v)}
    (ht : h.tetraOf u = h.tetraOf w) (hl : h.localDart u = h.localDart w) : u = w := by
  have hinj : ∀ a b : Fin (n * 36), (dartEquiv n a).1 = (dartEquiv n b).1 →
      (dartEquiv n a).2 = (dartEquiv n b).2 → a = b := fun a b h₁ h₂ =>
    (dartEquiv n).injective (Prod.ext h₁ h₂)
  rcases u with a | a | a | a <;> rcases w with b | b | b | b <;>
    simp [localDart] at hl <;>
    first
    | exact congrArg _ (hinj _ _ ht hl)
    | exact congrArg _ (Subtype.ext (hinj _ _ ht hl))

open scoped Classical in
/-- **The cells of the first stage weigh at most 108.** -/
theorem weight_cellDarts_start_le (d : Fin h.start.size) : weight (cellDarts d) ≤ 108 := by
  set te := truncEquiv (C := stage v h) (boundaryBridge v)
  set L : Finset Dart := Finset.univ.filter fun x => x.2.1 = x.2.2
  let g : Fin h.start.size → Dart ⊕ Dart × Fin 3 := fun x => h.localDart (te.symm x)
  have hinj : Set.InjOn g (cellDarts d : Set (Fin h.start.size)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_cellDarts] at hx hy
    refine te.symm.injective (h.eq_of_localDart (h.tetraOf_eq_of_cellSetoid ?_) hxy)
    exact (congrArg₂ (fun p q => h.start.cellSetoid p q) (te.apply_symm_apply x)
      (te.apply_symm_apply y)).mpr (Setoid.trans' _ (Setoid.symm' _ hx) hy)
  have hlong : ∀ e : {x : Fin (n * 36) // boundaryBridge v x = true},
      (dartEquiv n e.1).2 ∈ L := fun e =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h.isLong_of_boundaryBridge e.2⟩
  have hall : (cellDarts d).card ≤ 72 := by
    refine (Finset.card_le_card_of_injOn g (t := Finset.univ.disjSum (L ×ˢ Finset.univ))
      (fun x _ => ?_) hinj).trans (by
        simp only [Finset.card_disjSum, Finset.card_product, L, card_long]
        simp)
    rw [Finset.mem_coe]
    show h.localDart (te.symm x) ∈ _
    generalize te.symm x = u
    rcases u with a | e | e | e
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
    all_goals exact Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨hlong e, Finset.mem_univ _⟩)
  have hbridge : (bridgeDarts (cellDarts d)).card ≤ 12 := by
    refine (Finset.card_le_card_of_injOn g (t := L.disjSum ∅) (fun x hx => ?_)
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))).trans (by
        simp only [Finset.card_disjSum, L, card_long]
        simp)
    obtain ⟨-, hk, hkf⟩ := Finset.mem_filter.1 hx
    obtain ⟨u, rfl⟩ := te.surjective x
    rw [show h.start.kind (te u) = _ from truncate_kind _ u] at hk
    rw [show h.start.flip (te u) = _ from truncate_flip _ u,
      show h.start.kind (te _) = _ from truncate_kind _ _] at hkf
    rw [Finset.mem_coe]
    show h.localDart (te.symm (te u)) ∈ _
    rw [symm_apply_apply]
    clear hx
    rcases u with a | e | e | ⟨e, he⟩
    · revert a
      show ∀ a : Fin (n * 36), _
      intro a hk hkf
      refine Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      by_contra hl
      obtain ⟨b, -, hr, -⟩ := exists_matched_of_kind h (d := dartEquiv n a) hk
      obtain ⟨c, hc⟩ := exists_triangle_flip _ b hr hl
      have hb : ¬ boundaryBridge v a = true := fun hb => hl (h.isLong_of_boundaryBridge hb)
      simp only [truncFlip, dif_neg hb, truncKind] at hkf
      change kindOf v (dartEquiv n (reverse n a)) = .glued at hkf
      simp only [dartEquiv_lift, kindOf, hc] at hkf
      split at hkf <;> simp at hkf
    · simp [truncKind] at hk
    · simp [truncKind] at hk
    · simp only [truncKind] at hk
      exact absurd hk (by
        show kindOf v (dartEquiv n (turn n (turn n e))) ≠ .glued
        rw [kindOf_third_of_boundaryBridge h he]
        simp)
  simp only [weight]
  omega

/-- Along an old hexagon the rim is kept. -/
theorem next_tetraDart {i : Fin n} {x : Dart} {a : Fin 4} (hx : region x = .hexagon a) :
    h.start.next (h.tetraDart i x) =
      h.tetraDart i (TruncatedTetrahedron.rot (TruncatedTetrahedron.flip x)) := by
  set d : Fin (n * 36) := (dartEquiv n).symm (i, x) with hd
  have hb : ¬ boundaryBridge v (turn n (turn n (reverse n d))) = true := fun hb => by
    simp only [boundaryBridge, decide_eq_true_eq] at hb
    obtain ⟨h₁, h₂, -⟩ := hb
    simp only [dartEquiv_lift, hd, apply_symm_apply] at h₁ h₂
    have := (long_of_glued_glued h h₁ h₂).2
    have hr : ∀ y, TruncatedTetrahedron.rot (TruncatedTetrahedron.rot
        (TruncatedTetrahedron.rot y)) = y := rotFun_rotFun_rotFun
    simp [hr, region_rot_flip, hx] at this
  refine (show h.start.next (h.oldDart d) = _ from truncate_next _ _).trans ?_
  rw [show truncNext (isTruncatable_boundaryBridge h) (TruncDart.old (C := stage v h) d) =
    .old (turn n (reverse n d)) from dif_neg hb]
  exact congrArg h.oldDart ((dartEquiv n).injective (by
    simp [dartEquiv_lift, hd]))

/-- **No cell of the first stage is a prism.** -/
theorem not_isPrismCell_start (d : Fin h.start.size) : ¬ IsPrismCell d := by
  rintro ⟨W, hW⟩
  obtain ⟨a, b, -, -, -, -, -, hends, -, -⟩ := hW.exists_ends h.isSpherical_start
  obtain ⟨i, hi⟩ := h.exists_cellSetoid_tetraDart d
  choose x hx using fun c => (exists_region_eq c).2
  have hend : ∀ c : Fin 4, h.start.SameRegion a (h.tetraDart i (x c)) ∨
      h.start.SameRegion b (h.tetraDart i (x c)) := fun c => by
    refine (hends _).1 (hW.rot_mem_of_next_ne (mem_cellDarts.2
      (Setoid.trans' _ (Setoid.symm' _ hi) (h.cellSetoid_tetraDart i _))) ?_)
    have hreg : ∀ y : Dart, region (TruncatedTetrahedron.rot (TruncatedTetrahedron.flip y)) =
        region y := region_rot_flip
    rw [h.next_tetraDart (hx c), h.next_tetraDart (a := c) (by rw [hreg, hx]),
      h.next_tetraDart (a := c) (by rw [hreg, hreg, hx]),
      h.next_tetraDart (a := c) (by rw [hreg, hreg, hreg, hx])]
    intro e
    refine iterate_next_four_ne _ c (hx c) ?_
    have := congrArg (fun y => (dartEquiv n y).2) (TruncDart.old.inj
      ((truncEquiv (C := stage v h) (boundaryBridge v)).injective e))
    simpa [Function.iterate_succ_apply'] using this
  classical
  obtain ⟨c, c', hne, hcc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun c => decide (h.start.SameRegion a (h.tetraDart i (x c)))) (by simp)
  have hs : h.start.SameRegion (h.tetraDart i (x c)) (h.tetraDart i (x c')) := by
    simp only [decide_eq_decide] at hcc
    rcases hend c with h₁ | h₁
    · exact h₁.symm.trans (hcc.1 h₁)
    · rcases hend c' with h₂ | h₂
      · exact (hcc.2 h₂).symm.trans h₂
      · exact h₁.symm.trans h₂
  have hr : (stage v h).SameRegion ((dartEquiv n).symm (i, x c))
      ((dartEquiv n).symm (i, x c')) :=
    Quotient.exact (Sum.inl.inj ((sameRegion_truncate_iff (isTruncatable_boundaryBridge h)
      (u := .old ((dartEquiv n).symm (i, x c))) (w := .old ((dartEquiv n).symm (i, x c')))).1 hs))
  have := (region_of_sameRegion h hr).2
  simp only [apply_symm_apply, hx, Region.hexagon.injEq] at this
  exact hne this.symm

/-- **The first stage is small.** -/
theorem isSmallStage_start : h.start.IsSmallStage where
  weight_le d _ := (h.weight_cellDarts_start_le d).trans (by norm_num)

/-- **The potential of the first stage is linear in the number of tetrahedra.** -/
theorem stagePotential_start_le : h.start.stagePotential ≤ n * potentialBase ^ (256 ^ 6) := by
  refine (stagePotential_le_card_mul fun d _ =>
    (h.weight_cellDarts_start_le d).trans (by norm_num)).trans (Nat.mul_le_mul_right _ ?_)
  choose i hi using h.exists_cellSetoid_tetraDart
  refine (Finset.card_le_card_of_injOn i (fun x _ => Finset.mem_univ (i x)) fun x hx y hy e => ?_
    ).trans (Finset.card_fin n).le
  exact eq_of_mem_coreCells hx hy (Setoid.trans' _ (Setoid.symm' _ (hi x)) (e ▸ hi y))

end IsStageData

end NormalSurfaces.Knottedness
