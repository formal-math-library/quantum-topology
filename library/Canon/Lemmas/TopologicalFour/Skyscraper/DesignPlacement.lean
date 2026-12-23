/-
The tori of a design, placed so that they become small.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignHoles
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Small placements of the tori of a design

A placement gives each node of the tree a homeomorphism of the space, that of a node agreeing
with that of the node above outside the torus of the node.  It moves the tori to a new tree of
tori with the same patterns.  If placements which change only late stages can make some stage as
small as one likes, then one placement makes the tori of all late stages small, whatever the
intervals of the nodes.

* `TopologicalFour.Skyscraper.IsPlacement`: the condition on a placement.
* `TopologicalFour.Skyscraper.IsPlacement.isTorusTree`: the moved tori form a tree of tori.
* `TopologicalFour.Skyscraper.exists_isPlacement_small`: the small placement.
-/

open Set Filter Metric Topology

namespace TopologicalFour.Skyscraper

universe u

variable {X : Type*} [TopologicalSpace X] {S : ℕ → Type u} {par : ∀ n, S n → DesignNode S n}
  {tor A : ∀ n, S n → Set X}

/-- The homeomorphism of a node agrees with that of the node above outside the torus of the node,
and that of the root is supported anywhere. -/
def IsPlacement (par : ∀ n, S n → DesignNode S n) (tor : ∀ n, S n → Set X)
    (E : ∀ n, DesignNode S n → X ≃ₜ X) : Prop :=
  ∀ n k s, EqOn (E (n + 1) (k, s)) (E n (par n k)) (tor n k)ᶜ

/-- The tori moved by a placement. -/
def placedTorus (par : ∀ n, S n → DesignNode S n) (E : ∀ n, DesignNode S n → X ≃ₜ X)
    (tor : ∀ n, S n → Set X) (n : ℕ) (k : S n) : Set X :=
  E n (par n k) '' tor n k

namespace IsPlacement

variable {E : ∀ n, DesignNode S n → X ≃ₜ X} (hE : IsPlacement par tor E)

include hE

/-- The torus of a node is moved alike by its placement and by that of the node above. -/
theorem image_eq (n : ℕ) (k : S n) (s : Bool) :
    E (n + 1) (k, s) '' tor n k = placedTorus par E tor n k :=
  compl_injective (by
    rw [placedTorus, ← image_compl_eq (E n (par n k)).bijective, ← (hE n k s).image_eq,
      image_compl_eq (E (n + 1) (k, s)).bijective])

/-- The torus of a node in the moved tree is the image of its torus. -/
theorem nodeTorus_placedTorus : ∀ n v,
    nodeTorus (placedTorus par E tor) n v = E n v '' nodeTorus tor n v
  | 0, v => by simp [nodeTorus]
  | n + 1, (k, s) => (image_eq hE n k s).symm

/-- The moved tori form a tree of tori. -/
theorem isTorusTree (ht : IsTorusTree par tor A) :
    IsTorusTree par (placedTorus par E tor) fun n k => E n (par n k) '' A n k where
  subset n k := by rw [hE.nodeTorus_placedTorus]; exact image_mono (ht.subset n k)
  disc_subset n k := by rw [hE.nodeTorus_placedTorus]; exact image_mono (ht.disc_subset n k)
  disjoint n k k' hne hp := by
    simp only [placedTorus, ← hp]
    exact (ht.disjoint n k k' hne hp).image (E n (par n k)).injective.injOn
      (subset_univ _) (subset_univ _)

end IsPlacement

/-- The placement cut off after stage `N`: later nodes copy the node above. -/
def truncatePlacement (par : ∀ n, S n → DesignNode S n) (N : ℕ)
    (E : ∀ n, DesignNode S n → X ≃ₜ X) : ∀ n, DesignNode S n → X ≃ₜ X
  | 0, v => E 0 v
  | n + 1, v => if n < N then E (n + 1) v else truncatePlacement par N E n (par n v.1)

theorem truncatePlacement_of_le {N : ℕ} (E : ∀ n, DesignNode S n → X ≃ₜ X) :
    ∀ {n}, n ≤ N → ∀ v, truncatePlacement par N E n v = E n v
  | 0, _, _ => rfl
  | _ + 1, h, _ => if_pos (Nat.lt_of_succ_le h)

theorem truncatePlacement_succ {N n : ℕ} (E : ∀ n, DesignNode S n → X ≃ₜ X) (h : N ≤ n) (k : S n)
    (s : Bool) : truncatePlacement par N E (n + 1) (k, s) =
      truncatePlacement par N E n (par n k) :=
  if_neg h.not_gt

theorem IsPlacement.truncate {E : ∀ n, DesignNode S n → X ≃ₜ X} (hE : IsPlacement par tor E)
    (N : ℕ) : IsPlacement par tor (truncatePlacement par N E) := fun n k s => by
  rcases lt_or_ge n N with h | h
  · have e := truncatePlacement_of_le (par := par) E (show n + 1 ≤ N from h) (k, s)
    rw [e, truncatePlacement_of_le E h.le]
    exact hE n k s
  · rw [truncatePlacement_succ E h]
    exact eqOn_refl _ _

/-- The tree of moved tori decreases. -/
theorem IsPlacement.exists_placedTorus_subset {E : ∀ n, DesignNode S n → X ≃ₜ X}
    (hE : IsPlacement par tor E) (ht : IsTorusTree par tor A) {m n : ℕ} (hmn : m ≤ n) (k : S n) :
    ∃ j : S m, placedTorus par E tor n k ⊆ placedTorus par E tor m j := by
  induction hmn with
  | refl => exact ⟨k, subset_rfl⟩
  | step _ ih =>
    obtain ⟨j, hj⟩ := ih (par _ k).1
    exact ⟨j, ((hE.isTorusTree ht).subset _ k).trans hj⟩

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] {torY : ∀ n, S n → Set Y}
  [∀ n, Finite (S n)]

/-- One more round of shrinking: a placement cut off after stage `N` can be changed after that
stage so that some later stage has moved tori smaller than `ε`. -/
theorem exists_placement_step
    (hshrink : ∀ M, ∀ ε > 0, ∃ N, M ≤ N ∧ ∃ E, IsPlacement par torY E ∧
      (∀ m < M, ∀ v, E m v = Homeomorph.refl Y) ∧
      ∀ k, diam (placedTorus par E torY N k) < ε)
    {B : ∀ n, DesignNode S n → Y ≃ₜ Y} {N : ℕ} (hB : IsPlacement par torY B)
    (hBN : ∀ n ≥ N, ∀ k s, B (n + 1) (k, s) = B n (par n k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B' N', N < N' ∧ IsPlacement par torY B' ∧
      (∀ n ≥ N', ∀ k s, B' (n + 1) (k, s) = B' n (par n k)) ∧
      (∀ n ≤ N, ∀ v, B' n v = B n v) ∧ ∀ k, diam (placedTorus par B' torY N' k) < ε := by
  have hδ : ∀ w, ∃ δ > 0, ∀ x y, dist x y < δ → dist (B N w x) (B N w y) < ε / 2 := fun w =>
    (Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (B N w).continuous) (ε / 2) (half_pos hε)).imp
      fun δ h => ⟨h.1, fun x y => @h.2 x y⟩
  obtain ⟨δ, hδ0, hmod⟩ : ∃ δ > 0, ∀ w x y, dist x y < δ → dist (B N w x) (B N w y) < ε / 2 := by
    choose δ hδ0 hδ using hδ
    obtain ⟨d, hd, hd0⟩ := ((eventually_all.2 fun w => eventually_lt_nhds (hδ0 w)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨d, hd0, fun w x y h => hδ w x y (h.trans (hd w))⟩
  obtain ⟨N', hNN', E, hE, hEid, hEsmall⟩ := hshrink (N + 1) δ hδ0
  have hanc : ∀ n ≥ N, ∀ v, ∃ w, B n v = B N w := fun n hn => by
    induction hn with
    | refl => exact fun v => ⟨v, rfl⟩
    | step h ih =>
      rintro ⟨k, s⟩
      rw [hBN _ h k s]
      exact ih _
  set T := truncatePlacement par N' E with hT
  have hTid : ∀ n ≤ N, ∀ v, T n v = Homeomorph.refl Y := fun n hn v => by
    rw [hT, truncatePlacement_of_le E (hn.trans ((Nat.le_succ N).trans hNN')),
      hEid n (Nat.lt_succ_of_le hn)]
  refine ⟨fun n v => (T n v).trans (B n v), N', hNN', fun n k s x hx => ?_, fun n hn k s => ?_,
    fun n hn v => ?_, fun k => ?_⟩
  · simp only [Homeomorph.trans_apply, hE.truncate N' n k s hx, hT]
    rcases lt_or_ge n N with h | h
    · rw [← hT, hTid n h.le]
      exact hB n k s hx
    · rw [hBN n h k s]
  · have hNn : N ≤ n := (Nat.le_succ N).trans (hNN'.trans hn)
    simp only [hT, truncatePlacement_succ E hn, hBN n hNn k s]
  · simp only [hTid n hn v]
    exact Homeomorph.ext fun x => rfl
  · obtain ⟨w, hw⟩ := hanc N' ((Nat.le_succ N).trans hNN') (par N' k)
    refine (diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Homeomorph.trans_apply, hw, hT, truncatePlacement_of_le E le_rfl]
    exact (hmod w _ _ ((dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)).trans_lt (hEsmall k))).le

/-- **Small placements.**  If placements that are the identity up to any given stage can make some
later stage as small as one likes, then there is a placement for which the moved tori of late
stages are small. -/
theorem exists_isPlacement_small {AY : ∀ n, S n → Set Y} (ht : IsTorusTree par torY AY)
    (hshrink : ∀ M, ∀ ε > 0, ∃ N, M ≤ N ∧ ∃ E, IsPlacement par torY E ∧
      (∀ m < M, ∀ v, E m v = Homeomorph.refl Y) ∧
      ∀ k, diam (placedTorus par E torY N k) < ε) :
    ∃ E, IsPlacement par torY E ∧ (∀ v, E 0 v = Homeomorph.refl Y) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ v, diam (nodeTorus (placedTorus par E torY) n v) < δ := by
  let St := { p : (∀ n, DesignNode S n → Y ≃ₜ Y) × ℕ //
    IsPlacement par torY p.1 ∧ ∀ n ≥ p.2, ∀ k s, p.1 (n + 1) (k, s) = p.1 n (par n k) }
  choose B' N' hlt hB' hstab hkeep hsmall using fun (j : ℕ) (p : St) =>
    exists_placement_step hshrink p.2.1 p.2.2 (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
  let st : ℕ → St := fun j => Nat.rec
    ⟨(fun _ _ => Homeomorph.refl Y, 0), fun _ _ _ => eqOn_refl _ _, fun _ _ _ _ => rfl⟩
    (fun j p => ⟨(B' j p, N' j p), hB' j p, hstab j p⟩) j
  have hN : StrictMono fun j => (st j).1.2 := strictMono_nat_of_lt_succ fun j => hlt j (st j)
  have hstable : ∀ i j, i ≤ j → ∀ n ≤ (st i).1.2, ∀ v, (st j).1.1 n v = (st i).1.1 n v := by
    intro i j hij
    induction hij with
    | refl => exact fun n _ v => rfl
    | @step m hm ih =>
      intro n hn v
      rw [show (st (m + 1)).1.1 n v = _ from hkeep m (st m) n (hn.trans (hN.monotone hm)) v]
      exact ih n hn v
  set E : ∀ n, DesignNode S n → Y ≃ₜ Y := fun n v => (st n).1.1 n v with hEdef
  have hEst : ∀ i n, n ≤ (st i).1.2 → ∀ v, E n v = (st i).1.1 n v := fun i n hn v => by
    rcases le_total i n with h | h
    · exact hstable i n h n hn v
    · exact (hstable n i h n hN.le_apply v).symm
  have hE : IsPlacement par torY E := fun n k s => by
    have e₁ := hEst (n + 1) (n + 1) hN.le_apply (k, s)
    have e₂ := hEst (n + 1) n (n.le_succ.trans hN.le_apply) (par n k)
    rw [e₁, e₂]
    exact (st (n + 1)).2.1 n k s
  refine ⟨E, hE, fun v => rfl, fun δ hδ => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_gt_atTop ((st (j + 1)).1.2)] with n hn
  cases n with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n =>
  rintro ⟨k, s⟩
  obtain ⟨i, hi⟩ := hE.exists_placedTorus_subset ht (Nat.le_of_lt_succ hn) k
  refine ((diam_mono hi (Bornology.IsBounded.all _)).trans_lt ?_).trans hj
  rw [placedTorus, hEst (j + 1) _ le_rfl]
  exact hsmall j (st j) i

end TopologicalFour.Skyscraper
