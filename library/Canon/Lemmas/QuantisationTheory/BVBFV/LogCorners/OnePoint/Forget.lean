/-
Forgetting the last point in coordinates adapted to trees of clusters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Tree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators

/-!
# Forgetting the last point of a tree

A tree on `m + 1` points can forget the last point when this point is the axis only of nodes whose
other points form a node or a single point.  The nodes left are the sets of two or more old points
which are nodes, or become one with the last point, and they keep their axes.  In coordinates
forgetting the point drops its coordinates and multiplies the relative scales of two nodes with
the same old points, of which there is at most one pair.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterTree.IsForgettable`: the condition.
* `QuantisationTheory.BVBFV.ClusterTree.forget`: the tree left.
* `QuantisationTheory.BVBFV.ClusterTree.forgetCoords`: the map of coordinates.

## Main results

* `QuantisationTheory.BVBFV.ClusterTree.position_forgetCoords`: positions are forgotten.
* `QuantisationTheory.BVBFV.ClusterTree.forgetCoords_cases`: the two forms of the map.
* `QuantisationTheory.BVBFV.ClusterTree.exists_fibre`: every node forgets to a node or a point.
-/

open scoped ContDiff
open Finset

noncomputable section

namespace QuantisationTheory.BVBFV

namespace ClusterTree

variable {n m : ℕ} (T : ClusterTree n (m + 1))

/-- The old points `S` as points of the larger configuration. -/
abbrev oldPoints (S : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  S.map Fin.castSuccEmb

theorem last_notMem_oldPoints (S : Finset (Fin m)) : Fin.last m ∉ oldPoints S := by
  simp [oldPoints]

theorem castSucc_mem_oldPoints {S : Finset (Fin m)} {i : Fin m} :
    i.castSucc ∈ oldPoints S ↔ i ∈ S := by
  simp [oldPoints]

/-- The last point is the axis only of nodes whose old points form a node or one point. -/
def IsForgettable : Prop :=
  ∀ W : T.Node, T.axisPoint W = Fin.last m →
    W.1.erase (Fin.last m) ∈ T.nodes ∨ W.1.card = 2

/-- The nodes left by forgetting the last point. -/
def forgetNodes : Finset (Finset (Fin m)) :=
  univ.filter fun S => 1 < S.card ∧
    (oldPoints S ∈ T.nodes ∨ insert (Fin.last m) (oldPoints S) ∈ T.nodes)

theorem mem_forgetNodes {S : Finset (Fin m)} : S ∈ T.forgetNodes ↔ 1 < S.card ∧
    (oldPoints S ∈ T.nodes ∨ insert (Fin.last m) (oldPoints S) ∈ T.nodes) := by
  simp [forgetNodes]

/-- The smallest node whose old points are those of a node left. -/
def lift (S : {S // S ∈ T.forgetNodes}) : T.Node :=
  if h : oldPoints S.1 ∈ T.nodes then ⟨_, h⟩
  else ⟨_, ((T.mem_forgetNodes.1 S.2).2).resolve_left h⟩

theorem lift_eq (S : {S // S ∈ T.forgetNodes}) : (T.lift S).1 = oldPoints S.1 ∨
    (T.lift S).1 = insert (Fin.last m) (oldPoints S.1) ∧ oldPoints S.1 ∉ T.nodes := by
  rw [lift]
  split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr ⟨rfl, h⟩

theorem castSucc_mem_lift {S : {S // S ∈ T.forgetNodes}} {i : Fin m} :
    i.castSucc ∈ (T.lift S).1 ↔ i ∈ S.1 := by
  rcases T.lift_eq S with h | ⟨h, -⟩ <;> simp [h, Fin.castSucc_ne_last]

theorem erase_lift (S : {S // S ∈ T.forgetNodes}) :
    (T.lift S).1.erase (Fin.last m) = oldPoints S.1 := by
  rcases T.lift_eq S with h | ⟨h, -⟩
  · rw [h, erase_eq_of_notMem (last_notMem_oldPoints _)]
  · rw [h, erase_insert (last_notMem_oldPoints _)]

theorem lift_subset {S U : {S // S ∈ T.forgetNodes}} {W : T.Node}
    (hW : W.1.erase (Fin.last m) = oldPoints U.1) (h : S.1 ⊆ U.1) : (T.lift S).1 ⊆ W.1 := by
  have hold : oldPoints S.1 ⊆ W.1 :=
    (map_subset_map.2 h).trans (by rw [← oldPoints, ← hW]; exact erase_subset _ _)
  rcases T.lift_eq S with e | ⟨e, hnot⟩
  · rw [e]
    exact hold
  · rcases T.laminar _ (T.lift S).2 W.1 W.2 with hs | hs | hs
    · exact hs
    · rw [e] at hs ⊢
      refine insert_subset ?_ hold
      by_contra hlast
      refine hnot ?_
      have : W.1 = oldPoints S.1 := subset_antisymm
        (fun x hx => (mem_insert.1 (hs hx)).resolve_left fun hxl => hlast (hxl ▸ hx)) hold
      exact this ▸ W.2
    · obtain ⟨i, hi⟩ := card_pos.1 (zero_lt_one.trans (T.mem_forgetNodes.1 S.2).1)
      have := disjoint_left.1 hs (T.castSucc_mem_lift.2 hi)
      exact absurd (hold (castSucc_mem_oldPoints.2 hi)) this

theorem subset_of_lift_subset {S : {S // S ∈ T.forgetNodes}} {U : Finset (Fin m)} {W : T.Node}
    (hW : W.1.erase (Fin.last m) = oldPoints U) (h : (T.lift S).1 ⊆ W.1) : S.1 ⊆ U :=
  fun i hi => castSucc_mem_oldPoints.1
    (hW ▸ mem_erase.2 ⟨Fin.castSucc_ne_last i, h (T.castSucc_mem_lift.2 hi)⟩)

theorem lift_ssubset {S U : {S // S ∈ T.forgetNodes}} (h : S.1 ⊂ U.1) :
    (T.lift S).1 ⊂ (T.lift U).1 :=
  (T.lift_subset (T.erase_lift U) h.subset).ssubset_of_ne fun e =>
    h.not_subset (T.subset_of_lift_subset (T.erase_lift S) e.ge)

theorem exists_lt_lift_axisPoint (hT : T.IsForgettable) (S : {S // S ∈ T.forgetNodes}) :
    ∃ j : Fin m, j.castSucc = T.axisPoint (T.lift S) := by
  refine Fin.exists_castSucc_eq.2 fun h => ?_
  have hmem := T.axisPoint_mem (T.lift S)
  rw [h] at hmem
  rcases T.lift_eq S with e | ⟨e, hnot⟩
  · exact last_notMem_oldPoints _ (e ▸ hmem)
  · rcases hT _ h with h' | h'
    · exact hnot (T.erase_lift S ▸ h')
    · rw [e, card_insert_of_notMem (last_notMem_oldPoints _), card_map] at h'
      have := (T.mem_forgetNodes.1 S.2).1
      omega

/-- **The tree left by forgetting the last point.** -/
def forget (hT : T.IsForgettable) : ClusterTree n m where
  nodes := T.forgetNodes
  one_lt_card := fun S hS => (T.mem_forgetNodes.1 hS).1
  laminar := fun S hS U hU => by
    rcases T.laminar _ (T.lift ⟨S, hS⟩).2 _ (T.lift ⟨U, hU⟩).2 with h | h | h
    · exact Or.inl (T.subset_of_lift_subset (T.erase_lift ⟨U, hU⟩) h)
    · exact Or.inr (Or.inl (T.subset_of_lift_subset (T.erase_lift ⟨S, hS⟩) h))
    · exact Or.inr (Or.inr (disjoint_left.2 fun i hi hi' => disjoint_left.1 h
        (T.castSucc_mem_lift (S := ⟨S, hS⟩).2 hi) (T.castSucc_mem_lift (S := ⟨U, hU⟩).2 hi')))
  axisPoint := fun S => (T.exists_lt_lift_axisPoint hT S).choose
  axisComp := fun S => T.axisComp (T.lift S)
  axisSign := fun S => T.axisSign (T.lift S)
  axisSign_sq := fun S => T.axisSign_sq _
  axisPoint_mem := fun S => T.castSucc_mem_lift.1
    ((T.exists_lt_lift_axisPoint hT S).choose_spec.symm ▸ T.axisPoint_mem _)
  axisPoint_not_le := fun S => by
    obtain ⟨l, hl, hlt⟩ := T.axisPoint_not_le (T.lift S)
    obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.2
      (fun e => (Fin.le_last (T.axisPoint (T.lift S))).not_gt (e ▸ hlt))
    exact ⟨l', T.castSucc_mem_lift.1 hl,
      Fin.castSucc_lt_castSucc_iff.1 ((T.exists_lt_lift_axisPoint hT S).choose_spec.symm ▸ hlt)⟩
  axisPoint_le := fun S U hU hUS hj l hl => by
    have hspec := (T.exists_lt_lift_axisPoint hT S).choose_spec
    have h := T.axisPoint_le (T.lift S) _ (T.lift ⟨U, hU⟩).2
      (T.lift_ssubset (S := ⟨U, hU⟩) hUS) (hspec ▸ T.castSucc_mem_lift.2 hj) l.castSucc
      (T.castSucc_mem_lift.2 hl)
    rw [← hspec] at h
    exact Fin.castSucc_le_castSucc_iff.1 h

variable {T} (hT : T.IsForgettable)

theorem castSucc_forget_axisPoint (S : (T.forget hT).Node) :
    ((T.forget hT).axisPoint S).castSucc = T.axisPoint (T.lift S) :=
  (T.exists_lt_lift_axisPoint hT S).choose_spec

theorem castSucc_lead (S : (T.forget hT).Node) :
    ((T.forget hT).lead S).castSucc = T.lead (T.lift S) := by
  refine le_antisymm ?_ (T.lead_le _ (T.castSucc_mem_lift.2 ((T.forget hT).lead_mem S)))
  rcases Fin.eq_castSucc_or_eq_last (T.lead (T.lift S)) with ⟨j, hj⟩ | hl
  · rw [hj, Fin.castSucc_le_castSucc_iff]
    exact (T.forget hT).lead_le S (T.castSucc_mem_lift.1 (hj ▸ T.lead_mem _))
  · rw [hl]
    exact Fin.le_last _

/-- A child in the tree left is a child of the lift of its node. -/
theorem isChild_lift {S : (T.forget hT).Node} {i : Fin m} (h : (T.forget hT).IsChild S i) :
    T.IsChild (T.lift S) i.castSucc := by
  refine ⟨T.castSucc_mem_lift.2 h.1, fun e => h.2.1 (Fin.castSucc_injective _
    (e.trans (castSucc_lead hT S).symm)), fun W hW hiW => ?_⟩
  set U : Finset (Fin m) := univ.filter fun l => l.castSucc ∈ W.1
  have hU : W.1.erase (Fin.last m) = oldPoints U := by
    ext x
    rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl
    · simp [U, oldPoints, Fin.castSucc_ne_last]
    · simp [oldPoints, Fin.castSucc_ne_last]
  by_cases hc : 1 < U.card
  · have hmem : U ∈ T.forgetNodes := by
      refine T.mem_forgetNodes.2 ⟨hc, ?_⟩
      by_cases hl : Fin.last m ∈ W.1
      · exact Or.inr (by rw [← hU, insert_erase hl]; exact W.2)
      · exact Or.inl (by rw [← hU, erase_eq_of_notMem hl]; exact W.2)
    have hsub : U ⊆ S.1 := fun l hl => T.castSucc_mem_lift.1 (hW.subset (mem_filter.1 hl).2)
    have hne : U ≠ S.1 := fun e => by
      rcases T.lift_eq S with hS | ⟨hS, hnot⟩
      · exact hW.not_subset (hS ▸ (e ▸ hU ▸ erase_subset _ _))
      · refine hW.not_subset (hS ▸ insert_subset ?_ (e ▸ hU ▸ erase_subset _ _))
        by_contra hl
        refine hnot ?_
        rw [← e, ← hU, erase_eq_of_notMem hl]
        exact W.2
    have hlead := h.2.2 ⟨U, hmem⟩ (hsub.ssubset_of_ne hne) (mem_filter.2 ⟨mem_univ _, hiW⟩)
    refine le_antisymm (T.lead_le W hiW) ?_
    rcases Fin.eq_castSucc_or_eq_last (T.lead W) with ⟨j, hj⟩ | hl
    · rw [hj, Fin.castSucc_le_castSucc_iff, ← hlead]
      exact (T.forget hT).lead_le ⟨U, hmem⟩ (mem_filter.2 ⟨mem_univ _, hj ▸ T.lead_mem W⟩)
    · exact hl ▸ Fin.le_last _
  · refine le_antisymm (T.lead_le W hiW) ?_
    rcases Fin.eq_castSucc_or_eq_last (T.lead W) with ⟨j, hj⟩ | hl
    · have hji : j = i := card_le_one.1 (not_lt.1 hc) j
        (mem_filter.2 ⟨mem_univ _, hj ▸ T.lead_mem W⟩) i (mem_filter.2 ⟨mem_univ _, hiW⟩)
      rw [hj, hji]
    · exact hl ▸ Fin.le_last _

/-- A point which is a child of no node left is a child of no node. -/
theorem parent_castSucc_eq_none {i : Fin m} (h : (T.forget hT).parent i = none) :
    T.parent i.castSucc = none := by
  by_contra hne
  obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hne
  have hc := parent_eq_some.1 hW
  obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.2
    (fun e => (Fin.le_last i.castSucc).not_gt (e ▸ lead_lt hW))
  set U : Finset (Fin m) := univ.filter fun l => l.castSucc ∈ W.1
  have hU : W.1.erase (Fin.last m) = oldPoints U := by
    ext x
    rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl
    · simp [U, oldPoints, Fin.castSucc_ne_last]
    · simp [oldPoints, Fin.castSucc_ne_last]
  have hli : l ≠ i := fun e => hc.2.1 (by rw [← hl, e])
  have hlU : l ∈ U := mem_filter.2 ⟨mem_univ _, hl ▸ T.lead_mem W⟩
  have hiU : i ∈ U := mem_filter.2 ⟨mem_univ _, hc.1⟩
  have hmem : U ∈ T.forgetNodes := by
    refine T.mem_forgetNodes.2 ⟨Finset.one_lt_card.2 ⟨l, hlU, i, hiU, hli⟩, ?_⟩
    by_cases hl' : Fin.last m ∈ W.1
    · exact Or.inr (by rw [← hU, insert_erase hl']; exact W.2)
    · exact Or.inl (by rw [← hU, erase_eq_of_notMem hl']; exact W.2)
  have hlead : (T.forget hT).lead ⟨U, hmem⟩ ≠ i := fun e => by
    have h1 := (T.forget hT).lead_le ⟨U, hmem⟩ hlU
    rw [e, ← Fin.castSucc_le_castSucc_iff, hl] at h1
    exact h1.not_gt (lead_lt hW)
  obtain ⟨P, hP, -⟩ := exists_isChild (S := (⟨U, hmem⟩ : (T.forget hT).Node)) hiU hlead.symm
  rw [parent_eq_some.2 hP] at h
  exact Option.some_ne_none P h

variable (T)

open Classical in
/-- The product of the relative scales of the nodes with given old points. -/
def fibreProduct (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (S : Finset (Fin m)) : ℝ :=
  ∏ W ∈ univ.filter (fun W : T.Node => W.1.erase (Fin.last m) = oldPoints S), T.relScale q W

open Classical in
/-- **Forgetting the last point in coordinates.** -/
def forgetCoords (hT : T.IsForgettable) (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  if h : ∃ S : (T.forget hT).Node, (T.forget hT).axisPoint S = i then
    q i.castSucc + (T.fibreProduct q h.choose.1 - q i.castSucc ((T.forget hT).axisComp h.choose)) •
      EuclideanSpace.single ((T.forget hT).axisComp h.choose) 1
  else q i.castSucc

variable {T}

theorem forgetCoords_axisPoint (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (S : (T.forget hT).Node) : T.forgetCoords hT q ((T.forget hT).axisPoint S) =
      q ((T.forget hT).axisPoint S).castSucc + (T.fibreProduct q S.1 -
        q ((T.forget hT).axisPoint S).castSucc ((T.forget hT).axisComp S)) •
          EuclideanSpace.single ((T.forget hT).axisComp S) 1 := by
  classical
  have h : ∃ U : (T.forget hT).Node, (T.forget hT).axisPoint U = (T.forget hT).axisPoint S :=
    ⟨S, rfl⟩
  rw [forgetCoords, dif_pos h, axisPoint_injective h.choose_spec]

theorem relScale_forgetCoords (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (S : (T.forget hT).Node) :
    (T.forget hT).relScale (T.forgetCoords hT q) S = T.fibreProduct q S.1 := by
  rw [relScale, forgetCoords_axisPoint]
  simp

variable (T)

/-- Every node has as old points one point or a node left. -/
theorem exists_fibre (W : T.Node) :
    (W.1.erase (Fin.last m)).card = 1 ∨
      ∃ S ∈ T.forgetNodes, W.1.erase (Fin.last m) = oldPoints S := by
  classical
  set U : Finset (Fin m) := univ.filter fun l => l.castSucc ∈ W.1
  have hU : W.1.erase (Fin.last m) = oldPoints U := by
    ext x
    rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl
    · simp [U, oldPoints, Fin.castSucc_ne_last]
    · simp [oldPoints, Fin.castSucc_ne_last]
  have h1 := T.one_lt_card W.1 W.2
  have h2 := pred_card_le_card_erase (a := Fin.last m) (s := W.1)
  by_cases hc : 1 < U.card
  · refine Or.inr ⟨U, T.mem_forgetNodes.2 ⟨hc, ?_⟩, hU⟩
    by_cases hl : Fin.last m ∈ W.1
    · exact Or.inr (by rw [← hU, insert_erase hl]; exact W.2)
    · exact Or.inl (by rw [← hU, erase_eq_of_notMem hl]; exact W.2)
  · left
    rw [hU, card_map] at h2 ⊢
    omega

variable {T}

/-- The scale of a node left is that of its lift. -/
theorem scale_forgetCoords (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (S : (T.forget hT).Node) :
    (T.forget hT).scale (T.forgetCoords hT q) S = T.scale q (T.lift S) := by
  classical
  simp only [scale, relScale_forgetCoords, fibreProduct]
  rw [← prod_biUnion]
  · refine prod_congr (ext fun W => ?_) fun _ _ => rfl
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨U, hSU, hW⟩
      exact T.lift_subset hW hSU
    · intro hW
      rcases T.exists_fibre W with h | ⟨U, hU, hWU⟩
      · exfalso
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 ((T.forget hT).one_lt_card _ S.2)
        refine hij (Fin.castSucc_injective _ (card_le_one.1 h.le _ ?_ _ ?_))
        exacts [mem_erase.2 ⟨Fin.castSucc_ne_last i, hW (T.castSucc_mem_lift.2 hi)⟩,
          mem_erase.2 ⟨Fin.castSucc_ne_last j, hW (T.castSucc_mem_lift.2 hj)⟩]
      · exact ⟨⟨U, hU⟩, T.subset_of_lift_subset hWU hW, hWU⟩
  · intro U _ U' _ hne
    refine disjoint_left.2 fun W hW hW' => hne (Subtype.ext ?_)
    exact map_injective _ ((mem_filter.1 hW).2.symm.trans (mem_filter.1 hW').2)

/-- **Forgetting the coordinates forgets the point.** -/
theorem position_forgetCoords (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (T.forget hT).position (T.forgetCoords hT q) i = T.position q i.castSucc := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hp : (T.forget hT).parent i with _ | S
    · rw [(T.forget hT).position_of_none hp, T.position_of_none (parent_castSucc_eq_none hT hp),
        forgetCoords, dif_neg]
      rintro ⟨S, rfl⟩
      rw [(T.forget hT).parent_axisPoint S] at hp
      exact Option.some_ne_none S hp
    · have hc := parent_eq_some.1 hp
      rw [(T.forget hT).position_of_some hp,
        T.position_of_some (parent_eq_some.2 (isChild_lift hT hc)), ih _ (lead_lt hp),
        castSucc_lead, scale_forgetCoords]
      congr 2
      by_cases hj : i = (T.forget hT).axisPoint S
      · subst hj
        rw [castSucc_forget_axisPoint, direction, if_pos rfl, direction, if_pos rfl,
          forgetCoords_axisPoint, castSucc_forget_axisPoint]
        simp only [forget, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_pos, smul_eq_mul,
          mul_one]
        module
      · have hj' : i.castSucc ≠ T.axisPoint (T.lift S) := fun e =>
          hj (Fin.castSucc_injective _ (e.trans (castSucc_forget_axisPoint hT S).symm))
        rw [direction, if_neg hj, direction, if_neg hj', forgetCoords, dif_neg]
        rintro ⟨U, rfl⟩
        exact hj (congrArg _ ((parent_axisPoint U).symm.trans hp |> Option.some.inj))

variable (T)

@[fun_prop]
theorem contDiff_forgetCoords (hT : T.IsForgettable) :
    ContDiff ℝ ∞ (T.forgetCoords hT) := by
  refine contDiff_pi.2 fun i => ?_
  have h : ContDiff ℝ ∞ fun q : Fin (m + 1) → EuclideanSpace ℝ (Fin n) => q i.castSucc :=
    contDiff_apply ℝ _ _
  unfold forgetCoords
  split_ifs with hex
  · exact h.add (((contDiff_prod fun W _ => T.contDiff_relScale W).sub
      (contDiff_euclidean.1 h _)).smul contDiff_const)
  · exact h

/-- The node with the same old points as another is the latter with the last point. -/
theorem eq_insert_of_erase_eq {W W' : T.Node} (hne : W ≠ W')
    (h : W.1.erase (Fin.last m) = W'.1.erase (Fin.last m)) :
    Fin.last m ∈ W.1 ∧ Fin.last m ∉ W'.1 ∨ Fin.last m ∈ W'.1 ∧ Fin.last m ∉ W.1 := by
  by_cases h1 : Fin.last m ∈ W.1 <;> by_cases h2 : Fin.last m ∈ W'.1
  · exact absurd (Subtype.ext (by rw [← insert_erase h1, h, insert_erase h2])) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact absurd (Subtype.ext
      (by rw [← erase_eq_of_notMem h1, h, erase_eq_of_notMem h2])) hne

/-- A node and the node of the same points with the last one: the axis of the latter is the last
point. -/
theorem axisPoint_eq_last {C W : T.Node} (h : W.1 = insert (Fin.last m) C.1)
    (hC : Fin.last m ∉ C.1) : T.axisPoint W = Fin.last m := by
  have hss : C.1 ⊂ W.1 := h ▸ ssubset_insert hC
  have hj := T.axisPoint_mem W
  rw [h] at hj
  refine (mem_insert.1 hj).resolve_right fun hjC => ?_
  have h1 := (T.isChild_axisPoint W).2.2 C hss hjC
  refine T.lead_ne_axisPoint W (le_antisymm (T.lead_le W (T.axisPoint_mem W)) ?_)
  rw [← h1]
  refine T.lead_le C ?_
  have h2 := T.lead_mem W
  rw [h] at h2
  refine (mem_insert.1 h2).resolve_left fun e => ?_
  have h3 := T.lead_le W (T.axisPoint_mem W)
  rw [e] at h3
  exact T.lead_ne_axisPoint W (e.trans (le_antisymm h3 (Fin.le_last _)))

/-- **The two forms of forgetting coordinates**: dropping the coordinates of the point, or in
addition multiplying by the relative scale at the point the relative scale of the one node which
becomes a node with it. -/
theorem forgetCoords_cases (hT : T.IsForgettable) :
    (∀ q, T.forgetCoords hT q = fun i => q i.castSucc) ∨
      ∃ (C W : T.Node) (j : Fin m), T.axisPoint W = Fin.last m ∧ T.axisPoint C = j.castSucc ∧
        ∀ q i, T.forgetCoords hT q i = if i = j then q i.castSucc +
          (q i.castSucc (T.axisComp C) * q (Fin.last m) (T.axisComp W) -
            q i.castSucc (T.axisComp C)) • EuclideanSpace.single (T.axisComp C) 1
          else q i.castSucc := by
  classical
  by_cases hex : ∃ C W : T.Node, W.1 = insert (Fin.last m) C.1 ∧ Fin.last m ∉ C.1
  · obtain ⟨C, W, hW, hC⟩ := hex
    right
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 fun e => hC (e ▸ T.axisPoint_mem C)
    have hWa := T.axisPoint_eq_last hW hC
    refine ⟨C, W, j, hWa, hj.symm, fun q i => ?_⟩
    -- two nodes with the same old points are `C` and `W`
    have huniq : ∀ A B : T.Node, B.1 = insert (Fin.last m) A.1 → Fin.last m ∉ A.1 →
        A = C ∧ B = W := by
      intro A B hB hA
      obtain rfl := axisPoint_injective ((T.axisPoint_eq_last hB hA).trans hWa.symm)
      refine ⟨Subtype.ext ?_, rfl⟩
      rw [← erase_insert hA, ← hB, hW, erase_insert hC]
    unfold forgetCoords
    by_cases hi : i = j
    · subst hi
      rw [if_pos rfl]
      obtain ⟨U, hU, hCU⟩ : ∃ U ∈ T.forgetNodes, C.1 = oldPoints U := by
        rcases T.exists_fibre C with h | ⟨U, hU, h⟩
        · rw [erase_eq_of_notMem hC] at h
          exact absurd h (T.one_lt_card C.1 C.2).ne'
        · exact ⟨U, hU, by rw [← h, erase_eq_of_notMem hC]⟩
      have hlift : T.lift ⟨U, hU⟩ = C := by
        refine Subtype.ext ?_
        rw [lift, dif_pos (hCU ▸ C.2)]
        exact hCU.symm
      have hax : (T.forget hT).axisPoint ⟨U, hU⟩ = i := Fin.castSucc_injective _
        ((castSucc_forget_axisPoint hT _).trans ((congrArg T.axisPoint hlift).trans hj.symm))
      have h : ∃ S : (T.forget hT).Node, (T.forget hT).axisPoint S = i := ⟨_, hax⟩
      rw [dif_pos h, show h.choose = ⟨U, hU⟩ from axisPoint_injective (h.choose_spec.trans hax.symm)]
      have hcomp : (T.forget hT).axisComp ⟨U, hU⟩ = T.axisComp C :=
        congrArg T.axisComp hlift
      have hfib : univ.filter (fun V : T.Node => V.1.erase (Fin.last m) = oldPoints U) = {C, W} := by
        ext V
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        refine ⟨fun hV => ?_, ?_⟩
        · by_cases hVC : V = C
          · exact Or.inl hVC
          · rcases T.eq_insert_of_erase_eq hVC (hV.trans (by rw [← hCU, erase_eq_of_notMem hC]))
              with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact Or.inr (huniq C V (by rw [hCU, ← hV, insert_erase h1]) hC).2
            · exact absurd h1 hC
        · rintro (rfl | rfl)
          · rw [erase_eq_of_notMem hC, hCU]
          · rw [hW, erase_insert hC, hCU]
      have hne : C ≠ W := fun e => hC (by rw [e, hW]; exact mem_insert_self _ _)
      rw [hcomp, fibreProduct, hfib, prod_pair hne, relScale, relScale, ← hj, hWa]
    · rw [if_neg hi]
      split_ifs with h
      · have hne : h.choose.1 ∈ T.forgetNodes := h.choose.2
        set S : (T.forget hT).Node := h.choose with hSdef
        have hfib : univ.filter (fun V : T.Node => V.1.erase (Fin.last m) = oldPoints S.1) =
            {T.lift S} := by
          ext V
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          refine ⟨fun hV => ?_, fun hV => hV ▸ T.erase_lift S⟩
          by_contra hVne
          rcases T.eq_insert_of_erase_eq hVne (hV.trans (T.erase_lift S).symm) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hl : (T.lift S).1 = oldPoints S.1 := by
              rw [← T.erase_lift S, erase_eq_of_notMem h2]
            have := (huniq (T.lift S) V (by rw [hl, ← hV, insert_erase h1]) h2).1
            refine hi (Fin.castSucc_injective _ ?_)
            rw [hj, ← this, ← castSucc_forget_axisPoint hT S, hSdef, h.choose_spec]
          · rcases T.lift_eq S with e | ⟨e, hnot⟩
            · exact last_notMem_oldPoints _ (e ▸ h1)
            · exact hnot ((erase_eq_of_notMem h2 ▸ hV) ▸ V.2)
        rw [fibreProduct, hfib, prod_singleton, relScale, ← castSucc_forget_axisPoint hT S, hSdef,
          h.choose_spec]
        simp [forget]
      · rfl
  · left
    intro q
    funext i
    unfold forgetCoords
    split_ifs with h
    · set S : (T.forget hT).Node := h.choose with hSdef
      have hfib : univ.filter (fun V : T.Node => V.1.erase (Fin.last m) = oldPoints S.1) =
          {T.lift S} := by
        ext V
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun hV => ?_, fun hV => hV ▸ T.erase_lift S⟩
        by_contra hVne
        rcases T.eq_insert_of_erase_eq hVne (hV.trans (T.erase_lift S).symm) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hex ⟨T.lift S, V, by
            rw [← erase_eq_of_notMem h2, T.erase_lift S, ← hV, insert_erase h1], h2⟩
        · rcases T.lift_eq S with e | ⟨e, hnot⟩
          · exact last_notMem_oldPoints _ (e ▸ h1)
          · exact hnot ((erase_eq_of_notMem h2 ▸ hV) ▸ V.2)
      rw [fibreProduct, hfib, prod_singleton, relScale, ← castSucc_forget_axisPoint hT S, hSdef,
        h.choose_spec]
      simp [forget]
    · rfl

end ClusterTree

end QuantisationTheory.BVBFV

end
