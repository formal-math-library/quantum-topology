import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.Layer
import Canon.Other.Proofs.Lemmas.Topology.HoleSystem

/-!
# The shell cut along the edges off a tree

Let the edges off a maximal tree of a thickened graph be cut at their middle slices. The shell is
then covered by the regions of the nodes, and two regions meet exactly in the tube of the tree
edge between their nodes. So if the side meridians at each node form a hole system of its region,
gluing along the tree shows that the side meridians of the cut edges form a hole system of the cut
shell: its fundamental group is free on all but one of them, and their product is one.

## Main definitions

* `Canon.GraphThickening.nodeRegion`: the part of the star of a node in the cut shell;
* `Canon.GraphThickening.IsEndClass`: the class of a side meridian;
* `Canon.GraphThickening.HasHoleModel`: the side meridians form a hole system.

## Main results

* `Canon.GraphThickening.hasHoleModel_cutShell`, `Canon.GraphThickening.exists_mulEquiv_cutShell`
-/

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] (T : GraphThickening X)

/-- The node of an end of an edge: the second one for `true`. -/
def endNode (e : Fin T.edgeCount × Bool) : Fin T.nodeCount :=
  cond e.2 (T.tgt e.1) (T.src e.1)

/-- The points of the star of a node in the shell on its side of the middle slices of the given
edges. -/
def nodeRegion (E : Finset (Fin T.edgeCount)) (v : Fin T.nodeCount) : Set X :=
  {x | x ∈ T.star v ∧ x ∈ T.shell ∧ ∀ i ∈ E, |T.shift i v x| < 1 / 2}

/-- The class of a side meridian in a set. -/
def IsEndClass {S : Set X} {x : S} (z : FundamentalGroup S x) (e : Fin T.edgeCount × Bool) :
    Prop :=
  ∃ h : ∀ s, T.meridian e.1 (sideProgress e.2) s ∈ S,
    IsLoopClass z (cls (T.meridianLoop e.1 (sideProgress_mem e.2).1 h))

/-- A path connected set in which the side meridians of the ends with a property form a hole
system. -/
def HasHoleModel (S : Set X) (P : Fin T.edgeCount × Bool → Prop) : Prop :=
  IsPathConnected S ∧ ∃ (x : S) (l : List (Fin T.edgeCount × Bool))
    (c : Fin T.edgeCount × Bool → FundamentalGroup S x),
      IsHoleSystem c l ∧ (∀ e, e ∈ l ↔ P e) ∧ ∀ e ∈ l, T.IsEndClass (c e) e

variable {T} {E : Finset (Fin T.edgeCount)} {v w : Fin T.nodeCount} {k : Fin T.edgeCount}

theorem isOpen_nodeRegion : IsOpen (T.nodeRegion E v) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨hv, hs, hE⟩ => ?_
  have h : ∀ i ∈ E, {y | |T.shift i v y| < 1 / 2} ∈ 𝓝 x := fun i hi =>
    ((T.continuousOn_shift i v).continuousAt ((T.isOpen_star v).mem_nhds hv)).abs.eventually_lt
      continuousAt_const (hE i hi)
  filter_upwards [(T.isOpen_star v).mem_nhds hv, T.isOpen_shell.mem_nhds hs,
    (Filter.biInter_finset_mem E).2 h] with y hy hy' hy''
  exact ⟨hy, hy', fun i hi => mem_iInter₂.1 hy'' i hi⟩

theorem shift_src (i : Fin T.edgeCount) (x : X) : T.shift i (T.src i) x = T.progress i x :=
  if_pos rfl

theorem shift_tgt (i : Fin T.edgeCount) (x : X) : T.shift i (T.tgt i) x = T.progress i x - 1 := by
  rw [shift, if_neg (T.src_ne_tgt i).symm, if_pos rfl]

/-- The regions of the nodes cover the cut shell and lie in it. -/
theorem iUnion_nodeRegion : ⋃ v, T.nodeRegion E v = T.cutShell (E : Set (Fin T.edgeCount)) := by
  ext x
  have hcut : x ∈ T.cutShell (E : Set (Fin T.edgeCount)) ↔ x ∈ T.shell ∧
      ∀ i ∈ E, x ∈ (T.tube i).target → T.progress i x ≠ 1 / 2 := by
    simp only [cutShell, Set.mem_sdiff, mem_iUnion₂, mem_midSlice, Finset.mem_coe, not_exists,
      not_and]
  rw [hcut, mem_iUnion]
  constructor
  · rintro ⟨v, hv, hs, hE⟩
    refine ⟨hs, fun i hi hx hp => ?_⟩
    have := hE i hi
    rcases T.mem_ends_of_mem_target hx hv with rfl | rfl
    · rw [shift_src, hp] at this; norm_num at this
    · rw [shift_tgt, hp] at this; norm_num at this
  · rintro ⟨hs, hE⟩
    obtain ⟨u, hu⟩ := T.exists_mem_star hs.2
    by_cases h : ∃ i ∈ E, x ∈ (T.tube i).target
    · obtain ⟨i, hi, hx⟩ := h
      obtain ⟨h0, h1⟩ := progress_mem_Ioo hx
      have hoff : ∀ w, x ∈ T.star w → ∀ j ∈ E, j ≠ i → |T.shift j w x| < 1 / 2 := fun w hw j _ hj =>
        by rw [T.shift_eq_zero hw fun hxj => (T.disjoint_tube hj).notMem_of_mem_left hxj hx]
           norm_num
      rcases lt_or_gt_of_ne (hE i hi hx) with hp | hp
      · refine ⟨T.src i, (T.target_subset_star i hx).1, hs, fun j hj => ?_⟩
        rcases eq_or_ne j i with rfl | hji
        · rw [shift_src, abs_lt]; constructor <;> linarith
        · exact hoff _ (T.target_subset_star i hx).1 j hj hji
      · refine ⟨T.tgt i, (T.target_subset_star i hx).2, hs, fun j hj => ?_⟩
        rcases eq_or_ne j i with rfl | hji
        · rw [shift_tgt, abs_lt]; constructor <;> linarith
        · exact hoff _ (T.target_subset_star i hx).2 j hj hji
    · push Not at h
      refine ⟨u, hu, hs, fun j hj => ?_⟩
      rw [T.shift_eq_zero hu (h j hj)]
      norm_num

/-- A point of the regions of two nodes is in the layer of an edge between them that is not
cut. -/
theorem exists_edge_of_mem_nodeRegion (hvw : v ≠ w) {x : X} (hx : x ∈ T.nodeRegion E v)
    (hx' : x ∈ T.nodeRegion E w) : ∃ i ∉ E,
      ({T.src i, T.tgt i} : Set (Fin T.nodeCount)) = {v, w} ∧ x ∈ T.layer i (Ioo 0 1) := by
  obtain ⟨i, hi, hxi⟩ := (T.star_inter v w hvw x).1 ⟨hx.1, hx'.1⟩
  refine ⟨i, fun hE => ?_, hi, (mem_layer subset_rfl).2 ⟨hxi, hx.2.1, progress_mem_Ioo hxi⟩⟩
  have h1 := hx.2.2 i hE
  have h2 := hx'.2.2 i hE
  rcases pair_eq_pair_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [shift_src] at *; rw [shift_tgt] at *; rw [abs_lt] at h1 h2; linarith)

/-- The layer of an edge that is not cut is in the regions of its ends. -/
theorem layer_subset_nodeRegion (hk : k ∉ E) (hv : v = T.src k ∨ v = T.tgt k) :
    T.layer k (Ioo 0 1) ⊆ T.nodeRegion E v := by
  intro x hx
  obtain ⟨hxk, hs, -⟩ := (mem_layer subset_rfl).1 hx
  have hxv : x ∈ T.star v := by
    rcases hv with rfl | rfl
    exacts [(T.target_subset_star k hxk).1, (T.target_subset_star k hxk).2]
  refine ⟨hxv, hs, fun i hi => ?_⟩
  have hne : k ≠ i := fun h => hk (h.symm ▸ hi)
  rw [T.shift_eq_zero hxv fun h => (T.disjoint_tube hne).notMem_of_mem_left hxk h]
  norm_num

/-- Two meridians of a tube are freely homotopic through meridians. -/
theorem exists_meridianLoop_transport {i : Fin T.edgeCount} {S : Set X}
    {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (hsub : ∀ u ∈ uIcc t t', ∀ s, T.meridian i u s ∈ S) :
    ∃ q : Quotient (⟨_, hsub t left_mem_uIcc 0⟩ : S) ⟨_, hsub t' right_mem_uIcc 0⟩,
      cls (T.meridianLoop i ht (hsub t left_mem_uIcc)) =
        (q.trans (cls (T.meridianLoop i ht' (hsub t' right_mem_uIcc)))).trans q.symm := by
  have hmid : ∀ u : I, (1 - (u : ℝ)) * t + u * t' ∈ uIcc t t' := fun u =>
    convex_uIcc t t' left_mem_uIcc right_mem_uIcc (sub_nonneg.2 u.2.2) u.2.1 (by ring)
  let q : Path (⟨_, hsub t left_mem_uIcc 0⟩ : S) ⟨_, hsub t' right_mem_uIcc 0⟩ :=
    { toFun := fun u => ⟨T.meridian i ((1 - (u : ℝ)) * t + u * t') 0, hsub _ (hmid u) 0⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (T.tube i).continuousOn.comp_continuous (by fun_prop) fun u =>
          mem_tube_source_iff.2 ⟨by rw [norm_meridianPoint]; norm_num, ?_⟩
        exact (convex_Ioo (0 : ℝ) 1) ht ht' (sub_nonneg.2 u.2.2) u.2.1 (by ring)
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let f : C(I, S) := (T.meridianLoop i ht (hsub t left_mem_uIcc)).toContinuousMap
  let g : C(I, S) := (T.meridianLoop i ht' (hsub t' right_mem_uIcc)).toContinuousMap
  let F : f.Homotopy g :=
    { toFun := fun p => ⟨T.meridian i ((1 - (p.1 : ℝ)) * t + p.1 * t') p.2, hsub _ (hmid p.1) _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (T.tube i).continuousOn.comp_continuous (by fun_prop) fun p =>
          mem_tube_source_iff.2 ⟨by rw [norm_meridianPoint]; norm_num, ?_⟩
        exact (convex_Ioo (0 : ℝ) 1) ht ht' (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
      map_zero_left := fun s => Subtype.ext (by
        change T.meridian i ((1 - ((0 : I) : ℝ)) * t + ((0 : I) : ℝ) * t') s = T.meridian i t s
        simp)
      map_one_left := fun s => Subtype.ext (by
        change T.meridian i ((1 - ((1 : I) : ℝ)) * t + ((1 : I) : ℝ) * t') s = T.meridian i t' s
        simp) }
  have hid : Path.Homotopic (((⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1).map
      f.continuous).trans (F.evalAt 1)) ((F.evalAt 0).trans
        ((⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1).map g.continuous)) :=
    Path.Homotopic.map_trans_evalAt F _
  have e0 : F.evalAt 0 = q.cast (T.meridianLoop i ht _).source (T.meridianLoop i ht' _).source :=
    Path.ext (funext fun u => Subtype.ext (by
      change T.meridian i _ ((0 : I) : ℝ) = T.meridian i _ 0
      rw [Icc.coe_zero]))
  have e1 : F.evalAt 1 = q.cast (T.meridianLoop i ht _).target (T.meridianLoop i ht' _).target :=
    Path.ext (funext fun u => Subtype.ext (by
      change T.meridian i _ ((1 : I) : ℝ) = T.meridian i _ 0
      rw [Icc.coe_one, ← T.meridian_periodic i _ 0, zero_add]))
  rw [e0, e1] at hid
  have key : (cls (T.meridianLoop i ht (hsub t left_mem_uIcc))).trans (cls q) =
      (cls q).trans (cls (T.meridianLoop i ht' (hsub t' right_mem_uIcc))) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    obtain ⟨H⟩ := hid
    exact ⟨(H.pathCast (T.meridianLoop i ht _).source.symm
      (T.meridianLoop i ht' _).target.symm).cast
      (Path.ext (funext fun u => by simp [Path.trans_apply]; rfl))
      (Path.ext (funext fun u => by simp [Path.trans_apply]; rfl))⟩
  refine ⟨cls q, ?_⟩
  rw [← key, trans_assoc, trans_symm, trans_refl]

namespace IsEndClass

variable {S : Set X} {x : S} {z : FundamentalGroup S x} {e : Fin T.edgeCount × Bool}

theorem inv (h : T.IsEndClass z e) : T.IsEndClass z⁻¹ e :=
  ⟨h.1, h.2.inv⟩

theorem base (h : T.IsEndClass z e) {y : S} (q : Path x y) :
    T.IsEndClass (FundamentalGroup.fundamentalGroupMulEquivOfPath q z) e :=
  ⟨h.1, h.2.base q⟩

theorem map (h : T.IsEndClass z e) {S' : Set X} (hS : S ⊆ S') :
    T.IsEndClass (FundamentalGroup.map (setInclusion hS) x z) e :=
  ⟨fun s => hS (h.1 s), h.2.map (setInclusion hS)⟩

/-- At a layer in the set the meridian may be taken in the middle. -/
theorem isLoopClass_middle (h : T.IsEndClass z e) (hS : T.layer e.1 (Ioo 0 1) ⊆ S) :
    IsLoopClass z (cls (T.meridianLoop e.1 (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      fun s => hS (meridian_mem_layer (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
        s))) := by
  obtain ⟨q, hq⟩ := exists_meridianLoop_transport (T := T) (i := e.1) (S := S)
    (t := sideProgress e.2) (t' := 1 / 2) (sideProgress_mem e.2).1 ⟨by norm_num, by norm_num⟩
    fun u hu s => hS (meridian_mem_layer
      ((convex_Ioo (0 : ℝ) 1).segment_subset (sideProgress_mem e.2).1 ⟨by norm_num, by norm_num⟩
        (segment_eq_uIcc (sideProgress e.2) (1 / 2 : ℝ) ▸ hu)) s)
  exact h.2.trans_loop q hq

end IsEndClass

/-- The last class of a hole model may be made a given loop of which it is the class. -/
theorem exists_holeSystem_concat {S : Set X} {x : S} {l : List (Fin T.edgeCount × Bool)}
    {c : Fin T.edgeCount × Bool → FundamentalGroup S x} (hc : IsHoleSystem c l)
    (hend : ∀ e ∈ l, T.IsEndClass (c e) e) {e : Fin T.edgeCount × Bool} (he : e ∈ l) {p : S}
    {m : Quotient p p} (hm : IsLoopClass (c e) m) :
    ∃ (u : List (Fin T.edgeCount × Bool)) (c' : Fin T.edgeCount × Bool → FundamentalGroup S p),
      IsHoleSystem c' (u ++ [e]) ∧ (∀ i, i ∈ u ↔ i ∈ l ∧ i ≠ e) ∧
      c' e = FundamentalGroup.fromPath m ∧ ∀ i ∈ u, T.IsEndClass (c' i) i := by
  obtain ⟨r, hr⟩ := hm
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  set f := FundamentalGroup.fundamentalGroupMulEquivOfPath r
  have hf : f (FundamentalGroup.fromPath (((cls r).trans m).trans (cls r).symm)) =
      FundamentalGroup.fromPath m := by
    change (cls r).symm.trans ((((cls r).trans m).trans (cls r).symm).trans (cls r)) = m
    simp only [trans_assoc]
    rw [symm_trans, trans_refl, ← trans_assoc, symm_trans, refl_trans]
  obtain ⟨a, b, rfl⟩ := List.append_of_mem he
  have hsys : IsHoleSystem (fun i => f (c i)) ((b ++ a) ++ [e]) := by
    have h0 : IsHoleSystem (fun i => f (c i)) ((a ++ [e]) ++ b) := by
      simpa using hc.map f
    simpa using h0.rotate
  obtain ⟨hn, -, hne⟩ := List.nodup_append.1 hsys.nodup
  have hmem : ∀ i, i ∈ b ++ a ↔ i ∈ a ++ e :: b ∧ i ≠ e := fun i => by
    refine ⟨fun h => ⟨?_, hne i h e (List.mem_singleton_self e)⟩, fun ⟨h, h'⟩ => ?_⟩
    · rcases List.mem_append.1 h with h | h <;> simp [h]
    · simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto
  rcases hr with hr | hr
  · exact ⟨b ++ a, _, hsys, hmem, by rw [hr, hf],
      fun i hi => (hend i ((hmem i).1 hi).1).base r⟩
  · refine ⟨(b ++ a).reverse, fun i => (f (c i))⁻¹, ?_, fun i => by rw [List.mem_reverse, hmem],
      by change (f (c e))⁻¹ = _; rw [← map_inv, hr, hf], fun i hi => ((hend i ((hmem i).1
        (List.mem_reverse.1 hi)).1).base r).inv⟩
    have := hsys.reverse
    rw [List.reverse_append, List.reverse_singleton] at this
    exact this.rotate

/-- The edges off the cut ones inside a set of nodes. -/
private def innerEdges (E : Finset (Fin T.edgeCount)) (S : Finset (Fin T.nodeCount)) :
    Finset (Fin T.edgeCount) :=
  Finset.univ.filter fun i => i ∉ E ∧ T.src i ∈ S ∧ T.tgt i ∈ S

/-- In a set of nodes there are no more edges of a tree than one fewer than the nodes, and a
proper one is left by an edge of the tree. -/
private theorem card_innerEdges (hcard : E.card + T.nodeCount = T.edgeCount + 1)
    (hwalk : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i ∉ E,
      ({T.src i, T.tgt i} : Set (Fin T.nodeCount)) = {a, b}) v w)
    {S : Finset (Fin T.nodeCount)} (hS : S.Nonempty) :
    (innerEdges E S).card + 1 ≤ S.card ∧
      (S ≠ Finset.univ → ∃ i ∉ E, ∃ b, T.endNode (i, b) ∉ S ∧ T.endNode (i, !b) ∈ S) := by
  classical
  have hgrow : ∀ S : Finset (Fin T.nodeCount), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∉ E, ∃ b, T.endNode (i, b) ∉ S ∧ T.endNode (i, !b) ∈ S := by
    intro S ⟨v, hv⟩ hne
    obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
      by_contra! h
      exact hne (Finset.eq_univ_of_forall h)
    have h := hwalk v w
    induction h with
    | refl => exact absurd hv hw
    | @tail a c _ hac ih =>
      obtain ⟨i, hi, hp⟩ := hac
      by_cases ha : a ∈ S
      · rcases pair_eq_pair_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨i, hi, true, by rwa [endNode, cond_true, h2], by
            rwa [endNode, Bool.not_true, cond_false, h1]⟩
        · exact ⟨i, hi, false, by rwa [endNode, cond_false, h1], by
            rwa [endNode, Bool.not_false, cond_true, h2]⟩
      · exact ih ha
  refine ⟨?_, hgrow S hS⟩
  have key : ∀ n, ∀ S : Finset (Fin T.nodeCount), S.Nonempty → S.card + n = T.nodeCount →
      (innerEdges E S).card + n + 1 ≤ T.nodeCount := by
    intro n
    induction n with
    | zero =>
      intro S _ hSc
      have : (innerEdges E S).card ≤ (Finset.univ \ E).card :=
        Finset.card_le_card fun i hi => by
          simp [innerEdges] at hi
          simp [hi.1]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin]
        at this
      have := E.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    | succ n ih =>
      intro S hS hSc
      obtain ⟨i, hi, b, hb, hb'⟩ := hgrow S hS fun h => by
        rw [h, Finset.card_univ, Fintype.card_fin] at hSc
        omega
      have := ih (insert (T.endNode (i, b)) S) (Finset.insert_nonempty _ _)
        (by rw [Finset.card_insert_of_notMem hb]; omega)
      have hlt : (innerEdges E S).card < (innerEdges E (insert (T.endNode (i, b)) S)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i, ?_, ?_⟩)
        · simp [innerEdges] at hj ⊢
          exact ⟨hj.1, .inr hj.2.1, .inr hj.2.2⟩
        · cases b <;> simp [innerEdges, endNode, hi] at hb' ⊢ <;> exact .inr hb'
        · cases b <;> simp [innerEdges, endNode, hi] at hb ⊢ <;> tauto
      omega
  have hle : S.card ≤ T.nodeCount := by simpa using S.card_le_univ
  have := key (T.nodeCount - S.card) S hS (by omega)
  omega

/-- If at every node the side meridians form a hole system of its region, those of the cut edges
form one of the cut shell. -/
theorem hasHoleModel_cutShell (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hcard : E.card + T.nodeCount = T.edgeCount + 1)
    (hwalk : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i ∉ E,
      ({T.src i, T.tgt i} : Set (Fin T.nodeCount)) = {a, b}) v w)
    (hnode : ∀ v, T.HasHoleModel (T.nodeRegion E v) fun e => T.endNode e = v) :
    T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E := by
  classical
  let region : Finset (Fin T.nodeCount) → Set X := fun S => ⋃ v ∈ S, T.nodeRegion E v
  let P : Finset (Fin T.nodeCount) → Fin T.edgeCount × Bool → Prop := fun S e =>
    T.endNode e ∈ S ∧ e.1 ∉ innerEdges E S
  have hpos : 0 < T.nodeCount := by
    have := E.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  have main : ∀ n, n + 1 ≤ T.nodeCount → ∃ S : Finset (Fin T.nodeCount), S.card = n + 1 ∧
      (innerEdges E S).card = n ∧ T.HasHoleModel (region S) (P S) := by
    intro n
    induction n with
    | zero =>
      intro _
      set v : Fin T.nodeCount := ⟨0, hpos⟩
      have hinner : innerEdges E {v} = ∅ := Finset.filter_eq_empty_iff.2 fun i _ h => by
        simp at h
        exact T.src_ne_tgt i (h.2.1.trans h.2.2.symm)
      refine ⟨{v}, rfl, by rw [hinner]; rfl, ?_⟩
      have h1 : region {v} = T.nodeRegion E v := by simp [region]
      have h2 : P {v} = fun e => T.endNode e = v := funext fun e => by simp [P, hinner]
      rw [h1, h2]
      exact hnode v
    | succ n ih =>
      intro hn
      obtain ⟨S, hSc, hSe, hA, x, l, c, hc, hl, hend⟩ := ih (by omega)
      have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨k, hk, b, hb, hb'⟩ := (card_innerEdges hcard hwalk hSne).2 fun h => by
        rw [h, Finset.card_univ, Fintype.card_fin] at hSc
        omega
      set μ := T.endNode (k, b) with hμ
      set S' := insert μ S with hS'
      have hS'c : S'.card = n + 2 := by rw [hS', Finset.card_insert_of_notMem hb, hSc]
      have hkS : k ∉ innerEdges E S := fun h => by
        simp [innerEdges] at h
        cases b <;> simp [hμ, endNode] at hb <;> tauto
      have hkS' : k ∈ innerEdges E S' := by
        cases b <;> simp [innerEdges, hS', hμ, endNode, hk] at hb' ⊢ <;> tauto
      have hsub : innerEdges E S ⊆ innerEdges E S' := fun i hi => by
        simp [innerEdges, hS'] at hi ⊢
        tauto
      -- the edge just found is the only new one
      have hinner : innerEdges E S' = insert k (innerEdges E S) := by
        refine (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hkS' hsub) ?_).symm
        have := (card_innerEdges hcard hwalk (S := S') (Finset.insert_nonempty _ _)).1
        rw [Finset.card_insert_of_notMem hkS]
        omega
      refine ⟨S', hS'c, by rw [hinner, Finset.card_insert_of_notMem hkS, hSe], ?_⟩
      have hends : μ = T.src k ∨ μ = T.tgt k := by cases b <;> simp [hμ, endNode]
      set A := region S
      set B := T.nodeRegion E μ
      have hlayerA : T.layer k (Ioo 0 1) ⊆ A := fun y hy => mem_biUnion hb'
        (layer_subset_nodeRegion hk (by cases b <;> simp [endNode]) hy)
      have hlayerB : T.layer k (Ioo 0 1) ⊆ B := layer_subset_nodeRegion hk hends
      have hinter : A ∩ B = T.layer k (Ioo 0 1) := by
        refine Subset.antisymm ?_ (subset_inter hlayerA hlayerB)
        rintro y ⟨hy, hy'⟩
        obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
        obtain ⟨i, hi, hp, hyi⟩ :=
          exists_edge_of_mem_nodeRegion (fun e : v = μ => hb (e ▸ hv)) hyv hy'
        have : i ∈ innerEdges E S' := by
          rcases pair_eq_pair_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [innerEdges, hS', hi, h1, h2, hv]
        rw [hinner, Finset.mem_insert] at this
        rcases this with rfl | h
        · exact hyi
        · simp [innerEdges] at h
          rcases pair_eq_pair_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h2 ▸ h.2.2) hb
          · exact absurd (h1 ▸ h.2.1) hb
      obtain ⟨hBc, xB, lB, cB, hcB, hlB, hendB⟩ := hnode μ
      have hk2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hmer : ∀ s, T.meridian k (1 / 2) s ∈ A ∩ B := fun s => by
        rw [hinter]
        exact meridian_mem_layer hk2 s
      let p : (A ∩ B : Set X) := ⟨_, hmer 0⟩
      let γ : FundamentalGroup (A ∩ B : Set X) p :=
        FundamentalGroup.fromPath (cls (T.meridianLoop k hk2 hmer))
      have hγ : ∀ z, ∃ j : ℤ, z = γ ^ j := by
        intro z
        let φ : C((A ∩ B : Set X), T.layer k (Ioo 0 1)) := setInclusion hinter.subset
        let ψ : C(T.layer k (Ioo 0 1), (A ∩ B : Set X)) := setInclusion hinter.symm.subset
        obtain ⟨j, hj⟩ := exists_zpow_meridianLoop (convex_Ioo (0 : ℝ) 1) subset_rfl hk2
          (FundamentalGroup.map φ p z) (Path.refl _)
        refine ⟨j, ?_⟩
        have hz : FundamentalGroup.map ψ (φ p) (FundamentalGroup.map φ p z) = z := by
          induction z using Path.Homotopic.Quotient.ind with | mk w => rfl
        have hid : ∀ g : FundamentalGroup (T.layer k (Ioo 0 1)) (φ p),
            FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (φ p)) g = g := fun g => by
          change (cls (Path.refl (φ p))).symm.trans (Quotient.trans g (cls (Path.refl (φ p)))) = g
          rw [← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
            refl_trans, trans_refl]
        refine hz.symm.trans ((congrArg _ (hj.trans (hid _))).trans ?_)
        rw [map_zpow]
        rfl
      -- the two systems at the middle meridian
      have hkA : (k, !b) ∈ l := (hl _).2 ⟨hb', hkS⟩
      obtain ⟨u, c', hc', hu, hce, hu'⟩ := exists_holeSystem_concat hc hend hkA
        ((hend _ hkA).isLoopClass_middle hlayerA)
      have hkB : (k, b) ∈ lB := (hlB _).2 rfl
      obtain ⟨u', d', hd', hw, hde, hw'⟩ := exists_holeSystem_concat hcB hendB hkB
        ((hendB _ hkB).isLoopClass_middle hlayerB)
      have hd'' : IsHoleSystem (fun i => (d' i)⁻¹) ((k, b) :: u'.reverse) := by
        simpa using hd'.reverse
      have hdisj : ∀ i ∈ u, i ∉ u'.reverse := fun i hi hi' => by
        have h1 := ((hl i).1 ((hu i).1 hi).1).1
        have h2 := (hlB i).1 ((hw i).1 (List.mem_reverse.1 hi')).1
        exact hb (h2 ▸ h1)
      have hU := IsHoleSystem.union (A := A) (B := B)
        (isOpen_biUnion fun v _ => isOpen_nodeRegion) isOpen_nodeRegion hA hBc
        (hinter ▸ isPathConnected_layer (convex_Ioo (0 : ℝ) 1) subset_rfl (nonempty_Ioo.2 one_pos))
        hnice (x := p) (γ := γ) hγ (k := (k, !b)) (k' := (k, b)) (cA := c')
        (cB := fun i => (d' i)⁻¹) hc' hd'' hce (by rw [hde]; rfl) hdisj
      have hAB : A ∪ B = region S' := by
        simp [A, B, region, hS', union_comm]
      rw [← hAB]
      refine ⟨hA.union hBc ⟨_, hmer 0⟩, _, _, _, hU, fun e => ?_, fun e he => ?_⟩
      · simp only [P, List.mem_append, List.mem_reverse, hu, hw, hl, hlB, hinner, Finset.mem_insert]
        constructor
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h3⟩)
          · refine ⟨Finset.mem_insert_of_mem h1, ?_⟩
            rintro (h | h)
            · obtain ⟨e1, e2⟩ := e
              obtain rfl : e1 = k := h
              rcases eq_or_ne e2 b with rfl | hne
              · exact hb h1
              · exact h3 (by rw [(Bool.eq_not_of_ne hne)])
            · exact h2 h
          · refine ⟨h1 ▸ Finset.mem_insert_self μ S, ?_⟩
            rintro (h | h)
            · obtain ⟨e1, e2⟩ := e
              obtain rfl : e1 = k := h
              rcases eq_or_ne e2 b with rfl | hne
              · exact h3 rfl
              · rw [Bool.eq_not_of_ne hne] at h1
                exact hb (h1 ▸ hb')
            · simp [innerEdges] at h
              rcases Bool.eq_false_or_eq_true e.2 with he | he <;>
                simp [endNode, he] at h1 <;> exact hb (h1 ▸ by tauto)
        · rintro ⟨h1, h2⟩
          push Not at h2
          rcases Finset.mem_insert.1 h1 with h1 | h1
          · exact .inr ⟨h1, fun h => h2.1 (congrArg Prod.fst h)⟩
          · exact .inl ⟨⟨h1, h2.2⟩, fun h => h2.1 (congrArg Prod.fst h)⟩
      · by_cases h : e ∈ u
        · simpa [h] using (hu' e h).map (subset_union_left (t := B))
        · simp only [h, if_false]
          have := List.mem_reverse.1 ((List.mem_append.1 he).resolve_left h)
          exact (hw' e this).inv.map (subset_union_right (s := A))
  obtain ⟨S, hSc, hSe, hmodel⟩ := main (T.nodeCount - 1) (by omega)
  obtain rfl : S = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hall : innerEdges E Finset.univ = Finset.univ \ E := by
    ext i; simp [innerEdges]
  have h1 : region Finset.univ = T.cutShell (E : Set (Fin T.edgeCount)) := by
    simp [region, iUnion_nodeRegion]
  have h2 : P Finset.univ = fun e => e.1 ∈ E := funext fun e => by simp [P, hall]
  rwa [h1, h2] at hmodel

/-- The group of the cut shell is free on all but one of the side meridians, each carried to the
base point along a path, and their product in some order and with some signs is one. -/
theorem exists_mulEquiv_cutShell
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E) {n : ℕ}
    (hn : n + 1 = 2 * E.card) (x₀ : T.cutShell (E : Set (Fin T.edgeCount))) :
    IsPathConnected (T.cutShell (E : Set (Fin T.edgeCount))) ∧
    ∃ (φ : Fin (n + 1) ≃ E × Bool) (ε : Fin (n + 1) → ℤ)
      (r : ∀ c, Path x₀ (⟨T.meridian (φ c).1 (sideProgress (φ c).2) 0,
        meridian_side_mem_cutShell _ 0⟩ : T.cutShell (E : Set (Fin T.edgeCount))))
      (Φ : FreeGroup (Fin n) ≃* FundamentalGroup (T.cutShell (E : Set (Fin T.edgeCount))) x₀),
      (∀ c, ε c = 1 ∨ ε c = -1) ∧
      let loop := fun c => FundamentalGroup.fromPath (((cls (r c)).trans
        (cls (T.meridianLoop (φ c).1 (sideProgress_mem (φ c).2).1
          (meridian_side_mem_cutShell (φ c).2)))).trans (cls (r c)).symm) ^ ε c
      (∀ c, Φ (.of c) = loop c.castSucc) ∧
        Φ (List.ofFn FreeGroup.of).prod * loop (Fin.last n) = 1 := by
  classical
  obtain ⟨hconn, x, l, c, hc, hl, hend⟩ := hmodel
  refine ⟨hconn, ?_⟩
  have : PathConnectedSpace (T.cutShell (E : Set (Fin T.edgeCount))) :=
    isPathConnected_iff_pathConnectedSpace.1 hconn
  set f := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)
  have hlen : l.length = n + 1 := by
    rw [← List.toFinset_card_of_nodup hc.nodup, hn,
      show l.toFinset = E ×ˢ Finset.univ from Finset.ext fun e => by simp [hl],
      Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  let e : Fin (n + 1) → Fin T.edgeCount × Bool := fun j => l.get (j.cast hlen.symm)
  have hle : List.ofFn e = l := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    rw [List.getElem_ofFn]
    rfl
  have hmem : ∀ j, e j ∈ l := fun j => List.get_mem l _
  let φ' : Fin (n + 1) → E × Bool := fun j => (⟨(e j).1, (hl _).1 (hmem j)⟩, (e j).2)
  have hφ : Function.Bijective φ' := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, by simp [hn, mul_comm]⟩
    have : e a = e b := Prod.ext (congrArg (fun z : E × Bool => z.1.1) h) (congrArg (fun z : E ×
        Bool => z.2) h)
    exact (List.nodup_ofFn.1 (hle ▸ hc.nodup)) this
  obtain ⟨Φ, hΦ, hprod⟩ := IsHoleSystem.exists_mulEquiv e (hle.symm ▸ hc.map f)
  have hloop : ∀ j, ∃ (r : Path x₀ (⟨T.meridian (e j).1 (sideProgress (e j).2) 0,
        meridian_side_mem_cutShell _ 0⟩ : T.cutShell (E : Set (Fin T.edgeCount)))) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ f (c (e j)) = FundamentalGroup.fromPath (((cls r).trans
        (cls (T.meridianLoop (e j).1 (sideProgress_mem (e j).2).1
          (meridian_side_mem_cutShell (e j).2)))).trans (cls r).symm) ^ ε := fun j => by
    obtain ⟨_, r, hr⟩ := (hend _ (hmem j)).base (PathConnectedSpace.somePath x x₀)
    induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
    rcases hr with hr | hr
    · exact ⟨r, 1, .inl rfl, by rw [zpow_one]; exact hr⟩
    · exact ⟨r, -1, .inr rfl, by rw [zpow_neg_one, ← inv_inv (f (c (e j)))]; exact congrArg _ hr⟩
  choose r ε hε hr using hloop
  refine ⟨Equiv.ofBijective φ' hφ, ε, r, Φ, hε, fun j => (hΦ j).trans (hr _), ?_⟩
  rw [map_list_prod, List.map_ofFn]
  refine (congrArg₂ (· * ·) (congrArg List.prod (List.ofFn_inj.2 ?_)) (hr _).symm).trans hprod
  exact funext hΦ

/-- A homeomorphism carries hole models to those of the mapped thickening. -/
theorem HasHoleModel.map {S : Set X} {P : Fin T.edgeCount × Bool → Prop} (h : T.HasHoleModel S P)
    {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y) : (T.map φ).HasHoleModel (φ '' S) P := by
  obtain ⟨hS, x, l, c, hc, hl, hend⟩ := h
  let f : S ≃ₜ φ '' S := φ.image S
  have hb : Function.Bijective (FundamentalGroup.map ⟨f, f.continuous⟩ x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv f.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _
  refine ⟨hS.image φ.continuous, f x, l, fun e => FundamentalGroup.map ⟨f, f.continuous⟩ x (c e),
    hc.map (MulEquiv.ofBijective _ hb), hl, fun e he => ?_⟩
  obtain ⟨hm, hz⟩ := hend e he
  exact ⟨fun s => mem_image_of_mem φ (hm s), hz.map ⟨f, f.continuous⟩⟩

/-- The cut shell of a mapped thickening is the image of the cut shell. -/
theorem cutShell_map {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y) (E : Set (Fin T.edgeCount)) :
    (T.map φ).cutShell E = φ '' T.cutShell E := by
  have hmid : ∀ i, (T.map φ).midSlice i = φ '' T.midSlice i := fun i => by
    simp only [midSlice, ← image_comp]
    rfl
  simp only [cutShell, hmid]
  rw [image_sdiff φ.injective, image_iUnion₂, φ.image_eq_preimage_symm T.shell]
  rfl

end GraphThickening

end Canon
