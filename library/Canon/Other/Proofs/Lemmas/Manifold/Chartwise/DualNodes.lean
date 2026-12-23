import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Complex
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.TreeModel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.VertexPieces
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The node models of the thickened dual graph

At a node of the thickened dual graph of a triangulated three-manifold the region of the cut shell
is covered by the pieces of the vertices of the face. So the side meridians form a hole system of
it: two at a triangle, whose region is an annulus up to homotopy, and four at a tetrahedron, whose
region is a sphere with four holes. Hence the cut shell has its tree model.

## Main results

* `Canon.upperThickening.hasHoleModel_nodeRegion`
* `Canon.upperThickening.hasHoleModel_cutShell`
-/

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval Manifold
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X} {E : Finset (Fin T.edgeCount)}

/-- The progress on the side of an end of an edge. -/
def sideInterval (b : Bool) : Set ℝ :=
  cond b (Ioo (1 / 2) 1) (Ioo 0 (1 / 2))

theorem sideInterval_subset (b : Bool) : sideInterval b ⊆ Ioo (0 : ℝ) 1 := by
  cases b <;> exact Ioo_subset_Ioo (by norm_num) (by norm_num)

theorem convex_sideInterval (b : Bool) : Convex ℝ (sideInterval b) := by
  cases b <;> exact convex_Ioo _ _

theorem sideProgress_mem_sideInterval (b : Bool) : sideProgress b ∈ sideInterval b := by
  cases b <;> norm_num [sideProgress, sideInterval]

/-- A tube consists of the common points of the stars of its ends. -/
theorem target_eq_star_inter (i : Fin T.edgeCount) :
    (T.tube i).target = T.star (T.src i) ∩ T.star (T.tgt i) := by
  refine (T.target_subset_star i).antisymm fun x hx ↦ ?_
  obtain ⟨j, hj, hxj⟩ := (T.star_inter _ _ (T.src_ne_tgt i) x).1 hx
  rwa [T.ends_injective j i hj] at hxj

/-- The layer on the side of an end lies in the region of its node. -/
theorem layer_sideInterval_subset_nodeRegion (e : Fin T.edgeCount × Bool) :
    T.layer e.1 (sideInterval e.2) ⊆ T.nodeRegion E (T.endNode e) := by
  intro x hx
  obtain ⟨hxi, hs, hp⟩ := (mem_layer (sideInterval_subset e.2)).1 hx
  have hv : x ∈ T.star (T.endNode e) := by
    obtain ⟨i, b⟩ := e
    cases b
    exacts [(T.target_subset_star i hxi).1, (T.target_subset_star i hxi).2]
  refine ⟨hv, hs, fun j _ ↦ ?_⟩
  rcases eq_or_ne e.1 j with rfl | hne
  · obtain ⟨i, b⟩ := e
    obtain ⟨h0, h1⟩ := progress_mem_Ioo hxi
    cases b
    · change |T.shift i (T.src i) x| < _
      rw [shift_src, abs_lt]
      constructor <;> linarith [hp.2]
    · change |T.shift i (T.tgt i) x| < _
      rw [shift_tgt, abs_lt]
      constructor <;> linarith [hp.1]
  · rw [T.shift_eq_zero hv fun h ↦ (T.disjoint_tube hne).notMem_of_mem_left hxi h]
    norm_num

/-- A class of which all classes of a layer are powers is a class of the meridian. -/
theorem isLoopClass_meridianLoop {i : Fin T.edgeCount} {J : Set ℝ} (hJ : Convex ℝ J)
    (hJ0 : J ⊆ Ioo 0 1) {t : ℝ} (ht : t ∈ J) {S : Set X} (hS : S = T.layer i J) {x : S}
    {z : FundamentalGroup S x} (hz : ∀ g, g ∈ Subgroup.zpowers z) :
    IsLoopClass z (cls (T.meridianLoop i (hJ0 ht)
      (show ∀ s, T.meridian i t s ∈ S from hS ▸ meridian_mem_layer ht))) := by
  subst hS
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_layer (T := T) (i := i) hJ hJ0 ⟨t, ht⟩)
  let w : Path (⟨_, meridian_mem_layer ht 0⟩ : T.layer i J) x := PathConnectedSpace.somePath _ _
  let m := FundamentalGroup.fromPath (cls (T.meridianLoop i (hJ0 ht) (meridian_mem_layer ht)))
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath w
  obtain ⟨k, hk⟩ := exists_zpow_meridianLoop hJ hJ0 ht z w
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hz (e m))
  obtain ⟨f, s, hfs, hsf, hf⟩ := exists_circleMap_layer (T := T) (i := i) hJ hJ0 ht
  have hm : circleDegreeHom f _ m = Multiplicative.ofAdd 1 :=
    circleDegreeHom_of_lift f ⟨fun r ↦ 2 * Real.pi * r, by fun_prop⟩ (fun r ↦ (hf r).symm)
      (by simp)
  have hkn : k * n = 1 := by
    have h1 : e (m ^ k) ^ n = e m := by rw [← hn, hk]
    rw [← map_zpow, ← zpow_mul] at h1
    have h2 := congrArg (fun y ↦ (circleDegreeHom f _ y).toAdd) (e.injective h1)
    simpa [map_zpow, hm] using h2
  have hconj : e m = FundamentalGroup.fromPath
      (((cls w).symm.trans (cls (T.meridianLoop i (hJ0 ht) (meridian_mem_layer ht)))).trans
        (cls w).symm.symm) := by
    change _ = ((cls w).symm.trans _).trans _
    rw [← Path.Homotopic.Quotient.mk_symm w, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rfl
  refine ⟨(cls w).symm, ?_⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkn with rfl | rfl
  · left
    rw [hk, zpow_one]
    exact hconj
  · right
    rw [hk, zpow_neg_one, map_inv, inv_inv]
    exact hconj

end GraphThickening

/-- In a closed topological manifold every point has small simply connected neighbourhoods. -/
theorem IsClosedTopologicalManifold.exists_simplyConnected_nhds {n : ℕ} {M : Type*}
    [TopologicalSpace M] (h : IsClosedTopologicalManifold n M) (x : M) (O : Set M) (hO : O ∈ 𝓝 x) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  have hchart : ∀ y : M, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), y ∈ c.source :=
    fun y ↦ h.interior_eq_univ.superset (mem_univ y)
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := univ
      chartAt := fun y ↦ (hchart y).choose
      mem_chart_source := fun y ↦ (hchart y).choose_spec
      chart_mem_atlas := fun _ ↦ mem_univ _ }
  obtain ⟨U, hU, hUo, hxU, hUs⟩ :=
    exists_isOpen_isSimplyConnected_subset (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
      x O hO
  exact ⟨U, hUo, hxU, hU, hUs⟩

namespace upperThickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hM : IsClosedTopologicalManifold 3 K.space)

/-- The face of a node of the thickened dual graph. -/
def nodeFace (v : Fin (upperThickening hK hM).nodeCount) : Finset E :=
  ((sideFaces hK 3).equivFin.symm v).1

/-- The face at the end of an edge of the thickened dual graph. -/
def endFace (e : Fin (upperThickening hK hM).edgeCount × Bool) : Finset E :=
  cond e.2 ((sideEdges hK 3).equivFin.symm e.1).1.2 ((sideEdges hK 3).equivFin.symm e.1).1.1

variable {hK hM}
  {F : Finset (Fin (upperThickening hK hM).edgeCount)}
  {e : Fin (upperThickening hK hM).edgeCount × Bool} {v : Fin (upperThickening hK hM).nodeCount}
  {x : K.space}

theorem nodeFace_endNode :
    nodeFace hK hM ((upperThickening hK hM).endNode e) = endFace hK hM e := by
  obtain ⟨i, b⟩ := e
  cases b <;>
    simp [nodeFace, endFace, GraphThickening.endNode, upperThickening, sideThickening]

theorem endNode_eq_iff :
    (upperThickening hK hM).endNode e = v ↔ endFace hK hM e = nodeFace hK hM v := by
  rw [← nodeFace_endNode]
  exact ⟨congrArg _, fun h ↦ (sideFaces hK 3).equivFin.symm.injective (Subtype.ext h)⟩

theorem mem_star_iff : x ∈ (upperThickening hK hM).star v ↔
    0 < faceWeight hK (nodeFace hK hM v) x :=
  Iff.rfl

theorem progress_eq (i : Fin (upperThickening hK hM).edgeCount) :
    (upperThickening hK hM).progress i x = faceWeight hK (endFace hK hM (i, true)) x /
      (faceWeight hK (endFace hK hM (i, false)) x + faceWeight hK (endFace hK hM (i, true)) x) :=
  rfl

/-- The faces at the ends of an edge are a triangle and a tetrahedron on it. -/
theorem endFace_mem : endFace hK hM e ∈ sideFaces hK 3 := by
  obtain ⟨i, b⟩ := e
  have h := (mem_sideEdges hK).1 ((sideEdges hK 3).equivFin.symm i).2
  cases b
  exacts [h.1, h.2.1]

theorem endFace_false_ssubset (i : Fin (upperThickening hK hM).edgeCount) :
    endFace hK hM (i, false) ⊂ endFace hK hM (i, true) :=
  ((mem_sideEdges hK).1 ((sideEdges hK 3).equivFin.symm i).2).2.2

theorem card_endFace : (endFace hK hM e).card = cond e.2 4 3 := by
  obtain ⟨i, b⟩ := e
  have h := card_of_mem_sideEdges hK ((sideEdges hK 3).equivFin.symm i).2
  cases b
  exacts [h.1, h.2]

/-- The other end of an edge. -/
def otherEnd {n : ℕ} (e : Fin n × Bool) : Fin n × Bool :=
  (e.1, !e.2)

variable (hK hM)

/-- The weights that satisfy the conditions of the region of a node. -/
def nodeCondition (F : Finset (Fin (upperThickening hK hM).edgeCount))
    (v : Fin (upperThickening hK hM).nodeCount) : Set (Finset E → ℝ) :=
  {l | 0 < l (nodeFace hK hM v) ∧ ∀ e, e.1 ∈ F → endFace hK hM e = nodeFace hK hM v →
    l (endFace hK hM (otherEnd e)) < l (nodeFace hK hM v)}

/-- The weights that satisfy the conditions of the layer on the side of an end. -/
def endCondition (e : Fin (upperThickening hK hM).edgeCount × Bool) : Set (Finset E → ℝ) :=
  {l | 0 < l (endFace hK hM (otherEnd e)) ∧
    l (endFace hK hM (otherEnd e)) < l (endFace hK hM e)}

variable {hK hM}

theorem nodeRegion_eq (F : Finset (Fin (upperThickening hK hM).edgeCount))
    (v : Fin (upperThickening hK hM).nodeCount) :
    (upperThickening hK hM).nodeRegion F v = sideRegion hK (nodeCondition hK hM F v) := by
  ext x
  have hcut : x ∈ (upperThickening hK hM).star v → ∀ i,
      (|(upperThickening hK hM).shift i v x| < 1 / 2 ↔ ∀ b,
      endFace hK hM (i, b) = nodeFace hK hM v →
        faceWeight hK (endFace hK hM (i, !b)) x < faceWeight hK (nodeFace hK hM v) x) := by
    intro hv i
    have hne : ∀ b b', endFace hK hM (i, b) = endFace hK hM (i, b') → b = b' := fun b b' h ↦ by
      have := congrArg Finset.card h
      rw [card_endFace, card_endFace] at this
      cases b <;> cases b' <;> first | rfl | simp at this
    have hv' : 0 < faceWeight hK (nodeFace hK hM v) x := hv
    have hn : 0 ≤ faceWeight hK (endFace hK hM (i, false)) x ∧
        0 ≤ faceWeight hK (endFace hK hM (i, true)) x :=
      ⟨faceWeight_nonneg hK, faceWeight_nonneg hK⟩
    rcases em ((upperThickening hK hM).src i = v) with h | h
    · have hf : endFace hK hM (i, false) = nodeFace hK hM v := (endNode_eq_iff).1 h
      have hs : (upperThickening hK hM).shift i v x = (upperThickening hK hM).progress i x := by
        rw [← h, GraphThickening.shift_src]
      refine Iff.trans ?_ (Iff.intro
        (fun (H : faceWeight hK (endFace hK hM (i, true)) x < faceWeight hK (nodeFace hK hM v) x)
          b hb ↦ by
          obtain rfl := hne b false (hb.trans hf.symm)
          exact H)
        fun H ↦ H false hf)
      rw [hs, progress_eq, abs_of_nonneg (div_nonneg hn.2 (add_nonneg hn.1 hn.2)),
        div_lt_iff₀ (add_pos_of_pos_of_nonneg (hf ▸ hv') hn.2), ← hf]
      constructor <;> intro <;> linarith
    rcases em ((upperThickening hK hM).tgt i = v) with h' | h'
    · have ht : endFace hK hM (i, true) = nodeFace hK hM v := (endNode_eq_iff).1 h'
      have hs : (upperThickening hK hM).shift i v x = (upperThickening hK hM).progress i x - 1 := by
        rw [← h', GraphThickening.shift_tgt]
      have hpos : 0 < faceWeight hK (endFace hK hM (i, false)) x +
          faceWeight hK (endFace hK hM (i, true)) x :=
        add_pos_of_nonneg_of_pos hn.1 (ht ▸ hv')
      refine Iff.trans ?_ (Iff.intro
        (fun (H : faceWeight hK (endFace hK hM (i, false)) x < faceWeight hK (nodeFace hK hM v) x)
          b hb ↦ by
          obtain rfl := hne b true (hb.trans ht.symm)
          exact H)
        fun H ↦ H true ht)
      rw [hs, progress_eq, abs_of_nonpos (by rw [sub_nonpos, div_le_one hpos]; linarith), neg_sub,
        one_sub_div hpos.ne', div_lt_iff₀ hpos, ← ht]
      constructor <;> intro <;> linarith
    · have h0 : (upperThickening hK hM).shift i v x = 0 := by
        rw [GraphThickening.shift, if_neg (Ne.symm h), if_neg (Ne.symm h')]
      simp only [h0, abs_zero, one_div, inv_pos, Nat.ofNat_pos, true_iff]
      intro b hb
      cases b
      · exact absurd ((endNode_eq_iff (e := (i, false))).2 hb) h
      · exact absurd ((endNode_eq_iff (e := (i, true))).2 hb) h'
  constructor
  · rintro ⟨hv, hs, hE⟩
    exact ⟨hs.1, hv, fun ⟨i, b⟩ hi hb ↦ (hcut hv i).1 (hE i hi) b hb⟩
  · rintro ⟨hs, hv, hE⟩
    refine ⟨hv, ⟨hs, ?_⟩, fun i hi ↦ (hcut hv i).2 fun b hb ↦ hE (i, b) hi hb⟩
    change sideHeight hK 3 x < 1
    rw [sideHeight_apply, sub_lt_self_iff]
    exact hv.trans_le (Finset.single_le_sum (f := fun r ↦ faceWeight hK r x)
      (fun _ _ ↦ faceWeight_nonneg hK) ((sideFaces hK 3).equivFin.symm v).2)

theorem layer_eq (e : Fin (upperThickening hK hM).edgeCount × Bool) :
    (upperThickening hK hM).layer e.1 (GraphThickening.sideInterval e.2) =
      sideRegion hK (endCondition hK hM e) := by
  obtain ⟨i, b⟩ := e
  ext x
  rw [GraphThickening.mem_layer (GraphThickening.sideInterval_subset b),
    (upperThickening hK hM).target_eq_star_inter i, progress_eq]
  have hstar : ∀ c, (x ∈ (upperThickening hK hM).star ((upperThickening hK hM).endNode (i, c)) ↔
      0 < faceWeight hK (endFace hK hM (i, c)) x) :=
    fun c ↦ by rw [mem_star_iff, nodeFace_endNode]
  have h1 := hstar false
  have h2 := hstar true
  have hside : 0 < faceWeight hK (endFace hK hM (i, false)) x → sideHeight hK 3 x < 1 := fun h ↦ by
    rw [sideHeight_apply, sub_lt_self_iff]
    exact h.trans_le (Finset.single_le_sum (f := fun r ↦ faceWeight hK r x)
      (fun _ _ ↦ faceWeight_nonneg hK) endFace_mem)
  have hx : x ∈ (upperThickening hK hM).shell ↔ 0 < sideHeight hK 3 x ∧ sideHeight hK 3 x < 1 :=
    Iff.rfl
  simp only [GraphThickening.endNode, cond_false, cond_true] at h1 h2
  simp only [mem_inter_iff, h1, h2, hx, sideRegion, endCondition, mem_ofPred_eq, weightsAt,
    otherEnd]
  constructor
  · rintro ⟨⟨ha, hb⟩, ⟨hh, -⟩, hp⟩
    cases b <;> simp only [GraphThickening.sideInterval, cond_true, cond_false, mem_Ioo] at hp <;>
      refine ⟨hh, by assumption, ?_⟩
    · have := (div_lt_iff₀ (add_pos ha hb)).1 hp.2
      simp only [Bool.not_false]
      linarith
    · have := (lt_div_iff₀ (add_pos ha hb)).1 hp.1
      simp only [Bool.not_true]
      linarith
  · rintro ⟨hh, hc, hlt⟩
    cases b <;> simp only [Bool.not_false, Bool.not_true] at hc hlt <;>
      have hd := hc.trans hlt <;>
      refine ⟨⟨by assumption, by assumption⟩, ⟨hh, hside (by assumption)⟩, ?_⟩ <;>
      simp only [GraphThickening.sideInterval, cond_true, cond_false, mem_Ioo]
    · exact ⟨div_pos hc (add_pos hd hc),
        (div_lt_iff₀ (add_pos hd hc)).2 (by linarith)⟩
    · exact ⟨(lt_div_iff₀ (add_pos hc hd)).2 (by linarith),
        (div_lt_one (add_pos hc hd)).2 (by linarith)⟩

theorem isSideCondition_nodeCondition (F : Finset (Fin (upperThickening hK hM).edgeCount))
    (v : Fin (upperThickening hK hM).nodeCount) :
    IsSideCondition hK (nodeCondition hK hM F v) (nodeFace hK hM v) where
  convex := by
    intro l hl l' hl' a b ha hb hab
    have key : ∀ p p' q q' : ℝ, p < q → p' < q' → a * p + b * p' < a * q + b * q' :=
      fun p p' q q' h h' ↦ by
        rcases ha.eq_or_lt with rfl | ha'
        · rw [show b = 1 by linarith]
          simpa using h'
        · nlinarith [mul_lt_mul_of_pos_left h ha', mul_le_mul_of_nonneg_left h'.le hb]
    refine ⟨?_, fun e he he' ↦ key _ _ _ _ (hl.2 e he he') (hl'.2 e he he')⟩
    simpa using key 0 0 _ _ hl.1 hl'.1
  congr l l' h hl := by
    have hside : ∀ {r}, r ∈ sideFaces hK 3 → l r = l' r := fun {r} hr ↦ by
      obtain ⟨h1, h2⟩ := (mem_sideFaces hK).1 hr
      exact h r h1 (by omega)
    have hv := hside ((sideFaces hK 3).equivFin.symm v).2
    exact ⟨hv ▸ hl.1, fun e he he' ↦ hv ▸ hside endFace_mem ▸ hl.2 e he he'⟩
  isOpen := by
    have : weightsAt hK ⁻¹' nodeCondition hK hM F v = faceStar hK (nodeFace hK hM v) ∩
        ⋂ e ∈ {e : Fin (upperThickening hK hM).edgeCount × Bool |
            e.1 ∈ F ∧ endFace hK hM e = nodeFace hK hM v},
          {x : K.space | faceWeight hK (endFace hK hM (otherEnd e)) x <
            faceWeight hK (nodeFace hK hM v) x} := by
      ext x
      simp [nodeCondition, weightsAt, faceStar]
    rw [this]
    exact (isOpen_faceStar hK _).inter ((toFinite _).isOpen_biInter fun e _ ↦
      isOpen_lt (continuous_faceWeight hK _) (continuous_faceWeight hK _))
  mem_faces := ((mem_sideFaces hK).1 ((sideFaces hK 3).equivFin.symm v).2).1
  three_le_card := by
    have := ((mem_sideFaces hK).1 ((sideFaces hK 3).equivFin.symm v).2).2
    change 3 ≤ ((sideFaces hK 3).equivFin.symm v).1.card
    omega
  pos x hx := hx.1
  exists_centre := by
    have hne : ∀ e, endFace hK hM e = nodeFace hK hM v →
        endFace hK hM (otherEnd e) ≠ nodeFace hK hM v := fun e he h ↦ by
      have := congrArg Finset.card (h.trans he.symm)
      rw [card_endFace, card_endFace] at this
      obtain ⟨i, b⟩ := e
      cases b <;> simp [otherEnd] at this
    have hmem : nodeFace hK hM v ∈ K.faces :=
      ((mem_sideFaces hK).1 ((sideFaces hK 3).equivFin.symm v).2).1
    have key : ∀ r, 0 < (if r = nodeFace hK hM v then 1 / 2 else 0 : ℝ) →
        r = nodeFace hK hM v := fun r hr ↦ by
      by_contra h
      simp [h] at hr
    refine ⟨fun r ↦ if r = nodeFace hK hM v then 1 / 2 else 0,
      fun r ↦ by positivity, ?_, ⟨by simp, fun e _ he ↦ by simp [hne e he]⟩,
      fun r hr ↦ by rw [key r hr]; exact ⟨hmem, subset_rfl⟩,
      fun a b ha hb ↦ .inl (by rw [key a ha, key b hb]),
      fun r hr x hx ↦ by rw [key r hr]; exact hx.1⟩
    rw [Finset.sum_ite_eq', if_pos (hK.mem_toFinset.2 hmem)]

theorem isSideCondition_endCondition (e : Fin (upperThickening hK hM).edgeCount × Bool) :
    IsSideCondition hK (endCondition hK hM e) (endFace hK hM (e.1, false)) := by
  obtain ⟨hp, hps, hq, hqs⟩ : (endFace hK hM (otherEnd e)) ∈ K.faces ∧
      endFace hK hM (e.1, false) ⊆ endFace hK hM (otherEnd e) ∧ endFace hK hM e ∈ K.faces ∧
      endFace hK hM (e.1, false) ⊆ endFace hK hM e := by
    obtain ⟨i, b⟩ := e
    have hs := (endFace_false_ssubset (hK := hK) (hM := hM) i).subset
    refine ⟨((mem_sideFaces hK).1 endFace_mem).1, ?_, ((mem_sideFaces hK).1 endFace_mem).1, ?_⟩ <;>
      cases b <;> simp [otherEnd, hs]
  have hne : endFace hK hM (otherEnd e) ≠ endFace hK hM e := fun h ↦ by
    have := congrArg Finset.card h
    rw [card_endFace, card_endFace] at this
    obtain ⟨i, b⟩ := e
    cases b <;> simp [otherEnd] at this
  have hposAt : ∀ r, r = endFace hK hM (otherEnd e) ∨ r = endFace hK hM e → ∀ x,
      weightsAt hK x ∈ endCondition hK hM e → 0 < faceWeight hK r x := by
    rintro r (rfl | rfl) x hx
    exacts [hx.1, hx.1.trans hx.2]
  refine
    { convex := ?_
      congr := fun l l' h hl ↦ ?_
      isOpen := (isOpen_faceStar hK _).inter
        (isOpen_lt (continuous_faceWeight hK _) (continuous_faceWeight hK _))
      mem_faces := ((mem_sideFaces hK).1 endFace_mem).1
      three_le_card := by rw [card_endFace]; simp
      pos := fun x hx ↦ ?_
      exists_centre := ?_ }
  · intro l hl l' hl' a b ha hb hab
    have key : ∀ p p' q q' : ℝ, p < q → p' < q' → a * p + b * p' < a * q + b * q' :=
      fun p p' q q' h h' ↦ by
        rcases ha.eq_or_lt with rfl | ha'
        · rw [show b = 1 by linarith]
          simpa using h'
        · nlinarith [mul_lt_mul_of_pos_left h ha', mul_le_mul_of_nonneg_left h'.le hb]
    exact ⟨by simpa using key 0 0 _ _ hl.1 hl'.1, key _ _ _ _ hl.2 hl'.2⟩
  · have h3 : ∀ {e'}, 3 ≤ (endFace hK hM e').card := fun {e'} ↦ by
      rw [card_endFace]; cases e'.2 <;> simp
    change 0 < l' _ ∧ l' _ < l' _
    rw [← h _ hp h3, ← h _ hq h3]
    exact hl
  · obtain ⟨i, b⟩ := e
    cases b
    · exact hposAt _ (.inr rfl) x hx
    · exact hposAt _ (.inl rfl) x hx
  · refine ⟨fun r ↦ (if r = endFace hK hM (otherEnd e) then (1 / 6 : ℝ) else 0) +
      (if r = endFace hK hM e then 1 / 3 else 0), fun r ↦ by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (hK.mem_toFinset.2 hp), if_pos (hK.mem_toFinset.2 hq)]
      norm_num
    · simp [endCondition, hne, hne.symm]
      norm_num
    · intro r hr
      rcases em (r = endFace hK hM (otherEnd e)) with h | h
      · exact h ▸ ⟨hp, hps⟩
      rcases em (r = endFace hK hM e) with h' | h'
      · exact h' ▸ ⟨hq, hqs⟩
      · simp [h, h'] at hr
    · intro a b ha hb
      have key : ∀ r, 0 < (if r = endFace hK hM (otherEnd e) then (1 / 6 : ℝ) else 0) +
          (if r = endFace hK hM e then 1 / 3 else 0) →
          r = endFace hK hM (otherEnd e) ∨ r = endFace hK hM e := fun r hr ↦ by
        by_contra! h
        simp [h.1, h.2] at hr
      obtain ⟨i, c⟩ := e
      have hs := (endFace_false_ssubset (hK := hK) (hM := hM) i).subset
      rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl <;> cases c <;>
        simp [otherEnd, hs]
    · intro r hr
      refine hposAt r ?_
      by_contra! h
      simp [h.1, h.2] at hr

section Model

variable (F) (v)

/-- The product of three transitions round a triangle at a node is a class of the side meridian of
the edge from the node to it. -/
theorem isEndClass_of_transitions {x : sideRegion hK (nodeCondition hK hM F v)}
    {t : nodeFace hK hM v → nodeFace hK hM v →
      FundamentalGroup (sideRegion hK (nodeCondition hK hM F v)) x}
    (htri : ∀ {i j k : nodeFace hK hM v} {a b c : sideRegion hK (nodeCondition hK hM F v)}
      (α : Path a b) (β : Path b c) (γ : Path c a),
      (∀ s, (α s : K.space) ∈ vertexPiece hK (nodeCondition hK hM F v) i) →
      (∀ s, (β s : K.space) ∈ vertexPiece hK (nodeCondition hK hM F v) j) →
      (∀ s, (γ s : K.space) ∈ vertexPiece hK (nodeCondition hK hM F v) k) →
        IsLoopClass (t k i * t j k * t i j) (cls ((α.trans β).trans γ)))
    (he : endFace hK hM e = nodeFace hK hM v) {o p q : nodeFace hK hM v}
    (ho : (o : E) ∈ endFace hK hM (e.1, false)) (hp : (p : E) ∈ endFace hK hM (e.1, false))
    (hq : (q : E) ∈ endFace hK hM (e.1, false)) (hop : o ≠ p) (hpq : p ≠ q) (hqo : q ≠ o) :
    (upperThickening hK hM).IsEndClass (t q o * t p q * t o p) e := by
  have hpure := exists_topFace_superset_of_closed hK hM
  have hD := isSideCondition_endCondition (hK := hK) (hM := hM) e
  have hLR : sideRegion hK (endCondition hK hM e) ⊆ sideRegion hK (nodeCondition hK hM F v) := by
    rw [← layer_eq, ← nodeRegion_eq, ← endNode_eq_iff.2 he]
    exact GraphThickening.layer_sideInterval_subset_nodeRegion e
  obtain ⟨-, y, -, u, hu1, hu2, hu3, hu4, -, hutri⟩ := hD.exists_transitions hpure ho
  obtain ⟨a, b, c, α, β, γ, hα, hβ, hγ⟩ := hD.exists_triangle hpure ho hp hq
    (Subtype.coe_injective.ne hop) (Subtype.coe_injective.ne hpq) (Subtype.coe_injective.ne hqo)
  set o' : endFace hK hM (e.1, false) := ⟨o, ho⟩
  set p' : endFace hK hM (e.1, false) := ⟨p, hp⟩
  set q' : endFace hK hM (e.1, false) := ⟨q, hq⟩
  have hopq : ∀ i, i = o' ∨ i = p' ∨ i = q' := fun i ↦ by
    have hc : ({(o : E), (p : E), (q : E)} : Finset E) = endFace hK hM (e.1, false) := by
      refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ho, hp, hq]) ?_
      rw [card_endFace, Finset.card_insert_of_notMem, Finset.card_pair] <;>
        simp [hop, hpq, hqo.symm]
    have hi := i.2
    simp only [← hc, Finset.mem_insert, Finset.mem_singleton] at hi
    simpa [o', p', q', Subtype.ext_iff] using hi
  have hz : ∀ g, g ∈ Subgroup.zpowers (u p' q') := fun g ↦ by
    refine (eq_top_iff.1 hu4.symm.symm).trans ((Subgroup.closure_le _).2 ?_) (Subgroup.mem_top g)
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change u i j ∈ Subgroup.zpowers (u p' q')
    rcases hopq i with rfl | rfl | rfl <;> rcases hopq j with rfl | rfl | rfl <;>
      first
        | (rw [hu1]; exact one_mem _)
        | (rw [hu3]; exact one_mem _)
        | (rw [hu2 o', hu3, inv_one]; exact one_mem _)
        | exact Subgroup.mem_zpowers _
        | (rw [hu2 p' q']; exact inv_mem (Subgroup.mem_zpowers _))
  have hclass := hutri α β γ hα hβ hγ (i := o') (j := p') (k := q')
  rw [hu2 o' q', hu3, hu3, inv_one, one_mul, mul_one] at hclass
  have hmer : IsLoopClass (u p' q') (cls ((upperThickening hK hM).meridianLoop e.1
      (GraphThickening.sideProgress_mem e.2).1
      (show ∀ s, (upperThickening hK hM).meridian e.1 (GraphThickening.sideProgress e.2) s ∈
          sideRegion hK (endCondition hK hM e) from
        layer_eq e ▸ GraphThickening.meridian_mem_layer
          (GraphThickening.sideProgress_mem_sideInterval e.2)))) :=
    GraphThickening.isLoopClass_meridianLoop (GraphThickening.convex_sideInterval e.2)
      (GraphThickening.sideInterval_subset e.2)
      (GraphThickening.sideProgress_mem_sideInterval e.2) (layer_eq e).symm hz
  let f : C(sideRegion hK (endCondition hK hM e), sideRegion hK (nodeCondition hK hM F v)) :=
    setInclusion hLR
  have hmem : ∀ {w} {s : sideRegion hK (endCondition hK hM e)},
      (s : K.space) ∈ vertexPiece hK (endCondition hK hM e) w →
      (f s : K.space) ∈ vertexPiece hK (nodeCondition hK hM F v) w := fun hs ↦ ⟨hLR hs.1, hs.2⟩
  have hnode := htri (α.map f.continuous) (β.map f.continuous) (γ.map f.continuous)
    (fun s ↦ hmem (hα s)) (fun s ↦ hmem (hβ s)) (fun s ↦ hmem (hγ s))
  have hloop : cls ((((α.map f.continuous).trans (β.map f.continuous))).trans
      (γ.map f.continuous)) = (cls ((α.trans β).trans γ)).map f := by
    rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans]
  rw [hloop] at hnode
  exact ⟨fun s ↦ hLR ((layer_eq e).subset (GraphThickening.meridian_mem_layer
      (GraphThickening.sideProgress_mem_sideInterval e.2) s)),
    (hclass.map f).trans_class (hmer.map f) hnode⟩

/-- At a triangle the side meridians of the two edges form a hole system. -/
theorem hasHoleModel_triangle (hv : (nodeFace hK hM v).card = 3) :
    (upperThickening hK hM).HasHoleModel (sideRegion hK (nodeCondition hK hM F v))
      fun e ↦ endFace hK hM e = nodeFace hK hM v := by
  classical
  have hpure := exists_topFace_superset_of_closed hK hM
  have hD := isSideCondition_nodeCondition (hK := hK) (hM := hM) F v
  let f : (nodeFace hK hM v) ≃ Fin 3 := (nodeFace hK hM v).equivFinOfCardEq hv
  obtain ⟨hconn, x, -, t, ht1, ht2, ht3, ht4, ht5, htri⟩ :=
    hD.exists_transitions hpure (f.symm 0).2
  -- the two ends
  have htwo : (Finset.univ.filter fun e : Fin (upperThickening hK hM).edgeCount × Bool ↦
      endFace hK hM e = nodeFace hK hM v).card =
      2 := by
    rw [← card_filter_topFaces_eq_two hK hM hD.mem_faces hv]
    refine Finset.card_bij (fun e _ ↦ endFace hK hM (e.1, true)) (fun e he ↦ ?_)
      (fun e₁ he₁ e₂ he₂ h ↦ ?_) fun q hq ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨i, b⟩ := e
      cases b
      · exact Finset.mem_filter.2 ⟨(mem_topFaces hK).2 ⟨((mem_sideFaces hK).1 endFace_mem).1,
          card_endFace⟩, he ▸ (endFace_false_ssubset i).subset⟩
      · exact absurd (congrArg Finset.card he) (by rw [card_endFace, hv]; simp)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      obtain ⟨i, b⟩ := e₁
      obtain ⟨j, b'⟩ := e₂
      have := congrArg Finset.card he₁
      rw [card_endFace, hv] at this
      obtain rfl : b = false := by cases b <;> [rfl; simp at this]
      have := congrArg Finset.card he₂
      rw [card_endFace, hv] at this
      obtain rfl : b' = false := by cases b' <;> [rfl; simp at this]
      exact Prod.ext ((sideEdges hK 3).equivFin.symm.injective
        (Subtype.ext (Prod.ext (he₁.trans he₂.symm) h))) rfl
    · obtain ⟨hq, hsq⟩ := Finset.mem_filter.1 hq
      obtain ⟨hqK, hqc⟩ := (mem_topFaces hK).1 hq
      have hqe : ((nodeFace hK hM v), q) ∈ sideEdges hK 3 := (mem_sideEdges hK).2
        ⟨(mem_sideFaces hK).2 ⟨hD.mem_faces, .inl hv⟩, (mem_sideFaces hK).2 ⟨hqK, .inr hqc⟩,
          hsq.ssubset_of_ne fun h ↦ by rw [h] at hv; omega⟩
      exact ⟨((sideEdges hK 3).equivFin ⟨_, hqe⟩, false),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simp only [endFace, cond_false, Equiv.symm_apply_apply]⟩,
        by simp only [endFace, cond_true, Equiv.symm_apply_apply]⟩
  obtain ⟨e₁, e₂, hne, hpair⟩ := Finset.card_eq_two.1 htwo
  have hends : ∀ e, endFace hK hM e = (nodeFace hK hM v) ↔ e = e₁ ∨ e = e₂ := fun e ↦ by
    simpa using Finset.ext_iff.1 hpair e
  let z := t (f.symm 1) (f.symm 2)
  have h0 : ∀ i, t (f.symm 0) i = 1 := ht3
  have h0' : ∀ i, t i (f.symm 0) = 1 := fun i ↦ by rw [ht2 (f.symm 0), h0, inv_one]
  have hz : ∀ e, endFace hK hM e = (nodeFace hK hM v) →
      (upperThickening hK hM).IsEndClass z e := fun e he ↦ by
    have hfalse : endFace hK hM (e.1, false) = (nodeFace hK hM v) := by
      obtain ⟨i, b⟩ := e
      cases b
      · exact he
      · exact absurd (congrArg Finset.card he) (by rw [card_endFace, hv]; simp)
    have h := isEndClass_of_transitions F v htri he (o := f.symm 0) (p := f.symm 1) (q := f.symm 2)
      (by rw [hfalse]; exact (f.symm 0).2) (by rw [hfalse]; exact (f.symm 1).2)
      (by rw [hfalse]; exact (f.symm 2).2)
      (by simp) (by simp) (by simp)
    rwa [h0', h0, one_mul, mul_one] at h
  refine ⟨hconn, x, [e₁, e₂], fun e ↦ if e = e₁ then z else z⁻¹, ⟨by simp [hne], ?_, ?_, ?_⟩,
    fun e ↦ by simp [hends], fun e he ↦ ?_⟩
  · simp [hne.symm]
  · rw [eq_top_iff, ← ht4, Subgroup.closure_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨i, rfl⟩ := f.symm.surjective i
    obtain ⟨j, rfl⟩ := f.symm.surjective j
    have hzmem : z ∈ Subgroup.closure ((fun e ↦ if e = e₁ then z else z⁻¹) '' {e | e ∈ [e₁, e₂]}) :=
      Subgroup.subset_closure ⟨e₁, by simp, by simp⟩
    change t (f.symm i) (f.symm j) ∈ _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
        first
          | (simp only [h0, h0', ht1]; exact one_mem _)
          | exact hzmem
          | (rw [ht2 (f.symm 1) (f.symm 2)]; exact inv_mem hzmem)
  · intro H _ a ha
    let M : Fin 3 → Fin 3 → H := fun i j ↦
      if i = 1 ∧ j = 2 then a e₁ else if i = 2 ∧ j = 1 then (a e₁)⁻¹ else 1
    obtain ⟨ψ, hψ⟩ := ht5 (fun i j ↦ M (f i) (f j)) (fun i ↦ by
        simp only [M]; split_ifs <;> first | rfl | omega)
      (fun i j ↦ by
        generalize f i = i; generalize f j = j
        fin_cases i <;> fin_cases j <;> simp [M])
      (fun i ↦ by simp [M])
    refine ⟨ψ, fun e he ↦ ?_⟩
    have hψz : ψ z = a e₁ := by simp [z, hψ, M]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [hψz]
    · simp only [hne.symm, if_false, map_inv, hψz]
      simpa using (eq_inv_of_mul_eq_one_right (by simpa using ha)).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simpa using hz _ ((hends _).2 (.inl rfl))
    · simpa [hne.symm] using (hz _ ((hends _).2 (.inr rfl))).inv

/-- At a tetrahedron the side meridians of the four edges form a hole system. -/
theorem hasHoleModel_tetrahedron (hv : (nodeFace hK hM v).card = 4) :
    (upperThickening hK hM).HasHoleModel (sideRegion hK (nodeCondition hK hM F v))
      fun e ↦ endFace hK hM e = nodeFace hK hM v := by
  classical
  have hpure := exists_topFace_superset_of_closed hK hM
  have hD := isSideCondition_nodeCondition (hK := hK) (hM := hM) F v
  let f : (nodeFace hK hM v) ≃ Fin 4 := (nodeFace hK hM v).equivFinOfCardEq hv
  obtain ⟨hconn, x, -, t, ht1, ht2, ht3, ht4, ht5, htri⟩ :=
    hD.exists_transitions hpure (f.symm 0).2
  have herase : ∀ k : Fin 4, ((nodeFace hK hM v).erase (f.symm k : E), (nodeFace hK hM v)) ∈
      sideEdges hK 3 := fun k ↦
    (mem_sideEdges hK).2 ⟨(mem_sideFaces hK).2 ⟨K.down_closed hD.mem_faces
        (Finset.erase_subset _ _) (Finset.card_pos.1 (by
          rw [Finset.card_erase_of_mem (f.symm k).2]; omega)),
        .inl (by rw [Finset.card_erase_of_mem (f.symm k).2]; omega)⟩,
      (mem_sideFaces hK).2 ⟨hD.mem_faces, .inr hv⟩, Finset.erase_ssubset (f.symm k).2⟩
  let E₄ : Fin 4 → Fin (upperThickening hK hM).edgeCount × Bool := fun k ↦
    ((sideEdges hK 3).equivFin ⟨_, herase k⟩, true)
  have hEface : ∀ k, endFace hK hM (E₄ k) = (nodeFace hK hM v) ∧
      endFace hK hM ((E₄ k).1, false) = (nodeFace hK hM v).erase (f.symm k : E) := fun k ↦ by
    simp [E₄, endFace]
  have hEinj : Function.Injective E₄ := fun k l h ↦ by
    have h' := (hEface k).2.symm.trans ((congrArg (fun e ↦ endFace hK hM (e.1, false)) h).trans
      (hEface l).2)
    exact f.symm.injective (Subtype.ext (Finset.erase_injOn (nodeFace hK hM v)
      (f.symm k).2 (f.symm l).2 h'))
  have hends : ∀ e, endFace hK hM e = (nodeFace hK hM v) ↔ ∃ k, E₄ k = e := fun e ↦ by
    refine ⟨fun he ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (hEface k).1⟩
    obtain ⟨i, b⟩ := e
    obtain rfl : b = true := by
      have := congrArg Finset.card he
      rw [card_endFace, hv] at this
      cases b <;> [simp at this; rfl]
    have hsub := endFace_false_ssubset (hK := hK) (hM := hM) i
    rw [he] at hsub
    obtain ⟨w, hw, hwn⟩ := (Finset.ssubset_iff_of_subset hsub.subset).1 hsub
    have hτ : endFace hK hM (i, false) = (nodeFace hK hM v).erase w :=
        Finset.eq_of_subset_of_card_le
      (fun y hy ↦ Finset.mem_erase.2 ⟨fun h ↦ hwn (h ▸ hy), hsub.subset hy⟩) (by
        rw [Finset.card_erase_of_mem hw, card_endFace, hv]
        simp)
    refine ⟨f ⟨w, hw⟩, Prod.ext ?_ rfl⟩
    apply (sideEdges hK 3).equivFin.symm.injective
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [show (((sideEdges hK 3).equivFin.symm i).1).1 = (nodeFace hK hM v).erase w from hτ]
      simp [E₄]
    · rw [show (((sideEdges hK 3).equivFin.symm i).1).2 = (nodeFace hK hM v) from he]
      simp [E₄]
  let τ : Fin 4 → Fin 4 → FundamentalGroup (sideRegion hK (nodeCondition hK hM F v)) x :=
    fun i j ↦ t (f.symm i) (f.symm j)
  have hface : ∀ k o p q : Fin 4, o ≠ k → p ≠ k → q ≠ k → o ≠ p → p ≠ q → q ≠ o →
      (upperThickening hK hM).IsEndClass (τ q o * τ p q * τ o p) (E₄ k) := by
    intro k o p q hok hpk hqk hop hpq hqo
    have hmem : ∀ j, j ≠ k → (f.symm j : E) ∈ endFace hK hM ((E₄ k).1, false) := fun j hj ↦ by
      rw [(hEface k).2]
      exact Finset.mem_erase.2
        ⟨fun h ↦ hj (f.symm.injective (Subtype.ext h)), (f.symm j).2⟩
    exact isEndClass_of_transitions F v htri (hEface k).1 (hmem o hok) (hmem p hpk) (hmem q hqk)
      (f.symm.injective.ne hop) (f.symm.injective.ne hpq) (f.symm.injective.ne hqo)
  have hτ0 : ∀ i, τ 0 i = 1 := fun i ↦ ht3 _
  have hτ0' : ∀ i, τ i 0 = 1 := fun i ↦ by
    change t _ _ = 1
    rw [ht2 (f.symm 0), ht3, inv_one]
  let C : Fin 4 → FundamentalGroup (sideRegion hK (nodeCondition hK hM F v)) x :=
    ![(τ 3 1 * τ 2 3 * τ 1 2)⁻¹, τ 2 3, τ 3 1, τ 1 2]
  let c : Fin (upperThickening hK hM).edgeCount × Bool →
      FundamentalGroup (sideRegion hK (nodeCondition hK hM F v)) x :=
    Function.extend E₄ C 1
  have hc : ∀ k, c (E₄ k) = C k := fun k ↦ hEinj.extend_apply _ _ k
  have hC : ∀ k, (upperThickening hK hM).IsEndClass (C k) (E₄ k) := by
    intro k
    fin_cases k
    · exact (hface 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).inv
    · simpa [C, hτ0, hτ0'] using hface 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · simpa [C, hτ0, hτ0'] using hface 2 0 3 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · simpa [C, hτ0, hτ0'] using hface 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
  have hl : ∀ e, e ∈ [E₄ 2, E₄ 1, E₄ 3, E₄ 0] ↔ ∃ k, E₄ k = e := fun e ↦ by
    simp [Fin.exists_fin_succ, eq_comm]
    tauto
  refine ⟨hconn, x, [E₄ 2, E₄ 1, E₄ 3, E₄ 0], c, ⟨?_, ?_, ?_, ?_⟩,
    fun e ↦ (hl e).trans (hends e).symm,
    fun e he ↦ ?_⟩
  · simp [hEinj.eq_iff]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hc, mul_one]
    change τ 3 1 * (τ 2 3 * (τ 1 2 * (τ 3 1 * τ 2 3 * τ 1 2)⁻¹)) = 1
    group
  · rw [eq_top_iff, ← ht4, Subgroup.closure_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨i, rfl⟩ := f.symm.surjective i
    obtain ⟨j, rfl⟩ := f.symm.surjective j
    set N := Subgroup.closure (c '' {e | e ∈ [E₄ 2, E₄ 1, E₄ 3, E₄ 0]})
    have hN : ∀ k, C k ∈ N := fun k ↦
      Subgroup.subset_closure ⟨E₄ k, (hl _).2 ⟨k, rfl⟩, hc k⟩
    have hinv : ∀ i j, τ i j ∈ N → τ j i ∈ N := fun i j h ↦ by
      change t _ _ ∈ N
      rw [ht2 (f.symm i)]
      exact inv_mem h
    change τ i j ∈ N
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals
      first
        | (simp only [τ, ht1]; exact one_mem _)
        | (simp only [hτ0, hτ0']; exact one_mem _)
        | exact hN 1
        | exact hN 2
        | exact hN 3
        | exact hinv _ _ (hN 1)
        | exact hinv _ _ (hN 2)
        | exact hinv _ _ (hN 3)
  · intro H _ a ha
    let M : Fin 4 → Fin 4 → H :=
      ![![1, 1, 1, 1], ![1, 1, a (E₄ 3), (a (E₄ 2))⁻¹], ![1, (a (E₄ 3))⁻¹, 1, a (E₄ 1)],
        ![1, a (E₄ 2), (a (E₄ 1))⁻¹, 1]]
    obtain ⟨ψ, hψ⟩ := ht5 (fun i j ↦ M (f i) (f j))
      (fun i ↦ by generalize f i = i; fin_cases i <;> simp [M])
      (fun i j ↦ by
        generalize f i = i; generalize f j = j
        fin_cases i <;> fin_cases j <;> simp [M])
      (fun i ↦ by
        rw [Equiv.apply_symm_apply]
        generalize f i = i
        fin_cases i <;> simp [M])
    have hψτ : ∀ i j, ψ (τ i j) = M i j := fun i j ↦ by simp [τ, hψ]
    refine ⟨ψ, fun e he ↦ ?_⟩
    obtain ⟨k, rfl⟩ := (hl e).1 he
    have ha' : a (E₄ 2) * a (E₄ 1) * a (E₄ 3) * a (E₄ 0) = 1 := by
      simpa [mul_assoc] using ha
    rw [hc]
    fin_cases k
    · change ψ (τ 3 1 * τ 2 3 * τ 1 2)⁻¹ = a (E₄ 0)
      rw [map_inv, map_mul, map_mul, hψτ, hψτ, hψτ]
      exact (eq_inv_of_mul_eq_one_right ha').symm
    · exact hψτ 2 3
    · exact hψτ 3 1
    · exact hψτ 1 2
  · obtain ⟨k, rfl⟩ := (hl e).1 he
    exact (hc k).symm ▸ hC k

/-- At every node of the thickened dual graph the side meridians form a hole system. -/
theorem hasHoleModel_nodeRegion :
    (upperThickening hK hM).HasHoleModel ((upperThickening hK hM).nodeRegion F v)
      fun e ↦ (upperThickening hK hM).endNode e = v := by
  rw [nodeRegion_eq, funext fun e ↦ propext (endNode_eq_iff (e := e) (v := v))]
  rcases ((mem_sideFaces hK).1 ((sideFaces hK 3).equivFin.symm v).2).2 with h | h
  exacts [hasHoleModel_triangle F v h, hasHoleModel_tetrahedron F v h]

end Model

/-- The side meridians of the edges off a maximal tree of the thickened dual graph form a hole
system of the cut shell. -/
theorem hasHoleModel_cutShell
    (hcard : F.card + (upperThickening hK hM).nodeCount = (upperThickening hK hM).edgeCount + 1)
    (hwalk : ∀ v w, Relation.ReflTransGen (fun a b ↦ ∃ i ∉ F,
      ({(upperThickening hK hM).src i, (upperThickening hK hM).tgt i} :
        Set (Fin (upperThickening hK hM).nodeCount)) = {a, b}) v w) :
    (upperThickening hK hM).HasHoleModel
      ((upperThickening hK hM).cutShell (F : Set (Fin (upperThickening hK hM).edgeCount)))
      fun e ↦ e.1 ∈ F :=
  GraphThickening.hasHoleModel_cutShell hM.exists_simplyConnected_nhds hcard hwalk
    fun v ↦ hasHoleModel_nodeRegion F v

/-- The hole models of the cut shells pass to the images of the thickened dual graph. -/
theorem hasHoleModel_cutShell_map {Y : Type*} [TopologicalSpace Y] (φ : K.space ≃ₜ Y)
    (hcard : F.card + (upperThickening hK hM).nodeCount = (upperThickening hK hM).edgeCount + 1)
    (hwalk : ∀ v w, Relation.ReflTransGen (fun a b ↦ ∃ i ∉ F,
      ({(upperThickening hK hM).src i, (upperThickening hK hM).tgt i} :
        Set (Fin (upperThickening hK hM).nodeCount)) = {a, b}) v w) :
    ((upperThickening hK hM).map φ).HasHoleModel
      (((upperThickening hK hM).map φ).cutShell (F : Set (Fin (upperThickening hK hM).edgeCount)))
      fun e ↦ e.1 ∈ F := by
  rw [GraphThickening.cutShell_map]
  exact (hasHoleModel_cutShell hcard hwalk).map φ

end upperThickening

end Canon
