/-
Removing half discs does not change the homotopy type.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Radius

/-!
# Pushing a capped surface inwards

A capped surface is pushed inwards near the half discs of radius `1` of its half plane charts,
within the half discs of radius `4`. So removing these half discs does not change the homotopy type
of the surface, nor that of a part that contains or avoids the larger half discs.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.nonempty_homotopyEquiv_opened`: the homotopy equivalence.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

open OpenClosedTFT Manifold

/-- Two subsets are homotopy equivalent if a homotopy of the space that starts at the identity keeps
both of them and carries the larger one into the smaller one. -/
theorem nonempty_homotopyEquiv_of_push {X : Type*} [TopologicalSpace X] {U W : Set X} (hUW : U ⊆ W)
    {F : I × X → X} (hF : Continuous F) (h0 : ∀ x, F (0, x) = x) (hU : ∀ t, ∀ x ∈ U, F (t, x) ∈ U)
    (hW : ∀ t, ∀ x ∈ W, F (t, x) ∈ W) (h1 : ∀ x ∈ W, F (1, x) ∈ U) :
    Nonempty (ContinuousMap.HomotopyEquiv U W) := by
  have hF1 : Continuous fun x => F (1, x) := hF.comp (Continuous.prodMk_right 1)
  have hG : ∀ V : Set X, Continuous fun p : I × V => F (p.1, p.2) := fun V =>
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact ⟨
    { toFun := ⟨inclusion hUW, continuous_inclusion hUW⟩
      invFun := ⟨fun x => ⟨F (1, x), h1 x x.2⟩, (hF1.comp continuous_subtype_val).subtype_mk _⟩
      left_inv := ContinuousMap.Homotopic.symm ⟨
        { toFun := fun p => ⟨F (p.1, p.2), hU p.1 p.2 p.2.2⟩
          continuous_toFun := (hG U).subtype_mk _
          map_zero_left := fun x => Subtype.ext (h0 x)
          map_one_left := fun x => rfl }⟩
      right_inv := ContinuousMap.Homotopic.symm ⟨
        { toFun := fun p => ⟨F (p.1, p.2), hW p.1 p.2 p.2.2⟩
          continuous_toFun := (hG W).subtype_mk _
          map_zero_left := fun x => Subtype.ext (h0 x)
          map_one_left := fun x => rfl }⟩ }⟩

namespace CappedSurface

/-- How far a point is pushed. -/
def pushLength (t : I) (y : EuclideanHalfSpace 2) : ℝ := t * (2 * max 0 (min 1 (2 - ‖y.1‖)))

/-- Points are pushed inwards. -/
theorem pushLength_nonneg (t : I) (y : EuclideanHalfSpace 2) : 0 ≤ pushLength t y :=
  mul_nonneg t.2.1 (mul_nonneg zero_le_two (le_max_left _ _))

/-- The half plane, pushed inwards near the half disc of radius `1`. -/
def push (t : I) (y : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[y.1 0 + pushLength t y, y.1 1], add_nonneg y.2 (pushLength_nonneg t y)⟩

/-- Pushing is continuous. -/
theorem continuous_push : Continuous fun p : I × EuclideanHalfSpace 2 => push p.1 p.2 := by
  have h : Continuous fun p : I × EuclideanHalfSpace 2 => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk ?_ _
  unfold pushLength
  fun_prop

/-- Pushing starts at the identity. -/
theorem push_zero (y : EuclideanHalfSpace 2) : push 0 y = y := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [push, pushLength]

/-- The points of norm at least `2` stay fixed. -/
theorem push_of_two_le (t : I) {y : EuclideanHalfSpace 2} (hy : 2 ≤ ‖y.1‖) : push t y = y := by
  have h : pushLength t y = 0 := by
    rw [pushLength, max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [push, h]

/-- The norm in coordinates. -/
theorem norm_sq_plane (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Pushing does not decrease the norm. -/
theorem norm_le_norm_push (t : I) (y : EuclideanHalfSpace 2) : ‖y.1‖ ≤ ‖(push t y).1‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_plane, norm_sq_plane]
  have h1 := pushLength_nonneg t y
  have h2 : 0 ≤ y.1 0 := y.2
  have h3 : (push t y).1 0 = y.1 0 + pushLength t y := rfl
  have h4 : (push t y).1 1 = y.1 1 := rfl
  rw [h3, h4]
  nlinarith

/-- The half disc of radius `1` is pushed off itself. -/
theorem one_lt_norm_push_one {y : EuclideanHalfSpace 2} (hy : ‖y.1‖ ≤ 1) : 1 < ‖(push 1 y).1‖ := by
  have h2 : 0 ≤ y.1 0 := y.2
  have h : pushLength 1 y = 2 := by
    rw [pushLength, min_eq_left (by linarith), max_eq_right zero_le_one]
    simp
  have h3 : (push 1 y).1 0 = y.1 0 + 2 := congrArg (y.1 0 + ·) h
  have h5 : (push 1 y).1 0 ≤ ‖(push 1 y).1‖ :=
    (le_abs_self _).trans (PiLp.norm_apply_le (push 1 y).1 0)
  linarith

/-- The points that move stay in the half disc of radius `4`. -/
theorem norm_push_le (t : I) {y : EuclideanHalfSpace 2} (hy : ‖y.1‖ ≤ 2) : ‖(push t y).1‖ ≤ 4 := by
  have h : (push t y).1 = y.1 + pushLength t y • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [push]
  have h1 : pushLength t y ≤ 2 := by
    have h2 : max 0 (min 1 (2 - ‖y.1‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h3 : (0 : ℝ) ≤ max 0 (min 1 (2 - ‖y.1‖)) := le_max_left _ _
    have := t.2.2
    have := t.2.1
    unfold pushLength
    nlinarith
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (pushLength_nonneg t y), PiLp.norm_single, norm_one,
    mul_one]
  linarith

variable {ι : Type} (M : CappedSurface ι)

/-- A point lies in a chart or outside all charts. -/
theorem exists_cap_eq_or (x : M.carrier) : (∃ i y, M.cap i y = x) ∨ x ∉ range M.caps :=
  or_iff_not_imp_left.2 fun h ⟨p, hp⟩ => h ⟨p.1, p.2, hp⟩

/-- A homotopy of the half plane which leaves the points of norm at least `2` fixed moves the points
of all charts, continuously on the whole surface. -/
theorem continuous_collarConj_caps [Finite ι]
    {f : I × EuclideanHalfSpace 2 → EuclideanHalfSpace 2} (hf : Continuous f)
    (hf2 : ∀ t y, 2 ≤ ‖y.1‖ → f (t, y) = y) : Continuous fun p : I × M.carrier =>
      collarConj M.caps (Prod.map id fun y => f (p.1, y)) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  obtain ⟨i, y, rfl⟩ | hx := M.exists_cap_eq_or x
  · have he : IsOpenEmbedding (M.cap i) :=
      (M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenEmbedding_of_injective
        (M.injective_cap i)
    have h1 : ContinuousAt ((fun p : I × M.carrier =>
        collarConj M.caps (Prod.map id fun y => f (p.1, y)) p.2) ∘ Prod.map id (M.cap i)) (t, y) :=
      (he.continuous.comp hf).continuousAt.congr (Eventually.of_forall fun p =>
        (collarConj_apply M.injective_caps (Prod.map id fun y => f (p.1, y)) (i, p.2)).symm)
    exact (IsOpenEmbedding.id.prodMap he).continuousAt_iff.1 h1
  · have hK : IsClosed (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ 2}) := isClosed_iUnion_of_finite fun i =>
      ((isCompact_halfPlane 2).image (M.isLocalDiffeomorph_cap i).contMDiff.continuous).isClosed
    refine continuousAt_snd.congr ?_
    have hxK : x ∈ (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ 2})ᶜ := fun h => by
      obtain ⟨i, y, -, rfl⟩ := mem_iUnion.1 h
      exact hx ⟨(i, y), rfl⟩
    filter_upwards [continuousAt_snd.eventually_mem (hK.isOpen_compl.mem_nhds hxK)] with p hp
    obtain ⟨i, y, hy⟩ | hp' := M.exists_cap_eq_or p.2
    · have hy2 : 2 ≤ ‖y.1‖ := (not_le.1 fun h => hp (mem_iUnion.2 ⟨i, y, h, hy⟩)).le
      rw [← hy]
      exact (collarConj_apply_of_eq (q := (i, y)) M.injective_caps
        (Prod.ext rfl (hf2 p.1 y hy2))).symm
    · exact (collarConj_of_notMem_range hp' _).symm

/-- The surface, pushed inwards near the half discs of radius `1` of its charts. -/
def pushMap (t : I) (x : M.carrier) : M.carrier := collarConj M.caps (Prod.map id (push t)) x

/-- The push in a chart. -/
theorem pushMap_cap (t : I) (i : ι) (y : EuclideanHalfSpace 2) :
    M.pushMap t (M.cap i y) = M.cap i (push t y) :=
  collarConj_apply M.injective_caps _ (i, y)

/-- The points outside the charts stay fixed. -/
theorem pushMap_of_notMem (t : I) {x : M.carrier} (hx : x ∉ range M.caps) : M.pushMap t x = x :=
  collarConj_of_notMem_range hx _

/-- Pushing starts at the identity. -/
theorem pushMap_zero (x : M.carrier) : M.pushMap 0 x = x := by
  obtain ⟨i, y, rfl⟩ | hx := M.exists_cap_eq_or x
  · rw [pushMap_cap, push_zero]
  · exact M.pushMap_of_notMem 0 hx

/-- Pushing is continuous. -/
theorem continuous_pushMap [Finite ι] : Continuous fun p : I × M.carrier => M.pushMap p.1 p.2 :=
  M.continuous_collarConj_caps continuous_push fun t _ => push_of_two_le t

/-- The points of a chart outside the half discs. -/
theorem cap_mem_opened_iff (i : ι) (y : EuclideanHalfSpace 2) :
    M.cap i y ∈ M.opened ↔ 1 < ‖y.1‖ := by
  simp only [opened, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h => not_le.1 fun hy => h i ⟨y, hy, rfl⟩, fun hy j ⟨z, hz, hzy⟩ => hy.not_ge ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (M.injective_caps (a₁ := (j, z)) (a₂ := (i, y)) hzy)
  exact hz

/-- The points outside the charts are outside the half discs. -/
theorem mem_opened_of_notMem {x : M.carrier} (hx : x ∉ range M.caps) : x ∈ M.opened := fun h => by
  obtain ⟨i, y, -, rfl⟩ := mem_iUnion.1 h
  exact hx ⟨(i, y), rfl⟩

/-- Pushing keeps the surface without the half discs. -/
theorem pushMap_mem_opened (t : I) {x : M.carrier} (hx : x ∈ M.opened) :
    M.pushMap t x ∈ M.opened := by
  obtain ⟨i, y, rfl⟩ | hx' := M.exists_cap_eq_or x
  · rw [pushMap_cap, cap_mem_opened_iff]
    exact ((M.cap_mem_opened_iff i y).1 hx).trans_le (norm_le_norm_push t y)
  · rwa [M.pushMap_of_notMem t hx']

/-- At the end all points are outside the half discs. -/
theorem pushMap_one_mem_opened (x : M.carrier) : M.pushMap 1 x ∈ M.opened := by
  obtain ⟨i, y, rfl⟩ | hx := M.exists_cap_eq_or x
  · rw [pushMap_cap, cap_mem_opened_iff]
    rcases le_or_gt ‖y.1‖ 1 with hy | hy
    · exact one_lt_norm_push_one hy
    · exact hy.trans_le (norm_le_norm_push 1 y)
  · rw [M.pushMap_of_notMem 1 hx]
    exact M.mem_opened_of_notMem hx

/-- Removing the half discs of radius `1` does not change the homotopy type of the surface, nor that
of a part of the surface that contains or avoids each half disc of radius `4`. -/
theorem nonempty_homotopyEquiv_opened [Finite ι] {W : Set M.carrier}
    (hW : ∀ i y z, ‖y.1‖ ≤ 4 → ‖z.1‖ ≤ 4 → M.cap i y ∈ W → M.cap i z ∈ W) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(M.opened ∩ W) W) := by
  have hFW : ∀ t, ∀ x ∈ W, M.pushMap t x ∈ W := fun t x hx => by
    obtain ⟨i, y, rfl⟩ | hx' := M.exists_cap_eq_or x
    · rw [pushMap_cap]
      rcases le_total ‖y.1‖ 2 with hy | hy
      · exact hW i y _ (by linarith) (norm_push_le t hy) hx
      · rwa [push_of_two_le t hy]
    · rwa [M.pushMap_of_notMem t hx']
  exact nonempty_homotopyEquiv_of_push (F := fun p => M.pushMap p.1 p.2) inter_subset_right
    M.continuous_pushMap M.pushMap_zero (fun t x hx => ⟨M.pushMap_mem_opened t hx.1, hFW t x hx.2⟩)
    hFW fun x hx => ⟨M.pushMap_one_mem_opened x, hFW 1 x hx⟩

end CappedSurface

end StatementNotions.OpenModuli
