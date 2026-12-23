/-
The shadow of a fundamental shadow link is locally flat.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Fins
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Spine
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.VertexModel

/-!
# Flat charts of the thickening

The polyhedron in the thickening of a fundamental shadow link is locally flat: each of its points
has a chart of the thickening that takes the polyhedron to a local model in a flat slice.

## Main results

* `FundamentalShadowLink.isLocallyFlat_polyhedron`.
-/

noncomputable section

open Set Topology SimplePolyhedron
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

/-- A chart from the product of space and a line to the half-space: it moves the points by one along
the first axis. -/
theorem exists_chart_shift :
    ∃ e : OpenPartialHomeomorph ((Fin 3 → ℝ) × ℝ) (EuclideanHalfSpace 4), 0 ∈ e.source ∧
      ∀ y ∈ e.source, (e y).1 0 = y.1 0 + 1 ∧ (e y).1 1 = y.1 1 ∧ (e y).1 2 = y.1 2 ∧
        (e y).1 3 = y.2 := by
  let M : Set ((Fin 3 → ℝ) × ℝ) := {y | -1 < y.1 0}
  have hfst (i : Fin 3) : Continuous fun y : (Fin 3 → ℝ) × ℝ => y.1 i :=
    (continuous_apply i).comp continuous_fst
  have hM : IsOpen M := isOpen_lt continuous_const (hfst 0)
  have h0 : (0 : (Fin 3 → ℝ) × ℝ) ∈ M := by
    show (-1 : ℝ) < 0
    norm_num
  let d : M → EuclideanHalfSpace 4 := fun y =>
    ⟨!₂[y.1.1 0 + 1, y.1.1 1, y.1.1 2, y.1.2], by
      have h : -1 < y.1.1 0 := y.2
      show 0 ≤ y.1.1 0 + 1
      linarith⟩
  let b : EuclideanHalfSpace 4 → (Fin 3 → ℝ) × ℝ := fun y =>
    (![y.1 0 - 1, y.1 1, y.1 2], y.1 3)
  have hval : Continuous (Subtype.val : EuclideanHalfSpace 4 → EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val
  have hcoord (i : Fin 4) : Continuous fun y : EuclideanHalfSpace 4 => y.1 i := by
    have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp hval
    exact h
  have hb : Continuous b := by
    have h1 : Continuous fun y : EuclideanHalfSpace 4 => y.1 0 - 1 :=
      (hcoord 0).sub continuous_const
    have h2 : Continuous fun y : EuclideanHalfSpace 4 =>
        (![y.1 0 - 1, y.1 1, y.1 2] : Fin 3 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      exacts [h1, hcoord 1, hcoord 2]
    exact h2.prodMk (hcoord 3)
  have hdc : Continuous d := by
    have h1 (i : Fin 3) : Continuous fun y : M => y.1.1 i := (hfst i).comp continuous_subtype_val
    have h2 : Continuous fun y : M => y.1.2 := continuous_snd.comp continuous_subtype_val
    have h3 : Continuous fun y : M => y.1.1 0 + 1 := (h1 0).add continuous_const
    have h4 : Continuous fun y : M =>
        (![y.1.1 0 + 1, y.1.1 1, y.1.1 2, y.1.2] : Fin 4 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      exacts [h3, h1 1, h1 2, h2]
    have h5 : Continuous fun y : M =>
        (!₂[y.1.1 0 + 1, y.1.1 1, y.1.1 2, y.1.2] : EuclideanSpace ℝ (Fin 4)) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp h4
    exact Continuous.subtype_mk h5 _
  have hbd (y : M) : b (d y) = y.1 := by
    have h1 : y.1.1 0 + 1 - 1 = y.1.1 0 := add_sub_cancel_right _ _
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i
    exacts [h1, rfl, rfl]
  have hbe : IsEmbedding (b ∘ d) := by
    have h : b ∘ d = Subtype.val := funext hbd
    rw [h]
    exact .subtypeVal
  have hd : IsOpenEmbedding d := by
    refine ⟨.of_comp hdc hb hbe, ?_⟩
    have h : range d = {y : EuclideanHalfSpace 4 | 0 < y.1 0} := by
      ext y
      constructor
      · rintro ⟨n, rfl⟩
        have h1 : -1 < n.1.1 0 := n.2
        show 0 < n.1.1 0 + 1
        linarith
      · intro hy
        have h1 : 0 < y.1 0 := hy
        have h2 : b y ∈ M := by
          show -1 < y.1 0 - 1
          linarith
        have h3 : y.1 0 - 1 + 1 = y.1 0 := sub_add_cancel _ _
        refine ⟨⟨b y, h2⟩, Subtype.ext ?_⟩
        refine (EuclideanSpace.equiv (Fin 4) ℝ).injective (funext fun i => ?_)
        fin_cases i
        exacts [h3, rfl, rfl, rfl]
    rw [h]
    exact isOpen_lt continuous_const (hcoord 0)
  obtain ⟨e, he, h⟩ := exists_chart_of_isOpenEmbeddings hM.isOpenEmbedding_subtypeVal hd ⟨0, h0⟩
  refine ⟨e, he, fun y hy => ?_⟩
  obtain ⟨n, rfl, hn⟩ := h y hy
  rw [← hn]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The fins in a wedge: the height is zero, and the least of the three numbers is attained
twice. -/
theorem toHalfSpace_mem_fins_iff (m : Wedge) : Wedge.toHalfSpace m ∈ fins ↔
    m.1.2 = 0 ∧ ∃ i j, i ≠ j ∧ m.1.1 i = m.1.1 j ∧ ∀ k, m.1.1 i ≤ m.1.1 k := by
  have h (k : Fin 3) : (![m.1.1 0 - m.1.1 2, m.1.1 1 - m.1.1 2, 0] : Fin 3 → ℝ) k =
      m.1.1 k - m.1.1 2 := by
    fin_cases k <;> simp
  show m.1.2 = 0 ∧ (∃ i j, i ≠ j ∧
    (![m.1.1 0 - m.1.1 2, m.1.1 1 - m.1.1 2, 0] : Fin 3 → ℝ) i =
      ![m.1.1 0 - m.1.1 2, m.1.1 1 - m.1.1 2, 0] j ∧
    ∀ k, (![m.1.1 0 - m.1.1 2, m.1.1 1 - m.1.1 2, 0] : Fin 3 → ℝ) i ≤
      ![m.1.1 0 - m.1.1 2, m.1.1 1 - m.1.1 2, 0] k) ↔ _
  simp only [h, sub_left_inj, sub_le_sub_iff_right]

/-- The fins in a thick block without a coordinate that is not the least one. -/
theorem toHalfSpace_ofThick_mem_fins_iff {i : Fin 4} {x : ThickBlock}
    (h : low x.1.1.1 < x.1.1.1 i) :
    Wedge.toHalfSpace (Wedge.ofThick i x) ∈ fins ↔ x.1.2 = 0 ∧ IsTwiceLeast x.1.1.1 := by
  refine (toHalfSpace_mem_fins_iff _).trans (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨k, l, hkl, h1, h2⟩
    refine ⟨_, _, i.succAbove_right_injective.ne hkl, h1, i.forall_iff_succAbove.2 ⟨?_, h2⟩⟩
    obtain ⟨j, hj⟩ := exists_low_eq x.1.1.1
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun hji => (hji ▸ hj ▸ h).false)
    exact ((h2 j).trans_eq hj.symm).trans h.le
  · rintro ⟨a, b, hab, h1, h2⟩
    have h3 : x.1.1.1 a < x.1.1.1 i := (le_low_iff.2 h2).trans_lt h
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (show a ≠ i from fun hai => (hai ▸ h3).false)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (show b ≠ i from fun hbi => (hbi ▸ h1 ▸ h3).false)
    exact ⟨a, b, fun hab' => hab (hab' ▸ rfl), h1, fun k => h2 _⟩

/-- The point with given weights is in the model of a vertex when the least weight is attained
twice. -/
theorem vertexPoint_mem_iff {a : Fin 4 → ℝ} :
    vertexPoint a ∈ LocalModel.vertex.carrier ↔ IsTwiceLeast a := by
  have h (i : Fin 4) : vertexCoord (vertexPoint a) i = 0 ↔ ∀ k, a i ≤ a k := by
    rw [vertexCoord, sub_eq_zero]
    constructor
    · intro hi k
      have hk := vertexMin_le (vertexPoint a) k
      rw [← hi, vertexForm_vertexPoint, vertexForm_vertexPoint] at hk
      linarith
    · intro hi
      have hk (k : Fin 4) : vertexForm (vertexPoint a) i ≤ vertexForm (vertexPoint a) k := by
        rw [vertexForm_vertexPoint, vertexForm_vertexPoint]
        linarith [hi k]
      exact le_antisymm (le_min (le_min (hk 0) (hk 1)) (le_min (hk 2) (hk 3))) (vertexMin_le _ i)
  rw [mem_vertex_iff]
  constructor
  · rintro ⟨-, i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, le_antisymm ((h i).1 hi j) ((h j).1 hj i), (h i).1 hi⟩
  · rintro ⟨i, j, hij, h1, h2⟩
    exact ⟨vertexCoord_nonneg _, i, j, hij, (h i).2 h2, (h j).2 fun k => h1 ▸ h2 k⟩

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The fins do not change when the numbers and the height are multiplied. -/
theorem toHalfSpace_scale_mem_fins_iff {c : ℝ} (hc : 0 < c) (m : Wedge) :
    Wedge.toHalfSpace (m.scale hc.le) ∈ fins ↔ Wedge.toHalfSpace m ∈ fins := by
  rw [toHalfSpace_mem_fins_iff, toHalfSpace_mem_fins_iff]
  show c * m.1.2 = 0 ∧ (∃ i j, i ≠ j ∧ c * m.1.1 i = c * m.1.1 j ∧
    ∀ k, c * m.1.1 i ≤ c * m.1.1 k) ↔ _
  simp only [mul_eq_zero_iff_left hc.ne', mul_right_inj' hc.ne', mul_le_mul_iff_right₀ hc]

/-- Crossing a facet keeps the polyhedron. -/
theorem mk_acrossFacet_mem_iff (x : Fin g × ThickBlock) (i : Fin 4) :
    Quot.mk D.ThickGlued (D.acrossFacet x i) ∈ D.polyhedron ↔
      Quot.mk D.ThickGlued x ∈ D.polyhedron := by
  have h (x : Fin g × ThickBlock) (i : Fin 4) (hx : Quot.mk D.ThickGlued x ∈ D.polyhedron) :
      Quot.mk D.ThickGlued (D.acrossFacet x i) ∈ D.polyhedron := by
    rw [mk_mem_polyhedron_iff] at hx ⊢
    exact ⟨abs_eq_zero.1 ((D.abs_flipHeight _ _).trans (abs_eq_zero.2 hx.1)),
      isTwiceLeast_permBlock hx.2 _⟩
  refine ⟨fun hx => ?_, h x i⟩
  have h1 := h _ (D.gluing (x.1, i) i) hx
  rwa [D.acrossFacet_acrossFacet] at h1

/-- The polyhedron in a collar. -/
theorem toHalfSpace_mem_fins_iff_collar (e : Fin g × Fin 4) (m : Belt) :
    Wedge.toHalfSpace m.1 ∈ fins ↔ D.collar e m ∈ D.polyhedron := by
  have hcorner (m : Belt.upper) : Wedge.toHalfSpace m.1.1 ∈ fins ↔
      Quot.mk D.ThickGlued (e.1, cornerPoint e.2 m) ∈ D.polyhedron := by
    rw [mk_mem_polyhedron_iff, ← toHalfSpace_ofThick_mem_fins_iff, ofThick_cornerPoint]
    have h1 := half_lt_cornerPoint e.2 m
    refine lt_of_le_of_lt (low_le _ (e.2.succAbove 0)) (lt_of_not_ge fun h2 => ?_)
    exact Fin.succAbove_ne e.2 0 (eq_of_half_lt (cornerPoint e.2 m).1.1 (h1.trans_le h2) h1)
  rcases le_total (1 / 3) m.1.sum with h | h
  · have h1 : D.collar e m = Quot.mk D.ThickGlued (e.1, cornerPoint e.2 ⟨m, h⟩) := dif_pos h
    rw [h1]
    exact hcorner ⟨m, h⟩
  · have h0 := m.sum_pos
    have hc : 0 < (9 * m.1.sum ^ 2)⁻¹ := by positivity
    rw [D.collar_of_le e ⟨m, h⟩]
    exact (toHalfSpace_scale_mem_fins_iff hc m.1).symm.trans
      ((hcorner (Belt.reflectHomeo ⟨m, h⟩)).trans (D.mk_acrossFacet_mem_iff _ _).symm)

/-- Where the least coordinate is not attained four times, the polyhedron looks like the fins. -/
theorem exists_chart_fins {v : Fin g} {x : ThickBlock} (hx : x.1.2 = 0 ∧ IsTwiceLeast x.1.1.1)
    (h : ∃ i, low x.1.1.1 < x.1.1.1 i) :
    ∃ f : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
      Quot.mk D.ThickGlued (v, x) ∈ f.source ∧
        ((f (Quot.mk D.ThickGlued (v, x))).1 1 = 0 → (f (Quot.mk D.ThickGlued (v, x))).1 2 = 0 →
          (f (Quot.mk D.ThickGlued (v, x))).1 0 ≠ 0) ∧
        ∀ y ∈ f.source, f y ∈ fins ↔ y ∈ D.polyhedron := by
  have key {M : Type} [TopologicalSpace M] {c : M → D.Thickening} {d : M → Wedge}
      (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d)
      (h : ∀ m, Wedge.toHalfSpace (d m) ∈ fins ↔ c m ∈ D.polyhedron) {m : M}
      (hm : c m = Quot.mk D.ThickGlued (v, x)) (h0 : (d m).1.2 = 0) (h1 : 0 < (d m).sum) :
      ∃ f : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
        Quot.mk D.ThickGlued (v, x) ∈ f.source ∧
          ((f (Quot.mk D.ThickGlued (v, x))).1 1 = 0 → (f (Quot.mk D.ThickGlued (v, x))).1 2 = 0 →
            (f (Quot.mk D.ThickGlued (v, x))).1 0 ≠ 0) ∧
          ∀ y ∈ f.source, f y ∈ fins ↔ y ∈ D.polyhedron := by
    obtain ⟨f, hf, h2⟩ :=
      exists_chart_of_isOpenEmbeddings hc (Wedge.toHalfSpace.isOpenEmbedding.comp hd) m
    rw [← hm]
    refine ⟨f, hf, ?_, fun y hy => ?_⟩
    · obtain ⟨n, hn, h3⟩ := h2 _ hf
      obtain rfl : n = m := hc.injective hn
      rw [← h3]
      intro h4 h5 h6
      have h7 : low (d n).1.1 = 0 := by
        rw [← h6]
        show _ = low (d n).1.1 - |(d n).1.2|
        rw [h0, abs_zero, sub_zero]
      have h8 : (d n).1.1 0 - (d n).1.1 2 = 0 := h4
      have h9 : (d n).1.1 1 - (d n).1.1 2 = 0 := h5
      obtain ⟨k, hk⟩ := exists_low_eq (d n).1.1
      have h10 : (d n).1.1 2 = 0 := by
        fin_cases k <;> simp at hk <;> linarith
      rw [Wedge.sum, Fin.sum_univ_three] at h1
      linarith
    · obtain ⟨n, rfl, h3⟩ := h2 y hy
      rw [← h3]
      exact h n
  by_cases hi : ∃ i, 1 / 2 < x.1.1.1 i
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨m, rfl⟩ := (range_cornerPoint i).ge hi
    exact key (D.isOpenEmbedding_collar (v, i)) Belt.isOpenEmbedding_val
      (toHalfSpace_mem_fins_iff_collar D (v, i)) (m := m.1) (dif_pos m.2) hx.1 m.1.sum_pos
  · obtain ⟨i, h⟩ := h
    have hx' (j : Fin 4) : x.1.1.1 j < 2 / 3 :=
      lt_of_le_of_lt (not_lt.1 fun hj => hi ⟨j, hj⟩) (by norm_num)
    have hcoord (j : Fin 4) : Continuous fun x : ThickBlock => x.1.1.1 j :=
      (continuous_coord j).comp (continuous_fst.comp continuous_subtype_val)
    have hU : IsOpen {x : ThickBlock | low x.1.1.1 < x.1.1.1 i} :=
      isOpen_lt (continuous_low.comp (continuous_pi hcoord)) (hcoord i)
    have hd : IsOpenEmbedding (inclusion (inter_subset_left (s := side i)
        (t := {x : ThickBlock | low x.1.1.1 < x.1.1.1 i}))) := by
      refine ⟨.inclusion _, ?_⟩
      rw [range_inclusion]
      exact ((isOpen_side i).inter hU).preimage continuous_subtype_val
    refine key (m := ⟨x, ⟨hx', ?_⟩, h⟩) (D.isOpenEmbedding_inner v ((isOpen_side i).inter hU)
      fun x hx => hx.1.1) ((isOpenEmbedding_ofThick i).comp hd) (fun y =>
        (toHalfSpace_ofThick_mem_fins_iff y.2.2).trans (D.mk_mem_polyhedron_iff (v, y.1)).symm)
        rfl hx.1 ?_
    · exact (le_low_iff.2 x.2).trans_lt h
    · show 0 < (Wedge.ofThick i x).sum
      rw [Wedge.sum_ofThick]
      linarith [hx' i]

/-- At the middle of a block the polyhedron is a flat vertex. -/
theorem exists_flat_chart_vertex {v : Fin g} {x : ThickBlock} (hx : x.1.2 = 0)
    (h : ∀ i, x.1.1.1 i = 1 / 4) :
    ∃ (c : ℝ) (e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4)),
      Quot.mk D.ThickGlued (v, x) ∈ e.source ∧
        ((e (Quot.mk D.ThickGlued (v, x))).1 0 = c ∧ (e (Quot.mk D.ThickGlued (v, x))).1 1 = 0 ∧
          (e (Quot.mk D.ThickGlued (v, x))).1 2 = 0 ∧
          (e (Quot.mk D.ThickGlued (v, x))).1 3 = 0) ∧
          ∀ y ∈ e.source, e y ∈ LocalModel.vertex.flatCarrier c ↔ y ∈ D.polyhedron := by
  let U : Set ThickBlock := {x | (∀ j, x.1.1.1 j < 2 / 3) ∧ ∀ j, |x.1.2| < x.1.1.1 j}
  have hcoord (j : Fin 4) : Continuous fun x : ThickBlock => x.1.1.1 j :=
    (continuous_coord j).comp (continuous_fst.comp continuous_subtype_val)
  have hheight : Continuous fun x : ThickBlock => x.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt (hcoord j) continuous_const).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt hheight.abs (hcoord j))
  have hxU : x ∈ U := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [h]
      norm_num
    · rw [h, hx]
      norm_num
  let c : U → D.Thickening := fun m => Quot.mk D.ThickGlued (v, m.1)
  have hc : IsOpenEmbedding c := D.isOpenEmbedding_inner v hU fun x hx => hx.1
  let d : U → (Fin 3 → ℝ) × ℝ := fun m => (vertexPoint m.1.1.1.1, m.1.1.2)
  let a : (Fin 3 → ℝ) × ℝ → Fin 4 → ℝ := fun y i => vertexForm y.1 i + 1 / 4
  have ha (i : Fin 4) : Continuous fun y => a y i :=
    ((continuous_vertexForm i).comp continuous_fst).add continuous_const
  have hsnd : Continuous fun y : (Fin 3 → ℝ) × ℝ => y.2 := continuous_snd
  have had (m : U) : a (d m) = m.1.1.1.1 := by
    funext i
    show vertexForm (vertexPoint m.1.1.1.1) i + 1 / 4 = _
    rw [vertexForm_vertexPoint, m.1.1.1.2.2]
    ring
  have hd : IsOpenEmbedding d := by
    refine ⟨.of_comp (g := fun y => (a y, y.2)) ?_ ((continuous_pi ha).prodMk hsnd) ?_, ?_⟩
    · exact ((continuous_vertexPoint.comp (continuous_pi hcoord)).prodMk hheight).comp
        continuous_subtype_val
    · have h0 : IsEmbedding fun x : ThickBlock => (x.1.1.1, x.1.2) :=
        (IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal
      have h1 : IsEmbedding fun x : U => (x.1.1.1.1, x.1.1.2) := h0.comp .subtypeVal
      convert h1 using 2 with m
      exact Prod.ext (had m) rfl
    · have : range d = {y | (∀ j, a y j < 2 / 3) ∧ ∀ j, |y.2| < a y j} := by
        ext y
        constructor
        · rintro ⟨m, rfl⟩
          rw [mem_ofPred_eq, had]
          exact m.2
        · rintro ⟨h1, h2⟩
          refine ⟨⟨⟨(⟨a y, fun j => ⟨(abs_nonneg _).trans (h2 j).le, (h1 j).le⟩, ?_⟩, y.2),
            fun j => (h2 j).le⟩, h1, h2⟩, Prod.ext ?_ rfl⟩
          · simp only [a, vertexForm, Fin.sum_univ_four, Matrix.cons_val]
            ring
          · show vertexPoint (a y) = y.1
            funext i
            fin_cases i <;> simp [vertexPoint, a, vertexForm] <;> ring
      rw [this]
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun j => isOpen_lt (ha j) continuous_const).inter
        (isOpen_iInter_of_finite fun j =>
          isOpen_lt hsnd.abs (ha j))
  obtain ⟨e, he, h1⟩ := exists_chart_of_isOpenEmbeddings hc hd ⟨x, hxU⟩
  obtain ⟨f, hf, h2⟩ := exists_chart_shift
  have he0 : e (Quot.mk D.ThickGlued (v, x)) = 0 := by
    obtain ⟨n, hn, h3⟩ := h1 _ he
    obtain rfl := hc.injective hn
    refine h3.symm.trans (Prod.ext (funext fun i => ?_) hx)
    show vertexPoint x.1.1.1 i = 0
    fin_cases i <;> simp [vertexPoint, h]
  have hef : e (Quot.mk D.ThickGlued (v, x)) ∈ f.source := by
    rw [he0]
    exact hf
  have hf0 : (e.trans f) (Quot.mk D.ThickGlued (v, x)) = f 0 := congrArg (fun y => f y) he0
  refine ⟨1, e.trans f, ?_, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨he, hef⟩
  · rw [hf0]
    have h3 := h2 0 hf
    exact ⟨h3.1.trans (zero_add 1), h3.2.1, h3.2.2.1, h3.2.2.2⟩
  · rw [OpenPartialHomeomorph.trans_source] at hy
    obtain ⟨h3, h4, h5, h6⟩ := h2 (e y) hy.2
    have h7 : (f (e y)).1 0 - 1 = (e y).1 0 := by linarith
    have hv : (![(f (e y)).1 0 - 1, (f (e y)).1 1, (f (e y)).1 2] : Fin 3 → ℝ) = (e y).1 := by
      funext i
      fin_cases i
      exacts [h7, h4, h5]
    show ((![(f (e y)).1 0 - 1, (f (e y)).1 1, (f (e y)).1 2] : Fin 3 → ℝ) ∈
      LocalModel.vertex.carrier ∧ (f (e y)).1 3 = 0) ↔ _
    rw [hv, h6]
    obtain ⟨n, rfl, h8⟩ := h1 y hy.1
    rw [← h8]
    refine Iff.symm ?_
    exact (D.mk_mem_polyhedron_iff (v, n.1)).trans
      (and_comm.trans (and_congr_left' vertexPoint_mem_iff.symm))

/-- **The polyhedron is locally flat in the thickening.** -/
theorem isLocallyFlat_polyhedron : ∀ x ∈ D.polyhedron,
    ∃ (m : LocalModel) (c : ℝ) (e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4)),
      x ∈ e.source ∧ ((e x).1 0 = c ∧ (e x).1 1 = 0 ∧ (e x).1 2 = 0 ∧ (e x).1 3 = 0) ∧
        ∀ y ∈ e.source, e y ∈ m.flatCarrier c ↔ y ∈ D.polyhedron := by
  intro x hx
  obtain ⟨⟨v, x⟩, rfl⟩ := Quot.mk_surjective x
  have hx := (D.mk_mem_polyhedron_iff (v, x)).1 hx
  by_cases h : ∃ i, low x.1.1.1 < x.1.1.1 i
  · obtain ⟨f, hf, _, hP⟩ := D.exists_chart_fins (v := v) hx h
    obtain ⟨m, c, e, he, h1, h2⟩ := exists_flat_chart_fins ((hP _ hf).2
      ((D.mk_mem_polyhedron_iff (v, x)).2 hx))
    refine ⟨m, c, f.trans e, ?_, h1, fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hf, he⟩
    · rw [OpenPartialHomeomorph.trans_source] at hy
      exact (h2 (f y) hy.2).trans (hP y hy.1)
  · have h (i : Fin 4) : x.1.1.1 i = low x.1.1.1 :=
      le_antisymm (not_lt.1 fun hi => h ⟨i, hi⟩) (low_le _ i)
    have h4 := x.1.1.2.2
    rw [Fin.sum_univ_four, h 0, h 1, h 2, h 3] at h4
    obtain ⟨c, e, he⟩ := D.exists_flat_chart_vertex (v := v) hx.1 fun i =>
      (h i).trans (by linarith)
    exact ⟨.vertex, c, e, he⟩

end FundamentalShadowLink
