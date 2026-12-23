/-
The cores of a gluing and the caps at its vertices.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Cells
import Canon.Lemmas.NormalSurfaces.Crushing.EdgeColumns
import Canon.Lemmas.NormalSurfaces.Crushing.Filling
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Mathlib.Analysis.Convex.PathConnected

/-!
# Cores and corner caps

The conditions cutting out the core of a tetrahedron do not depend on the names of the corners,
so a point of the glued space is in a core in all its readings or in none.  At a vertex the
points with a coordinate at least `3/4` form a cap, a cone from the vertex on its rim, where the
coordinate is `3/4`.  The rim is connected.

## Main definitions

* `NormalSurfaces.pushPoint`: a point moved straight towards a corner.
* `NormalSurfaces.cornerCap`, `NormalSurfaces.capRim`.

## Main results

* `NormalSurfaces.mk_mem_crushedRegion_iff`, `NormalSurfaces.mk_mem_cornerCap_iff`.
* `NormalSurfaces.isConeOn_cornerCap`, `NormalSurfaces.isConnected_capRim`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set TetrahedralGluing
open scoped unitInterval

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ}

/-- A point is in a core in all its readings or in none. -/
theorem mk_mem_crushedRegion_iff {t : τ} {y : stdSimplex ℝ (Fin 4)} :
    Quot.mk g.Glued ⟨t, y⟩ ∈ crushedRegion g ↔ y ∈ crushedCore := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨t, y, h, rfl⟩⟩
  obtain ⟨t', y', hy', he⟩ := mem_iUnion.1 h
  refine mem_of_mk_eq (S := {p | p.2 ∈ crushedCore}) (fun p hp q hpq => ?_) hy' he
  obtain ⟨c, -, rfl⟩ := exists_eq_acrossFace g hpq
  obtain ⟨h1, h2⟩ := mem_crushedCore_iff.1 hp
  exact mem_crushedCore_iff.2 ⟨fun a => h1 _, fun a b hab => h2 _ _ (Equiv.injective _ |>.ne hab)⟩

/-- Two coordinates of a point are not both at least `3/4`. -/
theorem eq_of_three_quarters_le {y : stdSimplex ℝ (Fin 4)} {a b : Fin 4}
    (ha : 3 / 4 ≤ (y : Fin 4 → ℝ) a) (hb : 3 / 4 ≤ (y : Fin 4 → ℝ) b) : a = b := by
  by_contra hab
  have h := Finset.sum_le_univ_sum_of_nonneg (f := (y : Fin 4 → ℝ)) (s := {a, b}) y.2.1
  have h1 : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
  rw [Finset.sum_pair hab, h1] at h
  linarith

variable (g) in
/-- The cap at a vertex: the points with a coordinate at least `3/4` at one of its corners. -/
def cornerCap (v : g.EndPair) : Set g.space :=
  {z | ∃ t a, ∃ y : stdSimplex ℝ (Fin 4),
    Quot.mk g.Glued ⟨t, y⟩ = z ∧ 3 / 4 ≤ (y : Fin 4 → ℝ) a ∧ g.endPair (t, a, a) = v}

variable (g) in
/-- The rim of a cap, where the coordinate is `3/4`. -/
def capRim (v : g.EndPair) : Set g.space :=
  {z | ∃ t a, ∃ y : stdSimplex ℝ (Fin 4),
    Quot.mk g.Glued ⟨t, y⟩ = z ∧ (y : Fin 4 → ℝ) a = 3 / 4 ∧ g.endPair (t, a, a) = v}

/-- A coordinate that is not zero and its vertex go along to glued points. -/
theorem exists_corner_of_mk_eq {P : ℝ → Prop} (hP : ∀ r, P r → r ≠ 0) {v : g.EndPair}
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (hp : ∃ a, P ((p.2 : Fin 4 → ℝ) a) ∧
      g.endPair (p.1, a, a) = v) (h : Quot.mk g.Glued p = Quot.mk g.Glued q) :
    ∃ a, P ((q.2 : Fin 4 → ℝ) a) ∧ g.endPair (q.1, a, a) = v := by
  refine mem_of_mk_eq (S := {p | ∃ a, P ((p.2 : Fin 4 → ℝ) a) ∧ g.endPair (p.1, a, a) = v})
    (fun p hp q hpq => ?_) hp h
  obtain ⟨c, hc, rfl⟩ := exists_eq_acrossFace g hpq
  obtain ⟨a, ha, hv⟩ := hp
  have hca : c ≠ a := fun e => hP _ ha (e ▸ hc)
  refine ⟨g.vertexMap (p.1, c) a, ?_, ?_⟩
  · show P ((p.2 : Fin 4 → ℝ) ((g.vertexMap (p.1, c))⁻¹ (g.vertexMap (p.1, c) a)))
    simpa using ha
  · exact (g.endPair_map hca hca).trans hv

/-- A point is in a cap in all its readings or in none. -/
theorem mk_mem_cornerCap_iff {v : g.EndPair} {t : τ} {y : stdSimplex ℝ (Fin 4)} :
    Quot.mk g.Glued ⟨t, y⟩ ∈ cornerCap g v ↔
      ∃ a, 3 / 4 ≤ (y : Fin 4 → ℝ) a ∧ g.endPair (t, a, a) = v := by
  refine ⟨fun ⟨t', a, y', he, ha, hv⟩ => ?_, fun ⟨a, ha, hv⟩ => ⟨t, a, y, rfl, ha, hv⟩⟩
  exact exists_corner_of_mk_eq (P := fun r => 3 / 4 ≤ r) (fun r hr e => by linarith)
    ⟨a, ha, hv⟩ he

/-- A point is on a rim in all its readings or in none. -/
theorem mk_mem_capRim_iff {v : g.EndPair} {t : τ} {y : stdSimplex ℝ (Fin 4)} :
    Quot.mk g.Glued ⟨t, y⟩ ∈ capRim g v ↔
      ∃ a, (y : Fin 4 → ℝ) a = 3 / 4 ∧ g.endPair (t, a, a) = v := by
  refine ⟨fun ⟨t', a, y', he, ha, hv⟩ => ?_, fun ⟨a, ha, hv⟩ => ⟨t, a, y, rfl, ha, hv⟩⟩
  exact exists_corner_of_mk_eq (P := fun r => r = 3 / 4) (fun r hr e => by linarith)
    ⟨a, ha, hv⟩ he

/-- The caps at different vertices are disjoint. -/
theorem disjoint_cornerCap : Pairwise fun v w => Disjoint (cornerCap g v) (cornerCap g w) := by
  refine fun v w hvw => disjoint_left.2 fun z hz hz' => hvw ?_
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨a, ha, hv⟩ := mk_mem_cornerCap_iff.1 hz
  obtain ⟨b, hb, hw⟩ := mk_mem_cornerCap_iff.1 hz'
  rw [← hv, ← hw, eq_of_three_quarters_le ha hb]

/-- The rim of a cap lies in the cap. -/
theorem capRim_subset_cornerCap (v : g.EndPair) : capRim g v ⊆ cornerCap g v :=
  fun _ ⟨t, a, y, he, ha, hv⟩ => ⟨t, a, y, he, ha.ge, hv⟩

/-- A tetrahedron maps continuously into the disjoint union. -/
theorem continuous_tetrahedronMk (t : τ) :
    Continuous fun y : stdSimplex ℝ (Fin 4) => (⟨t, y⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  @continuous_sigmaMk τ (fun _ => stdSimplex ℝ (Fin 4)) _ t

/-- The caps are closed. -/
theorem isClosed_cornerCap [Finite τ] (v : g.EndPair) : IsClosed (cornerCap g v) := by
  have := g.t2Space_space
  have h : cornerCap g v = ⋃ c : {c : τ × Fin 4 // g.endPair (c.1, c.2, c.2) = v},
      (fun y => Quot.mk g.Glued ⟨c.1.1, y⟩) ''
        {y : stdSimplex ℝ (Fin 4) | 3 / 4 ≤ (y : Fin 4 → ℝ) c.1.2} := by
    ext z
    simp only [cornerCap, mem_ofPred_eq, mem_iUnion, mem_image]
    exact ⟨fun ⟨t, a, y, he, ha, hv⟩ => ⟨⟨(t, a), hv⟩, y, ha, he⟩,
      fun ⟨⟨(t, a), hv⟩, y, ha, he⟩ => ⟨t, a, y, he, ha, hv⟩⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun c => ((IsClosed.isCompact ?_).image ?_).isClosed
  · exact isClosed_le continuous_const ((continuous_apply c.1.2).comp continuous_subtype_val)
  · exact continuous_quot_mk.comp (continuous_tetrahedronMk c.1.1)

/-- A point moved towards the corner `a` by the share `s` of the way. -/
def pushPoint (a : Fin 4) (s : I) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (1 - (s : ℝ)) * (y : Fin 4 → ℝ) c + (if c = a then (s : ℝ) else 0), fun c => by
    have h0 : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
    have h1 := mul_nonneg (sub_nonneg.2 s.2.2) h0
    dsimp only
    split_ifs <;> linarith [s.2.1], by
    have h1 : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1]⟩

/-- The coordinates of a moved point. -/
theorem pushPoint_apply (a : Fin 4) (s : I) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    (pushPoint a s y : Fin 4 → ℝ) c =
      (1 - (s : ℝ)) * (y : Fin 4 → ℝ) c + (if c = a then (s : ℝ) else 0) := rfl

/-- The move depends continuously on share and point. -/
theorem continuous_pushPoint (a : Fin 4) :
    Continuous fun p : stdSimplex ℝ (Fin 4) × I => pushPoint a p.2 p.1 := by
  refine (continuous_pi fun c => ?_).subtype_mk _
  have hc : Continuous fun p : stdSimplex ℝ (Fin 4) × I => (p.1 : Fin 4 → ℝ) c :=
    (continuous_apply c).comp (continuous_subtype_val.comp continuous_fst)
  have hs : Continuous fun p : stdSimplex ℝ (Fin 4) × I => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub hs).mul hc).add
    (by by_cases h : c = a
        · simpa only [h, if_true] using hs
        · simpa only [h, if_false] using continuous_const)

/-- Moving commutes with relabelling. -/
theorem relabelPoint_pushPoint (π : Perm (Fin 4)) (a : Fin 4) (s : I)
    (y : stdSimplex ℝ (Fin 4)) :
    relabelPoint π⁻¹ (pushPoint a s y) = pushPoint (π a) s (relabelPoint π⁻¹ y) := by
  ext c
  show (pushPoint a s y : Fin 4 → ℝ) (π.symm c) = _
  rw [pushPoint_apply, pushPoint_apply]
  simp only [Equiv.symm_apply_eq]
  rfl

/-- Glued points of rims stay glued when moved. -/
theorem mk_pushPoint_eq {t t' : τ} {a a' : Fin 4} {y y' : stdSimplex ℝ (Fin 4)}
    (ha : (y : Fin 4 → ℝ) a = 3 / 4) (ha' : (y' : Fin 4 → ℝ) a' = 3 / 4)
    (h : Quot.mk g.Glued ⟨t, y⟩ = Quot.mk g.Glued ⟨t', y'⟩) (s : I) :
    Quot.mk g.Glued ⟨t, pushPoint a s y⟩ = Quot.mk g.Glued ⟨t', pushPoint a' s y'⟩ := by
  obtain ⟨b, hb, he⟩ := mem_of_mk_eq (S := {p : Σ _ : τ, stdSimplex ℝ (Fin 4) |
      ∃ b, (p.2 : Fin 4 → ℝ) b = 3 / 4 ∧
        Quot.mk g.Glued ⟨p.1, pushPoint b s p.2⟩ = Quot.mk g.Glued ⟨t, pushPoint a s y⟩})
    (fun p hp q hpq => by
      obtain ⟨c, hc, rfl⟩ := exists_eq_acrossFace g hpq
      obtain ⟨b, hb, he⟩ := hp
      have hcb : c ≠ b := fun e => by rw [e, hb] at hc; norm_num at hc
      refine ⟨g.vertexMap (p.1, c) b, ?_, ?_⟩
      · show (p.2 : Fin 4 → ℝ) ((g.vertexMap (p.1, c))⁻¹ (g.vertexMap (p.1, c) b)) = _
        simpa using hb
      · rw [← he]
        have hg := glued_acrossFace g (a := c) (y := ⟨p.1, pushPoint b s p.2⟩)
          (by rw [pushPoint_apply, hc, if_neg hcb]; ring)
        rw [Quot.sound hg]
        exact congrArg (fun x => Quot.mk g.Glued ⟨(g.partner (p.1, c)).1, x⟩)
          (relabelPoint_pushPoint _ _ _ _).symm)
    ⟨a, ha, rfl⟩ h
  rw [← he, eq_of_three_quarters_le (a := a') (b := b) ha'.ge hb.ge]

/-- Moved points of rims are glued only when the shares agree and, before the vertex, the points
are glued. -/
theorem eq_of_mk_pushPoint_eq {t t' : τ} {a a' : Fin 4} {y y' : stdSimplex ℝ (Fin 4)} {s s' : I}
    (ha : (y : Fin 4 → ℝ) a = 3 / 4) (ha' : (y' : Fin 4 → ℝ) a' = 3 / 4)
    (h : Quot.mk g.Glued ⟨t, pushPoint a s y⟩ = Quot.mk g.Glued ⟨t', pushPoint a' s' y'⟩) :
    s = s' ∧ (s = 1 ∨ Quot.mk g.Glued ⟨t, y⟩ = Quot.mk g.Glued ⟨t', y'⟩) := by
  have hval : ∀ (s : I) {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}, (y : Fin 4 → ℝ) a = 3 / 4 →
      (pushPoint a s y : Fin 4 → ℝ) a = 3 / 4 + (s : ℝ) / 4 := fun s a y hy => by
    rw [pushPoint_apply, hy, if_pos rfl]; ring
  obtain ⟨b, hb, -⟩ := exists_corner_of_mk_eq (P := fun r => r = 3 / 4 + (s : ℝ) / 4)
    (fun r hr e => by linarith [s.2.1]) (v := g.endPair (t, a, a)) ⟨a, hval s ha, rfl⟩ h
  dsimp only at hb
  obtain rfl : b = a' := eq_of_three_quarters_le (y := pushPoint a' s' y')
    (by rw [hb]; linarith [s.2.1]) (by rw [hval s' ha']; linarith [s'.2.1])
  obtain rfl : s = s' := Subtype.ext (by linarith [hval s' ha'])
  refine ⟨rfl, or_iff_not_imp_left.2 fun hs => ?_⟩
  have hs1 : (1 - (s : ℝ)) ≠ 0 := sub_ne_zero.2 fun e => hs (Subtype.ext e.symm)
  obtain ⟨c, w, hw, hq, he⟩ := mem_of_mk_eq (S := {p : Σ _ : τ, stdSimplex ℝ (Fin 4) |
      ∃ (c : Fin 4) (w : stdSimplex ℝ (Fin 4)), (w : Fin 4 → ℝ) c = 3 / 4 ∧
        p.2 = pushPoint c s w ∧
        Quot.mk g.Glued ⟨p.1, w⟩ = Quot.mk g.Glued ⟨t, y⟩})
    (fun p hp q hpq => by
      obtain ⟨d, hd, rfl⟩ := exists_eq_acrossFace g hpq
      obtain ⟨c, w, hw, hq, he⟩ := hp
      rw [hq] at hd
      have hdc : d ≠ c := fun e => by
        rw [e, hval s hw] at hd; linarith [s.2.1]
      rw [pushPoint_apply, if_neg hdc, add_zero] at hd
      refine ⟨g.vertexMap (p.1, d) c, relabelPoint (g.vertexMap (p.1, d))⁻¹ w, ?_, ?_, ?_⟩
      · show (w : Fin 4 → ℝ) ((g.vertexMap (p.1, d))⁻¹ (g.vertexMap (p.1, d) c)) = _
        simpa using hw
      · rw [← relabelPoint_pushPoint, ← hq]; rfl
      · rw [← he]
        exact (Quot.sound (glued_acrossFace g (y := ⟨p.1, w⟩)
          ((mul_eq_zero.1 hd).resolve_left hs1))).symm)
    ⟨a, y, ha, rfl, rfl⟩ h
  have hcb : c = b := eq_of_three_quarters_le (y := pushPoint b s y')
    (by rw [show pushPoint b s y' = pushPoint c s w from hq, hval s hw]; linarith [s.2.1])
    (by rw [hval s ha']; linarith [s.2.1])
  subst hcb
  have hwy : w = y' := by
    ext d
    have := congrArg (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) d) hq
    simp only [pushPoint_apply] at this
    exact (mul_left_cancel₀ hs1 (add_right_cancel this)).symm
  rw [← he, hwy]

/-- A point with a coordinate at least `3/4` is pushed from one where it is `3/4`. -/
theorem exists_pushPoint_eq {a : Fin 4} {s : I} {y : stdSimplex ℝ (Fin 4)}
    (hya : (y : Fin 4 → ℝ) a ≤ 1) (hs : (s : ℝ) = 4 * (y : Fin 4 → ℝ) a - 3) :
    ∃ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) a = 3 / 4 ∧ pushPoint a s w = y := by
  by_cases h1 : (y : Fin 4 → ℝ) a = 1
  · refine ⟨⟨fun c => if c = a then 3 / 4 else 1 / 12, fun c => ?_, ?_⟩, if_pos rfl, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', Finset.card_erase_of_mem]
      norm_num
    · ext c
      have hs1 : (s : ℝ) = 1 := by linarith
      simp only [pushPoint_apply, hs1]
      by_cases hc : c = a
      · subst hc; simp [h1]
      · rw [if_neg hc]
        have h2 := Finset.sum_le_univ_sum_of_nonneg (f := (y : Fin 4 → ℝ)) (s := {c, a}) y.2.1
        have h3 : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
        have h0 : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
        rw [Finset.sum_pair hc, h3, h1] at h2
        linarith
  · have hd : 0 < 4 * (1 - (y : Fin 4 → ℝ) a) :=
      mul_pos four_pos (sub_pos.2 (lt_of_le_of_ne hya h1))
    refine ⟨⟨fun c => ((y : Fin 4 → ℝ) c - if c = a then (s : ℝ) else 0) /
      (4 * (1 - (y : Fin 4 → ℝ) a)), fun c => ?_, ?_⟩, ?_, ?_⟩
    · refine div_nonneg ?_ hd.le
      have h0 : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
      split_ifs with hc
      · subst hc; rw [hs]; linarith
      · linarith
    · have h3 : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
      rw [← Finset.sum_div, Finset.sum_sub_distrib, h3, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), div_eq_one_iff_eq hd.ne']
      rw [hs]; ring
    · show ((y : Fin 4 → ℝ) a - if a = a then (s : ℝ) else 0) / _ = _
      rw [if_pos rfl, div_eq_iff hd.ne']
      rw [hs]; ring
    · ext c
      rw [pushPoint_apply]
      show (1 - (s : ℝ)) * (((y : Fin 4 → ℝ) c - if c = a then (s : ℝ) else 0) /
        (4 * (1 - (y : Fin 4 → ℝ) a))) + _ = _
      rw [show 1 - (s : ℝ) = 4 * (1 - (y : Fin 4 → ℝ) a) by rw [hs]; ring,
        mul_div_cancel₀ _ hd.ne']
      ring

variable [Finite τ]

open scoped Classical in
/-- **A cap is a cone on its rim.** -/
theorem isConeOn_cornerCap (v : g.EndPair) : IsConeOn (cornerCap g v) (capRim g v) := by
  have := g.t2Space_space
  choose T A Y hmk hA hV using fun z : capRim g v => z.2
  let Q : capRim g v × I → g.space := fun p =>
    Quot.mk g.Glued ⟨T p.1, pushPoint (A p.1) p.2 (Y p.1)⟩
  let P : Type := Σ c : {c : τ × Fin 4 // g.endPair (c.1, c.2, c.2) = v},
    {y : stdSimplex ℝ (Fin 4) // (y : Fin 4 → ℝ) c.1.2 = 3 / 4}
  have : ∀ c : {c : τ × Fin 4 // g.endPair (c.1, c.2, c.2) = v},
      CompactSpace {y : stdSimplex ℝ (Fin 4) // (y : Fin 4 → ℝ) c.1.2 = 3 / 4} := fun c =>
    isCompact_iff_compactSpace.1 (IsClosed.isCompact
      (isClosed_eq ((continuous_apply c.1.2).comp continuous_subtype_val) continuous_const))
  let f : P → capRim g v := fun p =>
    ⟨Quot.mk g.Glued ⟨p.1.1.1, p.2.1⟩, p.1.1.1, p.1.1.2, p.2.1, rfl, p.2.2, p.1.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_sigma fun c => ?_) _
    exact continuous_quot_mk.comp ((continuous_tetrahedronMk c.1.1).comp continuous_subtype_val)
  have hfs : Function.Surjective f := fun z =>
    ⟨⟨⟨(T z, A z), hV z⟩, ⟨Y z, hA z⟩⟩, Subtype.ext (hmk z)⟩
  have hQf : ∀ (p : P) (s : I),
      Q (f p, s) = Quot.mk g.Glued ⟨p.1.1.1, pushPoint p.1.1.2 s p.2.1⟩ := fun p s =>
    mk_pushPoint_eq (hA _) p.2.2 (hmk _) s
  have hQ : Continuous Q := by
    have hq : Topology.IsQuotientMap (Prod.map f (id : I → I)) :=
      (hf.prodMap continuous_id).isClosedMap.isQuotientMap (hf.prodMap continuous_id)
        (hfs.prodMap Function.surjective_id)
    refine hq.continuous_iff.2 ?_
    have hc : Continuous fun p : P × I =>
        Quot.mk g.Glued ⟨p.1.1.1.1, pushPoint p.1.1.1.2 p.2 p.1.2.1⟩ := by
      refine continuous_quot_mk.comp ?_
      rw [show (fun p : P × I => (⟨p.1.1.1.1, pushPoint p.1.1.1.2 p.2 p.1.2.1⟩ :
          Σ _ : τ, stdSimplex ℝ (Fin 4))) = (fun q : Σ c : {c : τ × Fin 4 //
            g.endPair (c.1, c.2, c.2) = v}, {y : stdSimplex ℝ (Fin 4) //
              (y : Fin 4 → ℝ) c.1.2 = 3 / 4} × I =>
          (⟨q.1.1.1, pushPoint q.1.1.2 q.2.2 q.2.1.1⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4))) ∘
          Homeomorph.sigmaProdDistrib from rfl]
      refine Continuous.comp (continuous_sigma fun c => ?_) Homeomorph.sigmaProdDistrib.continuous
      exact (continuous_tetrahedronMk c.1.1).comp
        ((continuous_pushPoint c.1.2).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    exact hc.congr fun p => (hQf p.1 p.2).symm
  refine ⟨Q, hQ, Subset.antisymm ?_ ?_, fun z => ?_, fun z z' => ?_, fun p p' h => ?_⟩
  · rintro _ ⟨⟨z, s⟩, rfl⟩
    refine ⟨T z, A z, _, rfl, ?_, hV z⟩
    rw [pushPoint_apply, hA z, if_pos rfl]
    linarith [s.2.1]
  · rintro z ⟨t, a, y, rfl, ha, hv⟩
    have hya : (y : Fin 4 → ℝ) a ≤ 1 :=
      (Finset.single_le_sum (fun c _ => y.2.1 c) (Finset.mem_univ a)).trans_eq y.2.2
    let s : I := ⟨4 * (y : Fin 4 → ℝ) a - 3, by constructor <;> linarith⟩
    obtain ⟨w, hw, hwy⟩ := exists_pushPoint_eq (a := a) (s := s) hya rfl
    exact ⟨(f ⟨⟨(t, a), hv⟩, w, hw⟩, s), (hQf _ _).trans (by rw [hwy])⟩
  · show Quot.mk g.Glued ⟨T z, pushPoint (A z) 0 (Y z)⟩ = z
    rw [show pushPoint (A z) 0 (Y z) = Y z by ext c; simp [pushPoint_apply]]
    exact hmk z
  · have h1 : ∀ z, Q (z, 1) = g.vertex (T z) (A z) := fun z =>
      congrArg (fun x => Quot.mk g.Glued ⟨T z, x⟩) (by
        ext c
        rw [pushPoint_apply]
        simp [Pi.single_apply])
    rw [h1, h1]
    -- both corners are at the vertex
    have key : ∀ x y : τ × Fin 4 × Fin 4, g.endPair x = g.endPair y →
        g.vertex x.1 x.2.1 = g.vertex y.1 y.2.1 := fun x y h =>
      congrArg (Quot.lift (r := g.PairGlued) (fun x => g.vertex x.1 x.2.1)
        fun x y ⟨c, hc, _, he⟩ => by
          subst he
          refine Quot.sound ⟨c, by simp [hc], rfl, fun d => ?_⟩
          simp [Pi.single_apply]) h
    exact key (T z, A z, A z) (T z', A z', A z') ((hV z).trans (hV z').symm)
  · obtain ⟨hs, h1⟩ := eq_of_mk_pushPoint_eq (hA p.1) (hA p'.1) h
    rcases h1 with h1 | h1
    · exact .inr ⟨h1, hs ▸ h1⟩
    · exact .inl (Prod.ext (Subtype.ext ((hmk p.1).symm.trans (h1.trans (hmk p'.1)))) hs)

omit [Finite τ] in
/-- The points with `y a = 3/4` of one tetrahedron are connected. -/
theorem isPreconnected_capTriangle (a : Fin 4) :
    IsPreconnected {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = 3 / 4} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have h : (Subtype.val : stdSimplex ℝ (Fin 4) → Fin 4 → ℝ) ''
      {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = 3 / 4} =
      stdSimplex ℝ (Fin 4) ∩ {x | x a = 3 / 4} := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun ⟨h1, h2⟩ => ⟨⟨x, h1⟩, h2, rfl⟩⟩
  rw [h]
  exact ((convex_stdSimplex ℝ _).inter
    (convex_hyperplane (LinearMap.proj a : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).isLinear _)).isPreconnected

omit [Finite τ] in
/-- **The rim at a vertex is connected.** -/
theorem isConnected_capRim {v : g.EndPair} (hv : g.tail v = v) : IsConnected (capRim g v) := by
  classical
  have key : ∀ (a c : Fin 4), a ≠ c → ∃ y : stdSimplex ℝ (Fin 4),
      (y : Fin 4 → ℝ) a = 3 / 4 ∧ (y : Fin 4 → ℝ) c = 0 := fun a c hac =>
    ⟨⟨fun d => if d = a then 3 / 4 else if d = c then 0 else 1 / 8,
      fun d => by dsimp only; split_ifs <;> norm_num, by
        fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four] at hac ⊢ <;> norm_num⟩,
      if_pos rfl, by show (if c = a then (3 / 4 : ℝ) else _) = 0; simp [hac.symm]⟩
  choose Y hYa hY0 using key
  have hne : ∀ a : Fin 4, a ≠ a + 1 := by decide
  let base : τ × Fin 4 → g.space := fun c =>
    Quot.mk g.Glued ⟨c.1, Y c.2 (c.2 + 1) (hne c.2)⟩
  -- one component for the triangles at a corner
  have hcomp : ∀ (t : τ) (a : Fin 4), g.endPair (t, a, a) = v →
      ∀ y : stdSimplex ℝ (Fin 4), (y : Fin 4 → ℝ) a = 3 / 4 →
        connectedComponentIn (capRim g v) (Quot.mk g.Glued ⟨t, y⟩) =
          connectedComponentIn (capRim g v) (base (t, a)) := fun t a h y hy => by
    have hpre : IsPreconnected ((fun y => Quot.mk g.Glued ⟨t, y⟩) ''
        {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = 3 / 4}) :=
      (isPreconnected_capTriangle a).image _
        (continuous_quot_mk.comp (continuous_tetrahedronMk t)).continuousOn
    exact (connectedComponentIn_eq (hpre.subset_connectedComponentIn ⟨y, hy, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨t, a, w, rfl, hw, h⟩)
      ⟨Y a (a + 1) (hne a), hYa a (a + 1) (hne a), rfl⟩))
  let G : τ × Fin 4 × Fin 4 → Set g.space := fun x =>
    if g.endPair (x.1, x.2.1, x.2.1) = v then
      connectedComponentIn (capRim g v) (base (x.1, x.2.1)) else ∅
  have hG : ∀ x y, g.PairGlued x y → G x = G y := by
    rintro ⟨t, a, b⟩ _ ⟨c, hc, -, rfl⟩
    dsimp only [G]
    rw [g.endPair_map hc hc]
    by_cases h : g.endPair (t, a, a) = v
    · rw [if_pos h, if_pos h, ← hcomp t a h _ (hYa a c hc.symm),
        ← hcomp _ _ ((g.endPair_map hc hc).trans h)
          (relabelPoint (g.vertexMap (t, c))⁻¹ (Y a c hc.symm)) (by
            show (Y a c hc.symm : Fin 4 → ℝ) ((g.vertexMap (t, c))⁻¹ (g.vertexMap (t, c) a)) = _
            simpa using hYa a c hc.symm)]
      congr 1
      exact Quot.sound (glued_acrossFace g (y := ⟨t, Y a c hc.symm⟩) (hY0 a c hc.symm))
    · rw [if_neg h, if_neg h]
  obtain ⟨⟨t₀, a₀, b₀⟩, rfl⟩ := g.exists_endPair v
  rw [tail_endPair] at hv
  have hmem : base (t₀, a₀) ∈ capRim g (g.endPair (t₀, a₀, b₀)) :=
    ⟨t₀, a₀, _, rfl, hYa _ _ _, hv⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hsub : capRim g (g.endPair (t₀, a₀, b₀)) ⊆
      connectedComponentIn (capRim g (g.endPair (t₀, a₀, b₀))) (base (t₀, a₀)) := by
    rintro z ⟨t, a, y, rfl, ha, h⟩
    have e : G (t, a, a) = G (t₀, a₀, a₀) :=
      congrArg (Quot.lift G hG) (h.trans hv.symm)
    simp only [G, if_pos h, if_pos hv] at e
    rw [← e, ← hcomp t a h y ha]
    exact mem_connectedComponentIn ⟨t, a, y, rfl, ha, h⟩
  have := isPreconnected_connectedComponentIn (F := capRim g (g.endPair (t₀, a₀, b₀)))
    (x := base (t₀, a₀))
  rwa [hsub.antisymm (connectedComponentIn_subset _ _)]

end NormalSurfaces
