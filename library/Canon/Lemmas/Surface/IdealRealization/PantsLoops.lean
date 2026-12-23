/-
The pants curves of the closed pants model as simple closed curves.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsWalls
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy

/-!
# The pants curves as simple closed curves

Let `T` be a triangulation of a surface by the pattern `Q` of pairs of pants
(`Surface.PantsPattern`): the vertices are the punctures on the pants curves, and every pants
curve `c` is the loop edge at its vertex, the side `1` of the hole triangles at `c` of the two
pairs of pants along `c`.  This file parametrises the pants curves: they are pairwise disjoint
simple closed curves `ℝ → S` of period `1`, and the curve `c` sweeps out the set on which the
mass at the vertex `c` (`Surface.PuncturedIdealTriangulation.exists_pantsWalls`) is `1`.  It runs
along the side `1` of the hole triangle at `c` of the pair of pants of the colour `false`.

## Main results

* `Surface.PuncturedIdealTriangulation.faceMap_triangleCorner_eq_of_eqvGen`: glued corners of
  the triangles are one point of the surface.
* `Surface.PuncturedIdealTriangulation.exists_pantsLoops`: the pants curves as simple closed
  curves.
-/

open Set Topology

noncomputable section

namespace Surface

variable {F E Γ P : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}

/-- The point of the side `1` of the closed triangle at the parameter `u`, clamped to `[0, 1]`:
it runs from the corner `1`, at `u = 0`, to the corner `2`, at `u = 1`. -/
private def loopPt (u : ℝ) : stdSimplex ℝ (Fin 3) :=
  ⟨![0, 1 - max 0 (min 1 u), max 0 (min 1 u)], by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k <;> simp
    · simp [Fin.sum_univ_three]⟩

/-- The point of the side `1` of the closed triangle depends continuously on the parameter. -/
private theorem continuous_loopPt : Continuous loopPt := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  fin_cases k <;> simp <;> fun_prop

/-- For a parameter `u` in `[0, 1]` the point of the side `1` has the barycentric coordinates `(0, 1
- u, u)`. -/
private theorem loopPt_apply {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (loopPt u : Fin 3 → ℝ) = ![0, 1 - u, u] := by
  change ![0, 1 - max 0 (min 1 u), max 0 (min 1 u)] = _
  rw [min_eq_right h1, max_eq_right h0]

namespace PuncturedIdealTriangulation

/-- Corners of the triangles which are glued to one another through a chain of glued sides are
the same point of the surface. -/
theorem faceMap_triangleCorner_eq_of_eqvGen (T : PuncturedIdealTriangulation S V F E)
    {a b : F × Fin 3} (h : Relation.EqvGen (CornerGlued T.side) a b) :
    T.faceMap a.1 (triangleCorner a.2) = T.faceMap b.1 (triangleCorner b.2) := by
  induction h with
  | rel a b hab =>
    obtain ⟨l, hl, hne, hs⟩ := (cornerGlued_iff T.side a b).1 hab
    rw [hl]
    exact (T.faceMap_triangleCorner_eq_of_side (fun h => hne h.symm) hs.symm).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The pants curves are simple closed curves.**  Let `T` be a triangulation of the surface
`S` by the pattern `Q` of pairs of pants, and `μ c` the mass at the vertex on the pants curve
`c`.  Then the pants curves are closed curves `c i : ℝ → S` of period `1`, each injective on a
period and any two of them disjoint, and the curve `c i` sweeps out the set `μ i = 1`: the loop
edge at the vertex `i`, with the vertex.  At the time `t` it is the point of the side `1` of the
hole triangle at `i` of the pair of pants of the colour `false` with the barycentric
coordinates `(0, 1 - fract t, fract t)`. -/
theorem exists_pantsLoops [DecidableEq Γ]
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (hT : T.side = Q.side) {μ : Γ → S → ℝ}
    (hμ : ∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0) :
    ∃ c : Γ → ℝ → S, (∀ i, Continuous (c i)) ∧ (∀ i t, c i (t + 1) = c i t) ∧
      (∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k) ∧
      (∀ i, range (c i) = {z | μ i z = 1}) ∧
      ∀ i, ∃ (p : P) (j : Fin 3), Q.colour p = false ∧ Q.curve p j = i ∧
        ∀ (t : ℝ) (x : stdSimplex ℝ (Fin 3)),
          (x : Fin 3 → ℝ) = ![0, 1 - Int.fract t, Int.fract t] →
            c i t = T.faceMap (p, .inr j) x := by
  choose p j hcol hcurve using fun i => Q.exists_curve_eq i false
  -- the labels of the corners of the hole triangle at the curve `i`
  have hv1 : ∀ i, Q.vert (p i, .inr (j i)) 1 = i := fun i => by
    simp [PantsPattern.vert, hcurve]
  have hv2 : ∀ i, Q.vert (p i, .inr (j i)) 2 = i := fun i => by
    simp [PantsPattern.vert, hcurve]
  have hv0 : ∀ i, Q.vert (p i, .inr (j i)) 0 ≠ i := fun i h => by
    have h1 : Q.curve (p i) (j i + 1) = Q.curve (p i) (j i) := by
      simpa [PantsPattern.vert, hcurve] using h
    have h2 := (Q.curve_injective rfl h1).2
    revert h2
    generalize j i = a
    fin_cases a <;> decide
  let f : Γ → P × (Bool ⊕ Fin 3) := fun i => (p i, .inr (j i))
  have hside1 : ∀ (q : P) (j' : Fin 3), T.side (q, .inr j') 1 = .inl (Q.curve q j') := by
    intro q j'
    rw [hT]
    simp [PantsPattern.side]
  -- the points of the side `1` of the hole triangle have the mass `1`
  have hmass : ∀ i (x : stdSimplex ℝ (Fin 3)), (x : Fin 3 → ℝ) 0 = 0 →
      μ i (T.faceMap (f i) x) = 1 := by
    intro i x hx
    have h : ∑ k, (x : Fin 3 → ℝ) k = 1 := x.2.2
    rw [Fin.sum_univ_three, hx, zero_add] at h
    rw [hμ, Fin.sum_univ_three, if_neg (hv0 i), if_pos (hv1 i), if_pos (hv2 i), zero_add, h]
  have hrep : ∀ z : S, ∃ g x, T.faceMap g x = z := fun z => by
    obtain ⟨g, x, h⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm z)
    exact ⟨g, x, by rw [faceMap, h, Homeomorph.apply_symm_apply]⟩
  have hsum : ∀ i i', i ≠ i' → ∀ z, μ i z + μ i' z ≤ 1 := by
    intro i i' hii z
    obtain ⟨g, x, rfl⟩ := hrep z
    rw [hμ, hμ, ← Finset.sum_add_distrib]
    have h1 : ∑ k, (x : Fin 3 → ℝ) k = 1 := x.2.2
    rw [← h1]
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 : 0 ≤ (x : Fin 3 → ℝ) k := x.2.1 k
    by_cases h : Q.vert g k = i
    · rw [if_pos h, if_neg (fun h' => hii (h.symm.trans h')), add_zero]
    · rw [if_neg h, zero_add]
      split_ifs
      · exact le_rfl
      · exact h0
  -- the two ends of the side are one point
  have e0 : loopPt 0 = triangleCorner 1 :=
    eq_triangleCorner (by rw [loopPt_apply le_rfl zero_le_one]; simp)
  have e1 : loopPt 1 = triangleCorner 2 :=
    eq_triangleCorner (by rw [loopPt_apply zero_le_one le_rfl]; simp)
  have hcorner : ∀ i (g : P × (Bool ⊕ Fin 3)) (k : Fin 3), Q.vert g k = i →
      T.faceMap g (triangleCorner k) = T.faceMap (f i) (loopPt 0) := by
    intro i g k hk
    rw [e0]
    have h : Relation.EqvGen (CornerGlued T.side) (g, k) (f i, 1) := by
      rw [hT, Q.eqvGen_cornerGlued_iff]
      exact hk.trans (hv1 i).symm
    exact T.faceMap_triangleCorner_eq_of_eqvGen h
  have hclose : ∀ i, T.faceMap (f i) (loopPt 0) = T.faceMap (f i) (loopPt 1) := fun i => by
    rw [e1]
    exact (hcorner i (f i) 2 (hv2 i)).symm
  have hmem : ∀ i u, 0 ≤ u → u ≤ 1 →
      T.faceMap (f i) (loopPt u) ∈ range fun t => T.faceMap (f i) (loopPt (Int.fract t)) := by
    intro i u h0 h1
    rcases h1.lt_or_eq with h1 | rfl
    · exact ⟨u, by simp only [Int.fract_eq_self.2 ⟨h0, h1⟩]⟩
    · exact ⟨0, by simp only [Int.fract_zero]; exact hclose i⟩
  -- the characteristic map of the hole triangle is injective off the corners
  have hinj : ∀ i, Function.Injective (T.toIdealTriangulation.faceMap (f i)) := fun i => by
    rw [IdealTriangulation.faceMap_injective_iff, toIdealTriangulation_side, hT]
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f, PantsPattern.side] at hab ⊢
  have hcor : ∀ u, 0 ≤ u → u < 1 → ((∃ k, (loopPt u : Fin 3 → ℝ) k = 1) ↔ u = 0) := by
    intro u h0 h1
    rw [loopPt_apply h0 h1.le]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k <;> simp at hk <;> linarith
    · rintro rfl
      exact ⟨1, by simp⟩
  have hfract : ∀ i u u', 0 ≤ u → u < 1 → 0 ≤ u' → u' < 1 →
      T.faceMap (f i) (loopPt u) = T.faceMap (f i) (loopPt u') → u = u' := by
    intro i u u' h0 h1 h0' h1' h
    have hiff : u = 0 ↔ u' = 0 := by
      rw [← hcor u h0 h1, ← hcor u' h0' h1', ← T.faceMap_mem_iff, ← T.faceMap_mem_iff, h]
    by_cases hu : u = 0
    · rw [hu, hiff.1 hu]
    · have hnc : ¬ ∃ k, (loopPt u : Fin 3 → ℝ) k = 1 := fun hk => hu ((hcor u h0 h1).1 hk)
      have hnc' : ¬ ∃ k, (loopPt u' : Fin 3 → ℝ) k = 1 := fun hk =>
        hu (hiff.2 ((hcor u' h0' h1').1 hk))
      have h2 : ofSimplex (loopPt u) hnc = ofSimplex (loopPt u') hnc' :=
        hinj i (Subtype.ext (by
          rw [coe_toIdealTriangulation_faceMap, coe_toIdealTriangulation_faceMap]
          exact h))
      have h3 : (loopPt u : Fin 3 → ℝ) 2 = (loopPt u' : Fin 3 → ℝ) 2 :=
        congrArg (fun y : idealTriangle => (y : Fin 3 → ℝ) 2) h2
      rw [loopPt_apply h0 h1.le, loopPt_apply h0' h1'.le] at h3
      simpa using h3
  refine ⟨fun i t => T.faceMap (f i) (loopPt (Int.fract t)), fun i => ?_, fun i t => ?_,
    fun i i' t t' h => ?_, fun i => ?_, fun i => ⟨p i, j i, hcol i, hcurve i, fun t x hx =>
      congrArg (T.faceMap (f i)) (DFunLike.ext _ _ fun k => by
        rw [loopPt_apply (Int.fract_nonneg t) (Int.fract_lt_one t).le, hx])⟩⟩
  · exact ((T.continuous_faceMap (f i)).comp continuous_loopPt).continuousOn.comp_fract''
      (hclose i)
  · simp only [Int.fract_add_one]
  · have hi : i = i' := by
      by_contra hne
      have h1 := hmass i (loopPt (Int.fract t)) rfl
      have h2 := hmass i' (loopPt (Int.fract t')) rfl
      have h3 := hsum i i' hne (T.faceMap (f i) (loopPt (Int.fract t)))
      change T.faceMap (f i) (loopPt (Int.fract t)) =
        T.faceMap (f i') (loopPt (Int.fract t')) at h
      rw [h1, h, h2] at h3
      norm_num at h3
    subst hi
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (hfract i _ _ (Int.fract_nonneg t) (Int.fract_lt_one t)
      (Int.fract_nonneg t') (Int.fract_lt_one t') h)
    exact ⟨-k, by push_cast; linarith⟩
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨t, rfl⟩
      exact hmass i _ rfl
    · obtain ⟨g, x, rfl⟩ := hrep z
      have hz1 : ∑ k, (if Q.vert g k = i then (x : Fin 3 → ℝ) k else 0) = 1 := by
        rw [← hμ]
        exact hz
      have hx1 : ∑ k, (x : Fin 3 → ℝ) k = 1 := x.2.2
      have hx0 : ∀ k, 0 ≤ (x : Fin 3 → ℝ) k := x.2.1
      -- the coordinates at the corners off the curve vanish
      have hzero : ∀ k, Q.vert g k ≠ i → (x : Fin 3 → ℝ) k = 0 := by
        have h : ∑ k, ((x : Fin 3 → ℝ) k -
            if Q.vert g k = i then (x : Fin 3 → ℝ) k else 0) = 0 := by
          rw [Finset.sum_sub_distrib, hx1, hz1, sub_self]
        have h' := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
          split_ifs
          · rw [sub_self]
          · rw [sub_zero]; exact hx0 k).1 h
        intro k hk
        have := h' k (Finset.mem_univ k)
        rwa [if_neg hk, sub_zero] at this
      -- a corner on the curve, or a point of the loop side of a hole triangle at the curve
      have hcase : (∃ k, Q.vert g k = i ∧ x = triangleCorner k) ∨
          ∃ (q : P) (j' : Fin 3), g = (q, .inr j') ∧ Q.curve q j' = i ∧
            (x : Fin 3 → ℝ) 0 = 0 := by
        obtain ⟨q, b | j'⟩ := g
        · left
          have hvinj : ∀ k k', Q.vert (q, .inl b) k = Q.vert (q, .inl b) k' → k = k' := by
            intro k k' h
            have h2 := (Q.curve_injective rfl h).2
            by_cases hb : b = Q.colour q
            · simpa [hb] using h2
            · simpa [hb] using h2
          by_cases hex : ∃ k₀, Q.vert (q, .inl b) k₀ = i
          · obtain ⟨k₀, hk₀⟩ := hex
            refine ⟨k₀, hk₀, eq_triangleCorner ?_⟩
            rw [← hx1]
            exact (Finset.sum_eq_single k₀ (fun k _ hk => hzero k fun h =>
              hk (hvinj k k₀ (h.trans hk₀.symm))) fun h => absurd (Finset.mem_univ k₀) h).symm
          · exfalso
            have : ∑ k, (x : Fin 3 → ℝ) k = 0 :=
              Finset.sum_eq_zero fun k _ => hzero k fun h => hex ⟨k, h⟩
            rw [hx1] at this
            exact one_ne_zero this
        · have hv12 : ∀ k, k ≠ 0 → Q.vert (q, .inr j') k = Q.curve q j' := fun k hk => by
            simp [PantsPattern.vert, hk]
          have hv0' : Q.vert (q, .inr j') 0 = Q.curve q (j' + 1) := by
            simp [PantsPattern.vert]
          have hne : Q.curve q (j' + 1) ≠ Q.curve q j' := fun h => by
            have h2 := (Q.curve_injective rfl h).2
            revert h2
            generalize j' = a
            fin_cases a <;> decide
          by_cases hA : Q.curve q j' = i
          · right
            exact ⟨q, j', rfl, hA, hzero 0 fun h => hne ((hv0'.symm.trans h).trans hA.symm)⟩
          · left
            refine ⟨0, ?_, eq_triangleCorner ?_⟩
            · by_contra h0
              have : ∑ k, (x : Fin 3 → ℝ) k = 0 := Finset.sum_eq_zero fun k _ => by
                by_cases hk : k = 0
                · rw [hk]; exact hzero 0 h0
                · exact hzero k fun h => hA ((hv12 k hk).symm.trans h)
              rw [hx1] at this
              exact one_ne_zero this
            · rw [← hx1]
              exact (Finset.sum_eq_single 0 (fun k _ hk => hzero k fun h =>
                hA ((hv12 k hk).symm.trans h)) fun h => absurd (Finset.mem_univ 0) h).symm
      rcases hcase with ⟨k, hk, rfl⟩ | ⟨q, j', rfl, hq, hx00⟩
      · rw [hcorner i g k hk]
        exact hmem i 0 le_rfl zero_le_one
      · have hx12 : (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := by
          rw [Fin.sum_univ_three, hx00, zero_add] at hx1
          exact hx1
        by_cases hc : Q.colour q = false
        · -- the hole triangle of the colour `false`: the point is a point of the loop
          obtain ⟨rfl, rfl⟩ := Q.curve_injective (hc.trans (hcol i).symm)
            (hq.trans (hcurve i).symm)
          have hx : x = loopPt ((x : Fin 3 → ℝ) 2) := by
            refine DFunLike.ext _ _ fun k => ?_
            have e := loopPt_apply (hx0 2) (by linarith [hx0 1])
            rw [e]
            fin_cases k <;> simp <;> linarith
          rw [hx]
          exact hmem i _ (hx0 2) (by linarith [hx0 1])
        · -- the hole triangle of the colour `true`: the point is glued to a point of the loop
          have hne : ((q, (Sum.inr j' : Bool ⊕ Fin 3)), (1 : Fin 3)) ≠ (f i, 1) := fun h => by
            have h1 : q = p i := congrArg (fun a => a.1.1) h
            exact hc (h1 ▸ hcol i)
          have hsd : T.side (q, .inr j') 1 = T.side (f i) 1 := by
            rw [hside1, hside1, hq, hcurve i]
          have hfl : IsSideFlip 1 1 (x : Fin 3 → ℝ) (loopPt ((x : Fin 3 → ℝ) 1) : Fin 3 → ℝ) := by
            rw [loopPt_apply (hx0 1) (by linarith [hx0 2])]
            refine ⟨hx00, by simp, ?_, by simp⟩
            simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
            have h2 : ((1 : Fin 3) + 1) = 2 := rfl
            rw [h2]
            linarith
          rw [show T.faceMap (q, .inr j') x = T.faceMap (f i) (loopPt ((x : Fin 3 → ℝ) 1)) from
            T.faceMap_eq_of_isSideFlip hne hsd hfl x.2 (loopPt _).2]
          exact hmem i _ (hx0 1) (by linarith [hx0 2])

end PuncturedIdealTriangulation

end Surface
