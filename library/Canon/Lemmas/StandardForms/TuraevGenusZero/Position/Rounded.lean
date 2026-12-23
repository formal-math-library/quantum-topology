/-
A polygonal link in position for the half turn gives a turned code of the same link.
-/
import Canon.Lemmas.Diagram.PolygonMarking
import Canon.Lemmas.Diagram.PolygonRounding
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.StandardForms.TuraevGenusZero.HalfTurn

/-!
# Polygons in position for the half turn

If every point of a polygonal link lies in the box, beyond the support of the half turn or on the
axis, and every vertex lies in one of the two open regions, a small rounding is in the same
position.

* `StandardForms.TuraevGenusZero.exists_region_radius`: the regions are open.
* `StandardForms.TuraevGenusZero.reidemeisterEquivalent_flipped_of_polygons`: the diagram of
  such polygons and the code turned over are Reidemeister equivalent.
-/

open Set Diagram
open scoped Manifold ContDiff Topology

noncomputable section

namespace StandardForms.TuraevGenusZero

/-- A small ball about a point of the box or of the region beyond the support stays there. -/
theorem exists_region_radius {K R : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : InBox K R x ∨ OutBox K R x) :
    ∃ δ > 0, ∀ y, ‖y - x‖ ≤ δ → InBox K R y ∨ OutBox K R y := by
  have hc : ∀ i : Fin 3, Continuous fun y : EuclideanSpace ℝ (Fin 3) => |y i| := fun i =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (n := ∞) (i := i)).continuous.abs
  have ho : IsOpen ({y : EuclideanSpace ℝ (Fin 3) | InBox K R y} ∪ {y | OutBox K R y}) := by
    refine IsOpen.union ?_ ?_
    · exact (isOpen_lt (hc 0) continuous_const).inter
        ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const))
    · exact (isOpen_lt continuous_const (hc 0)).union (isOpen_lt continuous_const (hc 1))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x h
  refine ⟨ε / 2, half_pos hε, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {D : PD} {a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ}
  {ε : Fin D.numCrossings → ℤˣ} {S : D.Crossing → Bool} {K R : ℝ}

/-- **Polygons in position for the half turn.**  The diagram `D` of polygons that lie in the box,
beyond the support of the half turn or on the axis, their vertices off the axis part and the
crossings sorted by `S`, is Reidemeister equivalent to `D` with the crossings of `S` turned
over. -/
theorem reidemeisterEquivalent_flipped_of_polygons
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hinj : Function.Injective (Sum.elim a b))
    (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    (hedge : ∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
      dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
      IsNextOnCircle
        (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
        (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
        (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))))
    (hloops : D.loops =
      (Finset.univ.filter fun j : Fin k => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card)
    (hS : IsPlanarPairing (flipEdge D S)) (hK : 0 ≤ K) (hR : 0 < R)
    (hpts : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, InBox K R (polygonPoint v p) ∨
      OutBox K R (polygonPoint v p) ∨ (polygonPoint v p 1 = 0 ∧ polygonPoint v p 2 = 0))
    (hvert : ∀ j i, InBox K R (v j i) ∨ OutBox K R (v j i))
    (hin : ∀ c, S c = true → InBox K R (polygonPoint v (a c)) ∧ InBox K R (polygonPoint v (b c)))
    (hout : ∀ c, S c = false →
      OutBox K R (polygonPoint v (a c)) ∧ OutBox K R (polygonPoint v (b c))) :
    D.ReidemeisterEquivalent (flipped D S hS) := by
  have hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0 := by
    intro p hp q hq hne hpq
    obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hsh p hp q hq hne hpq
    · exact ⟨(hc c).1.1, (hc c).2.2.2.1⟩
    · exact ⟨(hc c).2.1.1, by rw [polygonTurn_swap]; exact neg_ne_zero.2 (hc c).2.2.2.1⟩
  -- a common radius about the vertices, and a bound for the lengths of the edges
  choose δ hδ hnear using fun x : Σ j : Fin k, Fin (m j + 1) =>
    exists_region_radius (hvert x.1 x.2)
  obtain ⟨δ₀, hδ₀, hδle⟩ := Knot.exists_pos_forall_le_of_finite δ hδ
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ j i, ‖v j (i + 1) - v j i‖ ≤ Λ := by
    obtain ⟨M, hM⟩ :=
      Finite.bddAbove_range fun x : Σ j : Fin k, Fin (m j + 1) => ‖v x.1 (x.2 + 1) - v x.1 x.2‖
    exact ⟨max M 1, lt_max_of_lt_right one_pos,
      fun j i => (hM ⟨⟨j, i⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨r₁, hr₁, hrr⟩ := exists_pos_forall_mem_Ioo (a := a) (b := b) (fun c => (hc c).1)
    (fun c => (hc c).2.1)
  obtain ⟨r, hr, hrle, L, hL, hnr⟩ := exists_isRounding (ρ := 1) hv hreg
    (lt_min hr₁ (show 0 < δ₀ / (2 * Λ) by positivity)) one_pos (half_pos hδ₀)
  have hr' := hrr r (hrle.trans (min_le_left _ _))
  have hrΛ : Λ * r ≤ δ₀ / 2 := by
    have h1 : r ≤ δ₀ / (2 * Λ) := hrle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the position of the rounding
  have htri : ∀ i θ, InBox K R (L i θ) ∨ OutBox K R (L i θ) ∨ (L i θ 1 = 0 ∧ L i θ 2 = 0) := by
    intro i θ
    obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m i) t = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
    by_cases ht : Int.fract t ∈ Icc r (1 - r)
    · rw [hL.apply_eq_polygonPoint i ht]
      exact hpts _ (polygonPosition_mem i t)
    obtain ⟨z, hz⟩ : ∃ z : ℤ, |t - z| ≤ r := by
      have hfl := Int.floor_add_fract t
      rcases not_and_or.1 ht with h1 | h1 <;> rw [not_le] at h1
      · refine ⟨⌊t⌋, ?_⟩
        rw [abs_of_nonneg (by linarith [Int.fract_nonneg t])]
        linarith
      · refine ⟨⌊t⌋ + 1, ?_⟩
        push_cast
        rw [abs_of_nonpos (by linarith [Int.fract_lt_one t])]
        linarith
    have hvz : polygonRun (v i) (z : ℝ) = v i (polygonEdgeAt (m i) (z : ℝ)) := by
      rw [polygonRun_of_floor_le (v i) (z : ℝ) (by simp) (by simp)]
      simp
    have h1 : ‖L i (polygonAngle (m i) t) - polygonRun (v i) t‖ ≤ δ₀ / 2 := by
      rw [← polygonLoop_polygonAngle]
      exact hnr.1 i _
    have h2 : ‖polygonRun (v i) t - polygonRun (v i) (z : ℝ)‖ ≤ δ₀ / 2 :=
      ((norm_polygonRun_sub_le_abs (v i) (hΛ i) (by linarith [hL.lt])).trans
        (mul_le_mul_of_nonneg_left hz hΛ0.le)).trans hrΛ
    have h3 : ‖L i (polygonAngle (m i) t) - v i (polygonEdgeAt (m i) (z : ℝ))‖ ≤ δ₀ := by
      rw [← hvz]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (polygonRun (v i) t) _).trans (by linarith)
    rcases hnear ⟨i, _⟩ _ (h3.trans (hδle ⟨i, _⟩)) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  -- the two codes are diagrams of the rounding
  obtain ⟨o, ho⟩ := exists_orientation_out_iff (fun c => (hc c).2.2.2.1) fun d => (hedge d).2.1
  have htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] :=
    fun i j s t h hne => hL.linearIndependent_vertProj_deriv (fun c => (hc c).2.2.2.1) hsh h hne
  have htriple : ∀ i j l s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L l u) →
      SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u :=
    fun i j l s t u h h' => hL.sameParam_of_vertProj_eq hinj hsh h h'
  have hP := PlaneDiagram.isProjectionOf_ofLink L hL.vertProj_deriv_ne htrans htriple
  have hm := hL.isMarking hinj hc hsh hedge hloops hr' hP ho
  have hat : ∀ d : D.Dart,
      L (dartPassage a b d).1.1
          (polygonAngle (m (dartPassage a b d).1.1) (polygonPlace (dartPassage a b d))) =
        polygonPoint v (dartPassage a b d) := fun d => by
    refine hL.apply_polygonPlace ?_
    unfold dartPassage
    split_ifs
    · exact ⟨by linarith [(hr' d.1).1.1], by linarith [(hr' d.1).1.2]⟩
    · exact ⟨by linarith [(hr' d.1).2.1], by linarith [(hr' d.1).2.2]⟩
  refine PD.IsDiagramOf.reidemeisterEquivalent (o := o)
    (PD.Presents.isDiagramOf ⟨_, _, hm⟩ hP)
    (isDiagramOf_flipped hP hm hS hK hR htri (fun c h => ?_) (fun c h => ?_))
  · rw [hat, hat, dartPassage_zero, dartPassage_one]
    exact hin c h
  · rw [hat, hat, dartPassage_zero, dartPassage_one]
    exact hout c h

end StandardForms.TuraevGenusZero

end
