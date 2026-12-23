import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle.Model
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismSimplices
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains

/-!
# The four cubes over an element at a vertex of weight two

Modulo two the fundamental chain below a vertex of weight two is the sum of its four chains of
length two. In dimension one the cube of each is the prism map of the element after the matching
chart of the triangular prism.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set RealizationCohomology CubePlus

variable {n : ℕ} {u : CubeVertex n} {a b : Fin n}

/-- The last object of a chain of length two below a vertex of weight two. -/
def lastObject (star : Bool) : CubePlus n :=
  if star then CubePlus.star else CubePlus.vertex ⊥

/-- The last object of a square chain is below a vertex of weight one. -/
theorem lastObject_lt {w : CubeVertex n} (hw : (vertexState w).card = 1) (star : Bool) :
    lastObject star < CubePlus.vertex w := by
  have hne : w ≠ ⊥ := fun e => by
    rw [e, vertexState_eq_empty_iff.2 rfl, Finset.card_empty] at hw
    exact absurd hw zero_ne_one
  rcases star with - | -
  · exact CubePlus.vertex_lt_vertex.2 (bot_lt_iff_ne_bot.2 hne)
  · exact lt_of_le_of_ne (.inr ⟨rfl, fun v hv hv0 => by cases hv; exact hne hv0⟩) fun e => nomatch e

/-- The chain of length two through a vertex one step below and an object below that. -/
def squareChain (hc : (vertexState u).card = 2) {i : Fin n} (hi : i ∈ vertexState u)
    (star : Bool) : Chain (CubePlus.vertex u) 2 :=
  Chain.prepend (CubePlus.vertex_lt_vertex.2 (clearBit_lt hi))
    (Chain.prepend (lastObject_lt (by have := card_clearBit hi; omega) star) (Chain.empty _))

/-- The coordinates of a square chain. -/
theorem coord_squareChain (hc : (vertexState u).card = 2) {i : Fin n} (hi : i ∈ vertexState u)
    (star : Bool) (t : Fin 2 → I) (j : Fin n) :
    coord (squareChain hc hi star).1 t j =
      (if clearBit u i j then 1 else (t 0 : ℝ)) * if star then 1 else (t 1 : ℝ) := by
  rw [coord, Fin.prod_univ_two,
    show (squareChain hc hi star).1 0 = CubePlus.vertex (clearBit u i) from rfl,
    show (squareChain hc hi star).1 1 = lastObject star from rfl]
  cases star <;> rfl

/-- The star time of a square chain. -/
theorem starTime_squareChain (hc : (vertexState u).card = 2) {i : Fin n} (hi : i ∈ vertexState u)
    (star : Bool) (t : Fin 2 → I) :
    starTime (squareChain hc hi star).1 t = if star then (t 1 : ℝ) else 1 := by
  rw [starTime, Fin.prod_univ_two,
    show (squareChain hc hi star).1 0 = CubePlus.vertex (clearBit u i) from rfl,
    show (squareChain hc hi star).1 1 = lastObject star from rfl]
  cases star <;> exact one_mul _

/-- Modulo two the fundamental chain below a vertex of weight two is the sum of four chains. -/
theorem apply_fund_two (hc : (vertexState u).card = 2)
    (Φ : (Chain (CubePlus.vertex u) 2 →₀ ℤ) →+ ZMod 2) :
    Φ (fund 2 (CubePlus.vertex u)) = ∑ i ∈ (vertexState u).attach,
      (Φ (Finsupp.single (squareChain hc i.2 false) 1) +
        Φ (Finsupp.single (squareChain hc i.2 true) 1)) := by
  have hsign : ∀ (v : CubeVertex n) (i : Fin n) (z : ZMod 2), edgeSign v i • z = z := fun v i z =>
      by
    rcases neg_one_pow_eq_or ℤ ((vertexState v).filter fun b => i < b).card with h | h <;>
      simp [edgeSign, h, CharTwo.neg_eq]
  have h2 : fund 2 (CubePlus.vertex u) = cubeToChains (CubePlus.vertex u) 2
      (cubeBoundary (Finsupp.single (some (CubePlus.vertex u)) 1)) := rfl
  rw [h2, cubeBoundary_vertex (by omega), if_neg (by omega), sub_zero, map_sum, map_sum,
    ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, hsign, cubeToChains_some
    (CubePlus.vertex_lt_vertex.2 (clearBit_lt i.2))]
  have hw : (vertexState (clearBit u i)).card = 1 := by have := card_clearBit i.2; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hw
  have hjw : j ∈ vertexState (clearBit u i.1) := hj ▸ Finset.mem_singleton_self j
  have hbot : clearBit (clearBit u i.1) j = ⊥ := vertexState_eq_empty_iff.1 (by
    rw [vertexState_clearBit, hj, Finset.erase_singleton])
  have h1 : fund 1 (CubePlus.vertex (clearBit u i.1)) =
      edgeSign (clearBit u i.1) j • Finsupp.single
          (Chain.prepend (lastObject_lt hw false) (Chain.empty _)) 1 -
        Finsupp.single (Chain.prepend (lastObject_lt hw true) (Chain.empty _)) 1 := by
    show cubeToChains _ 1 (cubeBoundary (Finsupp.single (some (CubePlus.vertex _)) 1)) = _
    rw [cubeBoundary_vertex (by omega), if_pos hw, hj, Finset.sum_singleton, hbot, map_sub,
      map_zsmul]
    have e₁ := cubeToChains_some (lastObject_lt hw false) 0
    have e₂ := cubeToChains_some (lastObject_lt hw true) 0
    rw [show fund 0 (lastObject false : CubePlus n) = Finsupp.single (Chain.empty _) 1 from rfl,
      prependHom_single] at e₁
    rw [show fund 0 (lastObject true : CubePlus n) = Finsupp.single (Chain.empty _) 1 from rfl,
      prependHom_single] at e₂
    exact congrArg₂ (fun A B => edgeSign (clearBit u i.1) j • A - B) e₁ e₂
  rw [h1, map_sub, map_zsmul, map_sub, map_zsmul, hsign, prependHom_single, prependHom_single,
    CharTwo.sub_eq_add]
  rfl

namespace BurnsideCubeFunctor.NestedBoxes

variable {F : BurnsideCubeFunctor n} (N : F.NestedBoxes 1)

/-- The point of the simplex of a vertex with two given coordinates. -/
def pairPoint (hab : a ≠ b) (hu : vertexState u = {a, b}) :
    C(TriangularPrism.points, SimplexPoint u) :=
  ⟨fun w => ⟨fun i => if i = a then w.1 0 else if i = b then w.1 1 else 0,
    fun i _ => by
      dsimp only
      split_ifs
      exacts [w.2.1, w.2.2.1, le_rfl], by
      have e : ∀ s : Fin n → ℝ, simplexSum u s = ∑ i ∈ vertexState u, s i := fun s => by
        rw [simplexSum, vertexState, Finset.sum_filter]
      rw [e, hu, Finset.sum_pair hab, if_pos rfl, if_neg hab.symm, if_pos rfl]
      exact w.2.2.2.1⟩,
    by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      split_ifs
      exacts [(continuous_apply 0).comp continuous_subtype_val,
        (continuous_apply 1).comp continuous_subtype_val, continuous_const]⟩

/-- The prism of an element on the triangular prism, whose last coordinate runs over the box. -/
def triangularPrism (hab : a ≠ b) (hu : vertexState u = {a, b}) (x : F.obj u) :
    C(TriangularPrism.points, N.refinement.Realization) :=
  (⟨fun z => N.prism x z.1 z.2, N.continuous_prism x⟩ :
    C(SimplexPoint u × (Fin 1 → ℝ), N.refinement.Realization)).comp
    ((pairPoint hab hu).prodMk ⟨fun w _ =>
      (N.box x).lower 0 + ((N.box x).upper 0 - (N.box x).lower 0) * w.1 2,
      continuous_pi fun _ => continuous_const.add
        (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))⟩)

/-- The triangular prism of an element evaluated at a point. -/
theorem triangularPrism_apply (hab : a ≠ b) (hu : vertexState u = {a, b}) (x : F.obj u)
    (w : TriangularPrism.points) :
    N.triangularPrism hab hu x w = N.prism x (pairPoint hab hu w) fun _ =>
      (N.box x).lower 0 + ((N.box x).upper 0 - (N.box x).lower 0) * w.1 2 :=
  rfl

/-- The largest coordinate of a pair point. -/
theorem simplexMax_pairPoint (hab : a ≠ b) (hu : vertexState u = {a, b})
    (w : TriangularPrism.points) :
    simplexMax u (pairPoint hab hu w).1 = max (w.1 0) (w.1 1) := by
  have ha : u a = true := mem_vertexState.1 (by simp [hu])
  have hb : u b = true := mem_vertexState.1 (by simp [hu])
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rcases exists_eq_simplexMax u (pairPoint hab hu w).1 with h | ⟨i, hi, h⟩ <;> rw [h]
    · exact le_max_of_le_left w.2.1
    · rw [← mem_vertexState, hu, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [pairPoint]
      · simp [pairPoint, hab.symm]
  · simpa [pairPoint] using le_simplexMax (s := (pairPoint hab hu w).1) ha
  · simpa [pairPoint, hab.symm] using le_simplexMax (s := (pairPoint hab hu w).1) hb

/-- The sum of the coordinates of a pair point. -/
theorem simplexSum_pairPoint (hab : a ≠ b) (hu : vertexState u = {a, b})
    (w : TriangularPrism.points) :
    simplexSum u (pairPoint hab hu w).1 = w.1 0 + w.1 1 := by
  rw [simplexSum, ← Finset.sum_filter, show (Finset.univ.filter fun i => u i = true) = {a, b} from
    hu, Finset.sum_pair hab]
  simp [pairPoint, hab.symm]

/-- The scale of a point with the coordinates of a chart is twice the largest coordinate or the
denominator, and this gives back the times. -/
theorem chart_times {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc (0 : ℝ) 1) (h₁ : t₁ ∈ Icc (0 : ℝ) 1) (star : Bool)
    {M S : ℝ} (hM : M = (if star then 1 else t₁) / TriangularPrism.chartDen star t₀ t₁)
    (hS : S = (if star then 1 + t₀ else t₁ + t₀ * t₁) / TriangularPrism.chartDen star t₀ t₁) :
    max (M + 1 - S) (2 * M) = 2 / TriangularPrism.chartDen star t₀ t₁ ∧
      2 - max (M + 1 - S) (2 * M) / (M + 1 - S) = if star then t₁ else 1 := by
  have hD := TriangularPrism.one_le_chartDen star h₀ h₁
  have hpos : 0 < TriangularPrism.chartDen star t₀ t₁ := by nlinarith [h₀.1, h₁.1]
  set D := TriangularPrism.chartDen star t₀ t₁ with hD'
  rcases star with - | -
  · simp only [Bool.false_eq_true, if_false] at hM hS ⊢
    have hden : M + 1 - S = 2 / D := by
      rw [hM, hS, eq_div_iff hpos.ne', sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne',
        div_mul_cancel₀ _ hpos.ne', hD', TriangularPrism.chartDen, if_neg Bool.false_ne_true]
      ring
    have h2 : max (M + 1 - S) (2 * M) = 2 / D := by
      rw [hden, max_eq_left]
      rw [hM, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [h₁.2]) hpos.le
    rw [h2, hden, div_self (by positivity)]
    norm_num
  · simp only [if_true] at hM hS ⊢
    have h2t : (0 : ℝ) < 2 - t₁ := by linarith [h₁.2]
    have hden : M + 1 - S = 2 / (2 - t₁) / D := by
      rw [hM, hS, eq_div_iff hpos.ne', sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne',
        div_mul_cancel₀ _ hpos.ne', hD', TriangularPrism.chartDen, if_pos rfl]
      ring
    have h2 : max (M + 1 - S) (2 * M) = 2 / D := by
      rw [hden, hM, ← mul_div_assoc, mul_one, max_eq_right]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      rw [div_le_iff₀ h2t]
      linarith [h₁.2]
    refine ⟨h2, ?_⟩
    rw [h2, hden, div_div_div_cancel_right₀ hpos.ne', div_div_eq_mul_div, mul_comm,
      mul_div_assoc, div_self two_ne_zero, mul_one]
    ring

/-- The coordinate that the first object of the chain keeps. -/
def firstIndex (a b : Fin n) (first : Bool) : Fin n := if first then a else b

/-- The first index is a coordinate of the vertex. -/
theorem firstIndex_mem (hu : vertexState u = {a, b}) (first : Bool) :
    firstIndex a b first ∈ vertexState u := by
  cases first <;> simp [firstIndex, hu]

/-- The cube of a chain of length two is the prism after its chart. -/
theorem cubeMap_squareChain (hab : a ≠ b) (hu : vertexState u = {a, b}) (x : F.obj u)
    (first star : Bool) (y : Fin 3 → ℝ) :
    cubeMap N.refinement (CubeIndex.mk (squareChain (by rw [hu, Finset.card_pair hab])
      (firstIndex_mem hu first) star) x (show 2 + 1 = 3 from rfl)) y =
      N.triangularPrism hab hu x (TriangularPrism.chart first star y) := by
  have hc : (vertexState u).card = 2 := by rw [hu, Finset.card_pair hab]
  set t : Fin 2 → I := timesOf (show 2 + 1 = 3 from rfl) y with ht
  set w := TriangularPrism.chart first star y with hw
  have ht0 : (t 0 : ℝ) = TriangularPrism.clamp (y 0) := rfl
  have ht1 : (t 1 : ℝ) = TriangularPrism.clamp (y 1) := rfl
  rw [triangularPrism_apply, prism, cubeMap_mk]
  have hz : N.point x (fun _ => (N.box x).lower 0 + ((N.box x).upper 0 - (N.box x).lower 0) *
      w.1 2) = SphereWedge.mk x (sphereOf (show 2 + 1 = 3 from rfl) y) := by
    refine congrArg (SphereWedge.mk x) (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine Subtype.ext ?_
    have hB := (sub_pos.2 ((N.box x).lower_lt_upper 0)).ne'
    rw [Box.normalize, add_sub_cancel_left, mul_div_cancel_left₀ _ hB]
    rw [projIcc_of_mem _ (w.2.2.2.2)]
    rfl
  rw [hz, N.timesPoint_eq _ _ (squareChain hc (firstIndex_mem hu first) star).1
    (squareChain hc (firstIndex_mem hu first) star).2.1
    (squareChain hc (firstIndex_mem hu first) star).2.2 t ?_ ?_]
  · rfl
  all_goals
    have htimes := chart_times (TriangularPrism.clamp_mem (y 0)) (TriangularPrism.clamp_mem (y 1))
      star (M := simplexMax u (pairPoint hab hu w).1) (S := simplexSum u (pairPoint hab hu w).1)
      (by
        rw [simplexMax_pairPoint]
        obtain ⟨h0, h1⟩ := TriangularPrism.clamp_mem (y 0)
        obtain ⟨k0, k1⟩ := TriangularPrism.clamp_mem (y 1)
        have hD := TriangularPrism.one_le_chartDen star (TriangularPrism.clamp_mem (y 0))
          (TriangularPrism.clamp_mem (y 1))
        rw [hw]
        cases first <;> cases star <;>
          simp only [TriangularPrism.chart, TriangularPrism.chartCoord, ContinuousMap.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false,
            if_true, if_false] <;>
          first
          | (rw [max_eq_left (div_le_div_of_nonneg_right (by nlinarith) (by nlinarith))])
          | (rw [max_eq_right (div_le_div_of_nonneg_right (by nlinarith) (by nlinarith))]))
      (by
        rw [simplexSum_pairPoint, hw]
        cases first <;> cases star <;>
          simp only [TriangularPrism.chart, TriangularPrism.chartCoord, ContinuousMap.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false,
            if_true, if_false, ← add_div] <;>
          ring)
  · intro i hi
    rw [← mem_vertexState, hu, Finset.mem_insert, Finset.mem_singleton] at hi
    have hD := TriangularPrism.one_le_chartDen star (TriangularPrism.clamp_mem (y 0))
      (TriangularPrism.clamp_mem (y 1))
    have hpos : 0 < TriangularPrism.chartDen star (TriangularPrism.clamp (y 0))
        (TriangularPrism.clamp (y 1)) := by
      nlinarith [(TriangularPrism.clamp_mem (y 0)).1, (TriangularPrism.clamp_mem (y 1)).1]
    show coord _ t i = (projIcc 0 1 zero_le_one
      (2 * (pairPoint hab hu w).1 i / simplexScale u (pairPoint hab hu w).1) : ℝ)
    rw [simplexScale, simplexDen, htimes.1]
    obtain ⟨hs, hab'⟩ : u a = true ∧ u b = true :=
      ⟨mem_vertexState.1 (by simp [hu]), mem_vertexState.1 (by simp [hu])⟩
    obtain ⟨h0, h1⟩ := TriangularPrism.clamp_mem (y 0)
    obtain ⟨k0, k1⟩ := TriangularPrism.clamp_mem (y 1)
    rw [projIcc_of_mem _ ?_]
    · rcases hi with hi | hi <;> subst i <;> cases first <;> cases star <;>
        simp [coord_squareChain, firstIndex, clearBit, hs, hab', hab, hab.symm,
          pairPoint, hw, TriangularPrism.chart, TriangularPrism.chartCoord, ht0, ht1] <;>
        field_simp
    · rcases hi with hi | hi <;> subst i <;> cases first <;> cases star <;>
        simp [pairPoint, hab.symm, hw, TriangularPrism.chart, TriangularPrism.chartCoord] <;>
        field_simp <;> constructor <;> nlinarith
  · show starTime _ t = (projIcc 0 1 zero_le_one
      (2 - simplexScale u (pairPoint hab hu w).1 / simplexDen u (pairPoint hab hu w).1) : ℝ)
    rw [simplexScale, simplexDen, htimes.2, projIcc_of_mem _ (by
      cases star
      · exact ⟨zero_le_one, le_rfl⟩
      · exact TriangularPrism.clamp_mem _)]
    rw [starTime_squareChain, ht1]

end BurnsideCubeFunctor.NestedBoxes

end Canon.LinkHomology

end
