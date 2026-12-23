import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Refine

/-!
# Spanning discs inside a box

Folding space towards a slab, coordinate by coordinate, is an injective piecewise affine map that
fixes the slab. So a disc spanning a polygon in a box may be pushed into any larger box.

## Main results

* `Canon.PLDisc.IsSpanningDisc.exists_inBox`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A number with its excess beyond `[-R, R]` scaled by `c`. -/
def squeeze (R c x : ℝ) : ℝ := x + (c - 1) * (max (x - R) 0 + min (x + R) 0)

/-- Space with one coordinate squeezed towards the slab `[-R, R]`. -/
def fold (R c : ℝ) (i : Fin 3) (z : E) : E :=
  z + (squeeze R c (z i) - z i) • EuclideanSpace.single i 1

variable {R c : ℝ}

/-- Squeezing fixes the interval. -/
theorem squeeze_of_abs_le {x : ℝ} (hx : |x| ≤ R) : squeeze R c x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rw [squeeze, max_eq_right (by linarith), min_eq_right (by linarith)]
  ring

/-- Squeezing increases. -/
theorem strictMono_squeeze (hR : 0 ≤ R) (hc : 0 < c) : StrictMono (squeeze R c) := by
  intro x y h
  simp only [squeeze]
  rcases le_total c 1 with h1 | h1 <;>
    rcases max_cases (x - R) 0 with ⟨e₁, g₁⟩ | ⟨e₁, g₁⟩ <;>
    rcases max_cases (y - R) 0 with ⟨e₂, g₂⟩ | ⟨e₂, g₂⟩ <;>
    rcases min_cases (x + R) 0 with ⟨e₃, g₃⟩ | ⟨e₃, g₃⟩ <;>
    rcases min_cases (y + R) 0 with ⟨e₄, g₄⟩ | ⟨e₄, g₄⟩ <;>
    rw [e₁, e₂, e₃, e₄] <;> nlinarith

/-- Squeezing brings a bounded interval as near to `[-R, R]` as wanted. -/
theorem abs_squeeze_le (hR : 0 ≤ R) (hc : 0 < c) {x M : ℝ} (hx : |x| ≤ M) (hM : R ≤ M) :
    |squeeze R c x| ≤ R + c * (M - R) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rw [squeeze, abs_le]
  rcases max_cases (x - R) 0 with ⟨e₁, g₁⟩ | ⟨e₁, g₁⟩ <;>
    rcases min_cases (x + R) 0 with ⟨e₂, g₂⟩ | ⟨e₂, g₂⟩ <;>
    rw [e₁, e₂] <;> constructor <;> nlinarith

/-- The coordinates of a folded point. -/
theorem fold_apply (i j : Fin 3) (z : E) :
    fold R c i z j = if j = i then squeeze R c (z j) else z j := by
  rcases eq_or_ne j i with rfl | h
  · simp [fold]
  · simp [fold, h]

/-- A fold is piecewise affine. -/
theorem isPiecewiseAffineOn_fold (hR : 0 ≤ R) (i : Fin 3) :
    IsPiecewiseAffineOn (fold R c i) Set.univ := by
  let e : E := EuclideanSpace.single i 1
  let L : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + (c - 1) • (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight e
  have cont : Continuous (fold R c i) := by
    unfold fold squeeze
    fun_prop
  refine ⟨cont.continuousOn, fun z _ => ⟨Set.univ, Filter.univ_mem,
    {ContinuousAffineMap.id ℝ E,
      L.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (-((c - 1) * R) • e),
      L.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (((c - 1) * R) • e)},
    Set.toFinite _, fun y _ => ?_⟩⟩
  rcases le_total (y i) R with h₁ | h₁
  · rcases le_total (-R) (y i) with h₂ | h₂
    · refine ⟨_, Or.inl rfl, ?_⟩
      simp [fold, squeeze_of_abs_le (abs_le.2 ⟨h₂, h₁⟩)]
    · refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
      simp only [fold, squeeze, max_eq_right (show y i - R ≤ 0 by linarith),
        min_eq_left (show y i + R ≤ 0 by linarith), ContinuousAffineMap.coe_add, Pi.add_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
        Function.const_apply, L, add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, e]
      module
  · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
    simp only [fold, squeeze, max_eq_left (show 0 ≤ y i - R by linarith),
      min_eq_right (show 0 ≤ y i + R by linarith), ContinuousAffineMap.coe_add, Pi.add_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, L, add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, e]
    module

variable [DecidableEq E] {T : Finset (Finset E)} {n : ℕ} {q : ℕ → E}

/-- A disc spanning a polygon in the box `[-R, R]³` can be pushed into any larger box. It then
spans a refinement of the polygon, no chord joins two rim vertices and every triangle has a vertex
off the rim. -/
theorem IsSpanningDisc.exists_inBox (h : IsSpanningDisc T id n q) (hq : Polygon.IsEmbedded n q)
    {R r : ℝ} (hR : 0 ≤ R) (hRr : R < r) (hbox : ∀ k, k < n → ∀ i, |q k i| ≤ R) :
    ∃ T' n' q', Polygon.IsRefinement n q n' q' ∧ IsSpanningDisc T' id n' q' ∧
      (∀ e ∈ edges T', e ⊆ vertices (boundary T') → e ∈ boundary T') ∧
      (∀ t ∈ T', ∃ v ∈ t, v ∉ vertices (boundary T')) ∧
      ∀ v ∈ vertices T', ∀ i, |v i| < r := by
  classical
  -- a box that holds the disc
  obtain ⟨M, hM, hTM⟩ : ∃ M, R ≤ M ∧ ∀ v ∈ vertices T, ∀ i, |v i| ≤ M := by
    refine ⟨R + ∑ v ∈ vertices T, ∑ i, |v i|, le_add_of_nonneg_right (by positivity),
      fun v hv i => ?_⟩
    have h₁ := single_le_sum (f := fun v : E => ∑ i, |v i|) (fun _ _ => by positivity) hv
    have h₂ := single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    linarith
  obtain ⟨c, hc, hcM⟩ : ∃ c, 0 < c ∧ R + c * (M - R) < r := by
    refine ⟨(r - R) / (M - R + 1), div_pos (by linarith) (by linarith), ?_⟩
    have hlt : (M - R) / (M - R + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    calc R + (r - R) / (M - R + 1) * (M - R) = R + (r - R) * ((M - R) / (M - R + 1)) := by ring
      _ < r := by nlinarith
  set f : E → E := fold R c 0 ∘ fold R c 1 ∘ fold R c 2 with hfdef
  have hfj : ∀ z j, f z j = squeeze R c (z j) := fun z j => by
    simp only [hfdef, Function.comp_apply, fold_apply]
    fin_cases j <;> simp
  have hfix : ∀ z, (∀ i, |z i| ≤ R) → f z = z := fun z hz => by
    ext j
    rw [hfj, squeeze_of_abs_le (hz j)]
  have hinj : Function.Injective f := fun y z e => by
    ext j
    have := congrArg (fun w : E => w j) e
    simp only [hfj] at this
    exact (strictMono_squeeze hR hc).injective this
  have hpl : IsPiecewiseAffineOn f Set.univ :=
    (isPiecewiseAffineOn_fold hR 0).comp ((isPiecewiseAffineOn_fold hR 1).comp
      (isPiecewiseAffineOn_fold hR 2) (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
  have hcube : Convex ℝ {z : E | ∀ i, |z i| ≤ R} := by
    intro y hy z hz a b ha hb hab i
    have h₁ := abs_le.1 (hy i)
    have h₂ := abs_le.1 (hz i)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
    constructor <;> nlinarith
  have hseg : ∀ j < n, ∀ z ∈ segment ℝ (q j) (q (j + 1)), f z = z := fun j hj z hz => by
    refine hfix z (hcube.segment_subset (hbox j hj) ?_ hz)
    rcases Nat.lt_or_ge (j + 1) n with h' | h'
    · exact hbox _ h'
    · rw [show j + 1 = n by omega, hq.closed]
      exact hbox 0 hq.pos
  obtain ⟨T', n', q', hq', h', hset, hedge, hvert⟩ := h.exists_map hq hpl hinj
  obtain ⟨T'', n'', q'', hr, h'', hchord, hfree, hsub⟩ := h'.exists_offRim hq'
  suffices hmain : Polygon.IsRefinement n q n' q' ∧ ∀ v ∈ vertices T', ∀ i, |v i| < r by
    have hball : Convex ℝ {z : E | ∀ i, |z i| < r} := by
      intro y hy z hz a b ha hb hab i
      have h₁ := abs_lt.1 (hy i)
      have h₂ := abs_lt.1 (hz i)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_lt]
      rcases ha.eq_or_lt with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        constructor <;> linarith
      · constructor <;> nlinarith
    exact ⟨T'', n'', q'', hmain.1.trans hr, h'', hchord, hfree,
      fun v hv i => convexHull_min (fun w hw => hmain.2 w hw) hball (hsub hv) i⟩
  refine ⟨⟨hq', fun i hi => ?_, ?_⟩, fun v hv i => ?_⟩
  · obtain ⟨j, hj, hij⟩ := hedge i hi
    exact ⟨j, hj, fun z hz => by
      obtain ⟨y, hy, rfl⟩ := hij hz
      rwa [hseg j hj y hy]⟩
  · rw [hset]
    refine (Set.EqOn.image_eq fun z hz => ?_).trans (Set.image_id _)
    obtain ⟨j, hj, hz⟩ := Set.mem_iUnion₂.1 hz
    exact hseg j (Set.mem_Iio.1 hj) z hz
  · have hbig : Convex ℝ {z : E | ∀ i, |z i| ≤ M} := by
      intro y hy z hz a b ha hb hab i
      have h₁ := abs_le.1 (hy i)
      have h₂ := abs_le.1 (hz i)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
      constructor <;> nlinarith
    obtain ⟨u, hu, rfl⟩ := hvert hv
    rw [hfj]
    exact (abs_squeeze_le hR hc (convexHull_min (fun w hw => hTM w hw) hbig hu i) hM).trans_lt hcM

end Canon.PLDisc
