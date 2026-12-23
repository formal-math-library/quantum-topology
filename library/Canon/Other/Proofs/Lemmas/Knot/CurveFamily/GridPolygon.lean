import Canon.Other.Proofs.Lemmas.Topology.CirclePathTurn
import Canon.Other.Proofs.Lemmas.Topology.GridChains
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smoothed polygons and the cubic grid in space

A polygon is run through with a stop at each corner, which makes it a smooth loop in its edges.
The turn of a map to `ℝ / ℤ` along the polygon is the sum of its turns along the edges.
-/

noncomputable section

open Set Real
open scoped ContDiff Topology

namespace Canon.GridPolygon

open GridChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment from `a` to `b` run through with a stop at both ends. -/
def segPath (a b : E) (t : ℝ) : E := a + smoothTransition t • (b - a)

theorem continuous_segPath (a b : E) : Continuous (segPath a b) :=
  continuous_const.add (smoothTransition.continuous.smul continuous_const)

@[simp] theorem segPath_zero (a b : E) : segPath a b 0 = a := by simp [segPath]

@[simp] theorem segPath_one (a b : E) : segPath a b 1 = b := by simp [segPath]

theorem segPath_mem (a b : E) (t : ℝ) : segPath a b t ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨smoothTransition t, ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩, rfl⟩

/-- The polygon with corners `p 0, p 1, …` reached at the multiples of `1 / N`. -/
def polygon (N : ℕ) (p : ℤ → E) (t : ℝ) : E :=
  segPath (p ⌊(N : ℝ) * t⌋) (p (⌊(N : ℝ) * t⌋ + 1)) (Int.fract ((N : ℝ) * t))

theorem polygon_mem (N : ℕ) (p : ℤ → E) (t : ℝ) :
    polygon N p t ∈ segment ℝ (p ⌊(N : ℝ) * t⌋) (p (⌊(N : ℝ) * t⌋ + 1)) :=
  segPath_mem _ _ _

theorem polygon_eventuallyEq (N : ℕ) (p : ℤ → E) {t : ℝ} {m : ℤ}
    (h : (N : ℝ) * t ∈ Ioo ((m : ℝ) - 1) ((m : ℝ) + 1)) :
    polygon N p =ᶠ[𝓝 t] fun u => p (m - 1) +
      smoothTransition ((N : ℝ) * u - (m - 1)) • (p m - p (m - 1)) +
      smoothTransition ((N : ℝ) * u - m) • (p (m + 1) - p m) := by
  have ho : ∀ᶠ u in 𝓝 t, (N : ℝ) * u ∈ Ioo ((m : ℝ) - 1) ((m : ℝ) + 1) :=
    (by fun_prop : Continuous fun u : ℝ => (N : ℝ) * u).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds h)
  filter_upwards [ho] with u hu
  rcases lt_or_ge ((N : ℝ) * u) m with hm | hm
  · have hf : ⌊(N : ℝ) * u⌋ = m - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hu.1],
      by push_cast; linarith⟩
    rw [polygon, segPath, Int.fract, hf, sub_add_cancel,
      smoothTransition.zero_of_nonpos (by linarith : (N : ℝ) * u - m ≤ 0), zero_smul, add_zero]
    simp
  · have hf : ⌊(N : ℝ) * u⌋ = m := Int.floor_eq_iff.2 ⟨hm, hu.2⟩
    rw [polygon, segPath, Int.fract, hf,
      smoothTransition.one_of_one_le (by linarith : 1 ≤ (N : ℝ) * u - ((m : ℝ) - 1)), one_smul]
    abel

theorem contDiff_polygon (N : ℕ) (p : ℤ → E) : ContDiff ℝ 1 (polygon N p) :=
  contDiff_iff_contDiffAt.2 fun t => by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (polygon_eventuallyEq N p (m := ⌊(N : ℝ) * t⌋)
      ⟨by linarith [Int.floor_le ((N : ℝ) * t)], Int.lt_floor_add_one _⟩)
    refine ContDiffAt.add (contDiffAt_const.add (ContDiffAt.smul ?_ contDiffAt_const))
      (ContDiffAt.smul ?_ contDiffAt_const) <;>
    exact smoothTransition.contDiffAt.comp t (by fun_prop)

theorem periodic_polygon {N : ℕ} {p : ℤ → E} (hp : Function.Periodic p N) :
    Function.Periodic (polygon N p) 1 := fun t => by
  have e : (N : ℝ) * (t + 1) = (N : ℝ) * t + ((N : ℤ) : ℝ) := by push_cast; ring
  unfold polygon
  rw [e, Int.floor_add_intCast, Int.fract_add_intCast, hp,
    show ⌊(N : ℝ) * t⌋ + (N : ℤ) + 1 = ⌊(N : ℝ) * t⌋ + 1 + N by ring, hp]

theorem polygon_piece {N : ℕ} (hN : 0 < N) (p : ℤ → E) (j : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    polygon N p ((j + s) / N) = segPath (p j) (p (j + 1)) s := by
  have e : (N : ℝ) * ((j + s) / N) = j + s := by field_simp
  unfold polygon
  rw [e]
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [show (j : ℝ) + 1 = ((j + 1 : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast,
      Int.fract_intCast, segPath_zero, segPath_one]
  · rw [show ⌊(j : ℝ) + s⌋ = j from Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith⟩,
      Int.fract, show ⌊(j : ℝ) + s⌋ = j from Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith⟩,
      add_sub_cancel_left]

/-- An affine map carries polygons to polygons. -/
theorem map_polygon {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →ₗ[ℝ] E')
    (b : E') (N : ℕ) (p : ℤ → E) (t : ℝ) :
    L (polygon N p t) + b = polygon N (fun n => L (p n) + b) t := by
  simp only [polygon, segPath, map_add, map_smul, map_sub, add_sub_add_right_eq_sub]
  abel

/-- The turn of a map to `ℝ / ℤ` along a segment. -/
def segTurn (f : E → AddCircle (1 : ℝ)) (a b : E) : ℝ := pathTurn fun t => f (segPath a b t)

variable {f : E → AddCircle (1 : ℝ)} {a b : E}

theorem continuous_comp_segPath (hf : ContinuousOn f (segment ℝ a b)) :
    Continuous fun t => f (segPath a b t) :=
  hf.comp_continuous (continuous_segPath a b) (segPath_mem a b)

theorem coe_segTurn (hf : ContinuousOn f (segment ℝ a b)) :
    (segTurn f a b : AddCircle (1 : ℝ)) = f b - f a := by
  rw [segTurn, coe_pathTurn (continuous_comp_segPath hf), segPath_zero, segPath_one]

theorem segTurn_self (f : E → AddCircle (1 : ℝ)) (a : E) : segTurn f a a = 0 := by
  have : (fun t => f (segPath a a t)) = fun _ : ℝ => f a := by funext t; simp [segPath]
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (f a)
  rw [segTurn, this, pathTurn_eq continuous_const (θ := fun _ => x) continuousOn_const
    fun _ _ => hx, sub_self]

/-- The turn along a segment is read from a lift on a set containing it. -/
theorem segTurn_eq {S : Set E} (hS : segment ℝ a b ⊆ S) (hf : ContinuousOn f (segment ℝ a b))
    {θ : E → ℝ} (hθ : ContinuousOn θ S) (h : ∀ x ∈ S, (θ x : AddCircle (1 : ℝ)) = f x) :
    segTurn f a b = θ b - θ a := by
  rw [segTurn, pathTurn_eq (continuous_comp_segPath hf) (θ := fun t => θ (segPath a b t))
    (hθ.comp_continuous (continuous_segPath a b) fun t => hS (segPath_mem a b t)).continuousOn
    fun t _ => h _ (hS (segPath_mem a b t)), segPath_zero, segPath_one]

/-- On a convex set a continuous map to `ℝ / ℤ` has a lift, which gives the turns of segments. -/
theorem exists_lift_segTurn {S : Set E} (hS : Convex ℝ S) (hne : S.Nonempty)
    (hf : ContinuousOn f S) :
    ∃ θ : E → ℝ, (∀ a ∈ S, ∀ b ∈ S, segTurn f a b = θ b - θ a) ∧
      ContinuousOn θ S ∧ ∀ x ∈ S, (θ x : AddCircle (1 : ℝ)) = f x := by
  classical
  have := hS.contractibleSpace hne
  have := hS.locallyPathConnectedSpace
  obtain ⟨θ, hθ, hl⟩ := exists_addCircle_lift (continuousOn_iff_continuous_domRestrict.1 hf)
  let Θ : E → ℝ := fun x => if h : x ∈ S then θ ⟨x, h⟩ else 0
  have hΘ : ContinuousOn Θ S := continuousOn_iff_continuous_domRestrict.2 <| by
    convert hθ using 1; funext x; simp [Θ, x.2]
  have hlΘ : ∀ x ∈ S, (Θ x : AddCircle (1 : ℝ)) = f x := fun x hx => by
    simp only [Θ, dif_pos hx, hl]; rfl
  exact ⟨Θ, fun a ha b hb => segTurn_eq (hS.segment_subset ha hb)
    (hf.mono (hS.segment_subset ha hb)) hΘ hlΘ, hΘ, hlΘ⟩

theorem segTurn_swap (hf : ContinuousOn f (segment ℝ a b)) : segTurn f b a = -segTurn f a b := by
  obtain ⟨θ, hT, -, -⟩ := exists_lift_segTurn (convex_segment a b)
    ⟨a, left_mem_segment ℝ a b⟩ hf
  rw [hT b (right_mem_segment ℝ a b) a (left_mem_segment ℝ a b),
    hT a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)]
  ring

/-- The turns along the edges of a polygon add up to the turn along the polygon. -/
theorem sum_segTurn_eq {N : ℕ} (hN : 0 < N) {p : ℤ → E}
    (hf : Continuous fun t => f (polygon N p t)) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h : ∀ t, (θ t : AddCircle (1 : ℝ)) = f (polygon N p t)) :
    ∑ j ∈ Finset.range N, segTurn f (p j) (p (j + 1)) = θ 1 - θ 0 := by
  rw [← sum_pathTurn_eq hN hf hθ h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : ∀ s : ℝ, segPath (p j) (p (j + 1)) s =
      polygon N p (((j : ℤ) + max 0 (min 1 s)) / N) := fun s => by
    rw [polygon_piece hN p j ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩]
    simp only [segPath]
    congr 2
    rcases le_total s 0 with h0 | h0
    · rw [max_eq_left ((min_le_right _ _).trans h0), smoothTransition.zero,
        smoothTransition.zero_of_nonpos h0]
    · rw [max_eq_right (le_min zero_le_one h0)]
      rcases le_total 1 s with h1 | h1
      · rw [min_eq_left h1, smoothTransition.one, smoothTransition.one_of_one_le h1]
      · rw [min_eq_right h1]
  refine pathTurn_congr ?_ (hf.comp (by fun_prop)) fun s hs => ?_
  · simp only [hp]
    exact hf.comp (by fun_prop)
  · show f _ = f _
    rw [hp, min_eq_right hs.2, max_eq_right hs.1]
    simp

/-! ### The cubic grid -/

/-- Space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of the grid of mesh `h` with the given integer coordinates. -/
def gridPoint (h : ℝ) (v : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => h * v i

/-- The point of the dual grid above the given lattice point: the centre of its cube. -/
def dualPoint (h : ℝ) (v : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => h * (v i + 1 / 2)

@[simp] theorem gridPoint_apply (h : ℝ) (v : Fin 3 → ℤ) (i : Fin 3) :
    gridPoint h v i = h * v i := rfl

@[simp] theorem dualPoint_apply (h : ℝ) (v : Fin 3 → ℤ) (i : Fin 3) :
    dualPoint h v i = h * (v i + 1 / 2) := rfl

/-- The point of coordinate bounds. -/
theorem norm_le_of_abs_le {x : E3} {r : ℝ} (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [mul_self_le_mul_self (abs_nonneg _) (h 0), mul_self_le_mul_self (abs_nonneg _) (h 1),
    mul_self_le_mul_self (abs_nonneg _) (h 2)]

end Canon.GridPolygon
