/-
Plane tangles that draw the same word in a part of the plane.
-/
import Canon.Lemmas.PlaneTangle.Normals
import Canon.Lemmas.PlaneTangle.Tangents
import Canon.Lemmas.PlaneTangle.Turns

/-!
# Plane tangles that draw the same word in a part of the plane

Framed tangles with normal vectors of length one are the same in a part of the plane, if the curves
and the words are the same there.

## Main results

* `PlaneTangle.nor_eq_of_agree`: the normal vectors are the same.
* `PlaneTangle.isUpright_of_draws`: where there are no turning points the tangle is upright.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {a b c d : List Bool} {ω χ : List (Slab strandSig)} {M : FramedCurves 0 a b}
  {N : FramedCurves 0 c d} {z : ℂ}

theorem row_append_of_le {k : ℕ} (hk : k ≤ ω.length) : row a (ω ++ χ) k = row a ω k := by
  cases k with
  | zero => rfl
  | succ k => rw [row, row, List.getElem?_append_left hk]

theorem row_append_add (h : IsPath a ω b) (k : ℕ) :
    row a (ω ++ χ) (ω.length + k) = row b χ k := by
  cases k with
  | zero => exact (row_append_of_le le_rfl).trans (row_length h)
  | succ k => rw [← Nat.add_assoc, row, row, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]

/-- Framed tangles with normal vectors of length one are the same where the curves and the words
are the same. -/
theorem nor_eq_of_agree (hM : Draws M ω) (hN : Draws N χ) (hM₁ : ∀ z ∈ pic M, ‖nor M z‖ = 1)
    (hN₁ : ∀ z ∈ pic N, ‖nor N z‖ = 1) {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ z ∈ U, z ∈ pic M ↔ z ∈ pic N)
    (hrow : ∀ z ∈ U ∩ pic M, z.im ∉ turns (pic M) → z.im ∉ turns (pic N) → ∀ s,
      (row a ω (turns (pic M) ∩ Iio z.im).ncard)[leftCount (pic M) z]? = some s →
        (row c χ (turns (pic N) ∩ Iio z.im).ncard)[leftCount (pic N) z]? = some s) :
    ∀ z ∈ U ∩ pic M, nor M z = nor N z := by
  obtain ⟨X, v, A, B, hS⟩ := hM.isDrawing
  obtain ⟨X', v', A', B', hS'⟩ := hN.isDrawing
  have hE : {z ∈ pic M | z.im ∈ turns (pic M) ∪ turns (pic N)}.Finite := by
    refine (((finite_heights hS).union (finite_heights hS')).biUnion fun y _ =>
      (hS.finite_level y).image fun x => (⟨x, y⟩ : ℂ)).subset fun z hz => ?_
    exact mem_biUnion hz.2 ⟨z.re, hz.1, rfl⟩
  have key : ∀ z ∈ U ∩ pic M, z ∉ {z ∈ pic M | z.im ∈ turns (pic M) ∪ turns (pic N)} →
      0 < (nor M z).re * (nor N z).re := by
    intro z hz hzE
    have h1 : z.im ∉ turns (pic M) := fun h => hzE ⟨hz.2, .inl h⟩
    have h2 : z.im ∉ turns (pic N) := fun h => hzE ⟨hz.2, .inr h⟩
    have hzN := (h z hz.1).1 hz.2
    have h3 := hrow z hz h1 h2 _ (hM.direction z hz.2 h1)
    rw [hN.direction z hzN h2, Option.some_inj, decide_eq_decide] at h3
    rcases (re_nor_ne_zero hz.2 (isRegularAt_of_notMem_turns hz.2 h1)).lt_or_gt with h4 | h4
    · refine mul_pos_of_neg_of_neg h4 (lt_of_le_of_ne (not_lt.1 fun h5 => h4.not_gt (h3.1 h5)) ?_)
      exact re_nor_ne_zero hzN (isRegularAt_of_notMem_turns hzN h2)
    · exact mul_pos h4 (h3.2 h4)
  intro z hz
  obtain ⟨k, hk, e⟩ := exists_nor_eq_smul hU h hE key z hz
  have h1 := congrArg norm e
  rw [norm_smul, hM₁ z hz.2, hN₁ z ((h z hz.1).1 hz.2), Real.norm_of_nonneg hk.le, mul_one] at h1
  rw [e, ← h1, one_smul]

/-- Two real numbers of absolute value one with the same sign are equal. -/
theorem eq_of_norm_eq_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu₀ : u.im = 0) (hv₀ : v.im = 0)
    (h : 0 < u.re ↔ 0 < v.re) : u = v := by
  have key : ∀ {u : ℂ}, ‖u‖ = 1 → u.im = 0 → u.re = if 0 < u.re then 1 else -1 := by
    intro u hu hu₀
    have h1 : |u.re| = 1 := (Complex.abs_re_eq_norm.2 hu₀).trans hu
    split_ifs with h2
    · rwa [abs_of_pos h2] at h1
    · rw [abs_of_nonpos (not_lt.1 h2)] at h1
      linarith
  exact Complex.ext (by rw [key hu hu₀, key hv hv₀, if_congr h rfl rfl]) (hu₀.trans hv₀.symm)

/-- Between the turning points, where the curves are vertical lines, a framed tangle with normal
vectors of length one is upright. -/
theorem isUpright_of_draws (hM : Draws M ω) (hM₁ : ∀ z ∈ pic M, ‖nor M z‖ = 1) {U B : Set ℝ}
    (hU : IsOpen U) (h : ∀ z : ℂ, z.im ∈ U → (z ∈ pic M ↔ z.re ∈ B)) {k : ℕ}
    (hk : ∀ y ∈ U, y ∉ turns (pic M) ∧ (turns (pic M) ∩ Iio y).ncard = k) :
    M.framing.IsUpright U := by
  intro x hx t ht
  obtain ⟨z, hz⟩ : ∃ z, z = spot x.1 := ⟨_, rfl⟩
  have hzx : point z = x.1 := by rw [hz, point_spot]
  have hzM : z ∈ pic M := by simp [pic, hzx]
  have hzU : z.im ∈ U := by simpa [hz] using hx
  have hx' : mapCoord height (fun _ => t) x.1 = point ⟨z.re, t⟩ := by
    refine ext_coords (by simp) ?_ fun i => i.elim0
    rw [mapCoord_of_ne (Fin.castSucc_ne_last _), ← hzx, point_row, point_row]
  have htM : (⟨z.re, t⟩ : ℂ) ∈ pic M := (h ⟨z.re, t⟩ ht).2 ((h z hzU).1 hzM)
  have hcount : leftCount (pic M) ⟨z.re, t⟩ = leftCount (pic M) z := by
    refine (leftCount_mk _ _ _).trans (Eq.trans ?_ (leftCount_mk (pic M) z.re z.im).symm)
    congr 1
    ext u
    exact and_congr_left' ((h ⟨u, t⟩ ht).trans (h ⟨u, z.im⟩ hzU).symm)
  have him : ∀ q ∈ pic M, q.im ∈ U → (nor M q).im = 0 := fun q hq hqU => im_nor_eq_zero (by
    filter_upwards [hU.mem_nhds hqU] with y hy using (h ⟨q.re, y⟩ hy).2 ((h q hqU).1 hq))
  refine ⟨by rw [hx']; exact htM, ?_⟩
  have h1 := hM.direction z hzM (hk _ hzU).1
  have h2 := hM.direction ⟨z.re, t⟩ htM (hk _ ht).1
  rw [(hk _ hzU).2] at h1
  rw [(hk _ ht).2, hcount, h1, Option.some_inj, decide_eq_decide] at h2
  refine (frame_eq_iff _ x.2).2 ?_
  rw [hx', spot_point, ← hz]
  exact eq_of_norm_eq_one (hM₁ _ htM) (hM₁ _ hzM) (him _ htM ht) (him _ hzM hzU) h2.symm

end PlaneTangle
