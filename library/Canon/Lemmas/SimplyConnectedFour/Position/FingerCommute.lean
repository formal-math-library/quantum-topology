/-
The two meridians at a finger commute after the push.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.FingerModel
import Mathlib.Analysis.Convex.Contractible

/-!
# The finger makes two meridians commute

At the corner `(1/2, 0, 1, 5)`, outside the box, there are a meridian of the plane `x = y = 0` and
a meridian of the plane `x = 1, z = 0`, the boundary of a square in `y = 0, w = 5`.  If the profile
is `-1` over `w = 0`, `|y| ≤ 1/2`, the far side of the square slides along the finger onto
`x = 1/2, w = 0`.  The two loops then lie on a torus which misses both surfaces.

## Main results

* `SimplyConnectedFour.commute_of_square`: the sides of a square with opposite sides equal.
* `SimplyConnectedFour.Finger.IsProfile.commute_meridians`: the two meridians commute.
-/

open Set Topology unitInterval

noncomputable section

namespace SimplyConnectedFour

/-- **A torus.**  Two loops which are the sides of a square with equal opposite sides commute. -/
theorem commute_of_square {X : Type*} [TopologicalSpace X] {x : X} (a b : Path x x)
    (H : C(I × I, X)) (h₀ : ∀ t, H (t, 0) = a t) (h₁ : ∀ t, H (t, 1) = a t)
    (hl : ∀ s, H (0, s) = b s) (hr : ∀ s, H (1, s) = b s) :
    Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)) := by
  let pr : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  let G : C(ℝ × ℝ, X) := H.comp (pr.prodMap pr)
  have hG : ∀ t s : I, G ((t : ℝ), (s : ℝ)) = H (t, s) := fun t s => by
    simp [G, pr, projIcc_val]
  let hor : (s : I) → Path ((0 : ℝ), (s : ℝ)) (1, (s : ℝ)) := fun s =>
    { toFun := fun t => ((t : ℝ), (s : ℝ))
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let ver : (t : I) → Path ((t : ℝ), (0 : ℝ)) ((t : ℝ), 1) := fun t =>
    { toFun := fun s => ((t : ℝ), (s : ℝ))
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  have hh : ∀ s t, G (hor s t) = H (t, s) := fun s t => hG t s
  have hv : ∀ t s, G (ver t s) = H (t, s) := fun t s => hG t s
  have h00 : x = G ((0 : ℝ), (0 : ℝ)) := ((hG 0 0).trans ((h₀ 0).trans a.source)).symm
  have h11 : x = G ((1 : ℝ), (1 : ℝ)) := ((hG 1 1).trans ((h₁ 1).trans a.target)).symm
  have key := (SimplyConnectedSpace.paths_homotopic ((hor 0).trans (ver 1))
    ((ver 0).trans (hor 1))).map G
  have e₁ : a.trans b = (((hor 0).trans (ver 1)).map G.continuous).cast h00 h11 := by
    ext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [hh, h₀]
    · rw [hv, hr]
  have e₂ : b.trans a = (((ver 0).trans (hor 1)).map G.continuous).cast h00 h11 := by
    ext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [hv, hl]
    · rw [hh, h₁]
  have : (a.trans b).Homotopic (b.trans a) := by
    rw [e₁, e₂]
    exact key.pathCast h00 h11
  exact (congrArg FundamentalGroup.fromPath (Quotient.sound this) :).symm

namespace Finger

/-- The first coordinate round the boundary of the unit square. -/
def edgeU (s : ℝ) : ℝ := max 0 (min 1 (min (4 * s) (3 - 4 * s)))

/-- The second coordinate round the boundary of the unit square. -/
def edgeV (s : ℝ) : ℝ := max 0 (min 1 (min (4 * s - 1) (4 - 4 * s)))

/-- The unit square is bounded by `edgeU` and `edgeV`. -/
theorem edge_cases (s : ℝ) :
    edgeU s = 0 ∨ edgeU s = 1 ∨ edgeV s = 0 ∨ edgeV s = 1 := by
  rcases le_total (4 * s) 1 with h | h
  · exact Or.inr <| Or.inr <| Or.inl <| by
      rw [edgeV, max_eq_left]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  rcases le_total (4 * s) 2 with h' | h'
  · exact Or.inr <| Or.inl <| by
      rw [edgeU, min_eq_left (le_min h (by linarith)), max_eq_right zero_le_one]
  rcases le_total (4 * s) 3 with h'' | h''
  · exact Or.inr <| Or.inr <| Or.inr <| by
      rw [edgeV, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  · exact Or.inl <| by
      rw [edgeU, max_eq_left]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

/-- The point of the square with far side at first coordinate `X` and fourth coordinate `W`. -/
def square (X W u v : ℝ) : ℂ × ℂ :=
  pt (1 / 2 + u * (X - 1 / 2)) 0 (1 - 2 * v) (5 + u * (W - 5))

/-- Along the finger the boundary of the square misses both surfaces. -/
theorem IsProfile.square_mem {k : ℝ → ℝ → ℝ} (hk : IsProfile k) {X W : ℝ} (hX : 1 / 2 ≤ X)
    (h : X = 5 ∨ (W = 0 ∧ k 0 0 = -1)) (s : ℝ) :
    square X W (edgeU s) (edgeV s) ∈ offPlanes k := by
  have hu : 0 ≤ edgeU s := le_max_left _ _
  have hpos : 0 < 1 / 2 + edgeU s * (X - 1 / 2) :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hu (sub_nonneg.2 hX))
  refine ⟨fun h0 => hpos.ne' (congrArg Complex.re h0), fun hz => ?_⟩
  have hv : edgeV s = 1 / 2 := by
    have : 1 - 2 * edgeV s = 0 := hz
    linarith
  show 1 / 2 + edgeU s * (X - 1 / 2) ≠ k 0 (5 + edgeU s * (W - 5))
  rcases edge_cases s with h' | h' | h' | h'
  · rw [h', zero_mul, zero_mul, add_zero, add_zero, hk.eq_one 0 5 (Or.inr (by norm_num))]
    norm_num
  · rw [h', one_mul, one_mul, add_sub_cancel, add_sub_cancel]
    rcases h with rfl | ⟨rfl, hk0⟩
    · intro he
      have := _root_.abs_le.1 (hk.abs_le 0 W)
      linarith [this.2]
    · rw [hk0]
      linarith
  all_goals linarith

/-- The corner at which the meridians are based lies outside the box. -/
theorem corner_mem : pt (1 / 2) 0 1 5 ∈ offBox :=
  ⟨⟨by simp [pt, Complex.ext_iff], fun h => absurd h (by simp [pt])⟩,
    fun h => absurd h.2.2.2 (by norm_num [pt])⟩

/-- The meridian of the plane `x = y = 0` at the corner. -/
def meridianFst : Path (⟨_, corner_mem⟩ : offBox) ⟨_, corner_mem⟩ where
  toFun t := ⟨((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I), ⟨1, 5⟩),
    ⟨mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), fun h => absurd h one_ne_zero⟩,
      fun h => absurd h.2.2.2 (by norm_num)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext <| by simp [pt, Complex.ext_iff]
  target' := Subtype.ext <| by simp [pt, Complex.ext_iff, Complex.exp_two_pi_mul_I]

/-- The square before the push is outside the box. -/
theorem square_mem_offBox (s : ℝ) : square 5 5 (edgeU s) (edgeV s) ∈ offBox :=
  ⟨isProfile_one.square_mem (by norm_num) (Or.inl rfl) s, fun h => absurd h.2.2.2
    (by norm_num [square, pt])⟩

/-- The meridian of the plane `x = 1, z = 0` at the corner. -/
def meridianSnd : Path (⟨_, corner_mem⟩ : offBox) ⟨_, corner_mem⟩ where
  toFun t := ⟨square 5 5 (edgeU t) (edgeV t), square_mem_offBox t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [square, pt, edgeU, edgeV]
    exact (continuous_mk (by fun_prop) (by fun_prop)).prodMk
      (continuous_mk (by fun_prop) (by fun_prop))
  source' := Subtype.ext <| by norm_num [square, pt, edgeU, edgeV]
  target' := Subtype.ext <| by norm_num [square, pt, edgeU, edgeV]

/-- The square once it has slid along the finger. -/
theorem slid_mem {k : ℝ → ℝ → ℝ} (hk : IsProfile k) (hneg : ∀ y, |y| ≤ 1 / 2 → k y 0 = -1)
    (t s : ℝ) : ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I),
      (⟨1 - 2 * edgeV s, 5 + edgeU s * (0 - 5)⟩ : ℂ)) ∈ offPlanes k := by
  refine ⟨mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), fun hz => ?_⟩
  set z : ℂ := (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)
  have hn : ‖z‖ = 1 / 2 := by
    rw [norm_mul, show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
      by push_cast; rfl, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hx := abs_le.1 ((Complex.abs_re_le_norm z).trans hn.le)
  have hy := (Complex.abs_im_le_norm z).trans hn.le
  have hv : edgeV s = 1 / 2 := by
    have : 1 - 2 * edgeV s = 0 := hz
    linarith
  show z.re ≠ k z.im (5 + edgeU s * (0 - 5))
  rcases edge_cases s with h' | h' | h' | h'
  · rw [h', zero_mul, add_zero, hk.eq_one _ 5 (Or.inr (by norm_num))]
    linarith [hx.2]
  · rw [h', show (5 : ℝ) + 1 * (0 - 5) = 0 by norm_num, hneg _ hy]
    linarith [hx.1]
  all_goals linarith

/-- **The meridians commute.**  After a push with profile `-1` over `w = 0`, `|y| ≤ 1/2` the
meridians of the two surfaces at the corner commute. -/
theorem IsProfile.commute_meridians {k : ℝ → ℝ → ℝ} (hk : IsProfile k)
    (hneg : ∀ y, |y| ≤ 1 / 2 → k y 0 = -1) :
    Commute (FundamentalGroup.map (ContinuousMap.inclusion hk.offBox_subset) ⟨_, corner_mem⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk meridianFst)))
      (FundamentalGroup.map (ContinuousMap.inclusion hk.offBox_subset) ⟨_, corner_mem⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk meridianSnd))) := by
  set a := meridianFst.map (ContinuousMap.inclusion hk.offBox_subset).continuous
  set b := meridianSnd.map (ContinuousMap.inclusion hk.offBox_subset).continuous
  show Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b))
  let X : ℝ → ℝ := fun r => 5 - 9 / 2 * max 0 (min 1 (2 * r - 1))
  let W : ℝ → ℝ := fun r => 5 * max 0 (1 - 2 * r)
  have hXW : ∀ r, 1 / 2 ≤ X r ∧ (X r = 5 ∨ (W r = 0 ∧ k 0 0 = -1)) := fun r => by
    refine ⟨?_, ?_⟩
    · have : max 0 (min 1 (2 * r - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      simp only [X]
      linarith
    · rcases le_total (2 * r) 1 with h | h
      · exact Or.inl <| by
          simp only [X]
          rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, sub_zero]
      · exact Or.inr ⟨by simp only [W]; rw [max_eq_left (by linarith), mul_zero],
          hneg 0 (by norm_num)⟩
  let b' : Path (ContinuousMap.inclusion hk.offBox_subset (⟨_, corner_mem⟩ : offBox))
      (ContinuousMap.inclusion hk.offBox_subset ⟨_, corner_mem⟩) :=
    { toFun := fun s =>
        ⟨square (1 / 2) 0 (edgeU s) (edgeV s), hk.square_mem le_rfl
          (Or.inr ⟨rfl, hneg 0 (by norm_num)⟩) s⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        simp only [square, pt, edgeU, edgeV]
        exact (continuous_mk (by fun_prop) (by fun_prop)).prodMk
          (continuous_mk (by fun_prop) (by fun_prop))
      source' := Subtype.ext <| by norm_num [square, pt, edgeU, edgeV, ContinuousMap.inclusion]
      target' := Subtype.ext <| by norm_num [square, pt, edgeU, edgeV, ContinuousMap.inclusion] }
  have hb : b.Homotopic b' := ⟨{
    toFun := fun rs => ⟨square (X rs.1) (W rs.1) (edgeU rs.2) (edgeV rs.2),
      hk.square_mem (hXW _).1 (hXW _).2 _⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      simp only [square, pt, edgeU, edgeV, X, W]
      exact (continuous_mk (by fun_prop) (by fun_prop)).prodMk
        (continuous_mk (by fun_prop) (by fun_prop))
    map_zero_left := fun s => Subtype.ext <| by
      norm_num [X, W]
      rfl
    map_one_left := fun s => Subtype.ext <| by
      norm_num [X, W, b']
    prop' := fun r s hs => Subtype.ext <| by
      rcases hs with rfl | rfl <;> norm_num [square, pt, edgeU, edgeV, b, meridianSnd, ContinuousMap.inclusion] }⟩
  rw [show Path.Homotopic.Quotient.mk b = Path.Homotopic.Quotient.mk b' from Quotient.sound hb]
  refine commute_of_square a b' ⟨fun ts => ⟨_, slid_mem hk hneg ts.1 ts.2⟩, ?_⟩ ?_ ?_ ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    simp only [edgeU, edgeV]
    exact (by fun_prop : Continuous fun ts : I × I =>
      (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * (ts.1 : ℝ) * Complex.I)).prodMk
        (continuous_mk (by fun_prop) (by fun_prop))
  all_goals intro t; refine Subtype.ext (Prod.ext ?_ ?_)
  all_goals norm_num [a, b', meridianFst, square, pt, edgeU, edgeV, ContinuousMap.inclusion,
    Complex.ext_iff, Complex.exp_two_pi_mul_I]

end Finger

end SimplyConnectedFour
