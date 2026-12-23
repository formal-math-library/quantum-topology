import Canon.Lemmas.Knot.Transport
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Kauffman.ColumnGeometry

/-!
# The two arcs of a standard smoothing in the smoothed link

Let a link `K` carry a standard crossing in a column, and let `K'` be a link whose points are
those of `K` outside the box of the crossing together with the cores of a standard smoothing in
the box.  Over the open square of half side `(9/4) ε` the link `K'` consists of two arcs of its
components, each joining two of the four ends of the standard cross on the boundary of the
square: the two branches of the smoothing.

The cores of the `0`-smoothing are the graphs `p₁ - p₀ = ± smoothAbs (p₀ + p₁)` and those of the
`∞`-smoothing the graphs `p₀ + p₁ = ± smoothAbs (p₁ - p₀)`.  Both are treated at once, with a
sign `α`: a branch is the curve `Skein.KauffmanSphere.smoothingArc α β`, of parameter
`u = p₁ + α p₀`.

## Main definitions and statements

* `Skein.KauffmanSphere.smoothingArcs`, `Skein.KauffmanSphere.smoothingArc`: the cores of a
  standard smoothing and the parametrization of its branches.
* `Skein.KauffmanSphere.exists_arc`: a branch of the smoothing is an arc of a component of the
  smoothed link.
* `Skein.KauffmanSphere.exists_arcs`: the two arcs of the smoothed link over the square, with
  the parameter points of their ends, their directions and their parameter lengths.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

namespace KauffmanSphere

open Diagram

variable {n n' : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n} {K' : Knot.Link 𝓘(ℝ, E3) E3 n'}
  {q₀ : E3} {ε η : ℝ}

/-! ### The model -/

/-- The cores of the two bands of a standard smoothing: the `0`-smoothing for `α = 1` and the
`∞`-smoothing for `α = -1`. -/
def smoothingArcs (α : ℝ) : Set E3 :=
  {p | p 2 = 0 ∧ |p 1 - α * p 0| = smoothAbs (p 1 + α * p 0)}

/-- The cores of the standard `0`-smoothing are the cores of sign `1`. -/
theorem zeroArcs_eq_smoothingArcs : zeroArcs = smoothingArcs 1 := by
  ext p
  simp only [zeroArcs, smoothingArcs, mem_ofPred_eq, one_mul, add_comm (p 0) (p 1)]

/-- The cores of the standard `∞`-smoothing are the cores of sign `-1`. -/
theorem inftyArcs_eq_smoothingArcs : inftyArcs = smoothingArcs (-1) := by
  ext p
  simp only [inftyArcs, smoothingArcs, mem_ofPred_eq, neg_one_mul, sub_neg_eq_add,
    add_comm (p 0) (p 1), ← sub_eq_add_neg]

/-- The branch of sign `β` of a standard smoothing, parametrized by `u = p₁ + α p₀`. -/
noncomputable def smoothingArc (α β u : ℝ) : E3 :=
  !₂[α * (u - β * smoothAbs u) / 2, (u + β * smoothAbs u) / 2, 0]

/-- The first coordinate of a point of a branch. -/
@[simp]
theorem smoothingArc_apply_zero (α β u : ℝ) :
    smoothingArc α β u 0 = α * (u - β * smoothAbs u) / 2 := by
  simp [smoothingArc]

/-- The second coordinate of a point of a branch. -/
@[simp]
theorem smoothingArc_apply_one (α β u : ℝ) :
    smoothingArc α β u 1 = (u + β * smoothAbs u) / 2 := by
  simp [smoothingArc]

/-- The branches lie in the horizontal plane through the origin. -/
@[simp]
theorem smoothingArc_apply_two (α β u : ℝ) : smoothingArc α β u 2 = 0 := by
  simp [smoothingArc]

/-- The half sum of `|u|` and `smoothAbs u` is at most `c` if `|u|` is, for `c ≥ 2`. -/
theorem abs_add_smoothAbs_le {u c : ℝ} (hc : 2 ≤ c) (hu : |u| ≤ c) :
    (|u| + smoothAbs u) / 2 ≤ c := by
  by_cases h : 3 / 2 ≤ |u|
  · rw [smoothAbs_eq_abs_of_le h]
    linarith
  · have := smoothAbs_le u
    linarith [not_le.1 h]

/-- The half sum of `|u|` and `smoothAbs u` is less than `c` if `|u|` is, for `c ≥ 2`. -/
theorem abs_add_smoothAbs_lt {u c : ℝ} (hc : 2 ≤ c) (hu : |u| < c) :
    (|u| + smoothAbs u) / 2 < c := by
  by_cases h : 3 / 2 ≤ |u|
  · rw [smoothAbs_eq_abs_of_le h]
    linarith
  · have := smoothAbs_le u
    linarith [not_le.1 h]

/-- The coordinates of a point of a branch are bounded by the half sum of `|u|` and
`smoothAbs u`. -/
theorem abs_smoothingArc_le {α β : ℝ} (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) (u : ℝ)
    (k : Fin 3) : |smoothingArc α β u k| ≤ (|u| + smoothAbs u) / 2 := by
  have h1 := le_abs_self u
  have h2 := neg_abs_le u
  have h3 := smoothAbs_pos u
  fin_cases k
  · show |smoothingArc α β u 0| ≤ _
    rw [smoothingArc_apply_zero, abs_le]
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> constructor <;> linarith
  · show |smoothingArc α β u 1| ≤ _
    rw [smoothingArc_apply_one, abs_le]
    rcases hβ with rfl | rfl <;> constructor <;> linarith
  · show |smoothingArc α β u 2| ≤ _
    rw [smoothingArc_apply_two, abs_zero]
    linarith [abs_nonneg u]

/-- The points of a branch of parameter at most `5/2` in absolute value are points of the cores
of the smoothing in the box. -/
theorem smoothingArc_mem {α β : ℝ} (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) {u : ℝ}
    (hu : |u| ≤ 5 / 2) : smoothingArc α β u ∈ smoothingArcs α ∩ crossBox := by
  refine ⟨⟨smoothingArc_apply_two α β u, ?_⟩, fun k =>
    (abs_smoothingArc_le hα hβ u k).trans (abs_add_smoothAbs_le (by norm_num) hu)⟩
  have h1 : smoothingArc α β u 1 - α * smoothingArc α β u 0 = β * smoothAbs u := by
    rw [smoothingArc_apply_zero, smoothingArc_apply_one]
    rcases hα with rfl | rfl <;> ring
  have h2 : smoothingArc α β u 1 + α * smoothingArc α β u 0 = u := by
    rw [smoothingArc_apply_zero, smoothingArc_apply_one]
    rcases hα with rfl | rfl <;> ring
  rw [h1, h2]
  rcases hβ with rfl | rfl <;> simp [abs_of_pos (smoothAbs_pos u)]

/-- A point of the cores of a smoothing whose first two coordinates are less than `9/4` in
absolute value is a point of a branch, of parameter less than `9/4` in absolute value. -/
theorem exists_eq_smoothingArc {α : ℝ} (hα : α = 1 ∨ α = -1) {p : E3} (hp : p ∈ smoothingArcs α)
    (h0 : |p 0| < 9 / 4) (h1 : |p 1| < 9 / 4) :
    ∃ β : ℝ, (β = 1 ∨ β = -1) ∧ ∃ u : ℝ, |u| < 9 / 4 ∧ p = smoothingArc α β u := by
  obtain ⟨hp2, hp⟩ := hp
  have hβ : ∃ β : ℝ, (β = 1 ∨ β = -1) ∧ p 1 - α * p 0 = β * smoothAbs (p 1 + α * p 0) := by
    rcases le_total 0 (p 1 - α * p 0) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hp, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← hp, abs_of_nonpos h, neg_neg]⟩
  obtain ⟨β, hβ, hw⟩ := hβ
  refine ⟨β, hβ, p 1 + α * p 0, ?_, ext3 ?_ ?_ ?_⟩
  · by_cases h : 3 / 2 ≤ |p 1 + α * p 0|
    · rw [smoothAbs_eq_abs_of_le h] at hp
      rcases abs_eq_abs.1 hp with h' | h'
      · have hz : p 0 = 0 := by
          rcases hα with rfl | rfl <;> linarith
        rw [hz, mul_zero, add_zero]
        exact h1
      · have hz : p 1 = 0 := by linarith
        rw [hz, zero_add]
        rcases hα with rfl | rfl
        · rwa [one_mul]
        · rwa [neg_one_mul, abs_neg]
    · linarith [not_le.1 h]
  · rw [smoothingArc_apply_zero, ← hw]
    rcases hα with rfl | rfl <;> ring
  · rw [smoothingArc_apply_one, ← hw]
    ring
  · rw [smoothingArc_apply_two, hp2]

/-- The image of a point under the chart projects into the open square exactly when its first
two coordinates are less than `9/4` in absolute value. -/
theorem vertProj_boxChart_mem_portSquare (hε : 0 < ε) {p : E3} :
    vertProj (boxChart q₀ ε η p) ∈ portSquare q₀ ε ↔ |p 0| < 9 / 4 ∧ |p 1| < 9 / 4 := by
  simp only [portSquare, mem_ofPred_eq, vertProj_boxChart, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_sub_cancel_left, abs_mul, abs_of_pos hε, mul_comm (9 / 4 : ℝ) ε,
    mul_lt_mul_iff_right₀ hε]

/-- The branches of a smoothing, seen in the chart, are smooth curves. -/
theorem contDiff_boxChart_smoothingArc (q₀ : E3) (ε η α β c : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ => boxChart q₀ ε η (smoothingArc α β (x - c)) := by
  have hx : ContDiff ℝ ∞ fun x : ℝ => x - c := contDiff_id.sub contDiff_const
  have hs : ContDiff ℝ ∞ fun x : ℝ => smoothAbs (x - c) := contDiff_smoothAbs.comp hx
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ ∞ fun x : ℝ => boxChart q₀ ε η (smoothingArc α β (x - c)) 0
    simp only [boxChart_apply_zero, smoothingArc_apply_zero]
    exact contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul (hx.sub (contDiff_const.mul hs))).div_const 2))
  · show ContDiff ℝ ∞ fun x : ℝ => boxChart q₀ ε η (smoothingArc α β (x - c)) 1
    simp only [boxChart_apply_one, smoothingArc_apply_one]
    exact contDiff_const.add (contDiff_const.mul
      ((hx.add (contDiff_const.mul hs)).div_const 2))
  · show ContDiff ℝ ∞ fun x : ℝ => boxChart q₀ ε η (smoothingArc α β (x - c)) 2
    simp only [boxChart_apply_two, smoothingArc_apply_two]
    exact contDiff_const

/-- The branches of a smoothing, seen in the chart, are regular curves. -/
theorem deriv_boxChart_smoothingArc_ne_zero (q₀ : E3) {ε : ℝ} (hε : ε ≠ 0) (η : ℝ) {α : ℝ}
    (hα : α = 1 ∨ α = -1) (β c x : ℝ) :
    deriv (fun x : ℝ => boxChart q₀ ε η (smoothingArc α β (x - c))) x ≠ 0 := by
  intro h0
  have hd : HasDerivAt (fun x : ℝ => boxChart q₀ ε η (smoothingArc α β (x - c))) 0 x := by
    rw [← h0]
    exact (((contDiff_boxChart_smoothingArc q₀ ε η α β c).differentiable (by simp)) x).hasDerivAt
  let L : E3 →L[ℝ] ℝ := EuclideanSpace.proj 1 + α • EuclideanSpace.proj 0
  have h1 : HasDerivAt (fun x : ℝ => L (boxChart q₀ ε η (smoothingArc α β (x - c)))) (L 0) x :=
    L.hasFDerivAt.comp_hasDerivAt x hd
  have hL : (fun x : ℝ => L (boxChart q₀ ε η (smoothingArc α β (x - c)))) =
      fun x : ℝ => q₀ 1 + α * q₀ 0 + ε * (x - c) := by
    funext y
    simp only [L, add_apply, smul_apply, PiLp.proj_apply, boxChart_apply_zero,
      boxChart_apply_one, smoothingArc_apply_zero, smoothingArc_apply_one, smul_eq_mul]
    rcases hα with rfl | rfl <;> ring
  rw [hL, map_zero] at h1
  have h2 : HasDerivAt (fun x : ℝ => q₀ 1 + α * q₀ 0 + ε * (x - c)) ε x := by
    simpa using (((hasDerivAt_id x).sub_const c).const_mul ε).const_add (q₀ 1 + α * q₀ 0)
  exact hε (h2.unique h1)

/-! ### The arcs of the smoothed link -/

/-- A point of the smoothed link over the open square is the image under the chart of a point
of the cores of the smoothing in the box. -/
theorem exists_eq_boxChart_of_vertProj_mem_portSquare {S : Set E3}
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) {x : E3} (hx : x ∈ K'.carrier)
    (hsq : vertProj x ∈ portSquare q₀ ε) : ∃ p ∈ S ∩ crossBox, x = boxChart q₀ ε η p := by
  rw [h'] at hx
  rcases hx with ⟨hK, hnb⟩ | ⟨p, hp, rfl⟩
  · exfalso
    have h0 : |x 0 - q₀ 0| < 9 / 4 * ε := by simpa [vertProj] using hsq.1
    have h1 : |x 1 - q₀ 1| < 9 / 4 * ε := by simpa [vertProj] using hsq.2
    have hmem : x ∈ K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} :=
      ⟨hK, by linarith [abs_nonneg (x 0 - q₀ 0)], by linarith [abs_nonneg (x 1 - q₀ 1)]⟩
    rw [hcol] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    exact hnb ⟨p, hp.2, rfl⟩
  · exact ⟨p, hp, rfl⟩

/-- A branch of a standard smoothing is an arc of a component of the smoothed link: it runs
from the parameter `t false` to the parameter `t true` of the component `i`, of parameter length
`m`, leaves its end `h` in the direction `ν h`, and lies over the open square between its
ends. -/
theorem exists_arc (hε : 0 < ε) {α β : ℝ} (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1)
    (hsub : boxChart q₀ ε η '' (smoothingArcs α ∩ crossBox) ⊆ K'.carrier) :
    ∃ (i : Fin n') (t ν : Bool → ℝ) (m : ℝ), 0 < m ∧ (∀ h, ν h = 1 ∨ ν h = -1) ∧
      (∀ h, K' i (t h) = boxChart q₀ ε η (smoothingArc α β (if h then 9 / 4 else -(9 / 4)))) ∧
      (∀ h, t (!h) = t h + ν h * m) ∧
      (∀ h θ, 0 < θ → θ < m → vertProj (K' i (t h + ν h * θ)) ∈ portSquare q₀ ε) ∧
      ∀ u, |u| < 9 / 4 → ∃ s, K' i s = boxChart q₀ ε η (smoothingArc α β u) := by
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → E3,
      γ = fun x : ℝ => boxChart q₀ ε η (smoothingArc α β (x - 9 / 4)) := ⟨_, rfl⟩
  have hγ : ContDiff ℝ ∞ γ := hγdef ▸ contDiff_boxChart_smoothingArc q₀ ε η α β (9 / 4)
  have hγd : ∀ x, deriv γ x ≠ 0 := fun x =>
    hγdef ▸ deriv_boxChart_smoothingArc_ne_zero q₀ hε.ne' η hα β (9 / 4) x
  have hγx : ∀ x, γ x = boxChart q₀ ε η (smoothingArc α β (x - 9 / 4)) := fun x => by rw [hγdef]
  have hsq : ∀ x ∈ Ioo (0 : ℝ) (9 / 2), vertProj (γ x) ∈ portSquare q₀ ε := fun x hx => by
    have hu : |x - 9 / 4| < 9 / 4 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hγx, vertProj_boxChart_mem_portSquare hε]
    exact ⟨lt_of_le_of_lt (abs_smoothingArc_le hα hβ _ 0) (abs_add_smoothAbs_lt (by norm_num) hu),
      lt_of_le_of_lt (abs_smoothingArc_le hα hβ _ 1) (abs_add_smoothAbs_lt (by norm_num) hu)⟩
  have hmem : ∀ x ∈ Icc (0 : ℝ) (9 / 2), γ x ∈ K'.carrier := fun x hx => by
    have hu : |x - 9 / 4| ≤ 5 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hγx]
    exact hsub ⟨_, smoothingArc_mem hα hβ hu, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (9 / 2) := ⟨le_rfl, by norm_num⟩
  have h1 : (9 / 2 : ℝ) ∈ Icc (0 : ℝ) (9 / 2) := ⟨by norm_num, le_rfl⟩
  obtain ⟨i, hi⟩ := K'.exists_subset_range_of_subset_carrier
    (isPreconnected_Icc.image γ hγ.continuous.continuousOn) ⟨γ 0, mem_image_of_mem γ h0⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx)
  obtain ⟨θ, hθ⟩ := hi (mem_image_of_mem γ h0)
  obtain ⟨σ, ψ, hσ, hψc, hψm, hψ0, hψ, -⟩ := Knot.Link.exists_transport hγ hγd (K'.contDiff i)
    (K'.periodic i) (K'.deriv_ne_zero i) (fun s t h => (K'.injective h).2) (a := 0)
    (b := 9 / 2) (θ := θ) le_rfl (by norm_num) (by norm_num) hθ.symm
    (fun x hx => hi (mem_image_of_mem γ hx))
  have hm : 0 < ψ (9 / 2) := by
    have := hψm h0 h1 (by norm_num)
    rwa [hψ0] at this
  have hin : ∀ θ' ∈ Ioo 0 (ψ (9 / 2)), vertProj (K' i (θ + σ * θ')) ∈ portSquare q₀ ε := by
    intro θ' hθ'
    obtain ⟨x, hx, rfl⟩ : θ' ∈ ψ '' Ioo 0 (9 / 2) :=
      intermediate_value_Ioo (by norm_num) hψc ⟨by rw [hψ0]; exact hθ'.1, hθ'.2⟩
    rw [← hψ x (Ioo_subset_Icc_self hx)]
    exact hsq x hx
  refine ⟨i, fun h => if h then θ + σ * ψ (9 / 2) else θ, fun h => if h then -σ else σ,
    ψ (9 / 2), hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
    · simpa using hσ
    · rcases hσ with rfl | rfl <;> simp
  · intro h
    cases h
    · simp only [Bool.false_eq_true, if_false]
      rw [hθ, hγx, zero_sub]
    · simp only [if_true]
      rw [← hψ _ h1, hγx]
      norm_num
  · intro h
    cases h
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
      ring
  · intro h θ' h0' h1'
    cases h
    · simp only [Bool.false_eq_true, if_false]
      exact hin θ' ⟨h0', h1'⟩
    · simp only [if_true]
      have : θ + σ * ψ (9 / 2) + -σ * θ' = θ + σ * (ψ (9 / 2) - θ') := by ring
      rw [this]
      exact hin _ ⟨by linarith, by linarith⟩
  · intro u hu
    have hx : u + 9 / 4 ∈ Icc (0 : ℝ) (9 / 2) :=
      ⟨by linarith [(abs_lt.1 hu).1], by linarith [(abs_lt.1 hu).2]⟩
    refine ⟨θ + σ * ψ (u + 9 / 4), ?_⟩
    rw [← hψ _ hx, hγx, add_sub_cancel_right]

/-- The two arcs of a smoothing over the square, for a numbering of the four ends of the cross
by the branch on which they lie (`arcOf`) and the end of that branch (`endOf`). -/
theorem exists_arcs_of_ports (hε : 0 < ε) {α : ℝ} (hα : α = 1 ∨ α = -1)
    {τ : ZMod 4 → ZMod 4} (arcOf endOf : ZMod 4 → Bool) (harc : ∀ j, arcOf (τ j) = arcOf j)
    (hend : ∀ j, endOf (τ j) = !endOf j) (hsurj : ∀ b, ∃ j, arcOf j = b)
    (hport : ∀ j, portPt j =
      smoothingArc α (if arcOf j then 1 else -1) (if endOf j then 9 / 4 else -(9 / 4)))
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (smoothingArcs α ∩ crossBox)) :
    ∃ (q : ZMod 4 → Fin n' × ℝ) (ν m : ZMod 4 → ℝ),
      (∀ j, K' (q j).1 (q j).2 = boxChart q₀ ε η (portPt j)) ∧ (∀ j, ν j = 1 ∨ ν j = -1) ∧
      (∀ j, 0 < m j) ∧
      (∀ j, SameParam (q (τ j)).1 (q j).1 (q (τ j)).2 ((q j).2 + ν j * m j)) ∧
      (∀ j θ, 0 < θ → θ < m j → vertProj (K' (q j).1 ((q j).2 + ν j * θ)) ∈ portSquare q₀ ε) ∧
      (∀ j θ, vertProj (K' j θ) ∈ portSquare q₀ ε → ∃ i, (q i).1 = j) ∧
      ∀ j θ j' θ', vertProj (K' j θ) ∈ portSquare q₀ ε →
        vertProj (K' j θ) = vertProj (K' j' θ') → SameParam j j' θ θ' := by
  have hsub : boxChart q₀ ε η '' (smoothingArcs α ∩ crossBox) ⊆ K'.carrier := by
    rw [h']
    exact subset_union_right
  have key : ∀ b : Bool, ∃ (i : Fin n') (t ν : Bool → ℝ) (m : ℝ), 0 < m ∧
      (∀ h, ν h = 1 ∨ ν h = -1) ∧
      (∀ h, K' i (t h) = boxChart q₀ ε η
        (smoothingArc α (if b then 1 else -1) (if h then 9 / 4 else -(9 / 4)))) ∧
      (∀ h, t (!h) = t h + ν h * m) ∧
      (∀ h θ, 0 < θ → θ < m → vertProj (K' i (t h + ν h * θ)) ∈ portSquare q₀ ε) ∧
      ∀ u, |u| < 9 / 4 → ∃ s, K' i s =
        boxChart q₀ ε η (smoothingArc α (if b then 1 else -1) u) := fun b =>
    exists_arc hε hα (by cases b <;> simp) hsub
  choose i t ν m hm hν hK ht hin hcov using key
  refine ⟨fun j => (i (arcOf j), t (arcOf j) (endOf j)), fun j => ν (arcOf j) (endOf j),
    fun j => m (arcOf j), fun j => ?_, fun j => hν _ _, fun j => hm _, fun j => ?_,
    fun j θ h0 h1 => hin _ _ θ h0 h1, fun j θ hsq => ?_, fun j θ j' θ' hsq heq => ?_⟩
  · show K' (i (arcOf j)) (t (arcOf j) (endOf j)) = boxChart q₀ ε η (portPt j)
    rw [hK, hport]
  · show SameParam (i (arcOf (τ j))) (i (arcOf j)) (t (arcOf (τ j)) (endOf (τ j)))
      (t (arcOf j) (endOf j) + ν (arcOf j) (endOf j) * m (arcOf j))
    rw [harc, hend, ht]
    exact ⟨rfl, 0, by simp⟩
  · obtain ⟨p, hp, hx⟩ := exists_eq_boxChart_of_vertProj_mem_portSquare hcol h'
      (K'.apply_mem_carrier j θ) hsq
    rw [hx] at hsq
    obtain ⟨hp0, hp1⟩ := (vertProj_boxChart_mem_portSquare hε).1 hsq
    obtain ⟨β, hβ, u, hu, rfl⟩ := exists_eq_smoothingArc hα hp.1 hp0 hp1
    obtain ⟨b, rfl⟩ : ∃ b : Bool, β = if b then 1 else -1 := by
      rcases hβ with rfl | rfl
      · exact ⟨true, by simp⟩
      · exact ⟨false, by simp⟩
    obtain ⟨s, hs⟩ := hcov b u hu
    obtain ⟨j', hj'⟩ := hsurj b
    refine ⟨j', ?_⟩
    show i (arcOf j') = j
    rw [hj']
    exact (K'.injective (hs.trans hx.symm)).1
  · obtain ⟨p, hp, hx⟩ := exists_eq_boxChart_of_vertProj_mem_portSquare hcol h'
      (K'.apply_mem_carrier j θ) hsq
    obtain ⟨p', hp', hx'⟩ := exists_eq_boxChart_of_vertProj_mem_portSquare hcol h'
      (K'.apply_mem_carrier j' θ') (heq ▸ hsq)
    have e0 : K' j θ 0 = K' j' θ' 0 := by
      simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    have e1 : K' j θ 1 = K' j' θ' 1 := by
      simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq
    refine K'.injective (ext3 e0 e1 ?_)
    rw [hx, hx', boxChart_apply_two, boxChart_apply_two, hp.1.1, hp'.1.1]

/-- The two ends `9/4` and `-9/4` of the parameter interval of a branch have the rounded
absolute value `9/4`. -/
theorem smoothAbs_nine_fourths : smoothAbs (9 / 4) = 9 / 4 ∧ smoothAbs (-(9 / 4)) = 9 / 4 := by
  constructor
  · rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos] <;> norm_num), abs_of_pos (by norm_num)]
  · rw [smoothAbs_neg, smoothAbs_eq_abs_of_le (by rw [abs_of_pos] <;> norm_num),
      abs_of_pos (by norm_num)]

/-- (C3) **The new side**: the two arcs of a smoothing over the square.  `S = zeroArcs` with
`τ j = 3 - j`, or `S = inftyArcs` with `τ j = 1 - j`. -/
theorem exists_arcs (hε : 0 < ε) (hη : 0 < η) {S : Set E3} {τ : ZMod 4 → ZMod 4}
    (hS : (S = zeroArcs ∧ τ = fun j => 3 - j) ∨ (S = inftyArcs ∧ τ = fun j => 1 - j))
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox))
    (h' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (S ∩ crossBox)) :
    ∃ (q : ZMod 4 → Fin n' × ℝ) (ν m : ZMod 4 → ℝ),
      (∀ j, K' (q j).1 (q j).2 = boxChart q₀ ε η (portPt j)) ∧ (∀ j, ν j = 1 ∨ ν j = -1) ∧
      (∀ j, 0 < m j) ∧
      (∀ j, SameParam (q (τ j)).1 (q j).1 (q (τ j)).2 ((q j).2 + ν j * m j)) ∧
      (∀ j θ, 0 < θ → θ < m j → vertProj (K' (q j).1 ((q j).2 + ν j * θ)) ∈ portSquare q₀ ε) ∧
      (∀ j θ, vertProj (K' j θ) ∈ portSquare q₀ ε → ∃ i, (q i).1 = j) ∧
      ∀ j θ j' θ', vertProj (K' j θ) ∈ portSquare q₀ ε →
        vertProj (K' j θ) = vertProj (K' j' θ') → SameParam j j' θ θ' := by
  have _ := hη
  obtain ⟨hs1, hs2⟩ := smoothAbs_nine_fourths
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [zeroArcs_eq_smoothingArcs] at h'
    refine exists_arcs_of_ports hε (Or.inl rfl) (fun j => decide (j = 1 ∨ j = 2))
      (fun j => decide (j = 0 ∨ j = 1)) (by decide) (by decide) (by decide) (fun j => ?_) hcol h'
    rcases h4 j with rfl | rfl | rfl | rfl <;> refine ext3 ?_ ?_ ?_ <;>
      simp +decide [portPt, hs1, hs2]
    norm_num
  · rw [inftyArcs_eq_smoothingArcs] at h'
    refine exists_arcs_of_ports hε (Or.inr rfl) (fun j => decide (j = 0 ∨ j = 1))
      (fun j => decide (j = 1 ∨ j = 2)) (by decide) (by decide) (by decide) (fun j => ?_) hcol h'
    rcases h4 j with rfl | rfl | rfl | rfl <;> refine ext3 ?_ ?_ ?_ <;>
      simp +decide [portPt, hs1, hs2]

end KauffmanSphere

end Skein
