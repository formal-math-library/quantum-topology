import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Diagram.ColumnRuns
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Kauffman.ColumnGeometry

/-!
# The four half branches of a crossing in column position

Let `K` be a link of `ℝ³` whose points over the closed square of half side `(5/2) ε` about the
projection of `q₀` are the standard crossing in the chart `Skein.KauffmanSphere.boxChart q₀ ε η`,
let `D` be its vertical projection and let the code `P` be placed on `D`, with the crossing `c`
at the centre of the square.  Over the open square of half side `(9/4) ε` the diagram `D` is
then made of four half branches of the crossing `c`, one for each dart of `c`: each of them runs
from the centre along one of the four half axes to a port on the boundary of the square, and the
darts are met counterclockwise.

The two strands of the standard crossing are transported into the link by
`Knot.Link.exists_transport`; the dart of the upper strand is found from the heights, and the
counterclockwise order of the darts from the positivity condition of a marking.

## Main definitions

* `Skein.KauffmanSphere.crossStrand`: the two strands of the standard crossing in the chart, as
  parametrized curves.

## Main results

* `Skein.KauffmanSphere.exists_crossStrand_lift`: a strand is a reparametrized arc of one
  component of the link.
* `Skein.KauffmanSphere.exists_halfBranch`: a half strand, as a run of the link.
* `Skein.KauffmanSphere.exists_over_dart`: the dart of the upper strand.
* `Skein.KauffmanSphere.dirSign_succ_eq`: the darts leave the crossing counterclockwise.
* `Skein.KauffmanSphere.exists_branches`: the four half branches of the crossing over the
  square.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace KauffmanSphere

open Diagram

variable {q₀ : E3} {ε η : ℝ}

/-- The two strands of the standard crossing in the chart `boxChart q₀ ε η`, as curves: the upper
strand `x ↦ (x, 0, hill x)` for `b = true` and the lower strand `x ↦ (0, x, -hill x)` for
`b = false`. -/
def crossStrand (q₀ : E3) (ε η : ℝ) (b : Bool) (x : ℝ) : E3 :=
  boxChart q₀ ε η (if b then !₂[x, 0, hill x] else !₂[0, x, -hill x])

theorem crossStrand_apply_zero (q₀ : E3) (ε η : ℝ) (b : Bool) (x : ℝ) :
    crossStrand q₀ ε η b x 0 = q₀ 0 + ε * (if b then x else 0) := by
  cases b <;> simp [crossStrand]

theorem crossStrand_apply_one (q₀ : E3) (ε η : ℝ) (b : Bool) (x : ℝ) :
    crossStrand q₀ ε η b x 1 = q₀ 1 + ε * (if b then 0 else x) := by
  cases b <;> simp [crossStrand]

theorem crossStrand_apply_two (q₀ : E3) (ε η : ℝ) (b : Bool) (x : ℝ) :
    crossStrand q₀ ε η b x 2 = q₀ 2 + η * (if b then hill x else -hill x) := by
  cases b <;> simp [crossStrand]

/-- The strands of the standard crossing are smooth curves. -/
theorem contDiff_crossStrand (q₀ : E3) (ε η : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (crossStrand q₀ ε η b) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, crossStrand_apply_zero]
    cases b
    · simpa using contDiff_const
    · simpa using contDiff_const.add (contDiff_const.mul contDiff_id)
  · simp only [Fin.mk_one, crossStrand_apply_one]
    cases b
    · simpa using contDiff_const.add (contDiff_const.mul contDiff_id)
    · simpa using contDiff_const
  · simp only [Fin.reduceFinMk, crossStrand_apply_two]
    cases b
    · simpa using contDiff_const.add (contDiff_const.mul contDiff_hill.neg)
    · simpa using contDiff_const.add (contDiff_const.mul contDiff_hill)

/-- The horizontal velocity of a strand of the standard crossing. -/
theorem deriv_crossStrand_apply (q₀ : E3) (ε η : ℝ) (b : Bool) (x : ℝ) :
    deriv (crossStrand q₀ ε η b) x 0 = (if b then ε else 0) ∧
      deriv (crossStrand q₀ ε η b) x 1 = if b then 0 else ε := by
  have hd : DifferentiableAt ℝ (crossStrand q₀ ε η b) x :=
    (contDiff_crossStrand q₀ ε η b).differentiable (by simp) x
  rw [deriv_euclidean_apply hd, deriv_euclidean_apply hd]
  simp only [crossStrand_apply_zero, crossStrand_apply_one]
  cases b
  · constructor
    · simp
    · simp only [Bool.false_eq_true, if_false]
      rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  · constructor
    · simp only [if_true]
      rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    · simp

/-- The strands of the standard crossing are regular curves. -/
theorem deriv_crossStrand_ne_zero (hε : 0 < ε) (b : Bool) (x : ℝ) :
    deriv (crossStrand q₀ ε η b) x ≠ 0 := by
  intro h
  have h1 := deriv_crossStrand_apply q₀ ε η b x
  rw [h] at h1
  cases b
  · have := h1.2
    simp at this
    exact hε.ne' this.symm
  · have := h1.1
    simp at this
    exact hε.ne' this.symm

variable {n : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n} {D : PlaneDiagram n}

/-- The vertical projection of a point of a strand of the standard crossing. -/
theorem vertProj_crossStrand (q₀ : E3) (ε η : ℝ) (b : Bool) (x : ℝ) :
    vertProj (crossStrand q₀ ε η b x) =
      !₂[q₀ 0 + ε * (if b then x else 0), q₀ 1 + ε * (if b then 0 else x)] := by
  rw [vertProj, crossStrand_apply_zero, crossStrand_apply_one]

/-- The strands of the standard crossing lie on a link that is the standard crossing over the
square. -/
theorem crossStrand_mem_carrier
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) (b : Bool) {x : ℝ} (hx : |x| ≤ 5 / 2) :
    crossStrand q₀ ε η b x ∈ K.carrier := by
  have h : crossStrand q₀ ε η b x ∈ boxChart q₀ ε η '' (crossArcs ∩ crossBox) := by
    refine Set.mem_image_of_mem _ ⟨?_, fun k => ?_⟩
    · cases b
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inl ⟨by simp, by simp⟩
    · have hh : |hill x| ≤ 5 / 2 := (abs_hill_le x).trans (by norm_num)
      cases b <;> fin_cases k <;> simp [hx, hh] <;> norm_num
  rw [← hcol] at h
  exact h.1

/-- A point of the link over the square lies on one of the two strands of the standard
crossing. -/
theorem exists_eq_crossStrand
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {k : Fin n} {s : ℝ}
    (h0 : |K k s 0 - q₀ 0| ≤ 5 / 2 * ε) (h1 : |K k s 1 - q₀ 1| ≤ 5 / 2 * ε) :
    ∃ (b : Bool) (x : ℝ), |x| ≤ 5 / 2 ∧ K k s = crossStrand q₀ ε η b x := by
  have hmem : K k s ∈ K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} :=
    ⟨Knot.Link.mem_carrier.2 ⟨k, s, rfl⟩, h0, h1⟩
  rw [hcol] at hmem
  obtain ⟨p, ⟨hp, hbox⟩, hpe⟩ := hmem
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩
  · refine ⟨true, p 0, hbox 0, ?_⟩
    rw [← hpe, crossStrand]
    congr 1
    exact ext3 (by simp) (by simp [hp1]) (by simp [hp2])
  · refine ⟨false, p 1, hbox 1, ?_⟩
    rw [← hpe, crossStrand]
    congr 1
    exact ext3 (by simp [hp0]) (by simp) (by simp [hp2])

/-- A point of the link with the same vertical projection as a point of a strand of the standard
crossing other than the crossing point is that point. -/
theorem eq_crossStrand_of_vertProj_eq (hε : 0 < ε)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {k : Fin n} {s : ℝ} {b : Bool} {x : ℝ}
    (hx0 : x ≠ 0) (hx : |x| ≤ 5 / 2)
    (h : vertProj (K k s) = vertProj (crossStrand q₀ ε η b x)) :
    K k s = crossStrand q₀ ε η b x := by
  have e0 : K k s 0 = crossStrand q₀ ε η b x 0 := by
    rw [← PlaneDiagram.vertProj_apply_zero, h, PlaneDiagram.vertProj_apply_zero]
  have e1 : K k s 1 = crossStrand q₀ ε η b x 1 := by
    rw [← PlaneDiagram.vertProj_apply_one, h, PlaneDiagram.vertProj_apply_one]
  have hpos : (0 : ℝ) ≤ 5 / 2 * ε := by positivity
  have hxε : |ε * x| ≤ 5 / 2 * ε := by
    rw [abs_mul, abs_of_pos hε, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hε.le
  have h0 : |K k s 0 - q₀ 0| ≤ 5 / 2 * ε := by
    rw [e0, crossStrand_apply_zero, add_sub_cancel_left]
    cases b
    · simpa using hpos
    · simpa using hxε
  have h1 : |K k s 1 - q₀ 1| ≤ 5 / 2 * ε := by
    rw [e1, crossStrand_apply_one, add_sub_cancel_left]
    cases b
    · simpa using hxε
    · simpa using hpos
  obtain ⟨b', x', -, hK⟩ := exists_eq_crossStrand hcol h0 h1
  rw [hK, crossStrand_apply_zero, crossStrand_apply_zero, add_right_inj] at e0
  rw [hK, crossStrand_apply_one, crossStrand_apply_one, add_right_inj] at e1
  have e0' := mul_left_cancel₀ hε.ne' e0
  have e1' := mul_left_cancel₀ hε.ne' e1
  rw [hK]
  cases b <;> cases b'
  · simp only [Bool.false_eq_true, if_false] at e1'
    rw [e1']
  · simp only [Bool.false_eq_true, if_false, if_true] at e1'
    exact absurd e1'.symm hx0
  · simp only [Bool.false_eq_true, if_false, if_true] at e0'
    exact absurd e0'.symm hx0
  · simp only [if_true] at e0'
    rw [e0']

/-- The points of the link over the centre of the square are the two points of the standard
crossing. -/
theorem eq_crossStrand_zero_of_vertProj_eq (hε : 0 < ε)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {k : Fin n} {s : ℝ}
    (h : vertProj (K k s) = vertProj q₀) :
    K k s = crossStrand q₀ ε η true 0 ∨ K k s = crossStrand q₀ ε η false 0 := by
  have e0 : K k s 0 = q₀ 0 := by
    rw [← PlaneDiagram.vertProj_apply_zero, h, PlaneDiagram.vertProj_apply_zero]
  have e1 : K k s 1 = q₀ 1 := by
    rw [← PlaneDiagram.vertProj_apply_one, h, PlaneDiagram.vertProj_apply_one]
  have hpos : (0 : ℝ) ≤ 5 / 2 * ε := by positivity
  have h0 : |K k s 0 - q₀ 0| ≤ 5 / 2 * ε := by
    rw [e0, sub_self, abs_zero]
    exact hpos
  have h1 : |K k s 1 - q₀ 1| ≤ 5 / 2 * ε := by
    rw [e1, sub_self, abs_zero]
    exact hpos
  obtain ⟨b', x', -, hK⟩ := exists_eq_crossStrand hcol h0 h1
  rw [hK, crossStrand_apply_zero] at e0
  rw [hK, crossStrand_apply_one] at e1
  rw [hK]
  cases b'
  · simp only [Bool.false_eq_true, if_false, add_eq_left, mul_eq_zero] at e1
    rcases e1 with e1 | e1
    · exact absurd e1 hε.ne'
    · rw [e1]
      exact Or.inr rfl
  · simp only [if_true, add_eq_left, mul_eq_zero] at e0
    rcases e0 with e0 | e0
    · exact absurd e0 hε.ne'
    · rw [e0]
      exact Or.inl rfl

/-- A point of the link over the open square of half side `9/4` lies on one of the two strands
of the standard crossing, at distance less than `9/4` from the crossing point. -/
theorem exists_eq_crossStrand_of_mem_portSquare (hD : D.IsProjectionOf K) (hε : 0 < ε)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {k : Fin n} {s : ℝ}
    (h : D k s ∈ portSquare q₀ ε) :
    ∃ (b : Bool) (x : ℝ), |x| < 9 / 4 ∧ K k s = crossStrand q₀ ε η b x := by
  obtain ⟨h0, h1⟩ := h
  rw [hD.1, PlaneDiagram.vertProj_apply_zero] at h0
  rw [hD.1, PlaneDiagram.vertProj_apply_one] at h1
  have hle : 9 / 4 * ε ≤ 5 / 2 * ε := by nlinarith
  obtain ⟨b, x, -, hK⟩ := exists_eq_crossStrand hcol (h0.le.trans hle) (h1.le.trans hle)
  refine ⟨b, x, ?_, hK⟩
  rw [hK] at h0 h1
  rw [crossStrand_apply_zero, add_sub_cancel_left] at h0
  rw [crossStrand_apply_one, add_sub_cancel_left] at h1
  cases b
  · simp only [Bool.false_eq_true, if_false, abs_mul, abs_of_pos hε] at h1
    nlinarith
  · simp only [if_true, abs_mul, abs_of_pos hε] at h0
    nlinarith

/-- The projection of a point of a strand of the standard crossing at distance less than `9/4`
from the crossing point lies in the open square of half side `9/4`. -/
theorem vertProj_crossStrand_mem_portSquare (hε : 0 < ε) (b : Bool) {x : ℝ} (hx : |x| < 9 / 4) :
    vertProj (crossStrand q₀ ε η b x) ∈ portSquare q₀ ε := by
  have hpos : (0 : ℝ) < 9 / 4 * ε := by positivity
  have hxε : |ε * x| < 9 / 4 * ε := by
    rw [abs_mul, abs_of_pos hε, mul_comm]
    exact mul_lt_mul_of_pos_right hx hε
  constructor
  · rw [PlaneDiagram.vertProj_apply_zero, crossStrand_apply_zero, add_sub_cancel_left]
    cases b
    · simpa using hpos
    · simpa using hxε
  · rw [PlaneDiagram.vertProj_apply_one, crossStrand_apply_one, add_sub_cancel_left]
    cases b
    · simpa using hxε
    · simpa using hpos

/-- The projection of a point of a strand of the standard crossing other than the crossing point
is not a crossing of the diagram. -/
theorem vertProj_crossStrand_notMem_crossings (hD : D.IsProjectionOf K) (hε : 0 < ε)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) (b : Bool) {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| ≤ 5 / 2) : vertProj (crossStrand q₀ ε η b x) ∉ D.crossings := by
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  rw [hD.1] at h1 h2
  have e1 := eq_crossStrand_of_vertProj_eq hε hcol hx0 hx h1
  have e2 := eq_crossStrand_of_vertProj_eq hε hcol hx0 hx h2
  exact hne (K.injective (e1.trans e2.symm))

/-- A strand of the standard crossing is a reparametrized arc of the component of the link
through its crossing point, and the two curves are tangent there. -/
theorem exists_crossStrand_lift (hε : 0 < ε)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {b : Bool} {k : Fin n} {t : ℝ}
    (h0 : K k t = crossStrand q₀ ε η b 0) :
    ∃ (σ : ℝ) (ψ : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧ ContinuousOn ψ (Icc (-(5 / 2)) (5 / 2)) ∧
      StrictMonoOn ψ (Icc (-(5 / 2)) (5 / 2)) ∧ ψ 0 = 0 ∧
      (∀ x ∈ Icc (-(5 / 2) : ℝ) (5 / 2), crossStrand q₀ ε η b x = K k (t + σ * ψ x)) ∧
      ∃ a : ℝ, 0 < a ∧ deriv (K k) t = (σ * a) • deriv (crossStrand q₀ ε η b) 0 := by
  have hS : IsPreconnected (crossStrand q₀ ε η b '' Icc (-(5 / 2) : ℝ) (5 / 2)) :=
    isPreconnected_Icc.image _ (contDiff_crossStrand q₀ ε η b).continuous.continuousOn
  have hz : (0 : ℝ) ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := ⟨by norm_num, by norm_num⟩
  have hsub : crossStrand q₀ ε η b '' Icc (-(5 / 2) : ℝ) (5 / 2) ⊆ K.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact crossStrand_mem_carrier hcol b (abs_le.2 hx)
  obtain ⟨j, hj⟩ := K.exists_subset_range_of_subset_carrier hS
    ⟨_, Set.mem_image_of_mem _ hz⟩ hsub
  have hjk : j = k := by
    obtain ⟨t', ht'⟩ := hj (Set.mem_image_of_mem _ hz)
    rw [← h0] at ht'
    exact (K.injective ht').1
  subst hjk
  obtain ⟨σ, ψ, hσ, hc, hm, hψ0, hl, hd⟩ := Knot.Link.exists_transport
    (contDiff_crossStrand q₀ ε η b) (deriv_crossStrand_ne_zero hε b) (K.contDiff j)
    (K.periodic j) (K.deriv_ne_zero j) (fun s t h => (K.injective h).2) (a := -(5 / 2))
    (b := 5 / 2) (θ := t) (by norm_num) (by norm_num) (by norm_num) h0.symm
    (fun x hx => hj (Set.mem_image_of_mem _ hx))
  refine ⟨σ, ψ, hσ, hc, hm, hψ0, hl, ?_⟩
  obtain ⟨a, ha, hda⟩ := hd 0 ⟨by norm_num, by norm_num⟩
  rw [hψ0, mul_zero, add_zero] at hda
  exact ⟨a, ha, hda⟩

/-- A continuous strictly increasing function `ψ` on `[-5/2, 5/2]` with `ψ 0 = 0`, followed from
`0` in the direction `s`: the parameter `s * ψ (s * u)` runs increasingly from `0` to
`s * ψ (s * (9/4))` as `u` runs from `0` to `9/4`, through all values in between. -/
theorem exists_mul_eq_of_strictMonoOn {ψ : ℝ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : ContinuousOn ψ (Icc (-(5 / 2)) (5 / 2)))
    (hm : StrictMonoOn ψ (Icc (-(5 / 2)) (5 / 2))) (h0 : ψ 0 = 0) :
    0 < s * ψ (s * (9 / 4)) ∧
      (∀ θ, 0 ≤ θ → θ ≤ s * ψ (s * (9 / 4)) → ∃ u, 0 ≤ u ∧ u ≤ 9 / 4 ∧ (0 < θ → 0 < u) ∧
        (θ < s * ψ (s * (9 / 4)) → u < 9 / 4) ∧ ψ (s * u) = s * θ) ∧
      ∀ u, 0 ≤ u → u < 9 / 4 → 0 ≤ s * ψ (s * u) ∧ s * ψ (s * u) < s * ψ (s * (9 / 4)) := by
  have hmaps : ∀ u ∈ Icc (0 : ℝ) (9 / 4), s * u ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := by
    intro u hu
    rcases hs with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]
  have hφc : ContinuousOn (fun u => s * ψ (s * u)) (Icc (0 : ℝ) (9 / 4)) :=
    continuousOn_const.mul (hc.comp (continuousOn_const.mul continuousOn_id) hmaps)
  have hφm : StrictMonoOn (fun u => s * ψ (s * u)) (Icc (0 : ℝ) (9 / 4)) := by
    intro u hu v hv huv
    have h1 := hmaps u hu
    have h2 := hmaps v hv
    rcases hs with rfl | rfl
    · have := hm h1 h2 (by linarith)
      simpa using this
    · have := hm h2 h1 (by linarith)
      show -1 * ψ (-1 * u) < -1 * ψ (-1 * v)
      linarith
  have hφ0 : s * ψ (s * 0) = 0 := by rw [mul_zero, h0, mul_zero]
  have hl : (0 : ℝ) ∈ Icc (0 : ℝ) (9 / 4) := ⟨le_rfl, by norm_num⟩
  have hr : (9 / 4 : ℝ) ∈ Icc (0 : ℝ) (9 / 4) := ⟨by norm_num, le_rfl⟩
  have hpos : 0 < s * ψ (s * (9 / 4)) := by
    have := hφm hl hr (by norm_num)
    simp only [hφ0] at this
    exact this
  refine ⟨hpos, fun θ hθ0 hθ => ?_, fun u hu0 hu => ?_⟩
  · have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 9 / 4) hφc
    simp only [hφ0] at hivt
    obtain ⟨u, hu, hφu⟩ := hivt ⟨hθ0, hθ⟩
    simp only at hφu
    refine ⟨u, hu.1, hu.2, fun hθ' => ?_, fun hθ' => ?_, ?_⟩
    · rcases hu.1.eq_or_lt with h | h
      · rw [← h, hφ0] at hφu
        exact absurd hφu hθ'.ne
      · exact h
    · rcases hu.2.eq_or_lt with h | h
      · rw [h] at hφu
        exact absurd hφu hθ'.ne'
      · exact h
    · rw [← hφu]
      rcases hs with rfl | rfl <;> ring
  · have hu' : u ∈ Icc (0 : ℝ) (9 / 4) := ⟨hu0, hu.le⟩
    refine ⟨?_, hφm hu' hr hu⟩
    have := hφm.monotoneOn hl hu' hu0
    simp only [hφ0] at this
    exact this

/-- One half branch of the crossing: a strand of the standard crossing, followed from the crossing
point in the direction `s` up to distance `9/4`, is a run of the link of some parameter length
`l`, in the direction `ρ`. -/
theorem exists_halfBranch (hD : D.IsProjectionOf K) (hε : 0 < ε)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) {b : Bool} {k : Fin n} {t σ s ρ : ℝ}
    {ψ : ℝ → ℝ} (hs : s = 1 ∨ s = -1) (hρ : ρ = σ * s)
    (hψc : ContinuousOn ψ (Icc (-(5 / 2)) (5 / 2)))
    (hψm : StrictMonoOn ψ (Icc (-(5 / 2)) (5 / 2))) (hψ0 : ψ 0 = 0)
    (hlift : ∀ x ∈ Icc (-(5 / 2) : ℝ) (5 / 2), crossStrand q₀ ε η b x = K k (t + σ * ψ x)) :
    ∃ l : ℝ, 0 < l ∧
      (∀ θ, 0 ≤ θ → θ < l → D k (t + ρ * θ) ∈ portSquare q₀ ε) ∧
      (∀ θ, 0 < θ → θ ≤ l → D k (t + ρ * θ) ∉ D.crossings) ∧
      (∀ u, 0 ≤ u → u < 9 / 4 → ∃ θ, 0 ≤ θ ∧ θ < l ∧
        K k (t + ρ * θ) = crossStrand q₀ ε η b (s * u)) ∧
      K k (t + ρ * l) = crossStrand q₀ ε η b (s * (9 / 4)) := by
  obtain ⟨hl, h1, h2⟩ := exists_mul_eq_of_strictMonoOn hs hψc hψm hψ0
  have core : ∀ u θ, 0 ≤ u → u ≤ 9 / 4 → ψ (s * u) = s * θ →
      K k (t + ρ * θ) = crossStrand q₀ ε η b (s * u) := by
    intro u θ hu0 hu hψ
    have hmem : s * u ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := by
      rcases hs with rfl | rfl <;> constructor <;> linarith
    rw [hlift _ hmem, hψ, hρ, mul_assoc]
  have hsu : ∀ u, |s * u| = |u| := by
    intro u
    rcases hs with rfl | rfl <;> simp
  refine ⟨s * ψ (s * (9 / 4)), hl, fun θ hθ0 hθ => ?_, fun θ hθ0 hθ => ?_, fun u hu0 hu => ?_, ?_⟩
  · obtain ⟨u, hu0, hu, -, hu', hψ⟩ := h1 θ hθ0 hθ.le
    rw [hD.1, core u θ hu0 hu hψ]
    refine vertProj_crossStrand_mem_portSquare hε b ?_
    rw [hsu, abs_of_nonneg hu0]
    exact hu' hθ
  · obtain ⟨u, hu0, hu, hu', -, hψ⟩ := h1 θ hθ0.le hθ
    rw [hD.1, core u θ hu0 hu hψ]
    refine vertProj_crossStrand_notMem_crossings hD hε hcol b ?_ ?_
    · have := hu' hθ0
      rcases hs with rfl | rfl
      · simpa using this.ne'
      · simpa using this.ne'
    · rw [hsu, abs_of_nonneg hu0]
      linarith
  · obtain ⟨h3, h4⟩ := h2 u hu0 hu
    refine ⟨s * ψ (s * u), h3, h4, core u _ hu0 hu.le ?_⟩
    rcases hs with rfl | rfl <;> ring
  · refine core (9 / 4) _ (by norm_num) le_rfl ?_
    rcases hs with rfl | rfl <;> ring

variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-- The dart of the upper strand: one of the darts `0` and `1` of the crossing sits at the point
of the link on the upper strand of the standard crossing, the next dart at the point on the lower
strand, and the first one is an overcrossing dart of the code. -/
theorem exists_over_dart (hD : D.IsProjectionOf K) (hm : P.IsMarking o D comp par)
    (c : P.Crossing) (hε : 0 < ε) (hη : 0 < η)
    (hc : D (comp (c, 0)) (par (c, 0)) = vertProj q₀)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) :
    ∃ i₀ : ZMod 4, (i₀ = 0 ∨ i₀ = 1) ∧
      K (comp (c, i₀)) (par (c, i₀)) = crossStrand q₀ ε η true 0 ∧
      K (comp (c, i₀ + 1)) (par (c, i₀ + 1)) = crossStrand q₀ ε η false 0 ∧
      P.isOver (c, i₀) = true := by
  have hA0 : vertProj (K (comp (c, 0)) (par (c, 0))) = vertProj q₀ := by
    rw [← hD.1]
    exact hc
  have hA1 : vertProj (K (comp (c, 1)) (par (c, 1))) = vertProj q₀ := by
    rw [← hD.1, ← hm.apply_eq c]
    exact hc
  have hne : K (comp (c, 0)) (par (c, 0)) ≠ K (comp (c, 1)) (par (c, 1)) :=
    fun h => hm.not_sameParam c (K.injective h)
  have hne' : ¬ SameParam (comp (c, 1)) (comp (c, 0)) (par (c, 1)) (par (c, 0)) :=
    fun h => hm.not_sameParam c h.symm
  have hover := hD.2 (comp (c, 1)) (comp (c, 0)) (par (c, 1)) (par (c, 0)) (hm.apply_eq c).symm
    hne'
  have htop : crossStrand q₀ ε η true 0 2 = q₀ 2 + η := by
    rw [crossStrand_apply_two]
    simp [hill_zero]
  have hbot : crossStrand q₀ ε η false 0 2 = q₀ 2 - η := by
    rw [crossStrand_apply_two]
    simp [hill_zero]
    ring
  rcases eq_crossStrand_zero_of_vertProj_eq hε hcol hA0 with h0 | h0 <;>
    rcases eq_crossStrand_zero_of_vertProj_eq hε hcol hA1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · refine ⟨0, Or.inl rfl, h0, by rw [zero_add]; exact h1, ?_⟩
    have hnot : ¬ D.IsOver (comp (c, 1)) (par (c, 1)) := by
      rw [hover, h0, h1, htop, hbot]
      linarith
    have hodd : P.isOver (c, 1) ≠ true := fun h => hnot ((hm.oddOver_iff c).1 h)
    have hrot := P.isOver_rot c 0
    rw [zero_add] at hrot
    revert hodd hrot
    cases P.isOver (c, 1) <;> cases P.isOver (c, 0) <;> simp
  · refine ⟨1, Or.inr rfl, h1, ?_, ?_⟩
    · have h2 : comp (c, 0 + 2) = comp (c, 0) := hm.comp_opp (c, 0)
      have h3 : par (c, 0 + 2) = par (c, 0) := hm.par_opp (c, 0)
      have e : ((1 : ZMod 4) + 1) = 0 + 2 := by decide
      rw [e, h2, h3]
      exact h0
    · have : D.IsOver (comp (c, 1)) (par (c, 1)) := by
        rw [hover, h0, h1, htop, hbot]
        linarith
      exact (hm.oddOver_iff c).2 this
  · exact absurd (h0.trans h1.symm) hne

/-- The counterclockwise order of the darts: if the dart `i₀` of the upper strand leaves the
crossing along `s₀ e₁`, then the next dart, which lies on the lower strand, leaves it along
`s₀ e₂`.  Here `σx` and `σy` compare the directions of the two strands with the directions of
the link. -/
theorem dirSign_succ_eq (hD : D.IsProjectionOf K) (hm : P.IsMarking o D comp par)
    (c : P.Crossing) (hε : 0 < ε) {i₀ : ZMod 4} (hi₀ : i₀ = 0 ∨ i₀ = 1) {σx σy ax ay : ℝ}
    (hσx : σx = 1 ∨ σx = -1) (hσy : σy = 1 ∨ σy = -1) (hax : 0 < ax) (hay : 0 < ay)
    (hdx : deriv (K (comp (c, i₀))) (par (c, i₀)) =
      (σx * ax) • deriv (crossStrand q₀ ε η true) 0)
    (hdy : deriv (K (comp (c, i₀ + 1))) (par (c, i₀ + 1)) =
      (σy * ay) • deriv (crossStrand q₀ ε η false) 0) :
    dirSign (o.out (c, i₀ + 1)) = σy * (σx * dirSign (o.out (c, i₀))) := by
  have ux0 : deriv (D (comp (c, i₀))) (par (c, i₀)) 0 = σx * ax * ε := by
    rw [← (hD.deriv_apply _ _).1, hdx, PiLp.smul_apply, smul_eq_mul,
      (deriv_crossStrand_apply q₀ ε η true 0).1, if_pos rfl]
  have ux1 : deriv (D (comp (c, i₀))) (par (c, i₀)) 1 = 0 := by
    rw [← (hD.deriv_apply _ _).2, hdx, PiLp.smul_apply, smul_eq_mul,
      (deriv_crossStrand_apply q₀ ε η true 0).2, if_pos rfl, mul_zero]
  have vy0 : deriv (D (comp (c, i₀ + 1))) (par (c, i₀ + 1)) 0 = 0 := by
    rw [← (hD.deriv_apply _ _).1, hdy, PiLp.smul_apply, smul_eq_mul,
      (deriv_crossStrand_apply q₀ ε η false 0).1, if_neg Bool.false_ne_true, mul_zero]
  have vy1 : deriv (D (comp (c, i₀ + 1))) (par (c, i₀ + 1)) 1 = σy * ay * ε := by
    rw [← (hD.deriv_apply _ _).2, hdy, PiLp.smul_apply, smul_eq_mul,
      (deriv_crossStrand_apply q₀ ε η false 0).2, if_neg Bool.false_ne_true]
  have hpos : 0 < ax * ε * (ay * ε) := mul_pos (mul_pos hax hε) (mul_pos hay hε)
  have hout := hm.out_eq_iff c
  rcases hi₀ with rfl | rfl
  · rw [zero_add] at vy0 vy1 ⊢
    rw [planeDet, ux0, ux1, vy0, vy1] at hout
    by_cases h : o.out (c, 0) = o.out (c, 1)
    · have hp := hout.1 h
      rw [← h]
      rcases hσx with rfl | rfl <;> rcases hσy with rfl | rfl
      · ring
      · exfalso
        nlinarith
      · exfalso
        nlinarith
      · ring
    · have hp : ¬ 0 < σx * ax * ε * (σy * ay * ε) - 0 * 0 := fun h' => h (hout.2 h')
      have h1 : o.out (c, 1) = !o.out (c, 0) := by
        revert h
        cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp
      rw [h1, dirSign_not]
      rcases hσx with rfl | rfl <;> rcases hσy with rfl | rfl
      · exfalso
        apply hp
        nlinarith
      · ring
      · ring
      · exfalso
        apply hp
        nlinarith
  · have e : ((1 : ZMod 4) + 1) = 0 + 2 := by decide
    have h2 : comp (c, 0 + 2) = comp (c, 0) := hm.comp_opp (c, 0)
    have h3 : par (c, 0 + 2) = par (c, 0) := hm.par_opp (c, 0)
    have h4 : o.out (c, 0 + 2) = !o.out (c, 0) := o.out_opp (c, 0)
    rw [e, h2, h3] at vy0 vy1
    rw [e, h4, dirSign_not]
    rw [planeDet, ux0, ux1, vy0, vy1] at hout
    by_cases h : o.out (c, 0) = o.out (c, 1)
    · have hp := hout.1 h
      rw [← h]
      rcases hσx with rfl | rfl <;> rcases hσy with rfl | rfl
      · exfalso
        nlinarith
      · ring
      · ring
      · exfalso
        nlinarith
    · have hp : ¬ 0 < 0 * 0 - σy * ay * ε * (σx * ax * ε) := fun h' => h (hout.2 h')
      have h1 : o.out (c, 1) = !o.out (c, 0) := by
        revert h
        cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp
      rw [h1, dirSign_not]
      rcases hσx with rfl | rfl <;> rcases hσy with rfl | rfl
      · ring
      · exfalso
        apply hp
        nlinarith
      · exfalso
        apply hp
        nlinarith
      · ring

/-- The ends of the four half branches of the standard crossing are the four ports. -/
theorem crossStrand_eq_boxChart_portPt (q₀ : E3) (ε η : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    crossStrand q₀ ε η true (s * (9 / 4)) = boxChart q₀ ε η (s • portPt 0) ∧
      crossStrand q₀ ε η false (s * (9 / 4)) = boxChart q₀ ε η (s • portPt 1) ∧
      crossStrand q₀ ε η true (-s * (9 / 4)) = boxChart q₀ ε η (s • portPt 2) ∧
      crossStrand q₀ ε η false (-s * (9 / 4)) = boxChart q₀ ε η (s • portPt 3) := by
  have h1 : hill (s * (9 / 4)) = 0 := by
    apply hill_of_one_le
    rcases hs with rfl | rfl <;> norm_num
  have h2 : hill (-(s * (9 / 4))) = 0 := by
    rw [hill_neg]
    exact h1
  have p0 : portPt 0 = !₂[9 / 4, 0, 0] := if_pos rfl
  have p1 : portPt 1 = !₂[0, 9 / 4, 0] := by
    rw [portPt, if_neg (by decide), if_pos rfl]
  have p2 : portPt 2 = !₂[-(9 / 4), 0, 0] := by
    rw [portPt, if_neg (by decide), if_neg (by decide), if_pos rfl]
  have p3 : portPt 3 = !₂[0, -(9 / 4), 0] := by
    rw [portPt, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossStrand, if_pos rfl, p0]
    congr 1
    exact ext3 (by simp) (by simp) (by simp [h1])
  · rw [crossStrand, if_neg Bool.false_ne_true, p1]
    congr 1
    exact ext3 (by simp) (by simp) (by simp [h1])
  · rw [crossStrand, if_pos rfl, p2]
    congr 1
    exact ext3 (by simp) (by simp) (by simp [h2])
  · rw [crossStrand, if_neg Bool.false_ne_true, p3]
    congr 1
    exact ext3 (by simp) (by simp) (by simp [h2])

/-- (C2) **The old side**: the four half branches of the crossing over the square. -/
theorem exists_branches (hD : D.IsProjectionOf K) (hm : P.IsMarking o D comp par)
    (c : P.Crossing) (hε : 0 < ε) (hη : 0 < η)
    (hc : D (comp (c, 0)) (par (c, 0)) = vertProj q₀)
    (hcol : K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox)) :
    ∃ (i₀ : ZMod 4) (s₀ : ℝ) (len : ZMod 4 → ℝ), P.isOver (c, i₀) = true ∧ (s₀ = 1 ∨ s₀ = -1) ∧
      (∀ i, 0 < len i) ∧
      (∀ i θ, 0 ≤ θ → θ < len i →
        D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∈ portSquare q₀ ε) ∧
      (∀ i θ, 0 < θ → θ ≤ len i →
        D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∉ D.crossings) ∧
      (∀ k s, D k s ∈ portSquare q₀ ε → ∃ i θ, 0 ≤ θ ∧ θ < len i ∧
        SameParam k (comp (c, i)) s (par (c, i) + dirSign (o.out (c, i)) * θ)) ∧
      ∀ j : ZMod 4, K (comp (c, i₀ + j))
        (par (c, i₀ + j) + dirSign (o.out (c, i₀ + j)) * len (i₀ + j)) =
          boxChart q₀ ε η (s₀ • portPt j) := by
  obtain ⟨i₀, hi₀, hx0, hy0, hover⟩ := exists_over_dart hD hm c hε hη hc hcol
  obtain ⟨σx, ψx, hσx, hcx, hmx, hψx0, hlx, ax, hax, hdx⟩ := exists_crossStrand_lift hε hcol hx0
  obtain ⟨σy, ψy, hσy, hcy, hmy, hψy0, hly, ay, hay, hdy⟩ := exists_crossStrand_lift hε hcol hy0
  have hdir1 := dirSign_succ_eq hD hm c hε hi₀ hσx hσy hax hay hdx hdy
  have hs₀ : σx * dirSign (o.out (c, i₀)) = 1 ∨ σx * dirSign (o.out (c, i₀)) = -1 := by
    rcases hσx with rfl | rfl <;> rcases dirSign_eq (o.out (c, i₀)) with h | h <;> rw [h] <;>
      norm_num
  have hdir0 : dirSign (o.out (c, i₀)) = σx * (σx * dirSign (o.out (c, i₀))) := by
    rcases hσx with rfl | rfl <;> ring
  generalize σx * dirSign (o.out (c, i₀)) = s₀ at hs₀ hdir1 hdir0
  have hdir2 : dirSign (o.out (c, i₀ + 2)) = σx * -s₀ := by
    have h : o.out (c, i₀ + 2) = !o.out (c, i₀) := o.out_opp (c, i₀)
    rw [h, dirSign_not, hdir0]
    ring
  have e3 : i₀ + 3 = i₀ + 1 + 2 := by ring
  have hdir3 : dirSign (o.out (c, i₀ + 3)) = σy * -s₀ := by
    have h : o.out (c, i₀ + 1 + 2) = !o.out (c, i₀ + 1) := o.out_opp (c, i₀ + 1)
    rw [e3, h, dirSign_not, hdir1]
    ring
  have hl2 : ∀ x ∈ Icc (-(5 / 2) : ℝ) (5 / 2),
      crossStrand q₀ ε η true x = K (comp (c, i₀ + 2)) (par (c, i₀ + 2) + σx * ψx x) := by
    intro x hx
    have h1 : comp (c, i₀ + 2) = comp (c, i₀) := hm.comp_opp (c, i₀)
    have h2 : par (c, i₀ + 2) = par (c, i₀) := hm.par_opp (c, i₀)
    rw [h1, h2]
    exact hlx x hx
  have hl3 : ∀ x ∈ Icc (-(5 / 2) : ℝ) (5 / 2),
      crossStrand q₀ ε η false x = K (comp (c, i₀ + 3)) (par (c, i₀ + 3) + σy * ψy x) := by
    intro x hx
    have h1 : comp (c, i₀ + 1 + 2) = comp (c, i₀ + 1) := hm.comp_opp (c, i₀ + 1)
    have h2 : par (c, i₀ + 1 + 2) = par (c, i₀ + 1) := hm.par_opp (c, i₀ + 1)
    rw [e3, h1, h2]
    exact hly x hx
  have hns : -s₀ = 1 ∨ -s₀ = -1 := by
    rcases hs₀ with h | h <;> rw [h] <;> norm_num
  obtain ⟨hp0, hp1, hp2, hp3⟩ := crossStrand_eq_boxChart_portPt q₀ ε η hs₀
  obtain ⟨l0, hl0, m0, n0, c0, e0⟩ := exists_halfBranch hD hε hcol hs₀ hdir0 hcx hmx hψx0 hlx
  obtain ⟨l1, hl1, m1, n1, c1, e1⟩ := exists_halfBranch hD hε hcol hs₀ hdir1 hcy hmy hψy0 hly
  obtain ⟨l2, hl2', m2, n2, c2, e2⟩ := exists_halfBranch hD hε hcol hns hdir2 hcx hmx hψx0 hl2
  obtain ⟨l3, hl3', m3, n3, c3, e3'⟩ := exists_halfBranch hD hε hcol hns hdir3 hcy hmy hψy0 hl3
  have hj4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have key : ∀ j : ZMod 4, ∃ l : ℝ, 0 < l ∧
      (∀ θ, 0 ≤ θ → θ < l → D (comp (c, i₀ + j))
        (par (c, i₀ + j) + dirSign (o.out (c, i₀ + j)) * θ) ∈ portSquare q₀ ε) ∧
      (∀ θ, 0 < θ → θ ≤ l → D (comp (c, i₀ + j))
        (par (c, i₀ + j) + dirSign (o.out (c, i₀ + j)) * θ) ∉ D.crossings) ∧
      (∀ u, 0 ≤ u → u < 9 / 4 → ∃ θ, 0 ≤ θ ∧ θ < l ∧
        K (comp (c, i₀ + j)) (par (c, i₀ + j) + dirSign (o.out (c, i₀ + j)) * θ) =
          crossStrand q₀ ε η (decide (j = 0 ∨ j = 2))
            ((if j = 0 ∨ j = 1 then s₀ else -s₀) * u)) ∧
      K (comp (c, i₀ + j)) (par (c, i₀ + j) + dirSign (o.out (c, i₀ + j)) * l) =
        boxChart q₀ ε η (s₀ • portPt j) := by
    intro j
    rcases hj4 j with rfl | rfl | rfl | rfl
    · rw [add_zero]
      exact ⟨l0, hl0, m0, n0, c0, e0.trans hp0⟩
    · exact ⟨l1, hl1, m1, n1, c1, e1.trans hp1⟩
    · exact ⟨l2, hl2', m2, n2, c2, e2.trans hp2⟩
    · exact ⟨l3, hl3', m3, n3, c3, e3'.trans hp3⟩
  choose L hL using key
  have hi : ∀ i : ZMod 4, i₀ + (i - i₀) = i := fun i => add_sub_cancel i₀ i
  refine ⟨i₀, s₀, fun i => L (i - i₀), hover, hs₀, fun i => (hL (i - i₀)).1,
    fun i θ h1 h2 => ?_, fun i θ h1 h2 => ?_, fun k s hks => ?_, fun j => ?_⟩
  · have := (hL (i - i₀)).2.1 θ h1 h2
    rw [hi i] at this
    exact this
  · have := (hL (i - i₀)).2.2.1 θ h1 h2
    rw [hi i] at this
    exact this
  · obtain ⟨b, x, hx, hK⟩ := exists_eq_crossStrand_of_mem_portSquare hD hε hcol hks
    obtain ⟨j, hjb, hjs⟩ : ∃ j : ZMod 4, decide (j = 0 ∨ j = 2) = b ∧
        (if j = 0 ∨ j = 1 then s₀ else -s₀) * |x| = x := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
        rcases hs₀ with h | h
        · cases b
          · exact ⟨1, by decide, by rw [if_pos (by decide), h, one_mul]⟩
          · exact ⟨0, by decide, by rw [if_pos (by decide), h, one_mul]⟩
        · cases b
          · exact ⟨3, by decide, by rw [if_neg (by decide), h]; ring⟩
          · exact ⟨2, by decide, by rw [if_neg (by decide), h]; ring⟩
      · rw [abs_of_nonpos hx0]
        rcases hs₀ with h | h
        · cases b
          · exact ⟨3, by decide, by rw [if_neg (by decide), h]; ring⟩
          · exact ⟨2, by decide, by rw [if_neg (by decide), h]; ring⟩
        · cases b
          · exact ⟨1, by decide, by rw [if_pos (by decide), h]; ring⟩
          · exact ⟨0, by decide, by rw [if_pos (by decide), h]; ring⟩
    obtain ⟨θ, hθ0, hθ, hKθ⟩ := (hL j).2.2.2.1 |x| (abs_nonneg x) hx
    rw [hjb, hjs, ← hK] at hKθ
    refine ⟨i₀ + j, θ, hθ0, ?_, K.injective hKθ.symm⟩
    show θ < L (i₀ + j - i₀)
    rw [add_sub_cancel_left]
    exact hθ
  · show K (comp (c, i₀ + j)) (par (c, i₀ + j) + dirSign (o.out (c, i₀ + j)) * L (i₀ + j - i₀)) =
      boxChart q₀ ε η (s₀ • portPt j)
    rw [add_sub_cancel_left]
    exact (hL j).2.2.2.2

end KauffmanSphere

end Skein
