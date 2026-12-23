import Canon.Lemmas.Analysis.Staircase
import Canon.Topology.Knot.Tangle.Category

/-!
# The model arcs of the elementary tangles are embedded in their boxes

The arcs `TangleGenerator.arcs` lie in the box `[0, width] × (-1, 1) × [0, 1]`, their inner points
lie strictly between the two faces, each of them is injective, two of them are disjoint, and the
height has no critical point along `id`, `pos` and `neg` and exactly one, at the middle, along
`max` (a maximum) and `min` (a minimum).

## Main results

* `TangleGenerator.arcs_mem_box`, `TangleGenerator.arcs_height_mem_Ioo`.
* `TangleGenerator.arcs_contDiff`, `TangleGenerator.arcs_deriv_ne_zero`,
  `TangleGenerator.arcs_injOn`, `TangleGenerator.arcs_pairwise_disjoint`.
* `TangleGenerator.arcs_height_strictMono`, `TangleGenerator.arcs_max_height`,
  `TangleGenerator.arcs_min_height`.
-/

open Set Real
open scoped ContDiff

/-- `smoothTransition` takes the value `1 / 2` at `1 / 2` alone. -/
theorem Real.smoothTransition.eq_half_iff {x : ℝ} : smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  constructor
  · intro h
    rcases le_or_gt x 0 with h0 | h0
    · rw [smoothTransition.zero_of_nonpos h0] at h; norm_num at h
    rcases le_or_gt 1 x with h1 | h1
    · rw [smoothTransition.one_of_one_le h1] at h; norm_num at h
    have hd := smoothTransition.pos_denom x
    rw [smoothTransition, div_eq_iff hd.ne'] at h
    have he : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
    rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.2 h0), if_neg (not_le.2 (sub_pos.2 h1)),
      exp_eq_exp, neg_inj, inv_inj] at he
    linarith
  · rintro rfl
    rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have := expNegInvGlue.pos_of_pos (one_half_pos (α := ℝ))
    field_simp
    ring

namespace TangleGenerator

/-- Every point of a model arc lies in the box of its elementary tangle. -/
theorem arcs_mem_box (g : TangleGenerator)
    {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : f ∈ g.arcs) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    f s 0 ∈ Ioo 0 g.width ∧ f s 1 ∈ Ioo (-1 : ℝ) 1 ∧ f s 2 ∈ Icc (0 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg (2 * s - 1 / 2)
  have h1 := smoothTransition.le_one (2 * s - 1 / 2)
  obtain ⟨hs0, hs1⟩ := hs
  cases g <;>
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [width, bottom, top] <;> nlinarith

/-- The inner points of a model arc lie strictly between the bottom and the top face: it meets
the two faces at its end points alone. -/
theorem arcs_height_mem_Ioo (g : TangleGenerator)
    {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : f ∈ g.arcs) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : f s 2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  cases g <;>
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;> simp <;> nlinarith

/-- Along `id`, `pos` and `neg` the height increases with the parameter. -/
theorem arcs_height_strictMono {g : TangleGenerator} (hg : g = id ∨ g = pos ∨ g = neg)
    {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : f ∈ g.arcs) : StrictMono fun s => f s 2 := by
  intro a b hab
  rcases hg with rfl | rfl | rfl <;>
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl <;> simpa using hab

/-- The cap rises up to the middle of its arc and falls from there. -/
theorem arcs_max_height {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : f ∈ max.arcs) :
    StrictMonoOn (fun s => f s 2) (Iic (1 / 2)) ∧
      StrictAntiOn (fun s => f s 2) (Ici (1 / 2)) := by
  simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  constructor <;> intro a ha b hb hab <;> simp only [mem_Iic, mem_Ici] at ha hb <;> simp <;>
    nlinarith

/-- The cup falls up to the middle of its arc and rises from there. -/
theorem arcs_min_height {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : f ∈ min.arcs) :
    StrictAntiOn (fun s => f s 2) (Iic (1 / 2)) ∧
      StrictMonoOn (fun s => f s 2) (Ici (1 / 2)) := by
  simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  constructor <;> intro a ha b hb hab <;> simp only [mem_Iic, mem_Ici] at ha hb <;> simp <;>
    nlinarith

/-- Each model arc is smooth. -/
theorem arcs_contDiff (g : TangleGenerator)
    {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : f ∈ g.arcs) : ContDiff ℝ ∞ f := by
  have hu : ContDiff ℝ ∞ fun s : ℝ => smoothTransition (2 * s - 1 / 2) :=
    smoothTransition.contDiff.comp (by fun_prop)
  cases g <;>
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl <;>
    refine contDiff_euclidean.2 fun i => ?_ <;>
    fin_cases i <;> simp <;> (try simp only [one_div] at hu) <;> fun_prop

/-- No model arc has a vanishing velocity. -/
theorem arcs_deriv_ne_zero (g : TangleGenerator)
    {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : f ∈ g.arcs) (s : ℝ) :
    deriv f s ≠ 0 := by
  intro hd
  have hdiff := ((g.arcs_contDiff hf).differentiable (by decide)) s
  have hc : ∀ i : Fin 3, HasDerivAt (fun t => f t i) 0 s := fun i => by
    have := (PiLp.hasFDerivAt_apply 2 (f s) i).comp_hasDerivAt s hdiff.hasDerivAt
    rwa [hd, map_zero] at this
  have h0 := hc 0
  have h2 := hc 2
  obtain ⟨c, hcpos, hramp⟩ : ∃ c : ℝ, 0 < c ∧
      HasDerivAt (fun t : ℝ => smoothTransition (2 * t - 1 / 2)) c (1 / 2) := by
    have e : (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 := by norm_num
    have hS := ((smoothTransition.contDiff (n := 1)).differentiable (by decide)
      ((2 : ℝ) * (1 / 2) - 1 / 2)).hasDerivAt
    refine ⟨_, ?_, hS.comp (h := fun t : ℝ => 2 * t - 1 / 2) _
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const (1 / 2))⟩
    rw [e, mul_one]
    exact mul_pos (deriv_smoothTransition_pos one_half_pos one_half_lt_one) two_pos
  have hz := (((hasDerivAt_id' s).const_mul (2 : ℝ)).mul ((hasDerivAt_id' s).const_sub 1))
  cases g <;>
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl <;>
    simp at h0 h2
  case max | min =>
    have e : s = 1 / 2 := by
      first
        | have := h2.unique hz; linarith
        | have := h2.unique (hz.const_sub 1); linarith
    subst e
    simp only [one_div] at hramp h0
    have := h0.unique hramp
    linarith
  all_goals exact one_ne_zero ((hasDerivAt_id' s).unique h2)

/-- Each model arc is injective. -/
theorem arcs_injOn (g : TangleGenerator) {f : ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hf : f ∈ g.arcs) :
    InjOn f (Icc 0 1) := by
  intro s _ t _ h
  have h0 := congrArg (· 0) h
  have h2 := congrArg (· 2) h
  cases g <;>
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl <;>
    simp at h0 h2
  all_goals first
    | exact h2
    | have hd : (s - t) * (1 - (s + t)) = 0 := by linarith
      rcases mul_eq_zero.1 hd with hd | hd
      · linarith
      · have hu : smoothTransition (2 * t - 1 / 2) = 1 - smoothTransition (2 * s - 1 / 2) := by
          rw [show 2 * t - 1 / 2 = 1 - (2 * s - 1 / 2) by linarith, smoothTransition,
            smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - (2 * s - 1 / 2))),
            eq_sub_iff_add_eq, ← add_div, add_comm, div_self]
          exact (smoothTransition.pos_denom _).ne'
        have hh : smoothTransition (2 * s - 1 / 2) = 1 / 2 := by
          simp only [one_div] at hu ⊢
          linarith
        linarith [smoothTransition.eq_half_iff.1 hh]

/-- The model arcs of one elementary tangle have no common point. -/
theorem arcs_pairwise_disjoint (g : TangleGenerator) :
    g.arcs.Pairwise fun a b => Disjoint (a '' Icc 0 1) (b '' Icc 0 1) := by
  cases g <;> simp only [arcs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  all_goals
    refine disjoint_image_image fun s _ t _ h => ?_
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp only [one_div] at h0 h1 h2
    simp at h0 h2
    subst h2
    have hu : smoothTransition (2 * s - 2⁻¹) = 1 / 2 := by linarith
    simp [hu] at h1
    norm_num at h1

end TangleGenerator
