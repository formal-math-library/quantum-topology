/-
A nondegenerate minimum of a graph over the `x`-axis is a turning point of the diagram of a
tangle that coincides with the graph near it.
-/
import Canon.Lemmas.Tangle.MorseWordWindow

/-!
# The turning point of a graph

If near a point the image of a tangle is the graph `x ↦ (x, Y x, V x)` of two smooth functions,
and `V` has a nondegenerate minimum there, then the point of the plane below it is a turning
point of the diagram of the tangle, a minimum of the height
(`TangleB.isTurn_of_graph`).  The hypothesis is on the image of the tangle only, not on its
parametrisation.
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The points of the oriented image are points of the tangle. -/
theorem fst_mem_carrier_of_mem_orientedCarrier (S : TangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ S.orientedCarrier) : q.1 ∈ S.carrier := by
  rw [← S.image_fst_orientedCarrier]
  exact mem_image_of_mem Prod.fst hq

/-- **The turning point of a graph.**  Let the point `(x₁, Y x₁, V x₁)` lie on the tangle `S`,
strictly between the bottom and the top of the box, with a direction that is a multiple `e` of
the velocity of the graph of `(Y, V)`; let the points of `S` near it, in the diagram, lie on the
graph; and let `V` have a nondegenerate minimum at `x₁`.  Then `(x₁, V x₁)` is a turning point
of the diagram of `S`, a minimum of the height, passed from left to right exactly when
`0 < e`. -/
theorem isTurn_of_graph {S : TangleB a c} {Y V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {x₁ ε e : ℝ}
    (hε : 0 < ε)
    (hmem : ((x₁, Y x₁, V x₁), e • ((1 : ℝ), deriv Y x₁, deriv V x₁)) ∈ S.orientedCarrier)
    (hgraph : ∀ p ∈ S.carrier, |p.1 - x₁| < ε → |p.2.2 - V x₁| < ε → p = (p.1, Y p.1, V p.1))
    (hcrit : deriv V x₁ = 0) (hmin : 0 < iteratedDeriv 2 V x₁) (h0 : 0 < V x₁)
    (h1 : V x₁ < S.height) : S.IsTurn (x₁, V x₁) false (decide (0 < e)) := by
  have he : e ≠ 0 := by
    rintro rfl
    exact S.snd_ne_zero_of_mem_orientedCarrier hmem (zero_smul _ _)
  obtain ⟨u, hu, k, hk, rfl⟩ := S.exists_mem_jets_of_mem_orientedCarrier hmem
  obtain ⟨κ, t, ht, hj⟩ := S.mem_jets_iff_comp.1 hu
  obtain ⟨e1, e2⟩ := Prod.mk.inj hj
  have ex : (S.comp κ t).1 = x₁ := by rw [← e1]
  have ez : (S.comp κ t).2.2 = V x₁ := by rw [← e1]
  have ed1 : (deriv (S.comp κ) t).1 = k * e := by
    rw [← e2]
    simp
  have ed3 : (deriv (S.comp κ) t).2.2 = 0 := by
    rw [← e2]
    simp [hcrit]
  -- the parameter lies in the domain of the component, and nearby parameters too
  have hdom : t ∈ familyDomain (a := a) (c := c) κ := by
    rcases κ with i | j
    · exact ht
    · exact mem_univ t
  have hcar : ∀ᶠ τ in 𝓝 t, S.comp κ τ ∈ S.carrier := by
    rcases κ with i | j
    · have ht0 : t ≠ 0 := by
        rintro rfl
        rcases (S.arc_zero_mem i).2.2.2 with h | h
        · exact h0.ne' (ez.symm.trans h)
        · exact h1.ne (ez.symm.trans h)
      have ht1 : t ≠ 1 := by
        rintro rfl
        rcases (S.arc_one_mem i).2.2.2 with h | h
        · exact h0.ne' (ez.symm.trans h)
        · exact h1.ne (ez.symm.trans h)
      have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
        Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 ht1)
      filter_upwards [hI] with τ hτ
      exact S.fst_mem_carrier_of_mem_orientedCarrier
        (S.comp_mem_orientedCarrier (Sum.inl i) (t := τ) hτ)
    · exact Eventually.of_forall fun τ => S.fst_mem_carrier_of_mem_orientedCarrier
        (S.comp_mem_orientedCarrier (Sum.inr j) (t := τ) (mem_univ τ))
  have hcont : ContinuousAt (S.comp κ) t := (S.comp_contDiff κ).continuous.continuousAt
  have hnear1 : ∀ᶠ τ in 𝓝 t, |(S.comp κ τ).1 - x₁| < ε := by
    have h : ContinuousAt (fun τ => |(S.comp κ τ).1 - x₁|) t :=
      ((continuous_fst.continuousAt.comp hcont).sub continuousAt_const).abs
    have h' : |(S.comp κ t).1 - x₁| < ε := by rw [ex, sub_self, abs_zero]; exact hε
    exact h.eventually (gt_mem_nhds h')
  have hnear2 : ∀ᶠ τ in 𝓝 t, |(S.comp κ τ).2.2 - V x₁| < ε := by
    have h : ContinuousAt (fun τ => |(S.comp κ τ).2.2 - V x₁|) t :=
      (((continuous_snd.comp continuous_snd).continuousAt.comp hcont).sub continuousAt_const).abs
    have h' : |(S.comp κ t).2.2 - V x₁| < ε := by rw [ez, sub_self, abs_zero]; exact hε
    exact h.eventually (gt_mem_nhds h')
  have hev : (fun τ => (S.comp κ τ).2.2) =ᶠ[𝓝 t] fun τ => V ((S.comp κ τ).1) := by
    filter_upwards [hcar, hnear1, hnear2] with τ h1 h2 h3
    have h := hgraph _ h1 h2 h3
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hg : ContDiffAt ℝ 2 (fun τ => (S.comp κ τ).1) t :=
    ((S.comp_contDiff κ).fst.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hd : deriv (fun τ => (S.comp κ τ).1) t = k * e := by
    rw [(S.hasDerivAt_comp_fst κ t).deriv, ed1]
  have hsec : 0 < iteratedDeriv 2 (fun τ => (S.comp κ τ).2.2) t := by
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_comp hV hg, hd]
    simp only [ex, hcrit, zero_mul, add_zero]
    have : 0 < (k * e) ^ 2 := by positivity
    positivity
  refine ⟨κ, t, hdom, ?_, ed3, ?_, ?_, ?_, fun j hj hq => ?_⟩
  · rw [← e1]
    rfl
  · simpa using hsec
  · rw [ed1]
    exact mul_ne_zero hk.ne' he
  · rw [ed1, decide_eq_true_iff]
    exact (mul_pos_iff_of_pos_left hk).symm
  · have hjc : j.1 ∈ S.carrier :=
      S.fst_mem_carrier_of_mem_orientedCarrier (S.jets_subset_orientedCarrier hj)
    have hx : j.1.1 = x₁ := congrArg Prod.fst hq
    have hz : j.1.2.2 = V x₁ := congrArg Prod.snd hq
    have h := hgraph j.1 hjc (by rw [hx, sub_self, abs_zero]; exact hε)
      (by rw [hz, sub_self, abs_zero]; exact hε)
    rw [h, hx, ← e1]

end TangleB
