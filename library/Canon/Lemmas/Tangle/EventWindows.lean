/-
Windows of a hybrid of a family of tangles near an event point: joint smoothness of the hybrid
curves, localisation of the points over a small neighbourhood of the event point, and clean
crossing of small rectangles.
-/
import Canon.Lemmas.Tangle.HybridIsotopy
import Canon.Tangle.DiagramMoves
import Canon.Lemmas.Reidemeister.GenericOpen

/-!
# Windows of a hybrid near an event point

Tools for the local analysis of the events of a generic family of tangles.  The hybrids
`TangleB.hybridCurve F e χ k p` of a smooth family `F` form a family of curves that depends
smoothly on the pair of times `p` and equals the member `F e` at `p = (e, e)`.  Near an event
point the parameters of a hybrid over a small rectangle lie in small windows round the event
parameters, and on each window the hybrid crosses the rectangle cleanly.

## Main results

* `TangleB.contDiff_hybridCurve`, `TangleB.isHybrid_diag`, `TangleB.IsHybrid.mem_carrier_iff`: basic
  facts on hybrids.
* `TangleB.exists_pos_forall_mem_closedBall_imp`: the parameters of `F e` over a small
  neighbourhood of a point of the plane lie in small windows round the parameters over the point.
* `TangleB.exists_forall_eventually_clean_crossing`: clean crossing of small rectangles of a
  suitable shape by all members of a family of plane curves near a regular point of one member.
* `TangleB.isStrandIn_of_injOn_proj`: a window that crosses a rectangle cleanly is a strand.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {F : ℝ → TangleB a c} {e : ℝ} {χ : ℝ × ℝ → ℝ}

/-- The hybrid curves depend smoothly on the pair of times and the parameter. -/
theorem contDiff_hybridCurve (hF : IsSmoothFamily F) (e : ℝ) (hχ : ContDiff ℝ ∞ χ)
    (k : Fin a ⊕ Fin c) :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => hybridCurve F e χ k q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => projCurve F k e q.2 :=
    (hF.contDiff_projCurve k).comp (contDiff_const.prodMk contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ =>
      q.1.1 + (q.1.2 - q.1.1) * χ (projCurve F k e q.2) :=
    (contDiff_fst.comp contDiff_fst).add
      (((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst)).mul (hχ.comp h1))
  exact (hF.contDiff_familyCurve k).comp (h2.prodMk contDiff_snd)

/-- The closed curves of a family take the same value at parameters that differ by an
integer. -/
theorem familyCurve_inr_add_int (F : ℝ → TangleB a c) (j : Fin c) (u τ : ℝ) (m : ℤ) :
    familyCurve F (Sum.inr j) u (τ + m) = familyCurve F (Sum.inr j) u τ :=
  (F u).circle_add_int j τ m

/-- The hybrid closed curves take the same value at parameters that differ by an integer. -/
theorem hybridCurve_inr_add_int (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (j : Fin c)
    (p : ℝ × ℝ) (τ : ℝ) (m : ℤ) :
    hybridCurve F e χ (Sum.inr j) p (τ + m) = hybridCurve F e χ (Sum.inr j) p τ := by
  have h1 : projCurve F (Sum.inr j) e (τ + m) = projCurve F (Sum.inr j) e τ := by
    simp only [projCurve, familyCurve_inr_add_int]
  simp only [hybridCurve, hybridTime, h1, familyCurve_inr_add_int]

/-- The points of a hybrid are the points of its hybrid curves. -/
theorem IsHybrid.mem_carrier_iff {p : ℝ × ℝ} {H : TangleB a c} (hH : IsHybrid F e χ p H)
    {q : ℝ × ℝ × ℝ} :
    q ∈ H.carrier ↔ ∃ k τ, τ ∈ familyDomain k ∧ hybridCurve F e χ k p τ = q := by
  obtain ⟨-, -, harc, hcirc⟩ := hH
  constructor
  · rintro (hq | hq)
    · obtain ⟨i, τ, hτ, rfl⟩ := mem_iUnion.1 hq
      exact ⟨Sum.inl i, τ, hτ, (harc i τ).symm⟩
    · obtain ⟨j, τ, rfl⟩ := mem_iUnion.1 hq
      exact ⟨Sum.inr j, τ, mem_univ _, (hcirc j τ).symm⟩
  · rintro ⟨k, τ, hτ, rfl⟩
    cases k with
    | inl i => exact Or.inl (mem_iUnion.2 ⟨i, τ, hτ, harc i τ⟩)
    | inr j => exact Or.inr (mem_iUnion.2 ⟨j, τ, hcirc j τ⟩)

/-- Clean crossing of a square by a graph: a strictly increasing function `D` that passes from
below `-1` to above `1`, and a function `S` whose increments are at most `κ < 1` times those of
`D` and which is small where `D` is small.  The parameters at which both functions have absolute
value at most `1` form an interval, `D` takes the values `-1` and `1` at its ends, and `S` has
absolute value less than `1` on it. -/
theorem exists_clean_crossing_aux {D S : ℝ → ℝ} {a b κ τ₀ : ℝ}
    (hD : ContinuousOn D (Icc a b)) (hmono : StrictMonoOn D (Icc a b))
    (hκ0 : 0 ≤ κ)
    (hS : ∀ τ₁ ∈ Icc a b, ∀ τ₂ ∈ Icc a b, |S τ₂ - S τ₁| ≤ κ * |D τ₂ - D τ₁|)
    (ha : D a < -1) (hb : 1 < D b) (hτ₀ : τ₀ ∈ Icc a b)
    (h0 : |S τ₀| + κ * |D τ₀| < 1 - κ) :
    ∃ τm τp, a < τm ∧ τm < τp ∧ τp < b ∧ D τm = -1 ∧ D τp = 1 ∧
      (∀ τ ∈ Icc a b, (|D τ| ≤ 1 ∧ |S τ| ≤ 1) ↔ τ ∈ Icc τm τp) ∧
      (∀ τ ∈ Icc τm τp, |S τ| < 1) ∧ ∀ τ ∈ Ioo τm τp, |D τ| < 1 := by
  have hab : a ≤ b := hτ₀.1.trans hτ₀.2
  obtain ⟨τm, hτm, hDm⟩ : (-1 : ℝ) ∈ D '' Ioo a b :=
    intermediate_value_Ioo hab hD ⟨ha, by linarith⟩
  obtain ⟨τp, hτp, hDp⟩ : (1 : ℝ) ∈ D '' Ioo a b :=
    intermediate_value_Ioo hab hD ⟨by linarith, hb⟩
  have hm : τm ∈ Icc a b := Ioo_subset_Icc_self hτm
  have hp : τp ∈ Icc a b := Ioo_subset_Icc_self hτp
  have hlt : τm < τp := (hmono.lt_iff_lt hm hp).1 (by rw [hDm, hDp]; norm_num)
  have hsub : Icc τm τp ⊆ Icc a b := Icc_subset_Icc hτm.1.le hτp.2.le
  have hDiff : ∀ τ ∈ Icc a b, |D τ| ≤ 1 ↔ τ ∈ Icc τm τp := by
    intro τ hτ
    rw [abs_le, mem_Icc, ← hmono.le_iff_le hm hτ, ← hmono.le_iff_le hτ hp, hDm, hDp]
  have hSlt : ∀ τ ∈ Icc τm τp, |S τ| < 1 := by
    intro τ hτ
    have h1 := hS τ₀ hτ₀ τ (hsub hτ)
    have h2 : |D τ| ≤ 1 := (hDiff τ (hsub hτ)).2 hτ
    have h3 : |D τ - D τ₀| ≤ |D τ| + |D τ₀| := abs_sub _ _
    have h4 : |S τ| ≤ |S τ₀| + |S τ - S τ₀| := by
      have := abs_add_le (S τ₀) (S τ - S τ₀)
      rwa [add_sub_cancel] at this
    nlinarith [abs_nonneg (D τ₀), abs_nonneg (D τ)]
  refine ⟨τm, τp, hτm.1, hlt, hτp.2, hDm, hDp, fun τ hτ => ?_, hSlt, fun τ hτ => ?_⟩
  · exact ⟨fun h => (hDiff τ hτ).1 h.1, fun h => ⟨(hDiff τ hτ).2 h, (hSlt τ h).le⟩⟩
  · have hτ' : τ ∈ Icc a b := hsub (Ioo_subset_Icc_self hτ)
    rw [abs_lt, ← hDm, ← hDp]
    exact ⟨(hmono.lt_iff_lt hm hτ').2 hτ.1, (hmono.lt_iff_lt hτ' hp).2 hτ.2⟩

/-- Membership in a rectangle centred at `x₀`. -/
theorem mem_rect_sub_add {x₀ q : ℝ × ℝ} {r₁ r₂ : ℝ} :
    q ∈ rect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂)) ↔ |q.1 - x₀.1| ≤ r₁ ∧ |q.2 - x₀.2| ≤ r₂ := by
  simp only [rect, mem_prod, mem_Icc, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Membership in an open rectangle centred at `x₀`. -/
theorem mem_openRect_sub_add {x₀ q : ℝ × ℝ} {r₁ r₂ : ℝ} :
    q ∈ openRect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂)) ↔ |q.1 - x₀.1| < r₁ ∧ |q.2 - x₀.2| < r₂ := by
  simp only [openRect, mem_prod, mem_Ioo, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Clean crossing of a rectangle by a plane curve whose first coordinate dominates: on the
window `[a, b]` the velocity satisfies `|z'| * r₁ < κ * r₂ * |x'|` with `κ < 1`, the first
coordinate runs monotonically from one side of the rectangle to the other, and the curve is
close to the centre at one parameter.  Then the curve is injective on the window, and the
parameters of the window at which it lies in the closed rectangle form an interval whose interior
is carried into the open rectangle and whose ends are carried to the boundary. -/
theorem exists_clean_crossing_fst {γ : ℝ → ℝ × ℝ} (hγ : Differentiable ℝ γ) {x₀ : ℝ × ℝ}
    {a b τ₀ r₁ r₂ κ sgn : ℝ} (hsgn : |sgn| = 1) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hκ0 : 0 ≤ κ)
    (hτ₀ : τ₀ ∈ Icc a b)
    (hdom : ∀ τ ∈ Icc a b, |(deriv γ τ).2| * r₁ < κ * r₂ * (sgn * (deriv γ τ).1))
    (ha : sgn * ((γ a).1 - x₀.1) < -r₁) (hb : r₁ < sgn * ((γ b).1 - x₀.1))
    (h0 : |(γ τ₀).2 - x₀.2| / r₂ + κ * (|sgn * ((γ τ₀).1 - x₀.1)| / r₁) < 1 - κ) :
    InjOn γ (Icc a b) ∧ ∃ τm τp, a < τm ∧ τm < τp ∧ τp < b ∧
      (∀ τ ∈ Icc a b, γ τ ∈ rect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂)) ↔ τ ∈ Icc τm τp) ∧
      (∀ τ ∈ Ioo τm τp, γ τ ∈ openRect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂))) ∧
      γ τm ∉ openRect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂)) ∧
      γ τp ∉ openRect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂)) := by
  have hx : ∀ τ, HasDerivAt (fun τ => (γ τ).1) (deriv γ τ).1 τ := fun τ =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hγ τ).hasDerivAt
  have hz : ∀ τ, HasDerivAt (fun τ => (γ τ).2) (deriv γ τ).2 τ := fun τ =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hγ τ).hasDerivAt
  set X : ℝ → ℝ := fun τ => sgn * ((γ τ).1 - x₀.1) with hXdef
  set Z : ℝ → ℝ := fun τ => (γ τ).2 - x₀.2 with hZdef
  have hX : ∀ τ, HasDerivAt X (sgn * (deriv γ τ).1) τ := fun τ =>
    ((hx τ).sub_const x₀.1).const_mul sgn
  have hZ : ∀ τ, HasDerivAt Z (deriv γ τ).2 τ := fun τ => (hz τ).sub_const x₀.2
  have hXpos : ∀ τ ∈ Icc a b, 0 < sgn * (deriv γ τ).1 := by
    intro τ hτ
    have h1 := hdom τ hτ
    have h2 : 0 ≤ |(deriv γ τ).2| * r₁ := by positivity
    have h3 : 0 < κ * r₂ * (sgn * (deriv γ τ).1) := lt_of_le_of_lt h2 h1
    have h4 : 0 ≤ κ * r₂ := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have hXmono : StrictMonoOn X (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun τ _ => (hX τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
    rw [(hX τ).deriv]
    exact hXpos τ (interior_subset hτ)
  have hplus : MonotoneOn (fun τ => κ * r₂ * X τ + r₁ * Z τ) (Icc a b) := by
    have hd : ∀ τ, HasDerivAt (fun τ => κ * r₂ * X τ + r₁ * Z τ)
        (κ * r₂ * (sgn * (deriv γ τ).1) + r₁ * (deriv γ τ).2) τ := fun τ =>
      ((hX τ).const_mul _).add ((hZ τ).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hd τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(hd τ).deriv]
    have h1 := hdom τ (interior_subset hτ)
    have h2 := neg_abs_le (deriv γ τ).2
    nlinarith
  have hminus : MonotoneOn (fun τ => κ * r₂ * X τ - r₁ * Z τ) (Icc a b) := by
    have hd : ∀ τ, HasDerivAt (fun τ => κ * r₂ * X τ - r₁ * Z τ)
        (κ * r₂ * (sgn * (deriv γ τ).1) - r₁ * (deriv γ τ).2) τ := fun τ =>
      ((hX τ).const_mul _).sub ((hZ τ).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hd τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(hd τ).deriv]
    have h1 := hdom τ (interior_subset hτ)
    have h2 := le_abs_self (deriv γ τ).2
    nlinarith
  -- increments of `Z` are dominated by those of `X`
  have hle : ∀ τ₁ ∈ Icc a b, ∀ τ₂ ∈ Icc a b, τ₁ ≤ τ₂ →
      r₁ * |Z τ₂ - Z τ₁| ≤ κ * r₂ * |X τ₂ - X τ₁| := by
    intro τ₁ h₁ τ₂ h₂ h12
    have hp := hplus h₁ h₂ h12
    have hm := hminus h₁ h₂ h12
    have hXle : X τ₁ ≤ X τ₂ := hXmono.monotoneOn h₁ h₂ h12
    simp only at hp hm
    rw [abs_of_nonneg (sub_nonneg.2 hXle), ← abs_of_pos hr₁, ← abs_mul, abs_le]
    constructor <;> nlinarith
  have hS : ∀ τ₁ ∈ Icc a b, ∀ τ₂ ∈ Icc a b,
      |Z τ₂ / r₂ - Z τ₁ / r₂| ≤ κ * |X τ₂ / r₁ - X τ₁ / r₁| := by
    intro τ₁ h₁ τ₂ h₂
    have key : r₁ * |Z τ₂ - Z τ₁| ≤ κ * r₂ * |X τ₂ - X τ₁| := by
      rcases le_total τ₁ τ₂ with h12 | h12
      · exact hle τ₁ h₁ τ₂ h₂ h12
      · have := hle τ₂ h₂ τ₁ h₁ h12
        rwa [abs_sub_comm (Z τ₁), abs_sub_comm (X τ₁)] at this
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hr₁, abs_of_pos hr₂,
      div_le_iff₀ hr₂]
    have h5 : κ * (|X τ₂ - X τ₁| / r₁) * r₂ = κ * r₂ * |X τ₂ - X τ₁| / r₁ := by ring
    rw [h5, le_div_iff₀ hr₁]
    linarith
  obtain ⟨τm, τp, h1, h2, h3, hDm, hDp, hiff, hSlt, hDlt⟩ :=
    exists_clean_crossing_aux (D := fun τ => X τ / r₁) (S := fun τ => Z τ / r₂) (κ := κ)
      (τ₀ := τ₀)
      (fun τ _ => ((hX τ).continuousAt.div_const r₁).continuousWithinAt)
      (fun τ₁ h₁ τ₂ h₂ h12 => div_lt_div_of_pos_right (hXmono h₁ h₂ h12) hr₁) hκ0 hS
      (by simp only [hXdef]; rw [div_lt_iff₀ hr₁]; linarith)
      (by simp only [hXdef]; rw [lt_div_iff₀ hr₁]; linarith) hτ₀
      (by simp only [hXdef, hZdef]; rw [abs_div, abs_div, abs_of_pos hr₁, abs_of_pos hr₂]
          exact h0)
  have habs : ∀ τ, |X τ / r₁| ≤ 1 ↔ |(γ τ).1 - x₀.1| ≤ r₁ := fun τ => by
    rw [abs_div, abs_of_pos hr₁, div_le_one hr₁, hXdef, abs_mul, hsgn, one_mul]
  have habs' : ∀ τ, |X τ / r₁| < 1 ↔ |(γ τ).1 - x₀.1| < r₁ := fun τ => by
    rw [abs_div, abs_of_pos hr₁, div_lt_one hr₁, hXdef, abs_mul, hsgn, one_mul]
  have habsZ : ∀ τ, |Z τ / r₂| ≤ 1 ↔ |(γ τ).2 - x₀.2| ≤ r₂ := fun τ => by
    rw [abs_div, abs_of_pos hr₂, div_le_one hr₂]
  have habsZ' : ∀ τ, |Z τ / r₂| < 1 ↔ |(γ τ).2 - x₀.2| < r₂ := fun τ => by
    rw [abs_div, abs_of_pos hr₂, div_lt_one hr₂]
  have hsub : Icc τm τp ⊆ Icc a b := Icc_subset_Icc h1.le h3.le
  refine ⟨fun τ₁ h₁ τ₂ h₂ heq => hXmono.injOn h₁ h₂ (by simp only [hXdef, heq]),
    τm, τp, h1, h2, h3, fun τ hτ => ?_, fun τ hτ => ?_, ?_, ?_⟩
  · rw [mem_rect_sub_add, ← habs, ← habsZ]
    exact hiff τ hτ
  · rw [mem_openRect_sub_add, ← habs', ← habsZ']
    exact ⟨hDlt τ hτ, hSlt τ (Ioo_subset_Icc_self hτ)⟩
  · rw [mem_openRect_sub_add, ← habs']
    intro h
    have h5 : X τm / r₁ = -1 := hDm
    rw [h5] at h
    norm_num at h
  · rw [mem_openRect_sub_add, ← habs']
    intro h
    have h5 : X τp / r₁ = 1 := hDp
    rw [h5] at h
    norm_num at h

/-- An open condition that holds along a compact set of parameters for one member of a
continuous family holds along it for all nearby members. -/
theorem eventually_forall_mem_of_isOpen {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {G : X × Y → Z} (hG : Continuous G) {U : Set Z} (hU : IsOpen U)
    {K : Set Y} (hK : IsCompact K) {p₀ : X} (h : ∀ y ∈ K, G (p₀, y) ∈ U) :
    ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, G (p, y) ∈ U :=
  hK.eventually_forall_of_forall_eventually fun y hy =>
    hG.continuousAt.preimage_mem_nhds (hU.mem_nhds (h y hy))

/-- Clean crossing of small rectangles by the members of a family of plane curves near a regular
point of one member, when the first coordinate of the velocity dominates there: `|z'| < lam * |x'|`
for the rectangles with sides in the ratio `1 : lam`. -/
theorem exists_forall_eventually_clean_crossing_fst {X : Type*} [TopologicalSpace X]
    {g₀ : ℝ → ℝ × ℝ} (hg₀ : ContDiff ℝ 1 g₀) {τ₀ lam : ℝ} (hlam : 0 < lam)
    (hv : |(deriv g₀ τ₀).2| < lam * |(deriv g₀ τ₀).1|) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ∀ (G : X × ℝ → ℝ × ℝ) (p₀ : X), Continuous G →
        (∀ p, Differentiable ℝ fun τ => G (p, τ)) →
        Continuous (fun z : X × ℝ => deriv (fun τ => G (z.1, τ)) z.2) →
        (∀ τ, G (p₀, τ) = g₀ τ) →
        ∀ᶠ p in 𝓝 p₀, InjOn (fun τ => G (p, τ)) (Icc (τ₀ - w) (τ₀ + w)) ∧
          ∃ τm τp, τ₀ - w < τm ∧ τm < τp ∧ τp < τ₀ + w ∧
            (∀ τ ∈ Icc (τ₀ - w) (τ₀ + w),
              G (p, τ) ∈ rect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) ↔
                τ ∈ Icc τm τp) ∧
            (∀ τ ∈ Ioo τm τp,
              G (p, τ) ∈ openRect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r))) ∧
            G (p, τm) ∉ openRect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) ∧
            G (p, τp) ∉ openRect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) := by
  set v := deriv g₀ τ₀ with hvdef
  have hv1 : 0 < |v.1| := by
    by_contra h
    have h1 : |v.1| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
    rw [h1, mul_zero] at hv
    exact absurd hv (not_lt.2 (abs_nonneg _))
  obtain ⟨sgn, hsgn, hsv⟩ : ∃ sgn : ℝ, |sgn| = 1 ∧ sgn * v.1 = |v.1| := by
    rcases lt_or_ge 0 v.1 with h | h
    · exact ⟨1, by simp, by rw [one_mul, abs_of_pos h]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  set κ : ℝ := (lam * |v.1| + |v.2|) / (2 * (lam * |v.1|)) with hκdef
  have hden : 0 < 2 * (lam * |v.1|) := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ < 1 := by
    rw [hκdef, div_lt_one hden]
    linarith
  have hκv : |v.2| < κ * lam * (sgn * v.1) := by
    rw [hsv, hκdef]
    have h1 : (lam * |v.1| + |v.2|) / (2 * (lam * |v.1|)) * lam * |v.1| =
        (lam * |v.1| + |v.2|) / 2 := by
      field_simp
    rw [h1]
    linarith
  have hcd : Continuous (deriv g₀) := hg₀.continuous_deriv le_rfl
  have hg₀d : Differentiable ℝ g₀ := hg₀.differentiable (by norm_num)
  -- the static window
  have hUo : IsOpen {τ : ℝ | |(deriv g₀ τ).2| < κ * lam * (sgn * (deriv g₀ τ).1)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo τ₀ hκv
  refine ⟨ε / 2, by positivity, fun w hw hwε => ?_⟩
  have hW : ∀ τ ∈ Icc (τ₀ - w) (τ₀ + w), |(deriv g₀ τ).2| < κ * lam * (sgn * (deriv g₀ τ).1) := by
    intro τ hτ
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2]
  have hx : ∀ τ, HasDerivAt (fun τ => sgn * ((g₀ τ).1 - (g₀ τ₀).1)) (sgn * (deriv g₀ τ).1) τ :=
    fun τ => (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ
      (hg₀d τ).hasDerivAt).sub_const _).const_mul sgn
  have hmono : StrictMonoOn (fun τ => sgn * ((g₀ τ).1 - (g₀ τ₀).1)) (Icc (τ₀ - w) (τ₀ + w)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun τ _ => (hx τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
    rw [(hx τ).deriv]
    have h1 := hW τ (interior_subset hτ)
    have h2 : 0 ≤ κ * lam := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [abs_nonneg (deriv g₀ τ).2]
  have hτ₀W : τ₀ ∈ Icc (τ₀ - w) (τ₀ + w) := ⟨by linarith, by linarith⟩
  have hleft : sgn * ((g₀ (τ₀ - w)).1 - (g₀ τ₀).1) < 0 := by
    have := hmono ⟨le_rfl, by linarith⟩ hτ₀W (by linarith : τ₀ - w < τ₀)
    simpa using this
  have hright : 0 < sgn * ((g₀ (τ₀ + w)).1 - (g₀ τ₀).1) := by
    have := hmono hτ₀W ⟨by linarith, le_rfl⟩ (by linarith : τ₀ < τ₀ + w)
    simpa using this
  refine ⟨min (-(sgn * ((g₀ (τ₀ - w)).1 - (g₀ τ₀).1))) (sgn * ((g₀ (τ₀ + w)).1 - (g₀ τ₀).1)) / 2,
    by have := lt_min (neg_pos.2 hleft) hright; positivity, fun r hr hr₀ G p₀ hG hGd hGc hG₀ => ?_⟩
  have hr1 : 2 * r ≤ -(sgn * ((g₀ (τ₀ - w)).1 - (g₀ τ₀).1)) := by
    have := min_le_left (-(sgn * ((g₀ (τ₀ - w)).1 - (g₀ τ₀).1)))
      (sgn * ((g₀ (τ₀ + w)).1 - (g₀ τ₀).1))
    linarith
  have hr2 : 2 * r ≤ sgn * ((g₀ (τ₀ + w)).1 - (g₀ τ₀).1) := by
    have := min_le_right (-(sgn * ((g₀ (τ₀ - w)).1 - (g₀ τ₀).1)))
      (sgn * ((g₀ (τ₀ + w)).1 - (g₀ τ₀).1))
    linarith
  have hderiv₀ : ∀ τ, deriv (fun τ => G (p₀, τ)) τ = deriv g₀ τ := fun τ => by
    have : (fun τ => G (p₀, τ)) = g₀ := funext hG₀
    rw [this]
  -- the dominance persists
  have hE2 : ∀ᶠ p in 𝓝 p₀, ∀ τ ∈ Icc (τ₀ - w) (τ₀ + w),
      (fun z : X × ℝ => deriv (fun τ => G (z.1, τ)) z.2) (p, τ) ∈
        {u : ℝ × ℝ | |u.2| < κ * lam * (sgn * u.1)} :=
    eventually_forall_mem_of_isOpen hGc (isOpen_lt (by fun_prop) (by fun_prop)) isCompact_Icc
      fun τ hτ => by
        change |(deriv (fun τ => G (p₀, τ)) τ).2| <
          κ * lam * (sgn * (deriv (fun τ => G (p₀, τ)) τ).1)
        rw [hderiv₀]
        exact hW τ hτ
  have hcont : ∀ τ₁ : ℝ, Continuous fun p : X => G (p, τ₁) := fun τ₁ =>
    hG.comp (continuous_id.prodMk continuous_const)
  have hE3 : ∀ᶠ p in 𝓝 p₀, sgn * ((G (p, τ₀ - w)).1 - (g₀ τ₀).1) < -r := by
    have hc : Continuous fun p : X => sgn * ((G (p, τ₀ - w)).1 - (g₀ τ₀).1) := by
      have := hcont (τ₀ - w)
      fun_prop
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [hG₀]
    linarith
  have hE3' : ∀ᶠ p in 𝓝 p₀, r < sgn * ((G (p, τ₀ + w)).1 - (g₀ τ₀).1) := by
    have hc : Continuous fun p : X => sgn * ((G (p, τ₀ + w)).1 - (g₀ τ₀).1) := by
      have := hcont (τ₀ + w)
      fun_prop
    refine continuousAt_const.eventually_lt hc.continuousAt ?_
    rw [hG₀]
    linarith
  have hE4 : ∀ᶠ p in 𝓝 p₀, |(G (p, τ₀)).2 - (g₀ τ₀).2| / (lam * r) +
      κ * (|sgn * ((G (p, τ₀)).1 - (g₀ τ₀).1)| / r) < 1 - κ := by
    have hc : Continuous fun p : X => |(G (p, τ₀)).2 - (g₀ τ₀).2| / (lam * r) +
        κ * (|sgn * ((G (p, τ₀)).1 - (g₀ τ₀).1)| / r) := by
      have := hcont τ₀
      fun_prop
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [hG₀]
    simp only [sub_self, abs_zero, zero_div, mul_zero, add_zero]
    linarith
  filter_upwards [hE2, hE3, hE3', hE4] with p h2 h3 h3' h4
  exact exists_clean_crossing_fst (hGd p) hsgn hr (mul_pos hlam hr) hκ0 hτ₀W
    (fun τ hτ => by
      have h5 : |(deriv (fun τ => G (p, τ)) τ).2| <
          κ * lam * (sgn * (deriv (fun τ => G (p, τ)) τ).1) := h2 τ hτ
      nlinarith) h3 h3' h4

/-- The derivative of a plane curve with its coordinates exchanged. -/
theorem hasDerivAt_swap {f : ℝ → ℝ × ℝ} {τ : ℝ} (hf : DifferentiableAt ℝ f τ) :
    HasDerivAt (fun τ => (f τ).swap) (deriv f τ).swap τ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hf.hasDerivAt).prodMk
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hf.hasDerivAt)

/-- Clean crossing of small rectangles by the members of a family of plane curves near a regular
point of one member.  Let `g₀` be a plane curve whose velocity `v` at `τ₀` is not along a
diagonal of the rectangles with sides in the ratio `1 : lam`, that is `|v.2| ≠ lam * |v.1|`.  Then
for every small window round `τ₀`, every small rectangle of this shape centred at `g₀ τ₀`, and
every family of curves `G (p, ·)` that is continuous together with its velocity and equal to `g₀`
at `p₀`: for `p` near `p₀` the curve `G (p, ·)` is injective on the window, and the parameters of
the window at which it lies in the closed rectangle form an interval whose interior is carried
into the open rectangle and whose ends are carried to the boundary. -/
theorem exists_forall_eventually_clean_crossing {X : Type*} [TopologicalSpace X]
    {g₀ : ℝ → ℝ × ℝ} (hg₀ : ContDiff ℝ 1 g₀) {τ₀ lam : ℝ} (hlam : 0 < lam)
    (hv : |(deriv g₀ τ₀).2| ≠ lam * |(deriv g₀ τ₀).1|) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ∀ (G : X × ℝ → ℝ × ℝ) (p₀ : X), Continuous G →
        (∀ p, Differentiable ℝ fun τ => G (p, τ)) →
        Continuous (fun z : X × ℝ => deriv (fun τ => G (z.1, τ)) z.2) →
        (∀ τ, G (p₀, τ) = g₀ τ) →
        ∀ᶠ p in 𝓝 p₀, InjOn (fun τ => G (p, τ)) (Icc (τ₀ - w) (τ₀ + w)) ∧
          ∃ τm τp, τ₀ - w < τm ∧ τm < τp ∧ τp < τ₀ + w ∧
            (∀ τ ∈ Icc (τ₀ - w) (τ₀ + w),
              G (p, τ) ∈ rect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) ↔
                τ ∈ Icc τm τp) ∧
            (∀ τ ∈ Ioo τm τp,
              G (p, τ) ∈ openRect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r))) ∧
            G (p, τm) ∉ openRect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) ∧
            G (p, τp) ∉ openRect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact exists_forall_eventually_clean_crossing_fst hg₀ hlam hlt
  · have hg₀d : Differentiable ℝ g₀ := hg₀.differentiable (by norm_num)
    have hg₀' : ContDiff ℝ 1 fun τ => (g₀ τ).swap :=
      (contDiff_snd.comp hg₀).prodMk (contDiff_fst.comp hg₀)
    have hd' : deriv (fun τ => (g₀ τ).swap) τ₀ = (deriv g₀ τ₀).swap :=
      (hasDerivAt_swap (hg₀d τ₀)).deriv
    have hv' : |(deriv (fun τ => (g₀ τ).swap) τ₀).2| <
        lam⁻¹ * |(deriv (fun τ => (g₀ τ).swap) τ₀).1| := by
      rw [hd', Prod.snd_swap, Prod.fst_swap, lt_inv_mul_iff₀ hlam]
      exact hgt
    obtain ⟨w₀, hw₀, H⟩ := exists_forall_eventually_clean_crossing_fst (X := X) hg₀'
      (inv_pos.2 hlam) hv'
    refine ⟨w₀, hw₀, fun w hw hww => ?_⟩
    obtain ⟨r₀, hr₀, H2⟩ := H w hw hww
    refine ⟨r₀ / lam, div_pos hr₀ hlam, fun r hr hrr G p₀ hG hGd hGc hG₀ => ?_⟩
    have hrect : ∀ q : ℝ × ℝ,
        q.swap ∈ rect ((g₀ τ₀).swap - (lam * r, lam⁻¹ * (lam * r)))
          ((g₀ τ₀).swap + (lam * r, lam⁻¹ * (lam * r))) ↔
        q ∈ rect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) := fun q => by
      rw [mem_rect_sub_add, mem_rect_sub_add, inv_mul_cancel_left₀ hlam.ne']
      exact and_comm
    have hopen : ∀ q : ℝ × ℝ,
        q.swap ∈ openRect ((g₀ τ₀).swap - (lam * r, lam⁻¹ * (lam * r)))
          ((g₀ τ₀).swap + (lam * r, lam⁻¹ * (lam * r))) ↔
        q ∈ openRect (g₀ τ₀ - (r, lam * r)) (g₀ τ₀ + (r, lam * r)) := fun q => by
      rw [mem_openRect_sub_add, mem_openRect_sub_add, inv_mul_cancel_left₀ hlam.ne']
      exact and_comm
    have hGc' : Continuous fun z : X × ℝ => deriv (fun τ => (G (z.1, τ)).swap) z.2 := by
      have : (fun z : X × ℝ => deriv (fun τ => (G (z.1, τ)).swap) z.2) =
          fun z => (deriv (fun τ => G (z.1, τ)) z.2).swap :=
        funext fun z => (hasDerivAt_swap (hGd z.1 z.2)).deriv
      rw [this]
      exact continuous_swap.comp hGc
    have key := H2 (lam * r) (mul_pos hlam hr) (by rwa [le_div_iff₀' hlam] at hrr)
      (fun z => (G z).swap) p₀ (continuous_swap.comp hG)
      (fun p τ => (hasDerivAt_swap (hGd p τ)).differentiableAt) hGc'
      (fun τ => by rw [hG₀])
    filter_upwards [key] with p hp
    obtain ⟨hinj, τm, τp, h1, h2, h3, hiff, hint, hm, hpp⟩ := hp
    refine ⟨fun τ₁ h₁ τ₂ h₂ heq => hinj h₁ h₂ (by simp only [heq]), τm, τp, h1, h2, h3,
      fun τ hτ => ?_, fun τ hτ => ?_, ?_, ?_⟩
    · rw [← hrect]
      exact hiff τ hτ
    · rw [← hopen]
      exact hint τ hτ
    · rw [← hopen]
      exact hm
    · rw [← hopen]
      exact hpp

/-- Two points of the curves of a member of a family coincide only for the same component, and
for parameters that are equal, for an arc, or differ by an integer, for a closed curve. -/
theorem familyCurve_eq_imp (F : ℝ → TangleB a c) (u : ℝ) {k k' : Fin a ⊕ Fin c} {τ τ' : ℝ}
    (hτ : τ ∈ familyDomain k) (hτ' : τ' ∈ familyDomain k')
    (h : familyCurve F k u τ = familyCurve F k' u τ') :
    k = k' ∧ ∃ m : ℤ, (k.isLeft → m = 0) ∧ τ = τ' + m := by
  cases k with
  | inl i =>
    cases k' with
    | inl i' =>
      obtain ⟨h1, h2⟩ := (F u).arc_injective i i' τ hτ τ' hτ' h
      exact ⟨by rw [h1], 0, fun _ => rfl, by simp [h2]⟩
    | inr j => exact absurd h ((F u).arc_ne_circle i j τ hτ τ')
  | inr j =>
    cases k' with
    | inl i => exact absurd h.symm ((F u).arc_ne_circle i j τ' hτ' τ)
    | inr j' =>
      obtain ⟨h1, n, h2⟩ := (F u).circle_eq_imp h
      exact ⟨by rw [h1], n, by simp, by linarith⟩

/-- Localisation at a point of the plane.  If the parameters `t l` of the components `k l` are,
up to integers for closed curves, the only parameters at which the member `F e` lies over the
point `x₀`, then the parameters at which `F e` lies over a small neighbourhood of `x₀` are close
to these, up to integers for closed curves. -/
theorem exists_pos_forall_mem_closedBall_imp {ι : Type*} (hF : IsSmoothFamily F) (e : ℝ)
    {x₀ : ℝ × ℝ} (k : ι → Fin a ⊕ Fin c) (t : ι → ℝ)
    (hx : ∀ k' τ', τ' ∈ familyDomain k' → projCurve F k' e τ' = x₀ →
      ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ τ' = t l + m)
    {w : ℝ} (hw : 0 < w) :
    ∃ r > 0, ∀ k' τ', τ' ∈ familyDomain k' → projCurve F k' e τ' ∈ Metric.closedBall x₀ r →
      ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ' - m - t l| < w := by
  -- the parameters of `[0, 1]` away from the windows
  let B : Fin a ⊕ Fin c → Set ℝ := fun k' => Icc (0 : ℝ) 1 ∩
    ⋂ (l : ι) (_ : k' = k l) (m : ℤ) (_ : k'.isLeft → m = 0), {τ : ℝ | w ≤ |τ - m - t l|}
  have hBc : ∀ k', IsCompact (B k') := fun k' =>
    isCompact_Icc.inter_right (isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_iInter fun m => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop))
  have hcont : ∀ k', Continuous (projCurve F k' e) := fun k' =>
    (hF.contDiff_projCurve k').continuous.comp (continuous_const.prodMk continuous_id)
  have hdom : ∀ k' : Fin a ⊕ Fin c, Icc (0 : ℝ) 1 ⊆ familyDomain k' := by
    intro k' τ hτ
    cases k' with
    | inl i => exact hτ
    | inr j => exact mem_univ τ
  let C : Set (ℝ × ℝ) := ⋃ k', projCurve F k' e '' B k'
  have hC : IsCompact C := isCompact_iUnion fun k' => (hBc k').image (hcont k')
  have hx₀ : x₀ ∉ C := by
    intro hmem
    obtain ⟨k', τ, hτ, heq⟩ := mem_iUnion.1 hmem
    obtain ⟨l, hl, m, hm, hτm⟩ := hx k' τ (hdom k' hτ.1) heq
    have h1 := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hτ.2 l) hl) m) hm
    have h2 : w ≤ |τ - m - t l| := h1
    rw [hτm] at h2
    have h3 : t l + (m : ℝ) - m - t l = 0 := by ring
    rw [h3, abs_zero] at h2
    linarith
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl x₀ hx₀
  have hkey : ∀ k', ∀ τ ∈ Icc (0 : ℝ) 1, projCurve F k' e τ ∈ Metric.closedBall x₀ (r' / 2) →
      ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ - m - t l| < w := by
    intro k' τ hτ hmem
    have h1 : projCurve F k' e τ ∈ Cᶜ :=
      hball (Metric.closedBall_subset_ball (by linarith) hmem)
    have h2 : τ ∉ B k' := fun h => h1 (mem_iUnion.2 ⟨k', τ, h, rfl⟩)
    by_contra hcon
    push Not at hcon
    refine h2 ⟨hτ, ?_⟩
    simp only [mem_iInter]
    intro l hl m hm
    exact hcon l hl m hm
  refine ⟨r' / 2, by positivity, fun k' τ' hτ' hmem => ?_⟩
  cases k' with
  | inl i => exact hkey (Sum.inl i) τ' hτ' hmem
  | inr j =>
    have h3 : projCurve F (Sum.inr j) e τ' = projCurve F (Sum.inr j) e (Int.fract τ') := by
      conv_lhs => rw [← Int.fract_add_floor τ']
      simp only [projCurve, familyCurve_inr_add_int]
    rw [h3] at hmem
    obtain ⟨l, hl, m, -, hm⟩ := hkey (Sum.inr j) (Int.fract τ')
      ⟨Int.fract_nonneg τ', (Int.fract_lt_one τ').le⟩ hmem
    refine ⟨l, hl, m + ⌊τ'⌋, by simp, ?_⟩
    have h4 : τ' - ((m + ⌊τ'⌋ : ℤ) : ℝ) - t l = Int.fract τ' - m - t l := by
      rw [Int.fract]
      push_cast
      ring
    rw [h4]
    exact hm

/-- The image of the unit interval under the affine reparametrisation of a window. -/
theorem image_window_eq {α : Type*} (C : ℝ → α) {τm τp : ℝ} (h : τm < τp) :
    (fun u => C (τm + u * (τp - τm))) '' Icc 0 1 = C '' Icc τm τp := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨τm + u * (τp - τm), ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    have hpos : 0 < τp - τm := by linarith
    refine ⟨(τ - τm) / (τp - τm), ⟨div_nonneg (by linarith [hτ.1]) hpos.le, ?_⟩, ?_⟩
    · rw [div_le_one hpos]
      linarith [hτ.2]
    · simp only
      congr 1
      field_simp
      ring

/-- A window of a curve that crosses a rectangle cleanly and is injective in projection is a
strand across the rectangle, after an affine change of the parameter, with injective
projection. -/
theorem isStrandIn_of_injOn_proj {C : ℝ → ℝ × ℝ × ℝ} (hC : Continuous C) {a b : ℝ × ℝ} {τm τp : ℝ}
    (h : τm < τp) (hinj : InjOn (fun τ => proj (C τ)) (Icc τm τp))
    (hint : ∀ τ ∈ Ioo τm τp, proj (C τ) ∈ openRect a b)
    (hm : proj (C τm) ∈ rect a b \ openRect a b) (hp : proj (C τp) ∈ rect a b \ openRect a b) :
    IsStrandIn a b (fun u => C (τm + u * (τp - τm))) ∧
      InjOn (proj ∘ fun u => C (τm + u * (τp - τm))) (Icc 0 1) := by
  have hpos : 0 < τp - τm := by linarith
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, τm + u * (τp - τm) ∈ Icc τm τp := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hinj' : InjOn (proj ∘ fun u => C (τm + u * (τp - τm))) (Icc 0 1) := by
    intro u hu u' hu' heq
    have h1 := hinj (hmem u hu) (hmem u' hu') heq
    have h2 : u * (τp - τm) = u' * (τp - τm) := by linarith
    exact mul_right_cancel₀ hpos.ne' h2
  refine ⟨⟨(hC.comp (by fun_prop)).continuousOn, fun u hu u' hu' heq => hinj' hu hu' ?_,
    fun u hu => hint _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_, ?_⟩, hinj'⟩
  · simp only [Function.comp_apply, heq]
  · simpa using hm
  · have h1 : τm + 1 * (τp - τm) = τp := by ring
    simp only [h1]
    exact hp

end TangleB
