import Canon.Models.TangleStacking.AmbientMove
import Canon.Models.TangleStacking.SmoothCorner
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A smooth map of `ℝ` onto `ℝ` with positive derivative has a smooth inverse. -/
theorem exists_smooth_inverse {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hd : ∀ x, 0 < deriv r x) (hs : Function.Surjective r) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ x, ψ (r x) = x) ∧
      ∀ x, r (ψ x) = x := by
  have hmono : StrictMono r := strictMono_of_deriv_pos hd
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective r hmono hs
  let f : ℝ ≃ₜ ℝ := e.toHomeomorph
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : ℝ → ℝ) := hr
  have hdiff := differentiable_of_top hr
  refine ⟨f.symm, f.contDiff_symm_deriv (f' := deriv r) (fun x => (hd x).ne')
    (fun x => (hdiff x).hasDerivAt) hf, fun x => f.symm_apply_apply x,
    fun x => f.apply_symm_apply x⟩

/-- A map of `ℝ` that is the identity outside `[a, b]` and continuous is onto. -/
theorem surjective_of_eq_id_outside {r : ℝ → ℝ} (hc : Continuous r) {a b : ℝ} (hab : a ≤ b)
    (hid : ∀ h, h ≤ a ∨ b ≤ h → r h = h) : Function.Surjective r := by
  intro y
  by_cases hy : y ≤ a
  · exact ⟨y, hid y (Or.inl hy)⟩
  by_cases hy' : b ≤ y
  · exact ⟨y, hid y (Or.inr hy')⟩
  push Not at hy hy'
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hc.continuousOn
    (show y ∈ Icc (r a) (r b) by
      rw [hid a (Or.inl le_rfl), hid b (Or.inr le_rfl)]
      exact ⟨hy.le, hy'.le⟩)
  exact ⟨x, hx⟩

/-- The blend `(1 - σ t) h + σ t · r h` of the identity and `r` at time `t`. -/
def blendAt (r : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * h + Real.smoothTransition t * r h

/-- The blend at every time is smooth, with positive derivative, and the identity outside
`[a, b]`; so it has a smooth inverse. -/
theorem exists_inverse_blendAt {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hd : ∀ x, 0 < deriv r x) {a b : ℝ} (hab : a ≤ b) (hid : ∀ h, h ≤ a ∨ b ≤ h → r h = h)
    (t : ℝ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ x, ψ (blendAt r t x) = x) ∧ ∀ x, blendAt r t (ψ x) = x := by
  set sg := Real.smoothTransition t
  have hsg0 : 0 ≤ sg := Real.smoothTransition.nonneg t
  have hsg1 : sg ≤ 1 := Real.smoothTransition.le_one t
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (blendAt r t) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hr)
  have hder : ∀ x, HasDerivAt (blendAt r t) ((1 - sg) * 1 + sg * deriv r x) x := fun x =>
    ((hasDerivAt_id x).const_mul (1 - sg)).add
      (((differentiable_of_top hr) x).hasDerivAt.const_mul sg)
  have hpos : ∀ x, 0 < deriv (blendAt r t) x := fun x => by
    rw [(hder x).deriv]
    have := hd x
    rcases lt_or_eq_of_le hsg1 with h | h
    · nlinarith
    · rw [h]
      linarith
  have hid' : ∀ h, h ≤ a ∨ b ≤ h → blendAt r t h = h := fun h hh => by
    simp only [blendAt, hid h hh]
    ring
  exact exists_smooth_inverse hsm hpos (surjective_of_eq_id_outside hsm.continuous hab hid')

variable (T : RibbonTangle Lab) {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
  (hd : ∀ x, 0 < deriv r x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
  (hid : ∀ h, h ≤ a ∨ b ≤ h → r h = h)

/-- The vertical move `(x, y, h) ↦ (x, y, r h)`. -/
def vertMap (r : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, r p.2.2)

/-- The vertical move by a smooth `r` is smooth. -/
theorem contDiff_vertMap {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vertMap r) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hr.comp contDiff_snd.snd))

include hr hd hab hid in
/-- The inverse of `r`, smooth. -/
theorem exists_inverse_r : ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
    (∀ x, ψ (r x) = x) ∧ ∀ x, r (ψ x) = x :=
  exists_smooth_inverse hr hd (surjective_of_eq_id_outside hr.continuous hab hid)

include hid in
/-- The vertical move is the identity near the two planes. -/
theorem vertMap_fix (p : ℝ × ℝ × ℝ) (hp : p.2.2 < min a (1 - b) ∨ 1 - min a (1 - b) < p.2.2) :
    vertMap r p = p := by
  have h1 := min_le_left a (1 - b)
  have h2 := min_le_right a (1 - b)
  have : p.2.2 ≤ a ∨ b ≤ p.2.2 := by
    rcases hp with hp | hp
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  simp only [vertMap, hid _ this]

/-- `T` moved vertically by `r`. -/
def vertMove : RibbonTangle Lab :=
  moveBy T (vertMap r) (vertMap (exists_inverse_r hr hd hab hid).choose) (contDiff_vertMap hr)
    (contDiff_vertMap (exists_inverse_r hr hd hab hid).choose_spec.1)
    (fun p => by simp [vertMap, (exists_inverse_r hr hd hab hid).choose_spec.2.1])
    (min a (1 - b)) (lt_min ha (by linarith)) (vertMap_fix hid)

/-- `T` moved vertically by `r` is `T` with each height `h` replaced by `r h`. -/
theorem vertMove_toFun (x) :
    (vertMove T hr hd ha hab hb hid).toFun x = vertMap r (T.toFun x) := rfl

/-- `T` moved vertically by `r` is isotopic to `T`, along the blend of the identity and `r`. -/
theorem isotopic_vertMove : T.Isotopic (vertMove T hr hd ha hab hb hid) := by
  have hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  refine isotopic_moveBy T _ _ _ _ _ _ _ _
    (fun q => (q.2.1, q.2.2.1, blendAt r q.1 q.2.2.2)) ?_ (fun t => ?_) (fun p => ?_)
    (fun t p hp => ?_) (fun p => ?_)
  · unfold blendAt
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) =>
        Real.smoothTransition q.1 := hσ.comp contDiff_fst
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.2.2 :=
      contDiff_snd.snd.snd
    have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) => r q.2.2.2 :=
      hr.comp h2
    exact contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
      (((contDiff_const.sub h1).mul h2).add (h1.mul h3)))
  · obtain ⟨ψ, hψ, hψ1, hψ2⟩ := exists_inverse_blendAt hr hd hab hid t
    exact ⟨vertMap ψ, contDiff_vertMap hψ, fun p => by simp [vertMap, hψ1],
      fun p => by simp [vertMap, hψ2]⟩
  · simp [blendAt, Real.smoothTransition.zero]
  · have h1 := min_le_left a (1 - b)
    have h2 := min_le_right a (1 - b)
    have : p.2.2 ≤ a ∨ b ≤ p.2.2 := by
      rcases hp with hp | hp
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    simp only [blendAt, hid _ this]
    ext <;> simp <;> ring
  · simp [blendAt, Real.smoothTransition.one, vertMap]

end TangleStacking
