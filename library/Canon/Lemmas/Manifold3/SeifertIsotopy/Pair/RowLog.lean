/-
Counting crossings with the slits between the marked points by logarithms.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The slits between the marked points

The plane less the centres of the unit squares is cut along the slits
`[1 / 2 + 2 j, 3 / 2 + 2 j]` at the heights `k + 1 / 2`. The crossings of a path with the slits
are counted by a local cocycle, and those with the slits of one row are read off from a continuous
logarithm of a function that vanishes exactly at the centres of that row and is negative exactly
on its slits.

## Main definitions

* `Manifold3.SeifertIsotopy.IsCentre`: the centres of the squares.
* `Manifold3.SeifertIsotopy.slitJump`: the crossings of a short step with the slits.
* `Manifold3.SeifertIsotopy.rowFun`: the function of a row.

## Main results

* `Manifold3.SeifertIsotopy.eventually_slitJump_add`: the cocycle identity.
* `Manifold3.SeifertIsotopy.exists_follow`: a count along any path of the line.
* `Manifold3.SeifertIsotopy.continuousOn_rowLog`: the logarithm.
-/

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The centre of a unit square with integral corners. -/
def IsCentre (z : ℂ) : Prop :=
  Real.cos (π * z.re) = 0 ∧ ∃ k : ℤ, z.im = (k : ℝ) + 1 / 2

/-- The points of the plane other than the centres. -/
abbrev CutPlane : Type := {z : ℂ // ¬ IsCentre z}

/-- The number of slits that a short step crosses, upwards counted positively. -/
def slitJump (z z' : ℂ) : ℤ :=
  if Real.cos (π * z.re) < 0 then ⌊z'.im + 1 / 2⌋ - ⌊z.im + 1 / 2⌋ else 0

@[simp] theorem slitJump_self (z : ℂ) : slitJump z z = 0 := by simp [slitJump]

theorem eventually_floor_eq {x : ℝ} (hx : (⌊x⌋ : ℝ) ≠ x) : ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ := by
  filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le x) hx) (Int.lt_floor_add_one x)]
    with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- Near a point off the centres the slits are on one side of the vertical lines between them or
the height does not reach them. -/
theorem eventually_slitJump {z : ℂ} (hz : ¬ IsCentre z) :
    (∀ᶠ y in 𝓝 z, ⌊y.im + 1 / 2⌋ = ⌊z.im + 1 / 2⌋) ∨
      (Real.cos (π * z.re) < 0 ∧ ∀ᶠ y in 𝓝 z, Real.cos (π * y.re) < 0) ∨
      (0 < Real.cos (π * z.re) ∧ ∀ᶠ y in 𝓝 z, 0 < Real.cos (π * y.re)) := by
  have hc : Continuous fun y : ℂ => Real.cos (π * y.re) := by fun_prop
  by_cases h : (⌊z.im + 1 / 2⌋ : ℝ) = z.im + 1 / 2
  · refine Or.inr ?_
    rcases lt_trichotomy (Real.cos (π * z.re)) 0 with h0 | h0 | h0
    · exact Or.inl ⟨h0, hc.continuousAt.eventually (gt_mem_nhds h0)⟩
    · exact absurd ⟨h0, ⌊z.im + 1 / 2⌋ - 1, by push_cast; linarith⟩ hz
    · exact Or.inr ⟨h0, hc.continuousAt.eventually (lt_mem_nhds h0)⟩
  · exact Or.inl (((continuous_im.add continuous_const).tendsto z).eventually
      (eventually_floor_eq h))

/-- The cocycle identity for nearby points. -/
theorem eventually_slitJump_add {z : ℂ} (hz : ¬ IsCentre z) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ w in 𝓝 y, slitJump z w = slitJump z y + slitJump y w := by
  rcases eventually_slitJump hz with h | ⟨h0, h⟩ | ⟨h0, h⟩
  · filter_upwards [h.eventually_nhds] with y hy
    filter_upwards [hy] with w hw
    have hy' := hy.self_of_nhds
    simp only [slitJump, hw, hy', sub_self, ite_self, add_zero]
  · filter_upwards [h.eventually_nhds] with y hy
    filter_upwards with w
    simp [slitJump, h0, hy.self_of_nhds]
  · filter_upwards [h.eventually_nhds] with y hy
    filter_upwards with w
    simp [slitJump, h0.le.not_gt, hy.self_of_nhds.le.not_gt]

theorem isLocalCocycle_slitJump :
    IsLocalCocycle fun z w : CutPlane => Multiplicative.ofAdd (slitJump z.1 w.1) where
  self z := by simp
  trans z := by
    have h := eventually_slitJump_add z.2
    have hc := continuous_subtype_val (p := fun y : ℂ => ¬ IsCentre y)
    filter_upwards [(hc.tendsto z).eventually h] with y hy
    filter_upwards [(hc.tendsto y).eventually hy] with w hw
    rw [← ofAdd_add, hw]

/-- Along a path of the line the crossings with the slits are counted by a function. -/
theorem exists_follow {γ : ℝ → ℂ} (hγ : Continuous γ) (hoff : ∀ t, ¬ IsCentre (γ t)) :
    ∃ K : ℝ → ℤ, ∀ t, ∀ᶠ u in 𝓝 t, K u = K t + slitJump (γ t) (γ u) := by
  let φ := fun z w : CutPlane => Multiplicative.ofAdd (slitJump z.1 w.1)
  have hφ : IsLocalCocycle φ := isLocalCocycle_slitJump
  let f : C(ℝ, CutPlane) := ⟨fun t => ⟨γ t, hoff t⟩, hγ.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hφ.isCoveringMap.existsUnique_continuousMap_lifts f 0
    ⟨f 0, 1⟩ rfl
  refine ⟨fun t => (F t).value.toAdd, fun t => ?_⟩
  have hpt : ∀ u, (F u).point = f u := fun u => congrFun hF u
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (hφ.trans (f t))
  let O : Set (IsLocalCocycle.Total φ) :=
    {e | e.point ∈ U ∧ e.value = (F t).value * φ (f t) e.point}
  have hO : IsOpen O := by
    rintro ⟨y, g⟩ ⟨hy : y ∈ U, hg : g = (F t).value * φ (f t) y⟩
    subst hg
    filter_upwards [hUo.mem_nhds hy, hU y hy] with w hw hw'
    exact ⟨hw, by simp only [hw', mul_assoc]⟩
  have htO : F t ∈ O := ⟨(hpt t).symm ▸ htU, by rw [hpt, hφ.self, mul_one]⟩
  filter_upwards [(hO.preimage F.continuous).mem_nhds htO] with u hu
  simp only [hu.2, hpt, toAdd_mul, φ, toAdd_ofAdd]
  rfl

/-- The function of the row of height `r + 1 / 2`. -/
def rowFun (r : ℤ) (z : ℂ) : ℂ :=
  ⟨Real.cos (π * z.re), Real.sinh (π * (z.im - (r + 1 / 2)))⟩

theorem continuous_rowFun (r : ℤ) : Continuous (rowFun r) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (Real.cos (π * z.re), Real.sinh (π * (z.im - (r + 1 / 2)))))
    (by fun_prop)

theorem rowFun_add_two (r : ℤ) (z : ℂ) (j : ℤ) : rowFun r (z + 2 * j) = rowFun r z := by
  refine Complex.ext ?_ (by simp [rowFun])
  simp [rowFun, mul_add, show π * (2 * (j : ℝ)) = j * (2 * π) by ring,
    Real.cos_add_int_mul_two_pi]

theorem rowFun_im_eq_zero {r : ℤ} {z : ℂ} : (rowFun r z).im = 0 ↔ z.im = r + 1 / 2 := by
  simp [rowFun, Real.sinh_eq_zero, Real.pi_ne_zero, sub_eq_zero]

theorem rowFun_ne_zero {r : ℤ} {z : ℂ} (hz : ¬ IsCentre z) : rowFun r z ≠ 0 := fun h => by
  have h1 : (rowFun r z).im = 0 := by simp [h]
  have h2 : (rowFun r z).re = 0 := by simp [h]
  exact hz ⟨h2, r, rowFun_im_eq_zero.1 h1⟩

/-- Off the row the function of a row is never real. -/
theorem rowFun_mem_slitPlane {r : ℤ} {z : ℂ} (hz : z.im ≠ r + 1 / 2) :
    rowFun r z ∈ slitPlane :=
  Or.inr fun h => hz (rowFun_im_eq_zero.1 h)

theorem log_eq_log_neg_add_of_re_neg {w : ℂ} (hre : w.re < 0) :
    Complex.log w = Complex.log (-w) + (if 0 ≤ w.im then π else -π : ℝ) * I := by
  refine Complex.ext ?_ ?_
  · simp [log_re]
  · simp only [add_im, log_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      add_zero]
    split_ifs with h
    · have := arg_neg_eq_arg_sub_pi_iff.2
        (h.lt_or_eq.imp id fun h' => ⟨h'.symm, hre⟩)
      linarith
    · have := arg_neg_eq_arg_add_pi_iff.2 (Or.inl (not_le.1 h))
      linarith

/-- **The logarithm of a row.** While a path stays in the closed strip of a row off the centres,
the principal logarithm of the function of the row less `2 π i` times the crossings is
continuous. -/
theorem continuousOn_rowLog {γ : ℝ → ℂ} (hγ : Continuous γ) {K : ℝ → ℤ}
    (hK : ∀ t, ∀ᶠ u in 𝓝 t, K u = K t + slitJump (γ t) (γ u)) {S : Set ℝ} {r : ℤ}
    (hS : ∀ t ∈ S, (r : ℝ) ≤ (γ t).im ∧ (γ t).im ≤ r + 1) (hoff : ∀ t ∈ S, ¬ IsCentre (γ t)) :
    ContinuousOn (fun t => Complex.log (rowFun r (γ t)) - 2 * π * I * (K t : ℂ)) S := by
  intro t ht
  set z := γ t
  have hf : Continuous fun u => rowFun r (γ u) := (continuous_rowFun r).comp hγ
  have hfloor : ∀ u ∈ S, |(γ u).im - z.im| < 1 / 2 → z.im = r + 1 / 2 →
      ⌊(γ u).im + 1 / 2⌋ = if (r : ℝ) + 1 / 2 ≤ (γ u).im then r + 1 else r := by
    intro u hu hd hz
    obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
    split_ifs with h <;> refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hnear : ∀ᶠ u in 𝓝 t, |(γ u).im - z.im| < 1 / 2 :=
    (((continuous_im.comp hγ).sub continuous_const).abs.tendsto t).eventually
      (gt_mem_nhds (by simp [z]))
  by_cases hs : rowFun r z ∈ slitPlane
  · have h1 : ∀ᶠ u in 𝓝 t, u ∈ S → slitJump z (γ u) = 0 := by
      by_cases hcos : Real.cos (π * z.re) < 0
      · -- then the height is not that of the row
        have hne : z.im ≠ r + 1 / 2 := fun h => by
          rcases hs with h' | h'
          · exact absurd h' hcos.le.not_gt
          · exact h' (rowFun_im_eq_zero.2 h)
        obtain ⟨h2, h3⟩ := hS t ht
        have hint : (⌊z.im + 1 / 2⌋ : ℝ) ≠ z.im + 1 / 2 := by
          intro h
          have e1 : (r : ℝ) < ⌊z.im + 1 / 2⌋ := by rw [h]; linarith
          have e2 : (⌊z.im + 1 / 2⌋ : ℝ) < r + 2 := by rw [h]; linarith
          have : ⌊z.im + 1 / 2⌋ = r + 1 := by
            have e1' : r < ⌊z.im + 1 / 2⌋ := by exact_mod_cast e1
            have e2' : ⌊z.im + 1 / 2⌋ < r + 2 := by exact_mod_cast e2
            omega
          rw [this] at h
          push_cast at h
          exact hne (by linarith)
        filter_upwards [(((continuous_im.comp hγ).add continuous_const).tendsto t).eventually
          (eventually_floor_eq hint)] with u hu _
        have hu' : ⌊(γ u).im + 1 / 2⌋ = ⌊(γ t).im + 1 / 2⌋ := hu
        simp only [slitJump, z, hu', sub_self, ite_self]
      · exact .of_forall fun u _ => by simp [slitJump, hcos]
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun u =>
      Complex.log (rowFun r (γ u)) - 2 * π * I * (K t : ℂ))
      ((((continuousAt_clog hs).comp (f := fun u => rowFun r (γ u)) hf.continuousAt).sub
        continuousAt_const).continuousWithinAt) ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (hK t), nhdsWithin_le_nhds h1, self_mem_nhdsWithin]
      with u hu hu' huS
    simp [hu, show slitJump (γ t) (γ u) = 0 from hu' huS]
  · -- on a slit of the row
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hz : z.im = r + 1 / 2 := rowFun_im_eq_zero.1 hs.2
    have hre : (rowFun r z).re < 0 := lt_of_le_of_ne hs.1 fun h =>
      rowFun_ne_zero (hoff t ht) (Complex.ext h hs.2)
    have hcos : Real.cos (π * z.re) < 0 := hre
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun u =>
      Complex.log (-rowFun r (γ u)) + (π : ℝ) * I - 2 * π * I * (K t : ℂ)) ?_ ?_ ?_
    · exact ((((continuousAt_clog (show -rowFun r z ∈ slitPlane from Or.inl (by simpa using hre))
        ).comp (f := fun u => -rowFun r (γ u)) hf.neg.continuousAt).add continuousAt_const).sub
        continuousAt_const).continuousWithinAt
    · filter_upwards [nhdsWithin_le_nhds (hK t), nhdsWithin_le_nhds hnear, self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((continuous_re.comp hf).continuousAt.eventually (gt_mem_nhds hre))]
        with u hu hd huS hneg
      have hj : slitJump z (γ u) = if 0 ≤ (rowFun r (γ u)).im then 0 else -1 := by
        have e : (0 ≤ (rowFun r (γ u)).im) ↔ (r : ℝ) + 1 / 2 ≤ (γ u).im := by
          simp [rowFun, Real.pi_pos]
        rw [slitJump, if_pos hcos, hfloor u huS hd hz,
          hfloor t ht (by simp [z]) hz]
        rw [if_pos hz.ge]
        simp only [e]
        split_ifs <;> ring
      rw [hu, hj, log_eq_log_neg_add_of_re_neg hneg]
      split_ifs <;> push_cast <;> ring
    · rw [log_eq_log_neg_add_of_re_neg hre, if_pos hs.2.ge]

end Manifold3.SeifertIsotopy

end
