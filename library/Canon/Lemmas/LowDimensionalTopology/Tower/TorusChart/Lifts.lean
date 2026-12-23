/-
Lifts through a lattice cover of a set in a vector space.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Periods
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lifts to the plane

Let the plane cover a subset `X` of a normed space with the Gaussian integers as deck
translations.  The cover is open and injective on small discs.  A compact convex subset of `X`
lifts, two lifts on a connected set differ by a translation, and lifts on two closed sets with
connected intersection glue.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsLift`, `LowDimensionalTopology.Tower.IsLatticeCover.exists_lift`,
  `LowDimensionalTopology.Tower.IsLift.exists_union`.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X K L : Set V} {c : C(ℂ, X)}

/-- `φ` lifts the inclusion of `K` through `c`. -/
structure IsLift (c : C(ℂ, X)) (φ : V → ℂ) (K : Set V) : Prop where
  continuousOn : ContinuousOn φ K
  apply_eq : ∀ x ∈ K, (c (φ x) : V) = x

namespace IsLift

variable {φ ψ : V → ℂ}

omit [NormedSpace ℝ V] in
/-- A lift restricts. -/
theorem mono (h : IsLift c φ K) (hL : L ⊆ K) : IsLift c φ L :=
  ⟨h.continuousOn.mono hL, fun x hx => h.apply_eq x (hL hx)⟩

omit [NormedSpace ℝ V] in
/-- A lift is injective. -/
theorem injOn (h : IsLift c φ K) : InjOn φ K := fun x hx y hy e => by
  rw [← h.apply_eq x hx, e, h.apply_eq y hy]

end IsLift

namespace IsLatticeCover

variable (hc : IsLatticeCover c)
include hc

omit [NormedSpace ℝ V] in
/-- Every point comes from the square. -/
theorem exists_mem_square (x : X) : ∃ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, c z = x := by
  obtain ⟨z, rfl⟩ := hc.surjective x
  refine ⟨z + (((-⌊z.re⌋ : ℤ) : ℂ) + ((-⌊z.im⌋ : ℤ) : ℂ) * I), ?_, hc.apply_add _ _ _⟩
  simp [mem_reProdIm, Int.self_sub_floor, Int.fract_nonneg, (Int.fract_lt_one _).le,
    ← sub_eq_add_neg]

omit [NormedSpace ℝ V] in
/-- A lattice cover is open. -/
theorem isOpenMap : IsOpenMap c := by
  intro U hU
  have hS : IsOpen (c ⁻¹' (c '' U)) := by
    have : c ⁻¹' (c '' U) = ⋃ p : ℤ × ℤ, (fun z => z + (p.1 + p.2 * I)) ⁻¹' U := by
      ext z
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨w, hw, e⟩
        obtain ⟨a, b, hab⟩ := (hc.eq_iff w z).1 e
        exact ⟨(a, b), by rw [← hab, add_sub_cancel]; exact hw⟩
      · rintro ⟨p, hp⟩
        exact ⟨_, hp, hc.apply_add z p.1 p.2⟩
    exact this ▸ isOpen_iUnion fun p => hU.preimage (by fun_prop)
  have hco : (c '' U)ᶜ = c '' ((c ⁻¹' (c '' U))ᶜ ∩ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hc.exists_mem_square x
      exact ⟨z, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      exact hz
  rw [← isClosed_compl_iff, hco]
  exact (((isCompact_Icc.reProdIm isCompact_Icc).inter_left hS.isClosed_compl).image
    c.continuous).isClosed

omit [NormedSpace ℝ V] in
/-- A lattice cover is injective on discs of radius a half. -/
theorem injOn_ball (z₀ : ℂ) : InjOn (fun z => (c z : V)) (Metric.ball z₀ (1 / 2)) := by
  intro z hz w hw e
  obtain ⟨a, b, hab⟩ := (hc.eq_iff z w).1 (Subtype.ext e)
  rw [Metric.mem_ball, dist_eq_norm] at hz hw
  have hlt : ‖z - w‖ < 1 := by
    have := norm_sub_le_norm_sub_add_norm_sub z z₀ w
    rw [norm_sub_rev z₀ w] at this
    linarith
  rw [hab] at hlt
  have ha := (Complex.abs_re_le_norm _).trans_lt hlt
  have hb := (Complex.abs_im_le_norm _).trans_lt hlt
  simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at ha hb
  obtain rfl : a = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ha)
  obtain rfl : b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
  simpa [sub_eq_zero] using hab

/-- **Lifting.**  A compact convex subset lifts. -/
theorem exists_lift (hK : IsCompact K) (hconv : Convex ℝ K) (hKX : K ⊆ X) :
    ∃ φ, IsLift c φ K := by
  classical
  let pair : C(ℂ, Circle × Circle) :=
    ⟨fun z => (Circle.exp (2 * Real.pi * z.re), Circle.exp (2 * Real.pi * z.im)), by fun_prop⟩
  obtain ⟨g, hg⟩ := hc.exists_descend pair fun z w h => by
    obtain ⟨a, b, hab⟩ := (hc.eq_iff z w).1 h
    refine Prod.ext (exp_turn_eq.2 ⟨a, ?_⟩) (exp_turn_eq.2 ⟨b, ?_⟩)
    · have := congrArg Complex.re hab; simp at this; linarith
    · have := congrArg Complex.im hab; simp at this; linarith
  have angle : ∀ p : C(Circle × Circle, Circle),
      ∃ θ : V → ℝ, ContinuousOn θ K ∧ ∀ x (hx : x ∈ K),
        Circle.exp (2 * Real.pi * θ x) = p (g ⟨x, hKX hx⟩) := by
    intro p
    let f : V → ℂ := fun x => if h : x ∈ X then (p (g ⟨x, h⟩) : ℂ) else 1
    have hf : ContinuousOn f K := by
      refine ContinuousOn.mono (continuousOn_iff_continuous_domRestrict.2 ?_) hKX
      have : X.domRestrict f = fun x : X => (p (g x) : ℂ) := funext fun x => dif_pos x.2
      rw [this]
      fun_prop
    obtain ⟨ψ, hψ, he⟩ := ContinuousLog.hasLogOn_of_isCompact_convex hK hconv hf fun x hx => by
      simp [f, dif_pos (hKX hx), Circle.coe_ne_zero]
    refine ⟨fun x => (ψ x).im / (2 * Real.pi),
      (Complex.continuous_im.comp_continuousOn hψ).div_const _, fun x hx => Subtype.ext ?_⟩
    have h := he x hx
    rw [show f x = (p (g ⟨x, hKX hx⟩) : ℂ) from dif_pos (hKX hx)] at h
    have hre : (ψ x).re = 0 := by
      have := congrArg norm h
      rwa [Circle.norm_coe, Complex.norm_exp, eq_comm, Real.exp_eq_one_iff] at this
    rw [h, Circle.coe_exp, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    conv_rhs => rw [← Complex.re_add_im (ψ x), hre]
    simp
  obtain ⟨θ₁, h₁, e₁⟩ := angle ⟨Prod.fst, continuous_fst⟩
  obtain ⟨θ₂, h₂, e₂⟩ := angle ⟨Prod.snd, continuous_snd⟩
  refine ⟨fun x => (θ₁ x : ℂ) + θ₂ x * I, by fun_prop, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := hc.surjective ⟨x, hKX hx⟩
  have h1 := e₁ x hx
  have h2 := e₂ x hx
  simp only [← hz, ContinuousMap.coe_mk, hg, pair, exp_turn_eq] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have : c ((θ₁ x : ℂ) + θ₂ x * I) = ⟨x, hKX hx⟩ := by
    rw [← hz]
    exact (hc.eq_iff _ _).2 ⟨a, b, Complex.ext (by simp [ha]) (by simp [hb])⟩
  rw [this]

omit [NormedSpace ℝ V] in
/-- **Uniqueness.**  Two lifts on a connected set differ by a translation. -/
theorem exists_eq_add {φ ψ : V → ℂ} (hφ : IsLift c φ K) (hψ : IsLift c ψ K)
    (hK : IsPreconnected K) :
    ∃ v : ℂ, ∀ x ∈ K, ψ x = φ x + v := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  have : PreconnectedSpace K := Subtype.preconnectedSpace hK
  refine ⟨ψ x₀ - φ x₀, fun x hx => ?_⟩
  have key : ∀ y : K, ∃ a b : ℤ, ψ y - φ y = a + b * I := fun y =>
    (hc.eq_iff _ _).1 (Subtype.ext ((hψ.apply_eq y y.2).trans (hφ.apply_eq y y.2).symm))
  have hcont : Continuous fun y : K => ψ y - φ y :=
    (hψ.continuousOn.sub hφ.continuousOn).domRestrict
  have hre := eq_of_intValued (Complex.continuous_re.comp hcont)
    (fun y => by obtain ⟨a, b, h⟩ := key y; exact ⟨a, by simp [h]⟩) ⟨x, hx⟩ ⟨x₀, hx₀⟩
  have him := eq_of_intValued (Complex.continuous_im.comp hcont)
    (fun y => by obtain ⟨a, b, h⟩ := key y; exact ⟨b, by simp [h]⟩) ⟨x, hx⟩ ⟨x₀, hx₀⟩
  simp only [Function.comp_apply] at hre him
  rw [← Complex.ext hre him]
  ring

end IsLatticeCover

namespace IsLift

variable {φ ψ : V → ℂ}

omit [NormedSpace ℝ V] in
/-- A lift may be moved to any preimage at one point. -/
theorem exists_moved (hc : IsLatticeCover c) (h : IsLift c φ K) {x₀ : V} (hx₀ : x₀ ∈ K) {z : ℂ}
    (hz : (c z : V) = x₀) : ∃ ψ, IsLift c ψ K ∧ ψ x₀ = z := by
  obtain ⟨a, b, hab⟩ := (hc.eq_iff z (φ x₀)).1 (Subtype.ext (hz.trans (h.apply_eq x₀ hx₀).symm))
  refine ⟨fun x => φ x + (a + b * I),
    ⟨h.continuousOn.add continuousOn_const, fun x hx => ?_⟩, ?_⟩
  · rw [hc.apply_add, h.apply_eq x hx]
  · simp only [← hab, add_sub_cancel]

omit [NormedSpace ℝ V] in
/-- **Gluing.**  Lifts on two closed sets with connected intersection give one on the union. -/
theorem exists_union (hc : IsLatticeCover c) (hK : IsClosed K) (hL : IsClosed L)
    (hφ : IsLift c φ K) (hψ : IsLift c ψ L) (hKL : IsPreconnected (K ∩ L))
    (hne : (K ∩ L).Nonempty) : ∃ χ, IsLift c χ (K ∪ L) ∧ EqOn χ φ K := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ψ', hψ', he⟩ := hψ.exists_moved hc hx₀.2 (hφ.apply_eq x₀ hx₀.1)
  obtain ⟨v, hv⟩ := hc.exists_eq_add (hφ.mono inter_subset_left) (hψ'.mono inter_subset_right) hKL
  have hv0 : v = 0 := by
    have := hv x₀ hx₀
    rw [he, left_eq_add] at this
    exact this
  have hagree : ∀ x ∈ K ∩ L, ψ' x = φ x := fun x hx => by rw [hv x hx, hv0, add_zero]
  refine ⟨K.piecewise φ ψ', ⟨?_, fun x hx => ?_⟩, piecewise_eqOn _ _ _⟩
  · refine (hφ.continuousOn.congr (piecewise_eqOn _ _ _)).union_of_isClosed
      (hψ'.continuousOn.congr fun x hx => ?_) hK hL
    by_cases hxK : x ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hxK, hagree x ⟨hxK, hx⟩]
    · exact piecewise_eq_of_notMem _ _ _ hxK
  · by_cases hxK : x ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hxK]
      exact hφ.apply_eq x hxK
    · rw [piecewise_eq_of_notMem _ _ _ hxK]
      exact hψ'.apply_eq x (hx.resolve_left hxK)

end IsLift

end LowDimensionalTopology.Tower
