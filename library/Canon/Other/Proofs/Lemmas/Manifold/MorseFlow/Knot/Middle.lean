import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems.Planar
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.Isotopy

/-!
# A carried knot on the middle surface

The two arcs of a knot carried by a flow with one source and one sink are the orbits over two
points of the middle surface, which lie off the cores of all saddles. An isotopy of the surface
which fixes them gives a flow which still carries the knot.

## Main definitions

* `HeegaardFlow.MiddleSurface.upperFoot`, `lowerFoot`: the two points.

## Main results

* `HeegaardFlow.MiddleSurface.collar_mem_range_iff`: the knot meets the collar over these points;
* `HeegaardFlow.MiddleSurface.carriesKnot_isotopyFlow`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.HeegaardFlow.MiddleSurface

open LinearZeroFlow

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)
  (K : Circle → M.carrier)

/-- The foot of the upper arc of a carried curve. -/
def upperFoot : m.surface.carrier := m.foot (K (Circle.exp (π / 2)))

/-- The foot of the lower arc of a carried curve. -/
def lowerFoot : m.surface.carrier := m.foot (K (Circle.exp (-(π / 2))))

variable {K} (h : H.toLinearZeroFlow.CarriesKnot K)
include h

/-- Off its source and its sink the curve lies in the collar. -/
theorem mem_range_collar {z : Circle} (h1 : z ≠ 1) (h2 : z ≠ -1) : K z ∈ range m.collar :=
  m.mem_range_iff.2 ⟨h.notMem_lowGraph h1, h.notMem_highGraph h2⟩

omit h in
private theorem ne_ends {z : Circle} (hz : (z : ℂ).im ≠ 0) : z ≠ 1 ∧ z ≠ -1 :=
  ⟨fun e => hz (by simp [e]), fun e => hz (by simp [e])⟩

omit h in
private theorem im_quarter : (Circle.exp (π / 2) : ℂ).im = 1 ∧
    (Circle.exp (-(π / 2)) : ℂ).im = -1 := by
  simp [Circle.coe_exp]

/-- Points of one arc have one foot: the upper case. -/
theorem foot_eq_upperFoot {z : Circle} (hz : 0 < (z : ℂ).im) :
    m.foot (K z) = m.upperFoot K := by
  have hi : 0 < (Circle.exp (π / 2) : ℂ).im := by rw [im_quarter.1]; exact one_pos
  obtain ⟨t, ht⟩ := (h.range_flow_eq hi).symm.le ⟨z, hz, rfl⟩
  exact ((m.foot_eq_iff (m.mem_range_collar h (ne_ends hi.ne').1 (ne_ends hi.ne').2)
    (m.mem_range_collar h (ne_ends hz.ne').1 (ne_ends hz.ne').2)).2 ⟨t, ht⟩).symm

/-- Points of one arc have one foot: the lower case. -/
theorem foot_eq_lowerFoot {z : Circle} (hz : (z : ℂ).im < 0) :
    m.foot (K z) = m.lowerFoot K := by
  have hi : (Circle.exp (-(π / 2)) : ℂ).im < 0 := by rw [im_quarter.2]; norm_num
  set i : Circle := Circle.exp (-(π / 2))
  have hi' : 0 < ((-i : Circle) : ℂ).im := by simpa using neg_pos.2 hi
  obtain ⟨t, ht⟩ := (h.reverse.range_flow_eq hi').symm.le
    ⟨-z, by simpa using neg_pos.2 hz, rfl⟩
  simp only [LinearZeroFlow.reverse_flow, neg_neg] at ht
  exact ((m.foot_eq_iff (m.mem_range_collar h (ne_ends hi.ne).1 (ne_ends hi.ne).2)
    (m.mem_range_collar h (ne_ends hz.ne).1 (ne_ends hz.ne).2)).2 ⟨-t, ht⟩).symm

/-- The two arcs have different feet. -/
theorem upperFoot_ne_lowerFoot : m.upperFoot K ≠ m.lowerFoot K := fun e => by
  have hi : 0 < (Circle.exp (π / 2) : ℂ).im := by rw [im_quarter.1]; exact one_pos
  have hj : (Circle.exp (-(π / 2)) : ℂ).im < 0 := by rw [im_quarter.2]; norm_num
  obtain ⟨t, ht⟩ := (m.foot_eq_iff (m.mem_range_collar h (ne_ends hi.ne').1 (ne_ends hi.ne').2)
    (m.mem_range_collar h (ne_ends hj.ne).1 (ne_ends hj.ne).2)).1 e
  obtain ⟨w, hw, hwK⟩ := (h.range_flow_eq hi).le ⟨t, rfl⟩
  rw [h.injective (hwK.trans ht)] at hw
  exact absurd hw (not_lt.2 hj.le)

/-- The curve meets the collar in the orbits over the two feet. -/
theorem collar_mem_range_iff (y : m.surface.carrier) (t : ℝ) :
    m.collar (y, t) ∈ range K ↔ y = m.upperFoot K ∨ y = m.lowerFoot K := by
  constructor
  · rintro ⟨z, hz⟩
    have hy : m.foot (K z) = y := by rw [hz, foot, coords_collar]
    rcases lt_trichotomy (z : ℂ).im 0 with hlt | heq | hgt
    · exact Or.inr (hy ▸ m.foot_eq_lowerFoot h hlt)
    · exfalso
      have hsq : (z : ℂ).re * (z : ℂ).re = 1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply, heq] at this
        simpa using this
      obtain ⟨hl, hh⟩ := m.mem_range_iff.1 (mem_range_self (y, t))
      rw [← hz] at hl hh
      rcases mul_self_eq_one_iff.1 hsq with e | e
      · obtain rfl : z = 1 := Circle.ext (Complex.ext (by simp [e]) (by simp [heq]))
        exact hl (Or.inl h.source_mem)
      · obtain rfl : z = -1 := Circle.ext (Complex.ext (by simp [e]) (by simp [heq]))
        exact hh (Or.inl h.sink_mem)
    · exact Or.inl (hy ▸ m.foot_eq_upperFoot h hgt)
  · intro hy
    have key : ∀ z : Circle, (z : ℂ).im ≠ 0 → m.foot (K z) = y → m.collar (y, t) ∈ range K := by
      intro z hz e
      have hr := m.mem_range_collar h (ne_ends hz).1 (ne_ends hz).2
      have := h.flow_mem (t - (m.coords (K z)).2) z
      rw [(congrArg (H.flow _) (m.collar_coords hr)).symm, m.flow_collar, sub_add_cancel] at this
      rwa [← e]
    rcases hy with e | e
    · exact key _ (by rw [im_quarter.1]; exact one_ne_zero) e.symm
    · exact key _ (by rw [im_quarter.2]; norm_num) e.symm

/-- An orbit over a foot runs from the source to the sink of the curve. -/
theorem mem_comingFrom_of_eq_foot {y : m.surface.carrier}
    (hy : y = m.upperFoot K ∨ y = m.lowerFoot K) :
    y ∈ m.comingFrom (K 1) ∧ y ∈ m.reverse.comingFrom (K (-1)) := by
  obtain ⟨z, hz⟩ := (m.collar_mem_range_iff h y 0).2 hy
  have hne : z ≠ 1 ∧ z ≠ -1 := by
    obtain ⟨hl, hh⟩ := m.mem_range_iff.1 (hz ▸ mem_range_self (y, (0 : ℝ)) :
      K z ∈ range m.collar)
    exact ⟨fun e => hl (Or.inl (e ▸ h.source_mem)), fun e => hh (Or.inl (e ▸ h.sink_mem))⟩
  have hb := h.tendsto_atBot z hne.2
  have ht := h.tendsto_atTop z hne.1
  rw [hz, ← funext (m.collar_eq_flow y)] at hb ht
  exact ⟨hb, (ht.comp tendsto_neg_atBot_atTop : _)⟩

/-- The feet lie off the lower cores. -/
theorem notMem_comingFrom_of_eq_foot {y : m.surface.carrier}
    (hy : y = m.upperFoot K ∨ y = m.lowerFoot K) {q : M.carrier} (hq : q ∈ H.zeros 1) :
    y ∉ m.comingFrom q := fun hm => LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hq
  (tendsto_nhds_unique (m.mem_comingFrom_of_eq_foot h hy).1 hm ▸ h.source_mem)

/-- The feet lie off the upper cores. -/
theorem notMem_reverse_comingFrom_of_eq_foot {y : m.surface.carrier}
    (hy : y = m.upperFoot K ∨ y = m.lowerFoot K) {q : M.carrier} (hq : q ∈ H.reverse.zeros 1) :
    y ∉ m.reverse.comingFrom q := fun hm => by
  refine LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one (H := H.reverse.toLinearZeroFlow) hq ?_
  rw [← tendsto_nhds_unique (m.mem_comingFrom_of_eq_foot h hy).2 hm,
    show H.reverse.zeros 0 = H.zeros 3 from H.toLinearZeroFlow.reverse_zeros (by omega)]
  exact h.sink_mem

variable {Φ : ℝ → (m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)}
  (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × m.surface.carrier => Φ p.1 p.2)
  (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × m.surface.carrier => (Φ p.1).symm p.2)
  (h0 : ∀ x, Φ 0 x = x)
  (hu : ∀ t, Φ t (m.upperFoot K) = m.upperFoot K)
  (hl : ∀ t, Φ t (m.lowerFoot K) = m.lowerFoot K)
include hu hl

/-- An isotopy fixing the two feet gives a flow which carries the curve. -/
theorem carriesKnot_isotopyFlow :
    (m.isotopyFlow hΦ hΦ' h0).toLinearZeroFlow.CarriesKnot K := by
  have key : ∀ t z, (m.isotopyFlow hΦ hΦ' h0).flow t (K z) = H.flow t (K z) := by
    intro t z
    by_cases hr : K z ∈ range m.collar
    · obtain ⟨⟨y, s⟩, e⟩ := hr
      have hy := (m.collar_mem_range_iff h y s).1 ⟨z, e.symm⟩
      have hfix : ∀ u, Φ u y = y := hy.elim (fun e => e ▸ hu) fun e => e ▸ hl
      have hnew := (m.isotopySurface hΦ hΦ' h0).flow_collar y s t
      erw [m.isotopySurface_collar_of_fixed hΦ hΦ' h0 hfix,
        m.isotopySurface_collar_of_fixed hΦ hΦ' h0 hfix] at hnew
      rw [← e, m.flow_collar]
      exact hnew
    · exact m.isotopyFlow_of_notMem hΦ hΦ' h0 hr t
  refine ⟨h.continuous, h.injective, ?_, ?_, fun t z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [m.isotopyFlow_zeros]; exact h.source_mem
  · rw [m.isotopyFlow_zeros]; exact h.sink_mem
  · rw [key]; exact h.flow_mem t z
  · simpa only [key] using h.tendsto_atBot z hz
  · simpa only [key] using h.tendsto_atTop z hz

/-- The feet are kept. -/
theorem upperFoot_lowerFoot_isotopySurface :
    (m.isotopySurface hΦ hΦ' h0).upperFoot K = m.upperFoot K ∧
      (m.isotopySurface hΦ hΦ' h0).lowerFoot K = m.lowerFoot K := by
  have key : ∀ z : Circle, (z : ℂ).im ≠ 0 → (∀ u, Φ u (m.foot (K z)) = m.foot (K z)) →
      (m.isotopySurface hΦ hΦ' h0).foot (K z) = m.foot (K z) := fun z hz hfix => by
    have hr := m.mem_range_collar h (ne_ends hz).1 (ne_ends hz).2
    have e : (m.isotopySurface hΦ hΦ' h0).collar (m.coords (K z)) = K z :=
      (m.isotopySurface_collar_of_fixed hΦ hΦ' h0 hfix _).trans (m.collar_coords hr)
    conv_lhs => rw [← e]
    exact congrArg Prod.fst ((m.isotopySurface hΦ hΦ' h0).coords_collar (m.coords (K z)))
  exact ⟨key _ (by rw [im_quarter.1]; exact one_ne_zero) hu,
    key _ (by rw [im_quarter.2]; norm_num) hl⟩

end Canon.HeegaardFlow.MiddleSurface

end
