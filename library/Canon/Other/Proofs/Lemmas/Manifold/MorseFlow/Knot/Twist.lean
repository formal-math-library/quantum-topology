import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Middle
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.BranchTwist

/-!
# A twist at a branch which keeps a carried knot

A twist at a branch of a saddle of index two whose side misses the two feet of a carried knot
gives a flow which still carries it, with the same feet.

## Main results

* `HeegaardFlow.MiddleSurface.BranchDisc.carriesKnot_twistFlow`;
* `HeegaardFlow.MiddleSurface.BranchDisc.upperFoot_lowerFoot_twistSurface`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.HeegaardFlow.MiddleSurface.BranchDisc

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface} {q : M.carrier}
  (D : m.BranchDisc q) {Φ : ℝ → (EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2))}
  (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ p.1 p.2)
  (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ p.1).symm p.2)
  (h0 : ∀ w, Φ 0 w = w) {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
  (hfix : ∀ t, ∀ w ∉ C, Φ t w = w)
  (hcentre : ∀ l ∈ H.zeros 2, (Φ 1).symm 0 ≠ 0 →
    D.foot ((Φ 1).symm 0) ∉ m.reverse.comingFrom l)
  {K : Circle → M.carrier} (h : H.toLinearZeroFlow.CarriesKnot K)
  (hu : m.upperFoot K ∉ D.side) (hl : m.lowerFoot K ∉ D.side)
include h hu hl

/-- A carried knot misses a disc whose side misses its feet. -/
theorem notMem_range_param (z : Circle) : K z ∉ range D.param := by
  rintro ⟨⟨w, s⟩, e⟩
  by_cases hw : w = 0
  · subst hw
    have hb : Tendsto (fun t => H.flow t (K z)) atBot (𝓝 q) := by
      simp only [← e, D.flow_param]
      exact D.tendsto_centre.comp (tendsto_atBot_add_const_right atBot s tendsto_id)
    by_cases hz : z = -1
    · subst hz
      have e := tendsto_nhds_unique (LinearZeroFlow.tendsto_atBot_self h.sink_mem) hb
      refine LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one (H := H.toLinearZeroFlow.reverse)
        (p := q) ?_ ?_
      · rw [LinearZeroFlow.reverse_zeros _ (by omega)]
        exact D.mem_zeros
      · rw [LinearZeroFlow.reverse_zeros _ (by omega), ← e]
        exact h.sink_mem
    · have e := tendsto_nhds_unique (h.tendsto_atBot z hz) hb
      exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one le_rfl (e ▸ h.source_mem)
        D.mem_zeros
  · obtain ⟨⟨y, t⟩, e'⟩ := D.mem_range w hw s
    have hy := (m.collar_mem_range_iff h y t).1 ⟨z, e.symm.trans e'.symm⟩
    have hs : y ∈ D.side :=
      D.collar_mem_range_param_iff.1 ⟨(w, s), e'.symm⟩
    rcases hy with rfl | rfl
    exacts [hu hs, hl hs]

/-- The twisted flow carries the knot. -/
theorem carriesKnot_twistFlow :
    (D.twistFlow hΦ hΦ' h0 hC hfix hcentre).toLinearZeroFlow.CarriesKnot K := by
  have key : ∀ t z, (D.twistFlow hΦ hΦ' h0 hC hfix hcentre).flow t (K z) = H.flow t (K z) :=
    fun t z => D.twistFlow_of_notMem hΦ hΦ' h0 hC hfix hcentre
      (D.notMem_range_param h hu hl z) t
  refine ⟨h.continuous, h.injective, ?_, ?_, fun t z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [D.twistFlow_zeros]; exact h.source_mem
  · rw [D.twistFlow_zeros]; exact h.sink_mem
  · rw [key]; exact h.flow_mem t z
  · simpa only [key] using h.tendsto_atBot z hz
  · simpa only [key] using h.tendsto_atTop z hz

/-- The feet are kept. -/
theorem upperFoot_lowerFoot_twistSurface :
    (D.twistSurface hΦ hΦ' h0 hC hfix hcentre).upperFoot K = m.upperFoot K ∧
      (D.twistSurface hΦ hΦ' h0 hC hfix hcentre).lowerFoot K = m.lowerFoot K := by
  have key : ∀ z : Circle, z ≠ 1 → z ≠ -1 → m.foot (K z) ∉ D.side →
      (D.twistSurface hΦ hΦ' h0 hC hfix hcentre).foot (K z) = m.foot (K z) :=
    fun z h1 h2 hs => by
      have hr := m.mem_range_collar h h1 h2
      have e : (D.twistSurface hΦ hΦ' h0 hC hfix hcentre).collar (m.coords (K z)) = K z :=
        (D.twistSurface_collar_of_notMem hΦ hΦ' h0 hC hfix hcentre hs _).trans
          (m.collar_coords hr)
      conv_lhs => rw [← e]
      exact congrArg Prod.fst
        ((D.twistSurface hΦ hΦ' h0 hC hfix hcentre).coords_collar (m.coords (K z)))
  have hne : ∀ θ : ℝ, Real.sin θ ≠ 0 → Circle.exp θ ≠ 1 ∧ Circle.exp θ ≠ -1 := fun θ hθ =>
    have him : ∀ c : Circle, Circle.exp θ = c → Real.sin θ = (c : ℂ).im := fun c e => by
      rw [← e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    ⟨fun e => hθ (by simpa using him _ e), fun e => hθ (by simpa using him _ e)⟩
  have hp : Real.sin (π / 2) ≠ 0 := by simp
  have hm : Real.sin (-(π / 2)) ≠ 0 := by simp
  exact ⟨key _ (hne _ hp).1 (hne _ hp).2 hu, key _ (hne _ hm).1 (hne _ hm).2 hl⟩

end Canon.HeegaardFlow.MiddleSurface.BranchDisc

end
