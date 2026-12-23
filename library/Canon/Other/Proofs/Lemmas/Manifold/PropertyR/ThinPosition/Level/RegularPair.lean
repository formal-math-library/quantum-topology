import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.RobustDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Sweep

/-!
# A regular level without side discs

Copies of a level function on a plane domain, equal on the frontier, are swept by the levels of an
interval. If no copy has a low disc at a level where another copy has a high one, and at one level
of the first copy there is no high disc and at another no low one, then some copy has a regular
level with neither.

## Main results

* `Canon.exists_regular_pair_without_side_disc`
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- The sweep of side discs: some regular pair of a copy and a level has neither a low nor a high
disc. -/
theorem exists_regular_pair_without_side_disc {Ω : Set ℂ} {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    (hA : ∀ i, IsPreconnected (A i)) (hAΩ : Ωᶜ = ⋃ i, A i) (hc : IsClosed Ω) {F : ℝ → ℂ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (univ ×ˢ Ω))
    (hfr : ∀ t, ∀ z ∈ frontier Ω, F t z = F 0 z)
    {R : Set (ℝ × ℝ)} (hR : ∀ p ∈ R, IsRegularLevel Ω fun z => F p.1 z - p.2)
    (hmove : ∀ t r, (t, r) ∈ R → ∃ᶠ t' in 𝓝[≠] t, (t', r) ∈ R)
    (hexcl : ∀ t t' r, t ≠ t' → (t, r) ∈ R → (t', r) ∈ R → ∀ P Q,
      IsLowDisc Ω (fun z => F t z - r) P → ¬IsLowDisc Ω (fun z => r - F t' z) Q)
    {a b : ℝ} {C : Finset ℝ} (hreg : ∀ r ∈ Ioo a b, r ∉ C → ((0 : ℝ), r) ∈ R)
    (hcrit : ∀ c ∈ C, c ∈ Ioo a b → ∃ ε η : ℝ, 0 < ε ∧ 0 ≤ η ∧
      (∀ s ∈ Icc (c - ε) (c + ε), s ≠ c → ((0 : ℝ), s) ∈ R) ∧
      (∀ t ∈ Icc 0 η, (t, c - ε) ∈ R ∧ (t, c + ε) ∈ R) ∧
      ∃ r ∈ Ioo (c - ε) (c + ε), (r < c ∧ ∀ s ∈ Icc r (c + ε), (η, s) ∈ R) ∨
        (c < r ∧ ∀ s ∈ Icc (c - ε) r, (η, s) ∈ R))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo a b) (hr₂ : r₂ ∈ Ioo a b)
    (hr₁R : ((0 : ℝ), r₁) ∈ R) (hr₂R : ((0 : ℝ), r₂) ∈ R)
    (h₁ : ∀ P, ¬IsLowDisc Ω (fun z => r₁ - F 0 z) P)
    (h₂ : ∀ P, ¬IsLowDisc Ω (fun z => F 0 z - r₂) P) :
    ∃ p ∈ R, (∀ P, ¬IsLowDisc Ω (fun z => F p.1 z - p.2) P) ∧
      ∀ P, ¬IsLowDisc Ω (fun z => p.2 - F p.1 z) P := by
  by_contra! hall
  set L : Set (ℝ × ℝ) := {p | ∃ P, IsRobustLowDisc Ω (fun z => F p.1 z - p.2) P}
  set U : Set (ℝ × ℝ) := {p | ∃ P, IsRobustLowDisc Ω (fun z => p.2 - F p.1 z) P}
  have hF' : ContinuousOn (fun q : (ℝ × ℝ) × ℂ => F q.1.1 q.2) (univ ×ˢ Ω) :=
    hF.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℂ => (q.1.1, q.2)).continuousOn
      fun q hq => ⟨trivial, hq.2⟩
  have hsnd : ContinuousOn (fun q : (ℝ × ℝ) × ℂ => q.1.2) (univ ×ˢ Ω) := by fun_prop
  have hL : IsOpen L := isOpen_iff_eventually.2 fun p ⟨P, hP⟩ =>
    ((hP.eventually hc (hF'.sub hsnd) fun q z hz z' hz' => by
      linarith [hfr q.1 z hz, hfr q.1 z' hz', hfr p.1 z hz, hfr p.1 z' hz'])).mono
        fun q hq => ⟨P, hq⟩
  have hU : IsOpen U := isOpen_iff_eventually.2 fun p ⟨P, hP⟩ =>
    ((hP.eventually hc (hsnd.sub hF') fun q z hz z' hz' => by
      linarith [hfr q.1 z hz, hfr q.1 z' hz', hfr p.1 z hz, hfr p.1 z' hz'])).mono
        fun q hq => ⟨P, hq⟩
  have hneg : ∀ p ∈ R, IsRegularLevel Ω fun z => p.2 - F p.1 z := fun p hp => by
    simpa only [neg_sub] using (hR p hp).neg
  have hlow : ∀ p ∈ R, p ∈ L → ∃ P, IsLowDisc Ω (fun z => F p.1 z - p.2) P :=
    fun p hp ⟨_, hP⟩ => hP.exists_isLowDisc (hR p hp)
  have hhigh : ∀ p ∈ R, p ∈ U → ∃ P, IsLowDisc Ω (fun z => p.2 - F p.1 z) P :=
    fun p hp ⟨_, hP⟩ => hP.exists_isLowDisc (hneg p hp)
  have hcover : R ⊆ L ∪ U := fun p hp => by
    by_cases h : ∃ P, IsLowDisc Ω (fun z => F p.1 z - p.2) P
    · obtain ⟨P, hP⟩ := h
      exact .inl (hP.exists_isRobustLowDisc (hR p hp) A hA hAΩ)
    · obtain ⟨P, hP⟩ := hall p hp (not_exists.1 h)
      exact .inr (hP.exists_isRobustLowDisc (hneg p hp) A hA hAΩ)
  refine not_both_kinds_of_sweep hL hU hcover (fun t t' r ht ht' hl hu => ?_) hreg hcrit hr₁ hr₂
    ((hcover hr₁R).resolve_right fun h => ?_) ((hcover hr₂R).resolve_left fun h => ?_)
  · -- a high disc stays one in some other copy
    obtain ⟨t'', ⟨ht'', hu''⟩, hne⟩ : ∃ t'', ((t'', r) ∈ R ∧ (t'', r) ∈ U) ∧ t ≠ t'' := by
      rcases eq_or_ne t t' with rfl | hne
      · have hev : ∀ᶠ t'' in 𝓝[≠] t, (t'', r) ∈ U ∧ t ≠ t'' :=
          Eventually.and (nhdsWithin_le_nhds ((Continuous.prodMk_left r).continuousAt
            |>.preimage_mem_nhds (hU.mem_nhds hu)))
            (eventually_nhdsWithin_of_forall fun _ h => Ne.symm h)
        obtain ⟨t'', hR'', hU'', hne⟩ := ((hmove t r ht).and_eventually hev).exists
        exact ⟨t'', ⟨hR'', hU''⟩, hne⟩
      · exact ⟨t', ⟨ht', hu⟩, hne⟩
    obtain ⟨P, hP⟩ := hlow _ ht hl
    obtain ⟨Q, hQ⟩ := hhigh _ ht'' hu''
    exact hexcl t t'' r hne ht ht'' P Q hP hQ
  · obtain ⟨P, hP⟩ := hhigh _ hr₁R h
    exact h₁ P hP
  · obtain ⟨P, hP⟩ := hlow _ hr₂R h
    exact h₂ P hP

end Canon

end
