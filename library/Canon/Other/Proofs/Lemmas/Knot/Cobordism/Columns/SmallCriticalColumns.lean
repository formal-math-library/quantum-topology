import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.OfFine
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary

/-!
# Small columns with critical points

A fine surface has finitely many singular times, so what holds for small enough columns about each
non-degenerate critical point alone over its place holds, with one size, for all small columns
during which there is a critical point.

## Main results

* `LinkCobordism.IsFine.exists_small_critical`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- Small enough columns of a fine surface have no critical point or the property that small
columns about each non-degenerate critical point alone over its place have. -/
theorem IsFine.exists_small_critical (hT : T.IsFine) {Q : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}
    (hQ : ∀ p, T.IsNondegenerateCriticalPoint p → T.HasNoVerticalTangent p →
      (∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) →
        ∃ δ > 0, ∀ {r a b : ℝ}, r < δ → b - a < δ → p.2 ∈ Ioo a b → Q (shadowPoint p) r a b) :
    ∃ δ > 0, ∀ {R : ℝ} {centre : ℝ × ℝ} {radius s t : ℝ},
      T.IsSmallColumn δ R centre radius s t → T.IsColumn centre radius s t →
        (∀ p ∈ T.carrier, p.2 ∈ Icc s t → ¬ T.IsCriticalPoint p) ∨ Q centre radius s t := by
  let S := {τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ}
  -- one size for all the singular times
  have hev : ∀ τ ∈ S, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ τ' ∈ S, τ' ≠ τ → δ ≤ dist τ' τ) ∧
      ∀ p : SpaceTime, p.2 = τ → T.IsNondegenerateCriticalPoint p → T.HasNoVerticalTangent p →
        (∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) →
        T.IsGenericOver τ {shadowPoint p}ᶜ →
        ∀ {r a b : ℝ}, r < δ → b - a < δ → p.2 ∈ Ioo a b → Q (shadowPoint p) r a b := by
    intro τ hτ
    refine ((hT.finite.eventually_all (p := fun τ' δ => τ' ≠ τ → δ ≤ dist τ' τ)).2 fun τ' _ =>
      ?_).and ?_
    · rcases eq_or_ne τ' τ with rfl | hne
      · exact .of_forall fun _ h => absurd rfl h
      · exact eventually_nhdsWithin_of_eventually_nhds
          ((eventually_le_nhds (dist_pos.2 hne)).mono fun _ h _ => h)
    by_cases hcrit : ∃ p : SpaceTime, p.2 = τ ∧ T.IsNondegenerateCriticalPoint p ∧
        T.HasNoVerticalTangent p ∧
        (∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) ∧
        T.IsGenericOver τ {shadowPoint p}ᶜ
    swap
    · exact .of_forall fun _ p h₁ h₂ h₃ h₄ h₅ =>
        absurd ⟨p, h₁, h₂, h₃, h₄, h₅⟩ hcrit
    obtain ⟨p₀, hp₀, hnd, hv, halone, hgen₀⟩ := hcrit
    obtain ⟨δ, hδ, h⟩ := hQ p₀ hnd hv halone
    refine (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hδ)).mono
      fun e he p hp hnd' _ _ hgen => ?_
    -- no other such point at the time
    obtain rfl : p = p₀ := by
      refine halone p hnd'.1.1 (hp.trans hp₀.symm) (not_not.1 fun hne => ?_)
      exact (hgen₀.1 p ⟨hnd'.1.1, hp, hne⟩).1 hnd'.1
    exact fun hr hab => h (hr.trans_le he) (hab.trans_le he)
  obtain ⟨δ, hδS, hδ⟩ := (((hT.finite.eventually_all).2 hev).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun {R centre radius s t} hsmall hcol => or_iff_not_imp_left.2 fun hcrit => ?_⟩
  obtain ⟨p, hp, hpt, hc⟩ : ∃ p ∈ T.carrier, p.2 ∈ Icc s t ∧ T.IsCriticalPoint p := by
    simpa only [not_forall, not_not, exists_prop] using hcrit
  have hmem := hcol.mem_columnPiece hc hpt
  have hpin : p.2 ∈ Ioo s t :=
    ⟨hpt.1.lt_of_ne fun e => (hcol.generic_start.1 p ⟨hp, e.symm, mem_univ _⟩).1 hc,
      hpt.2.lt_of_ne fun e => (hcol.generic_end.1 p ⟨hp, e, mem_univ _⟩).1 hc⟩
  obtain ⟨hr, hlen, ⟨τ, hτ, hbad⟩ | ⟨-, hfar⟩⟩ := hsmall
  swap
  · exact absurd hmem.2.1 (hfar p hp hpt)
  have hpS : p.2 ∈ S := ⟨hcol.subset hpt, fun hg => (hg.1 p ⟨hp, rfl, mem_univ _⟩).1 hc⟩
  have hτS : τ ∈ S := ⟨hcol.subset (Ioo_subset_Icc_self hτ), fun hg =>
    hbad (hg.mono (subset_univ _))⟩
  obtain rfl : τ = p.2 := by
    by_contra hne
    refine ((hδS _ hpS).1 τ hτS hne).not_gt ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2, hpin.1, hpin.2]
  obtain ⟨p₀, hp₀, hnd, hv, halone, hgen⟩ | ⟨a₀, b₀, F, u, hF, hu, he, -⟩ :=
    hT.event p.2 hpS.1 hpS.2
  · obtain rfl : centre = shadowPoint p₀ := by
      by_contra hne
      exact hbad (hgen.mono (singleton_subset_iff.2 hne))
    exact (hδS _ hpS).2 p₀ hp₀ hnd hv (hp₀.symm ▸ halone) hgen hr hlen (hp₀ ▸ hpin)
  · exact absurd hc (hF.not_isCriticalPoint hu (by rw [he]))

end Canon.LinkCobordism

end
