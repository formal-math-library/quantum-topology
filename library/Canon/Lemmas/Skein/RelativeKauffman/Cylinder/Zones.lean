/-
The relative Kauffman skein module of the cylinder: the end zones of a relative link and their
blends lie near the framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Blend

/-!
# The end zones lie near the framed points

* `exists_endZone_blendZone_subset`: for a parametrised relative link of the cylinder and an open
  set containing the framed points, the end zones and the blended end zones to every sufficiently
  small depth lie in the open set, for every profile with values in `[0, 1]` and every `ε`.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- The end germs of the rectangles of a parametrised relative link are continuous on the
rectangle. -/
theorem continuousOn_endGerm_of_isRelLinkParam {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    (j : Fin m) (e : Bool) :
    ContinuousOn (endGerm a j e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have ha : ContinuousOn (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := (hp.2.2.1 j).continuousOn
  cases e
  · exact ha.congr fun p _ => by simp [endGerm]
  · have hflip : Continuous fun p : ℝ × ℝ => (1 - p.1, -p.2) := by fun_prop
    refine (ha.comp hflip.continuousOn fun p hp => ?_).congr fun p _ => by simp [endGerm]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2], by linarith [hp.2.1]⟩

/-- The end of an end germ of a parametrised relative link lies on a framed point. -/
theorem endGerm_zero_mem_framed {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (j : Fin m) (e : Bool)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ∃ i, endGerm a j e (0, t) = ξ i (-t) := by
  obtain ⟨i, i', h⟩ := hp.2.2.2.2.2.2.2.1 j
  cases e
  · exact ⟨i, by simpa [endGerm] using (h t ht).1⟩
  · refine ⟨i', ?_⟩
    have := (h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
    simpa [endGerm] using this

/-- One end germ: all points between the germ and the cone over its end, to a small depth, lie
in a given open set containing the framed points. -/
theorem exists_forall_germ_add_smul_mem {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    {U : Set E3} (hU : IsOpen U) (hξU : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U) (j : Fin m)
    (e : Bool) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ c ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) θ, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm a j e (s, t) + c • (coneArc (endGerm a j e (0, t)) s - endGerm a j e (s, t)) ∈ U := by
  set g := endGerm a j e with hg
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_endGerm_of_isRelLinkParam hp j e
  set S : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) with hS
  have hScomp : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set Ψ : ℝ × ℝ × ℝ → E3 := fun q =>
    g q.2 + q.1 • (coneArc (g (0, q.2.2)) q.2.1 - g q.2) with hΨ
  have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => g q.2) S :=
    hgc.comp continuous_snd.continuousOn fun q hq => hq.2
  have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ => g (0, q.2.2)) S := by
    have hψ : Continuous fun q : ℝ × ℝ × ℝ => ((0 : ℝ), q.2.2) := by fun_prop
    exact hgc.comp hψ.continuousOn fun q hq => ⟨⟨le_rfl, zero_le_one⟩, hq.2.2⟩
  have hΨc : ContinuousOn Ψ S := by
    have hs : Continuous fun q : ℝ × ℝ × ℝ => 1 - q.2.1 := by fun_prop
    have hcone : ContinuousOn (fun q : ℝ × ℝ × ℝ => coneArc (g (0, q.2.2)) q.2.1) S := by
      unfold coneArc
      exact continuousOn_const.add (hs.continuousOn.smul (h2.sub continuousOn_const))
    exact h1.add (continuous_fst.continuousOn.smul (hcone.sub h1))
  have hD : IsCompact (S ∩ Ψ ⁻¹' Uᶜ) :=
    hScomp.of_isClosed_subset (hΨc.preimage_isClosed_of_isClosed hScomp.isClosed hU.isClosed_compl)
      inter_subset_left
  have hzero : ∀ q ∈ S ∩ Ψ ⁻¹' Uᶜ, 0 < q.2.1 := by
    rintro ⟨c, s, t⟩ ⟨hq, hq'⟩
    rcases hq.2.1.1.lt_or_eq with hpos | h0
    · exact hpos
    · exfalso
      apply hq'
      obtain ⟨i, hi⟩ := endGerm_zero_mem_framed hp j e hq.2.2
      have hs0 : s = 0 := h0.symm
      have : Ψ (c, s, t) = ξ i (-t) := by
        simp only [hΨ, hs0, coneArc_zero, sub_self, smul_zero, add_zero]
        exact hi
      rw [this]
      exact hξU i (-t) ⟨by linarith [hq.2.2.2], by linarith [hq.2.2.1]⟩
  rcases (S ∩ Ψ ⁻¹' Uᶜ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun c hc s hs t ht => ?_⟩
    by_contra hnot
    have : (c, s, t) ∈ S ∩ Ψ ⁻¹' Uᶜ := ⟨⟨hc, hs, ht⟩, hnot⟩
    rw [hemp] at this
    exact this
  · obtain ⟨q₀, hq₀, hmin⟩ := hD.exists_isMinOn hne
      (continuous_fst.comp continuous_snd).continuousOn
    have hq₀1 : q₀.2.1 ≤ 1 := hq₀.1.2.1.2
    refine ⟨q₀.2.1 / 2, half_pos (hzero q₀ hq₀), fun c hc s hs t ht => ?_⟩
    by_contra hnot
    have hmem : (c, s, t) ∈ S ∩ Ψ ⁻¹' Uᶜ :=
      ⟨⟨hc, ⟨hs.1, by linarith [hs.2]⟩, ht⟩, hnot⟩
    have := hmin hmem
    simp only [mem_ofPred_eq, Function.comp] at this
    linarith [hs.2, hzero q₀ hq₀]

/-- **The zones lie near the framed points.**  For a parametrised relative link of the cylinder
and an open set `U` containing the framed points there is a depth up to which the end zones, and
their blends for every profile with values in `[0, 1]` and every `ε`, lie in `U`. -/
theorem exists_endZone_blendZone_subset {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    {U : Set E3} (hU : IsOpen U) (hξU : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ≤ θ₀, endZone a θ ⊆ U ∧
      ∀ (χ : ℝ → ℝ) (ε : ℝ), (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → blendZone χ ε a θ ⊆ U := by
  choose θ hθ hθU using fun je : Fin m × Bool =>
    exists_forall_germ_add_smul_mem hp hU hξU je.1 je.2
  obtain ⟨θ₀, hθ₀, hle⟩ : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ je, θ₀ ≤ θ je := by
    rcases isEmpty_or_nonempty (Fin m × Bool) with hemp | hne
    · exact ⟨1, one_pos, fun je => (hemp.false je).elim⟩
    · obtain ⟨je₀, hje₀⟩ := Finite.exists_min θ
      exact ⟨θ je₀, hθ je₀, hje₀⟩
  refine ⟨θ₀, hθ₀, fun θ' hθ' => ⟨?_, fun χ ε hχ => ?_⟩⟩
  · rintro x ⟨j, e, s, hs, t, ht, rfl⟩
    have := hθU (j, e) 0 ⟨le_rfl, zero_le_one⟩ s ⟨hs.1, hs.2.trans (hθ'.trans (hle (j, e)))⟩ t ht
    simpa using this
  · rintro x ⟨j, e, s, hs, t, ht, rfl⟩
    exact hθU (j, e) (χ (s / ε)) (hχ _) s ⟨hs.1, hs.2.trans (hθ'.trans (hle (j, e)))⟩ t ht

end RelKauffmanCylinder

end Skein
