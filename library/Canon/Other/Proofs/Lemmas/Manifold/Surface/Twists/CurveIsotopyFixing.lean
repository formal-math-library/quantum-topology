import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands

/-!
# Isotopy extension keeping a crossing curve

A smooth family of curves which cross a given curve once, always at one point, is followed by maps
isotopic to the identity which fix every point of that curve: in bands about the members whose
fibre over zero runs along it, the maps fix that fibre.

## Main results

* `Canon.exists_isIsotopicToIdIn_of_family_fixing`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The parameters of the points of a fibred band on the fibre curve are the small ones. -/
theorem IsFibredBand.exists_of_mem_strip {e : ℝ × ℝ → F} {a : SimpleClosedCurve (𝓡 2) F} {w : ℝ}
    (hb : IsFibredBand e a w) {t : ℝ} (ht : a t ∈ e '' strip w) :
    ∃ s, |s| < w ∧ a t = e (0, s) := by
  obtain ⟨t', ⟨h₁, h₂⟩, e'⟩ := a.periodic.exists_mem_Ico one_pos t (-(1 / 2))
  have hw := hb.width_lt
  have hlt : |t'| < w := abs_lt.2
    ⟨not_le.1 fun h => hb.avoid (t' + 1) ⟨by linarith, by linarith⟩
      (by rw [a.periodic, ← e']; exact ht),
      not_le.1 fun h => hb.avoid t' ⟨h, by linarith⟩ (e' ▸ ht)⟩
  exact ⟨t', hlt, by rw [e', hb.fibre t' hlt]⟩

/-- A smooth family of curves in an open set, each of which crosses a curve `y` once, at the fixed
point `y 0`, is followed by maps isotopic to the identity inside the set which fix every point of
`y`. -/
theorem exists_isIsotopicToIdIn_of_family_fixing (o : ManifoldOrientation (𝓡 2) F)
    {H : ℝ × ℝ → F} (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ H)
    (hper : ∀ u t, H (u, t + 1) = H (u, t)) {U : Set F} (hU : IsOpen U)
    {y : SimpleClosedCurve (𝓡 2) F} (h0 : ∀ u ∈ Icc (0 : ℝ) 1, H (u, 0) = y 0)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ γ : SimpleClosedCurve (𝓡 2) F, (∀ t, γ t = H (u, t)) ∧
      γ.range ⊆ U ∧ y.IsTransverse γ ∧ ∀ s t, y s = γ t → ∃ m : ℤ, s = m) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ (∀ t, h (H (0, t)) = H (1, t)) ∧ EqOn h id y.range := by
  refine isPreconnected_Icc.induction₂'
    (fun a b => ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ (∀ t, h (H (a, t)) = H (b, t)) ∧
      EqOn h id y.range)
    (fun a ha => ?_)
    (fun a b c _ _ _ ⟨g, hg, hab, hgy⟩ ⟨g', hg', hbc, hgy'⟩ => ⟨g' ∘ g, hg'.comp hg,
      fun t => by simp [hab, hbc], fun z hz => by rw [comp_apply, hgy hz]; exact hgy' hz⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨γ, hγ, hγU, hyγ, hone⟩ := hfam a ha
  obtain ⟨e, w, -, hb, hcore, heU⟩ :=
    exists_isFibredBand o (by rw [hγ, h0 a ha]) hyγ hone hU hγU
  obtain ⟨he', hrange⟩ := hb.band.isBand_squeezeLine
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (he'.eventually_exists_isotopy finrank_euclideanSpace_fin hH hper fun t => by
      simp [squeezeLine, hcore, hγ]), self_mem_nhdsWithin] with b ⟨h, hh, hab, hfix⟩ hbI
  have hy : EqOn h id y.range := by
    rintro _ ⟨t, rfl⟩
    by_cases hmem : y t ∈ e '' strip w
    · obtain ⟨s, hs, e'⟩ := hb.exists_of_mem_strip hmem
      obtain ⟨s', rfl⟩ : ∃ s', squeezeLine w s' = s := ⟨_, squeezeLine_tan hb.band.pos hs⟩
      rw [id, e']
      exact hfix 0 s' (by rw [h0 a ha, h0 b hbI])
    · exact hh.apply_of_notMem (hrange ▸ hmem)
  obtain ⟨g, hg, hl, -⟩ := hh.exists_inverse
  exact ⟨⟨h, hh.mono (hrange ▸ heU), hab, hy⟩, g, hg.mono (hrange ▸ heU),
    fun t => by rw [← hab t]; exact hl _,
    fun z hz => ((congrArg g (hy hz)).symm.trans (hl z) :)⟩

end Canon
