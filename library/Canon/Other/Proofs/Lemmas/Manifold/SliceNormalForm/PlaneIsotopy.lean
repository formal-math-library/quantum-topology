import Canon.Other.Proofs.Lemmas.Manifold.SliceMotion

/-!
# Isotopies of the slice as slice motions

An isotopy of the plane with compact support in the open part of a slice is the restriction of a
slice motion of the region, and a slice motion keeps the part of the slice inside the region and
above the floor.

## Main results

* `Canon.exists_sliceMotion_of_isotopy`, `Canon.IsSliceMotion.mapsTo`.
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {D : Set E3}

/-- An isotopy of the plane with compact support in an open set of the slice inside a closed
region, above the floor, is the restriction of a slice motion of the region. -/
theorem exists_sliceMotion_of_isotopy (hD : IsClosed D) {U : Set ℂ}
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {φ : ℂ → ℂ}
    (hφ : IsIsotopicToIdIn 𝓘(ℝ, ℂ) U φ) :
    ∃ h : E3 → E3, IsSliceMotion D h ∧ sliceMap h = φ := by
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, K, hK, hKU, hfix⟩ := hφ
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦ hΦ'
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- the isotopy, resting before time zero and after time one
  let Ψ : ℝ × ℂ → ℂ := fun p ↦ Φ (Real.smoothTransition p.1) p.2
  have hΨ : ContDiff ℝ ∞ Ψ := (contMDiff_iff_contDiff.1 hΦ).comp
    ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  let G : ℝ × ℂ → ℂ := fun p ↦ (Φ (Real.smoothTransition p.1)).symm p.2
  have hG : ContDiff ℝ ∞ G := (contMDiff_iff_contDiff.1 hΦ').comp
    ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  let X : ℝ × ℂ → ℂ := fun p ↦ fderiv ℝ Ψ (p.1, G p) (1, 0)
  have hX : ContDiff ℝ ∞ X :=
    ((hΨ.fderiv_right (by simp)).comp (contDiff_fst.prodMk hG)).clm_apply contDiff_const
  have hline : ∀ s q, HasDerivAt (fun u ↦ Ψ (u, q)) (fderiv ℝ Ψ (s, q) (1, 0)) s := fun s q ↦
    (hΨ.differentiable (by simp) (s, q)).hasFDerivAt.comp_hasDerivAt
      (f := fun u ↦ (u, q)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s q))
  have hsupp : ∀ p, p ∉ Icc (0 : ℝ) 1 ×ˢ K → X p = 0 := by
    rintro ⟨s, q⟩ hp
    have hrest : (fun u ↦ Ψ (u, G (s, q))) =ᶠ[𝓝 s] fun _ ↦ Ψ (s, G (s, q)) := by
      by_cases hq : q ∈ K
      · rcases not_and_or.1 (fun h : 0 ≤ s ∧ s ≤ 1 ↦ hp ⟨h, hq⟩) with hs | hs
        · filter_upwards [eventually_lt_nhds (not_le.1 hs)] with u hu
          simp [Ψ, Real.smoothTransition.zero_of_nonpos hu.le,
            Real.smoothTransition.zero_of_nonpos (not_le.1 hs).le]
        · filter_upwards [eventually_gt_nhds (not_le.1 hs)] with u hu
          simp [Ψ, Real.smoothTransition.one_of_one_le hu.le,
            Real.smoothTransition.one_of_one_le (not_le.1 hs).le]
      · have e : G (s, q) = q := by
          show (Φ _).symm q = q
          conv_lhs => rw [← hfix (Real.smoothTransition s) q hq]
          exact (Φ _).symm_apply_apply q
        exact Eventually.of_forall fun u ↦ by simp [Ψ, e, hfix _ q hq]
    exact (hline s (G (s, q))).unique ((hasDerivAt_const s _).congr_of_eventuallyEq hrest)
  obtain ⟨h, hh, -, htr⟩ := exists_sliceMotion_of_planeField hD hUD hX hK hKU hsupp
  refine ⟨h, hh, funext fun q ↦ ?_⟩
  have key := htr (fun s ↦ Ψ (s, q)) fun s ↦ by
    have e : G (s, Ψ (s, q)) = q := (Φ _).symm_apply_apply q
    show HasDerivAt (fun u ↦ Ψ (u, q)) (fderiv ℝ Ψ (s, G (s, Ψ (s, q))) (1, 0)) s
    rw [e]
    exact hline s q
  simp only [Ψ, Real.smoothTransition.zero, Real.smoothTransition.one, h0] at key
  rw [sliceMap, key, sliceCoord_slicePoint]

/-- A smooth family of maps of the plane with smooth inverses, which starts at the identity and
moves no point outside a compact part of a set, ends at an isotopy inside the set. -/
theorem isIsotopicToIdIn_of_family {C U : Set ℂ} {g f : ℝ → ℂ → ℂ} (hC : IsCompact C)
    (hCU : C ⊆ U) (hg : ContDiff ℝ ∞ (uncurry g)) (hf : ContDiff ℝ ∞ (uncurry f))
    (hfg : ∀ s q, f s (g s q) = q) (hgf : ∀ s q, g s (f s q) = q) (hg0 : ∀ q, g 0 q = q)
    (hgC : ∀ s, ∀ q ∉ C, g s q = q) : IsIsotopicToIdIn 𝓘(ℝ, ℂ) U (g 1) := by
  refine ⟨fun s ↦ ⟨⟨g s, f s, hfg s, hgf s⟩,
    (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hf.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩,
    ?_, ?_, hg0, rfl, C, hC, hCU, hgC⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.contMDiff

namespace IsSliceMotion

variable {h : E3 → E3}

/-- A slice motion is the identity on the floor and below. -/
theorem sliceMap_of_nonpos (hh : IsSliceMotion D h) {q : ℂ} (hq : q.im ≤ 0) :
    sliceMap h q = q := by
  rw [sliceMap, hh.1.apply_of_nonpos (by simpa using hq), sliceCoord_slicePoint]

/-- A slice motion permutes the points of the slice. -/
theorem injective_sliceMap (hh : IsSliceMotion D h) : Injective (sliceMap h) := fun a b e ↦ by
  apply slicePoint_injective
  apply hh.1.1.bijective.1
  rw [← hh.slicePoint_sliceMap, e, hh.slicePoint_sliceMap]

/-- A slice motion keeps the part of the slice inside the region and above the floor. -/
theorem mapsTo (hh : IsSliceMotion D h) :
    MapsTo (sliceMap h) {q | slicePoint q ∈ interior D ∧ 0 < q.im}
      {q | slicePoint q ∈ interior D ∧ 0 < q.im} := by
  rintro q ⟨hq, hq'⟩
  refine ⟨?_, lt_of_not_ge fun hle ↦ ?_⟩
  · obtain ⟨g, hg, hl, hr⟩ := hh.1.exists_inverse
    rw [hh.slicePoint_sliceMap]
    have hopen : IsOpen (g ⁻¹' interior D) := isOpen_interior.preimage hg.contDiff.continuous
    have hsub : g ⁻¹' interior D ⊆ D := fun x hx ↦ by
      exact hh.1.2.1.subset ⟨g x, interior_subset hx, hr x⟩
    exact interior_maximal hsub hopen (show g (h _) ∈ interior D by rwa [hl])
  · exact absurd hq' (not_lt.2 ((hh.injective_sliceMap (hh.sliceMap_of_nonpos hle)) ▸ hle))

end IsSliceMotion

end Canon

end
