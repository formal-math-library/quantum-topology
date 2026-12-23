/-
Differentials of the second kind of a complex torus are fixed by one period.
-/
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PeriodsUnique

/-!
# Differentials of the second kind on the torus

Two forms with one pole and the same singular part differ by a holomorphic form, so by a multiple
of the differential of the coordinate; when both periods along the first circle vanish, the
multiple is zero.

## Main results

* `FarTopology.PlumbedTorus.exists_eq_smul_differential_of_expansion`: a form off a point whose
  expansion there has no negative powers is a multiple of the differential.
* `FarTopology.PlumbedTorus.expansion_unique`: the expansion of a normalised form is unique.
-/

open Set Filter LaurentSeries FarTopology.ConformalBlocks
open Manifold (FlatTorus)
open Manifold.FlatTorus (pt windingClassTwo)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarTopology.PlumbedTorus

variable {k : ℤ}

/-- A form which is holomorphic off a point, where its expansion has no negative powers, is off
the point a multiple of the differential of the coordinate. -/
theorem exists_eq_smul_differential_of_expansion {x : FlatTorus 2}
    {ξ : OpenPartialHomeomorph (FlatTorus 2) ℂ}
    (hξ : letI := chartedSpace k; ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FlatTorus 2))
    (hx : x ∈ ξ.source) (hξx : ξ x = 0) {η : CovectorField (FlatTorus 2)}
    (hη : letI := chartedSpace k; IsHolomorphicFormOn η {x}ᶜ) {F : ℂ → ℂ} {c : LaurentSeries ℂ}
    (hc : c.IsExpansionAtZero F) (hneg : ∀ n < 0, c.coeff n = 0)
    (hF : ∀ y ∈ ξ.source \ {x}, ∀ v, η y v = F (ξ y) * coordinateDifferential ξ y v) :
    ∃ a : ℂ, ∀ y ≠ x, ∀ v, η y v = a * differential k y v := by
  let := chartedSpace k
  have : IsManifold 𝓘(ℂ) ω (FlatTorus 2) := isManifold (k := k)
  obtain ⟨A, hA, hAF, -⟩ := hc.exists_eq_zpow_mul hneg
  obtain ⟨d, hd, hdξ⟩ := differential_mem_holomorphicForms k ξ hξ
  rw [inter_univ] at hd hdξ
  have hd0 : ∀ y ∈ ξ.source, d (ξ y) ≠ 0 := fun y hy e => by
    obtain ⟨v, hv⟩ := exists_differential_ne_zero k y
    exact hv (by rw [hdξ y hy, e, zero_mul])
  set Φ : FlatTorus 2 → ℂ := fun y => A (ξ y) / d (ξ y)
  classical
  set w : CovectorField (FlatTorus 2) := Function.update η x (Φ x • differential k x)
  have hne : ∀ y ≠ x, w y = η y := fun y hy => Function.update_of_ne hy _ _
  -- near the point, off it, the form is `Φ` times the differential
  have hnear : ∀ᶠ y in 𝓝[≠] x, y ∈ ξ.source ∧ ∀ v, η y v = Φ y * differential k y v := by
    have ht : Tendsto ξ (𝓝[≠] x) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hξx ▸ (ξ.continuousAt hx).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (ξ.open_source.mem_nhds hx), self_mem_nhdsWithin]
        with y hy (hyx : y ≠ x) e
      exact hyx (ξ.injOn hy hx (e.trans hξx.symm))
    filter_upwards [nhdsWithin_le_nhds (ξ.open_source.mem_nhds hx), self_mem_nhdsWithin,
      ht.eventually hAF] with y hy (hyx : y ≠ x) hFA
    refine ⟨hy, fun v => ?_⟩
    rw [hF y ⟨hy, hyx⟩ v, hFA, zpow_zero, one_mul, hdξ y hy v, ← mul_assoc,
      div_mul_cancel₀ _ (hd0 y hy)]
  have hhol : w ∈ holomorphicForms (FlatTorus 2) := by
    intro e he
    obtain ⟨g, hg, hgη⟩ := hη e he
    obtain ⟨b, hb, hbe⟩ := differential_mem_holomorphicForms k e he
    rw [inter_univ] at hb hbe
    rw [inter_univ]
    refine ⟨fun u => if e.symm u = x then Φ x * b u else g u, ?_, fun y hy v => ?_⟩
    · rintro u ⟨y, hy, rfl⟩
      rcases eq_or_ne y x with hxy | hyx
      · subst hxy
        have hu := e.map_source hy
        have hcomp : DifferentiableAt ℂ (fun s => ξ (e.symm s)) (e y) := by
          have h := IsManifold.compatible_of_mem_maximalAtlas he hξ
          rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
          exact (show DifferentiableOn ℂ (e.symm ≫ₕ ξ) (e.symm ≫ₕ ξ).source by
            simpa using h.1.differentiableOn (by simp)).differentiableAt
            ((e.symm ≫ₕ ξ).open_source.mem_nhds ⟨hu, by simpa [e.left_inv hy] using hx⟩)
        have hA' : DifferentiableAt ℂ A (ξ (e.symm (e y))) := by
          rw [e.left_inv hy, hξx]
          exact hA.differentiableAt
        have hd' : DifferentiableAt ℂ d (ξ (e.symm (e y))) := by
          rw [e.left_inv hy]
          exact hd.differentiableAt (by
            rw [ξ.image_source_eq_target]
            exact ξ.open_target.mem_nhds (ξ.map_source hx))
        have hb' : DifferentiableAt ℂ b (e y) := hb.differentiableAt (by
          rw [e.image_source_eq_target]
          exact e.open_target.mem_nhds hu)
        refine ((((hA'.comp (e y) hcomp).div (hd'.comp (e y) hcomp)
          (by simpa [e.left_inv hy] using hd0 y hx)).mul hb').congr_of_eventuallyEq ?_
          ).differentiableWithinAt
        have hsym := (e.symm.continuousAt hu).tendsto
        rw [e.left_inv hy] at hsym
        filter_upwards [e.open_target.mem_nhds hu,
          hsym.eventually (eventually_nhdsWithin_iff.1 hnear)] with s hs hs'
        simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
        rcases eq_or_ne (e.symm s) y with h0 | h0
        · rw [if_pos h0, h0]
        · obtain ⟨-, hv⟩ := hs' h0
          rw [if_neg h0]
          obtain ⟨v, hv0⟩ := exists_differential_ne_zero k (e.symm s)
          have hsrc := e.map_target hs
          have e1 := (hgη _ ⟨hsrc, h0⟩ v).symm.trans (hv v)
          rw [hbe _ hsrc v, e.right_inv hs, ← mul_assoc] at e1
          rw [hbe _ hsrc v, e.right_inv hs] at hv0
          exact mul_right_cancel₀ (right_ne_zero_of_mul hv0) e1
      · have hu : e y ∈ e '' (e.source ∩ {x}ᶜ) := mem_image_of_mem _ ⟨hy, hyx⟩
        have hopen := (e.isOpen_image_of_subset_source
          (e.open_source.inter isOpen_compl_singleton) inter_subset_left).mem_nhds hu
        refine ((hg.differentiableAt hopen).congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [hopen] with s hs
        obtain ⟨y', ⟨hy', hy'x⟩, rfl⟩ := hs
        exact if_neg (by rw [e.left_inv hy']; exact hy'x)
    · simp only [e.left_inv hy]
      rcases eq_or_ne y x with rfl | hyx
      · rw [if_pos rfl, show w y = Φ y • differential k y from Function.update_self ..]
        show Φ y * differential k y v = _
        rw [hbe y hy v, mul_assoc]
      · rw [if_neg hyx, hne y hyx, hgη y ⟨hy, hyx⟩ v]
  obtain ⟨a, ha⟩ := exists_eq_smul_differential hhol
  refine ⟨a, fun y hy v => ?_⟩
  rw [← hne y hy, ha]
  rfl

/-- On the torus two normalised differentials of the second kind of one order at the middle of
the second circle have the same expansion. -/
theorem expansion_unique {ξ : OpenPartialHomeomorph BordismB.flatTorus.carrier ℂ}
    (hξ : letI := surfaceChartedSpace k
      ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω BordismB.flatTorus.carrier ∧
        FlatTorus.proj (pt 0 (1 / 2)) ∈ ξ.source ∧ ξ (FlatTorus.proj (pt 0 (1 / 2))) = 0)
    {m : ℕ} {η η' : CovectorField (FlatTorus 2)} {c c' : LaurentSeries ℂ}
    (h : letI := surfaceChartedSpace k
      IsNormalisedSecondKind BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (FlatTorus.proj (pt 0 (1 / 2))) ξ m η c)
    (h' : letI := surfaceChartedSpace k
      IsNormalisedSecondKind BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (FlatTorus.proj (pt 0 (1 / 2))) ξ m η' c') : c = c' := by
  let := surfaceChartedSpace k
  set x := FlatTorus.proj (pt 0 (1 / 2))
  obtain ⟨hol, hper, hpol, f, hf, hfη⟩ := h
  obtain ⟨hol', hper', hpol', f', hf', hfη'⟩ := h'
  have hdiff : ((c - c') : LaurentSeries ℂ).IsExpansionAtZero (f - f') := by
    filter_upwards [hf, hf'] with s hs hs'
    simpa [sub_mul] using hs.sub hs'
  have hsub : letI := chartedSpace k; IsHolomorphicFormOn (η + (-1 : ℂ) • η') {x}ᶜ := hol.add (hol'.const_smul (-1))
  have hF : ∀ y ∈ ξ.source \ {x}, ∀ v, (η + (-1 : ℂ) • η' : CovectorField (FlatTorus 2)) y v =
      (f - f') (ξ y) * coordinateDifferential ξ y v := fun y hy v => by
    show η y v + (-1 : ℂ) * η' y v = _
    rw [Pi.sub_apply]
    exact (congrArg₂ (fun p q : ℂ => p + (-1) * q) (hfη y hy v) (hfη' y hy v)).trans (by ring)
  obtain ⟨a, ha⟩ := exists_eq_smul_differential_of_expansion hξ.1 hξ.2.1 hξ.2.2 hsub hdiff
    (fun n hn => by rw [HahnSeries.coeff_sub, hpol n hn, hpol' n hn, sub_self]) hF
  -- the first circle misses the point, and the differential has a period along it
  have hl : ContDiff ℝ ∞ (segment (pt 1 0)) := contDiff_id.smul contDiff_const
  have hmem : ∀ t, FlatTorus.proj (segment (pt 1 0) t) ∈ ({x}ᶜ : Set (FlatTorus 2)) := fun t e => by
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 e 1
    simp [segment, pt] at hn
    have h2 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  have hw := Submodule.mem_span_singleton_self (R := ℤ) (windingClassTwo ℤ)
  have h0 := hper _ hw _ isDualLoop_segmentOne (range_subset_iff.2 hmem)
  have h1 := hper' _ hw _ isDualLoop_segmentOne (range_subset_iff.2 hmem)
  have hη := (continuous_apply_velocity hol isOpen_compl_singleton hl hmem).intervalIntegrable
    0 1 (μ := MeasureTheory.volume)
  have hη' := (continuous_apply_velocity hol' isOpen_compl_singleton hl hmem).intervalIntegrable
    0 1 (μ := MeasureTheory.volume)
  have hsum : a * pathIntegral (differential k) (FlatTorus.proj ∘ segment (pt 1 0)) =
      pathIntegral η (FlatTorus.proj ∘ segment (pt 1 0)) -
        pathIntegral η' (FlatTorus.proj ∘ segment (pt 1 0)) := by
    refine (intervalIntegral.integral_const_mul a _).symm.trans
      (Eq.trans (intervalIntegral.integral_congr fun t _ => ?_)
        (intervalIntegral.integral_sub hη hη'))
    refine (ha _ (hmem t) _).symm.trans ?_
    show (_ : ℂ) + (-1 : ℂ) * _ = _
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  replace hsum := hsum.trans ((congrArg₂ (· - ·) h0 h1).trans (sub_zero 0))
  rw [pathIntegral_differential hl] at hsum
  have ha0 : a = 0 := (mul_eq_zero.1 hsum).resolve_right fun e => by
    have e' := congrArg Complex.re e
    have hp := potential_add_one 0
    rw [zero_add] at hp
    simp [segment, cylinder_apply, pt, hp] at e'
    have := strictMono_potential zero_lt_one
    linarith
  refine sub_eq_zero.1 ((hdiff.of_eventuallyEq ?_).eq_zero_series)
  filter_upwards [nhdsWithin_le_nhds (ξ.open_target.mem_nhds (hξ.2.2 ▸ ξ.map_source hξ.2.1)),
    self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
  have hy : ξ.symm s ≠ x := fun e => hs0 (by rw [← ξ.right_inv hs, e, hξ.2.2])
  obtain ⟨d, -, hd⟩ := differential_mem_holomorphicForms k ξ hξ.1
  obtain ⟨v, hv⟩ := exists_differential_ne_zero k (ξ.symm s)
  rw [hd _ ⟨ξ.map_target hs, mem_univ _⟩ v] at hv
  have e1 := (hF _ ⟨ξ.map_target hs, hy⟩ v).symm.trans (ha _ hy v)
  rw [ha0, zero_mul, ξ.right_inv hs] at e1
  exact (mul_eq_zero.1 e1).resolve_right (right_ne_zero_of_mul hv)

end FarTopology.PlumbedTorus

end
