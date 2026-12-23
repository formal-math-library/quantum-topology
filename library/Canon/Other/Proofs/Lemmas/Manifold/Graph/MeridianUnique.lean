import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseOn
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A strand of a graph has one meridian class

About every inner point of a strand of a ribbon graph in an oriented 3-manifold there is a small
copy of space with that strand as its axis. So any two meridians of a strand are homologous in the
complement of the graph, the inner points of an arc being those of an injective curve on the line.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_meridianChart`
* `Canon.EmbeddedRibbonGraph.loopHomologyClass_meridian_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The line as the open unit interval. -/
private def unitLine (x : ℝ) : ℝ := 1 / 2 + Real.arctan x / π

private lemma unitLine_mem (x : ℝ) : unitLine x ∈ Ioo (0 : ℝ) 1 := by
  have h₁ := Real.arctan_lt_pi_div_two x
  have h₂ := Real.neg_pi_div_two_lt_arctan x
  have hπ := Real.pi_pos
  constructor
  · have : -(1 / 2 : ℝ) < Real.arctan x / π := by rw [lt_div_iff₀ hπ]; linarith
    simp only [unitLine]; linarith
  · have : Real.arctan x / π < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
    simp only [unitLine]; linarith

private lemma unitLine_strictMono : StrictMono unitLine := fun x y h => by
  have := div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos
  simp only [unitLine]; linarith

private lemma unitLine_tan {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    unitLine (Real.tan (π * (u - 1 / 2))) = u := by
  have hπ := Real.pi_pos
  rw [unitLine, Real.arctan_tan (by nlinarith [hu.1]) (by nlinarith [hu.2])]
  field_simp
  ring

private lemma continuous_tan_comp {s : ℝ → ℝ} (hs : Continuous s)
    (hu : ∀ z, s z ∈ Ioo (0 : ℝ) 1) : Continuous fun z => Real.tan (π * (s z - 1 / 2)) := by
  refine continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := Real.tan) ?_
    (continuous_const.mul (hs.sub continuous_const)).continuousAt
  refine Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;>
    nlinarith [Real.pi_pos, (hu z).1, (hu z).2]

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)

/-- About an inner point of a strand, inside any neighbourhood, there is a copy of space with the
strand as its axis, centred at the point. -/
theorem exists_meridianChart (o : ManifoldOrientation (𝓡 3) M) {e : T.Strand} {t : ℝ}
    (ht : t ∈ interior (T.domain e)) {U : Set M} (hU : U ∈ nhds (T.curve e t)) :
    ∃ φ s, IsMeridianChart o T.image (T.curve e) φ s ∧ s 0 = t ∧ range φ ⊆ U ∧
      ∀ z, s z ∈ interior (T.domain e) := by
  obtain ⟨φ, s, hl, hi, ho, hr, hK, hs, hsc, hs1, ha⟩ := T.exists_strandBox o ht hU
  set v : E3 := !₂[1, 0, 1]
  have hτl : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x : E3 => x + v) y := fun y =>
    InvOn.isLocalDiffeomorphAt (g := fun x : E3 => x - v) (U := univ) (V := univ)
      ⟨fun x _ => add_sub_cancel_right x v, fun x _ => sub_add_cancel x v⟩ isOpen_univ isOpen_univ
      (mapsTo_univ _ _) (mapsTo_univ _ _)
      (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)).contMDiffOn
      (contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)).contMDiffOn (mem_univ y)
  have hτo : ∀ y, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (fun x : E3 => x + v) y := fun y => by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
      (show HasFDerivAt (fun x : E3 => x + v) (ContinuousLinearMap.id ℝ E3) y from
        (hasFDerivAt_id y).add_const v).fderiv]
    show 0 < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
    simp
  refine ⟨fun x => φ (x + v), fun z => s (z + 1),
    { localDiffeomorph := fun x => (hτl x).comp (K := 𝓡 3) (P := M) (hl _)
      injective := hi.comp fun x y e => add_right_cancel e
      oriented := fun x => PreservesOrientationAt.comp (f := fun y : E3 => y + v) (g := φ) (ho _)
        (hτo x) ((hl _).mdifferentiableAt (by simp)) ((hτl x).mdifferentiableAt (by simp))
      mem_iff := fun x => (hK _).trans (by simp [v])
      strictMono := hs.comp fun z z' h => by linarith
      continuous_param := hsc.comp (continuous_id.add continuous_const)
      axis := fun z => by
        refine Eq.trans ?_ (ha (z + 1)).2.1
        congr 1
        ext k; fin_cases k <;> simp [v] }, by simp [hs1],
    (range_comp_subset_range (· + v) φ).trans hr, fun z => (ha _).1⟩

/-- **Any two meridians of a strand are homologous.** -/
theorem loopHomologyClass_meridian_eq (e : T.Strand) {μ μ' : C(Circle, ↥T.imageᶜ)}
    (h : IsMeridianLoop o T.image (T.curve e) (T.domain e) μ)
    (h' : IsMeridianLoop o T.image (T.curve e) (T.domain e) μ') :
    loopHomologyClass μ = loopHomologyClass μ' := by
  rcases e with i | i
  · refine IsMeridianLoop.loopHomologyClass_eq
      (fun t t' e => (T.isFramedLinkBand.injective i i t t' e).2) (fun t => ?_) h h'
    obtain ⟨φ, s, hφ, hs0, -⟩ := T.exists_meridianChart o (e := .inl i) (t := t)
      (by simp [domain]) Filter.univ_mem
    exact ⟨φ, s, hφ, hs0⟩
  · -- the inner points, as an injective curve on the line
    let a : ℝ → M := fun x => T.curve (.inr i) (unitLine x)
    have hconv : ∀ {μ : C(Circle, ↥T.imageᶜ)},
        IsMeridianLoop o T.image (T.curve (.inr i)) (T.domain (.inr i)) μ →
          IsMeridianLoop o T.image a univ μ := by
      rintro μ ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, ha⟩, h6⟩
      have hu : ∀ z, s z ∈ Ioo (0 : ℝ) 1 := fun z =>
        ⟨lt_of_le_of_lt (ha (z - 1)).1.1 (hs (by linarith)),
          lt_of_lt_of_le (hs (by linarith)) (ha (z + 1)).1.2⟩
      refine ⟨φ, h1, h2, h3, h4, ⟨fun z => Real.tan (π * (s z - 1 / 2)), fun x y hxy => ?_,
        continuous_tan_comp hsc hu, fun z => ⟨mem_univ _, ?_⟩⟩, h6⟩
      · refine unitLine_strictMono.lt_iff_lt.1 ?_
        rw [unitLine_tan (hu x), unitLine_tan (hu y)]
        exact hs hxy
      · show φ _ = T.curve _ (unitLine _)
        rw [unitLine_tan (hu z)]
        exact (ha z).2
    refine IsMeridianLoop.loopHomologyClass_eq (a := a) (fun t t' e => ⟨0, ?_⟩) (fun t => ?_)
      (hconv h) (hconv h')
    · have := congrArg Prod.snd (T.injOn_edge (x₁ := (i, unitLine t)) (x₂ := (i, unitLine t'))
        (Ioo_subset_Icc_self (unitLine_mem t)) (Ioo_subset_Icc_self (unitLine_mem t')) e)
      simpa using (unitLine_strictMono.injective this).symm
    · obtain ⟨φ, s, hφ, hs0, -, hs'⟩ := T.exists_meridianChart o (e := .inr i) (t := unitLine t)
        (by simpa [domain] using unitLine_mem t) Filter.univ_mem
      have hu : ∀ z, s z ∈ Ioo (0 : ℝ) 1 := fun z => by simpa [domain] using hs' z
      refine ⟨φ, fun z => Real.tan (π * (s z - 1 / 2)),
        ⟨hφ.localDiffeomorph, hφ.injective, hφ.oriented, hφ.mem_iff, fun x y hxy => ?_,
          continuous_tan_comp hφ.continuous_param hu, fun z => ?_⟩, ?_⟩
      · refine unitLine_strictMono.lt_iff_lt.1 ?_
        rw [unitLine_tan (hu x), unitLine_tan (hu y)]
        exact hφ.strictMono hxy
      · show φ _ = T.curve _ (unitLine _)
        rw [unitLine_tan (hu z)]
        exact hφ.axis z
      · exact unitLine_strictMono.injective ((unitLine_tan (hu 0)).trans hs0)

end EmbeddedRibbonGraph

end Canon

end
