/-
Smooth forms on compactified configurations in coordinates with corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Orthant.Extension
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.NodeScale
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeReading

/-!
# Smooth forms on compactified configurations up to the corners

The compactified space of configurations of a closed manifold is a manifold with corners.  Near each
of its points it has tree coordinates, and the relative scales of clusters, which are some of them,
are at least zero there and positive on the configurations of distinct points.  A form on these
configurations is smooth on the compactified space exactly when in all tree coordinates it extends
smoothly to vanishing relative scales.

## Main definitions

* `QuantisationTheory.BVBFV.TreeChart.corner`: the coordinates of the compactified configurations.

## Main results

* `QuantisationTheory.BVBFV.isSmoothOnCompactification_iff_corner`: smooth up to the corners.
* `QuantisationTheory.BVBFV.range_configurationTerm`: the forms in regular functionals.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **Extension near a point of an orthant** that is given by linear coordinates. -/
theorem exists_contDiff_eqOn_functionals_nhds {ι E W : Type} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [DecidableEq ι] {ℓ : ι → E →L[ℝ] ℝ} {e : ι → E}
    (he : ∀ i j, ℓ i (e j) = if i = j then 1 else 0) {U : Set E} (hU : IsOpen U) {f : E → W}
    (hf : ContDiffOn ℝ ∞ f (U ∩ {x | ∀ i, 0 ≤ ℓ i x})) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set E) (g : E → W), IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ g ∧
      EqOn g f (V ∩ {x | ∀ i, 0 ≤ ℓ i x}) := by
  have := Fintype.ofFinite ι
  set a := Fintype.equivFin ι
  let inc : E → (Fin (Fintype.card ι) → ℝ) × E := fun x => (fun i => ℓ (a.symm i) x, x)
  let ret : (Fin (Fintype.card ι) → ℝ) × E → E := fun p =>
    p.2 + ∑ i, (p.1 (a i) - ℓ i p.2) • e i
  have hinc : ContDiff ℝ ∞ inc :=
    (contDiff_pi.2 fun i => (ℓ (a.symm i)).contDiff).prodMk contDiff_id
  have hret : ContDiff ℝ ∞ ret := contDiff_snd.add (ContDiff.sum fun i _ =>
    (((contDiff_apply ℝ ℝ (a i)).comp contDiff_fst).sub
      ((ℓ i).contDiff.comp contDiff_snd)).smul contDiff_const)
  have hri : ∀ x, ret (inc x) = x := fun x => by simp [ret, inc]
  have hℓ : ∀ i p, ℓ i (ret p) = p.1 (a i) := fun i p => by
    simp [ret, he]
  obtain ⟨V, g, hV, hxV, -, hg, -, hgf⟩ := exists_contDiff_eqOn_orthant_nhds
    (hU.preimage hret.continuous) (f := f ∘ ret)
    (hf.comp hret.contDiffOn fun p hp => ⟨hp.1, fun i => (hℓ i p).symm ▸ hp.2 (a i)⟩)
    (x₀ := inc x₀) (show ret (inc x₀) ∈ U from (hri x₀).symm ▸ hx₀)
  refine ⟨inc ⁻¹' V, g ∘ inc, hV.preimage hinc.continuous, hxV, hg.comp hinc, fun x hx => ?_⟩
  exact (hgf ⟨hx.1, fun i => hx.2 (a.symm i)⟩).trans (congrArg f (hri x))

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {ε : N → EuclideanSpace ℝ (Fin D)}

/-- The coordinates of the compactified configurations: no relative scale is negative. -/
def TreeChart.corner (C : TreeChart (n := n) ε m) : Set (PowerVector n m) :=
  C.coords ∩ {q | ∀ S, 0 ≤ C.tree.relScale q S}

variable [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]
  {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}

/-- **Smooth forms on the compactified configurations** are the forms on configurations of distinct
points that in all tree coordinates extend smoothly to vanishing relative scales. -/
theorem isSmoothOnCompactification_iff_corner
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) :
    IsSmoothOnCompactification κ ↔ ∀ C : TreeChart (n := n) ε m,
      ∃ w : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ w C.corner ∧ EqOn (C.reading κ) w C.inner := by
  constructor
  · intro hκ C
    obtain ⟨Θ, hΘ, hκΘ⟩ := hκ D ε h₁ h₂ h₃
    refine ⟨fun q => (Θ (C.blowup q)).compContinuousLinearMap (fderiv ℝ C.blowup q), ?_, ?_⟩
    · exact (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hΘ.comp_contDiffOn C.contDiffOn_blowup).prodMk
          (C.contDiffOn_blowup.fderiv_of_isOpen C.isOpen_coords le_rfl))).mono inter_subset_left
    · refine fun q hq => Eq.trans ?_ (TreeChart.reading_blowupPull h₁ h₂.injective Θ hq)
      exact congrArg (fun α : PowerVector n m [⋀^Fin d]→L[ℝ] ℝ =>
        α.compContinuousLinearMap (C.pointDeriv q))
          (ContinuousAlternatingMap.ext (hκΘ _ (TreeChart.injective_point hq)))
  · intro h
    obtain ⟨Θ, hΘ, hκΘ⟩ := exists_blowupPullback_of_local (ε := ε) (γ := fun y w => κ y w)
      fun z₀ hz₀ => by
        choose c hc using exists_eq_of_mem_closure h₁.continuous hz₀
        obtain ⟨T, hnodes, haxes, -⟩ := exists_tree h₁ h₂ h₃ hz₀ hc
        obtain ⟨C, hz, -⟩ := exists_treeChart h₁ h₂ h₃ hz₀ hc T hnodes haxes
        obtain ⟨w, hw, hκw⟩ := h C
        obtain ⟨V, g, hV, hzV, hg, hgw⟩ := exists_contDiff_eqOn_functionals_nhds
          C.tree.scaleFunctional_axisVector C.isOpen_coords hw (C.mapsTo_toCoords hz)
        have hO : IsOpen (C.domain ∩ C.toCoords ⁻¹' V) :=
          C.contDiffOn_toCoords.continuousOn.isOpen_inter_preimage C.isOpen_domain hV
        refine ⟨_, hO.mem_nhds ⟨hz, hzV⟩, fun z => (g (C.toCoords z)).compContinuousLinearMap
          (fderiv ℝ C.toCoords z), ?_, fun y hy hyO w' => ?_⟩
        · exact (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
            ((hg.comp_contDiffOn C.contDiffOn_toCoords).prodMk
              (C.contDiffOn_toCoords.fderiv_of_isOpen C.isOpen_domain le_rfl))).mono
                inter_subset_left
        · obtain ⟨hq, hpos, -⟩ := C.toCoords_spec hy hyO.1
          have hgκ : g (C.toCoords (blowupMap (ε ∘ y))) =
              C.reading κ (C.toCoords (blowupMap (ε ∘ y))) :=
            (hgw ⟨hyO.2, fun S => (hpos S).le⟩).trans (hκw ⟨hq, hpos⟩).symm
          rw [← C.reading_toCoords h₁ h₂.injective h₃ κ hy hyO.1, ← hgκ]
          rfl
    intro D' ε' h₁' h₂' h₃'
    obtain ⟨Θ', hΘ', h'⟩ :=
      exists_blowupPullback_eq h₁ h₂.injective h₃ h₁' h₂'.injective h₃' hΘ
    exact ⟨Θ', hΘ', fun y hy w => (hκΘ y hy w).trans (h' y hy w)⟩

/-- **The summands of regular functionals**: for any coefficient, number of points and places of the
fields their forms are those that in all tree coordinates extend smoothly to vanishing relative
scales. -/
theorem range_configurationTerm (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) (k : ℕ) :
    (range fun t : ConfigurationTerm n N k => (⟨t.weight, t.points, t.place, t.degree, t.kernel⟩ :
      ℂ × (m : ℕ) × (Fin k → Fin m) × (d : ℕ) × ((Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ))) =
      {x | ∀ C : @TreeChart n D N _ _ ε x.2.1,
        ∃ w : PowerVector n x.2.1 → PowerVector n x.2.1 [⋀^Fin x.2.2.2.1]→L[ℝ] ℝ,
          ContDiffOn ℝ ∞ w C.corner ∧ EqOn (C.reading x.2.2.2.2) w C.inner} := by
  refine Subset.antisymm (range_subset_iff.2 fun t =>
    (isSmoothOnCompactification_iff_corner h₁ h₂ h₃).1 t.isSmooth) ?_
  rintro ⟨c, m, p, d, κ⟩ hκ
  exact ⟨⟨c, m, p, d, κ, (isSmoothOnCompactification_iff_corner h₁ h₂ h₃).2 hκ⟩, rfl⟩

end QuantisationTheory.BVBFV

end
