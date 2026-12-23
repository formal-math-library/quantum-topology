/-
The moduli space of trajectories in one homotopy class has one dimension.
-/
import Canon.Lemmas.Supplements.Monopole.PathClasses.Functional
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Reducible.Ends
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis

/-!
# The dimensions of the moduli spaces of the homotopy classes

For a regular perturbation the moduli space `M_z(a, b)` of the trajectories in one homotopy class
has the same dimension everywhere, and so has its reducible part.  If the first Chern class is
torsion, the dimension only depends on the ends.  Otherwise it is determined by the change of the
functional, which is the same along all trajectories in the class.

## Main results

* `Supplements.Monopole.exists_hasDimension_class`: **the dimension of a class**.
* `Supplements.Monopole.exists_hasReducibleDimension`: **the dimension of the reducible part**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

section

variable {D : SliceDatum}
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : D.BlownUpClass} {γ γ' : ℝ → BlownUp D.Slice}
  {hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ}
  {hγ' : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ'} {m n : ℕ}

include ha

/-- Between irreducible classes the dimension only depends on the homotopy class. -/
private theorem hasDimension_eq_of_mem_irreducibleClasses
    (h : trajectoryClass D.field_ne_zero hγ = trajectoryClass _ hγ')
    (haO : a ∈ irreducibleClasses _ _ _) (hbO : b ∈ irreducibleClasses _ _ _)
    (hm : HasDimension D.isLocalFrameOn D.field D.perturbation γ m)
    (hn : HasDimension D.isLocalFrameOn D.field D.perturbation γ' n) : m = n := by
  have hs {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) := isSmoothField_blowDown hc.1
  obtain ⟨c₀, hc₀, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c₁, hc₁, h₁⟩ := hγ.2.2.2.2
  obtain ⟨c₀', hc₀', h₀'⟩ := hγ'.2.2.2.1
  obtain ⟨c₁', hc₁', h₁'⟩ := hγ'.2.2.2.2
  have h1 := functional_sub_eq h hc₀ hc₁ hc₀' hc₁' h₀ h₁ h₀' h₁'
  rw [SliceDatum.hasDimension_iff_flow ha hγ haO hbO hc₀ h₀ hc₁ h₁] at hm
  rw [SliceDatum.hasDimension_iff_flow ha hγ' haO hbO hc₀' h₀' hc₁' h₁'] at hn
  have h2 {a : D.BlownUpClass} {c c' : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c)
      (hc' : a.IsRepresentedBy _ _ _ c') : 2 * Real.pi ^ 2 * D.flow c.blowDown c'.blowDown =
        D.functional c'.blowDown - D.functional c.blowDown := by
    obtain ⟨g, hg, rfl⟩ := hc.areGaugeEquivalent D.field_ne_zero hc'
    rw [blowDown_gauge]
    exact SliceDatum.flow_gaugeField hg (hs hc.1.1)
  have h3 : D.flow c₀.blowDown c₀'.blowDown = D.flow c₁.blowDown c₁'.blowDown := by
    have h4 : 2 * Real.pi ^ 2 * D.flow c₀.blowDown c₀'.blowDown =
        2 * Real.pi ^ 2 * D.flow c₁.blowDown c₁'.blowDown := by
      rw [h2 hc₀ hc₀', h2 hc₁ hc₁']
      linarith
    exact_mod_cast mul_left_cancel₀ (by positivity) h4
  have h4 := SliceDatum.flow_add (hs hc₀.1.1) (hs hc₀'.1.1) (hs hc₁'.1.1)
  have h5 := SliceDatum.flow_add (hs hc₀.1.1) (hs hc₁.1.1) (hs hc₁'.1.1)
  omega

/-- The dimension of the reducible part only depends on the ends. -/
private theorem hasReducibleDimension_eq (hγ : IsTrajectory _ _ _ a b γ)
    (hγ' : IsTrajectory _ _ _ a b γ') (h0 : ∀ t, (γ t).radius = 0) (h0' : ∀ t, (γ' t).radius = 0)
    (hm : HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ m)
    (hn : HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ' n) : m = n := by
  have hf : HasFlatConnection D.isLocalFrameOn D.field := by
    obtain ⟨c, hc, h⟩ := hγ.2.2.2.1
    refine of_not_not fun hf => ha.2.2 hf c hc.1 (tendsto_nhds_unique h.2.1 ?_)
    simp [h0]
  obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts hf ha
  have h1 := hdeg.sub_eq_of_radius_eq_zero hγ h0 hm
  have h2 := hdeg.sub_eq_of_radius_eq_zero hγ' h0' hn
  omega

/-- The dimension only depends on the homotopy class. -/
private theorem hasDimension_eq (h : trajectoryClass D.field_ne_zero hγ = trajectoryClass _ hγ')
    (hm : HasDimension D.isLocalFrameOn D.field D.perturbation γ m)
    (hn : HasDimension D.isLocalFrameOn D.field D.perturbation γ' n) : m = n := by
  by_cases hf : HasFlatConnection D.isLocalFrameOn D.field
  · by_cases hab : a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _
    · have h0 {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ) :=
        radius_eq_zero_of_isTrajectory D.contMDiff_field D.field_ne_zero D.isTame (.inl hab.1) hγ
      have h1 {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ) {n : ℕ} :=
        hasDimension_iff_hasReducibleDimension D.contMDiff_field D.field_ne_zero D.isTame hγ (h0 hγ)
          (n := n) (.inl hab.1)
      exact hasReducibleDimension_eq ha hγ hγ' (h0 hγ) (h0 hγ') ((h1 hγ).1 hm) ((h1 hγ').1 hn)
    · obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts hf ha
      have h1 := hdeg.sub_eq hγ hab hm
      have h2 := hdeg.sub_eq hγ' hab hn
      omega
  · have hO (a : D.BlownUpClass) : a ∈ irreducibleClasses _ _ _ := by
      obtain ⟨c, rfl⟩ := Quot.exists_rep a
      exact ⟨c.1, ⟨c.2, rfl⟩, c.2.1.2.1.lt_of_ne' (ha.2.2 hf c.1 c.2)⟩
    exact hasDimension_eq_of_mem_irreducibleClasses ha h (hO a) (hO b) hm hn

end

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q}

attribute [local instance] configurationTopology

include hu hq ha

/-- **The moduli space of a homotopy class** of trajectories has a dimension. -/
theorem exists_hasDimension_class
    (z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b)) :
    ∃ n, ∀ γ (hγ : IsTrajectory he u q a b γ), trajectoryClass hu0 hγ = z →
      HasDimension he u q γ n := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  by_cases hz : ∃ γ, ∃ hγ : IsTrajectory he u q a b γ, trajectoryClass hu0 hγ = z
  · obtain ⟨γ, hγ, rfl⟩ := hz
    obtain ⟨n, hn⟩ := (MonopoleFloer.exists_hasDimension hu hu0 hq hγ ha.1).1
    refine ⟨n, fun γ' hγ' h => ?_⟩
    obtain ⟨m, hm⟩ := (MonopoleFloer.exists_hasDimension hu hu0 hq hγ' ha.1).1
    exact hasDimension_eq (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) ha h hm
      hn ▸ hm
  · exact ⟨0, fun γ hγ h => absurd ⟨γ, hγ, h⟩ hz⟩

include hu0 in
variable (a b) in
/-- **The reducible part of a moduli space** has a dimension. -/
theorem exists_hasReducibleDimension : ∃ n, ∀ γ, IsTrajectory he u q a b γ →
    (∀ t, (γ t).radius = 0) → HasReducibleDimension he u q γ n := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  by_cases hz : ∃ γ, IsTrajectory he u q a b γ ∧ ∀ t, (γ t).radius = 0
  · obtain ⟨γ, hγ, h0⟩ := hz
    obtain ⟨n, hn⟩ := (MonopoleFloer.exists_hasDimension hu hu0 hq hγ ha.1).2
    refine ⟨n, fun γ' hγ' h0' => ?_⟩
    obtain ⟨m, hm⟩ := (MonopoleFloer.exists_hasDimension hu hu0 hq hγ' ha.1).2
    exact hasReducibleDimension_eq (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ =>
      trivial⟩) ha hγ' hγ h0' h0 hm hn ▸ hm
  · exact ⟨0, fun γ hγ h => absurd ⟨γ, hγ, h⟩ hz⟩

end Supplements.Monopole
