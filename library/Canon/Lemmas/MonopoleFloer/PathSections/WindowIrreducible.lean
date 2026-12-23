/-
Limits of trajectories of low dimension without reducible critical points.
-/
import Canon.Lemmas.MonopoleFloer.DimensionUnique
import Canon.Lemmas.MonopoleFloer.PathSections.Basic
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.MonopoleFloer.Stable.RegularData

/-!
# Limits of trajectories without reducible critical points

If the first Chern class is not torsion, an admissible perturbation has no reducible critical
points.  The trajectories in moduli spaces of dimension at most two run between finitely many
classes, with one bound for their energies and rates.  Up to gauge transformations they subconverge
at time zero to trajectories of the same kind.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_le_of_not_hasFlatConnection`: **the
  bounds**.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_subseq_of_not_hasFlatConnection`: **the limits**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- Gauge transforms of trajectories lie in moduli spaces of the same dimension. -/
theorem IsLowWithin.gauge
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y} (h : IsLowWithin he u q T γ) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) :
    IsLowWithin he u q T fun t => (γ t).gauge (e := e) he u g := by
  obtain ⟨⟨a, b, hγ⟩, hT, n, hn, hd⟩ := h
  refine ⟨⟨a, b, hγ.gauge hu hu0 hq hg⟩, hT, n, hn, hd.gauge hu hu0 hq hg hγ fun k v hv => ?_⟩
  obtain rfl | ⟨rfl, -⟩ := hT
  exacts [trivial, hv]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Trajectories of low dimension run between the classes of monopoles, if there are no reducible
critical points. -/
theorem exists_isTrajectory_of_isLowWithin (hall : D.allowed = univ)
    (hi : IsIrreducible D.isLocalFrameOn D.field D.perturbation) {T : Set (ℝ → Tangent D.Slice)}
    {γ : ℝ → BlownUp D.Slice} (h : IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ) :
    ∃ (a b : D.CriticalClass) (n : Fin 3),
      IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ ∧
        HasDimension D.isLocalFrameOn D.field D.perturbation γ n := by
  have hx (a : D.BlownUpClass) : ∃ a' : D.CriticalClass, a'.1 = a :=
    let ⟨x, _, hx⟩ := exists_isMonopole hi a
    ⟨⟨a, x, hall ▸ mem_univ x, hx⟩, rfl⟩
  obtain ⟨⟨a, b, hγ⟩, hT, n, hn, hd⟩ := h
  obtain ⟨a, rfl⟩ := hx a
  obtain ⟨b, rfl⟩ := hx b
  refine ⟨a, b, ⟨n, by omega⟩, hγ, ?_⟩
  obtain rfl | ⟨-, h0⟩ := hT
  · exact hd
  · obtain ⟨c, hc, h⟩ := hγ.2.2.2.1
    exact (hi c hc.1 (tendsto_nhds_unique h.2.1 (by simp [h0]))).elim

variable (hf : ¬ HasFlatConnection D.isLocalFrameOn D.field)
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
include hf ha

/-- **The energies and rates** of trajectories of low dimension are bounded, if there are no
reducible critical points. -/
theorem exists_forall_le_of_not_hasFlatConnection : ∃ A L, ∀ γ T,
    IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ →
      (∀ s t, ∫ τ in s..t, fieldNorm D.frame 0
        (gradient D.isLocalFrameOn D.field D.perturbation (γ τ).blowDown) ^ 2 ≤ A) ∧
      ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ L := by
  have hi := isIrreducible_of_isAdmissiblePerturbation ha hf
  let D' : SliceDatum := { D with allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial }
  have hD : D'.IsRegular := isRegular_of_isIrreducible ha hi rfl
  have := hD.finite_criticalClass
  choose A hA using fun p : D'.CriticalClass × D'.CriticalClass × Fin 3 =>
    hD.exists_integral_gradient_le p.1 p.2.1 p.2.2
  choose L hL using fun p : D'.CriticalClass × D'.CriticalClass × Fin 3 =>
    hD.exists_abs_rate_le rfl p.1 p.2.1 p.2.2
  obtain ⟨A', hA'⟩ := (finite_range A).bddAbove
  obtain ⟨L', hL'⟩ := (finite_range L).bddAbove
  refine ⟨A', L', fun γ T h => ?_⟩
  obtain ⟨a, b, n, hγ, hd⟩ := exists_isTrajectory_of_isLowWithin (D := D') rfl hi h
  exact ⟨fun s t => (hA (a, b, n) γ hγ hd s t).trans (hA' (mem_range_self _)),
    fun t => (hL (a, b, n) γ hγ hd t).trans (hL' (mem_range_self _))⟩

/-- **Limits of trajectories of low dimension** for perturbations without reducible critical
points.  Nothing breaks off if the limit lies in a moduli space of dimension two. -/
theorem exists_subseq_of_not_hasFlatConnection {R : ℝ} {γ : ℕ → ℝ → BlownUp D.Slice}
    (hγ : ∀ i, ∃ T, IsLowWithin D.isLocalFrameOn D.field D.perturbation T (γ i))
    (hR : ∀ i, |rate D.isLocalFrameOn D.field D.perturbation (γ i 0)| ≤ R) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a b : D.BlownUpClass,
      (∀ i, IsTrajectory _ _ _ a b (γ (ψ i))) ∧ ∃ γ₀ : ℝ → BlownUp D.Slice,
      (∃ T, IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ₀) ∧
      |rate D.isLocalFrameOn D.field D.perturbation (γ₀ 0)| ≤ R ∧
      (∃ g : ℕ → D.Slice → ℂ, (∀ i, g i ∈ gaugeGroup D.Slice) ∧
        TendsToPair D.frame (fun i => (γ (ψ i) 0).gauge D.isLocalFrameOn D.field (g i)) (γ₀ 0)) ∧
      ((∀ t, 0 < (γ₀ t).radius) ∧ HasDimension D.isLocalFrameOn D.field D.perturbation γ₀ 2 ∨
          (∀ t, (γ₀ t).radius = 0) ∧
            HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ₀ 2 →
        IsTrajectory _ _ _ a b γ₀ ∧
          ((∀ t, (γ₀ t).radius = 0) → ∀ i t, (γ (ψ i) t).radius = 0) ∧
          MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i => γ (ψ i)) γ₀) := by
  have hi := isIrreducible_of_isAdmissiblePerturbation ha hf
  let D' : SliceDatum := { D with allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial }
  have hD : D'.IsRegular := isRegular_of_isIrreducible ha hi rfl
  have := hD.finite_criticalClass
  choose T hT using hγ
  choose a b n hγ hd using fun i => exists_isTrajectory_of_isLowWithin (D := D') rfl hi (hT i)
  -- infinitely many of the trajectories have the same ends
  obtain ⟨p, h0⟩ : ∃ p, ∃ᶠ i in atTop, (a i, b i, n i) = p := by
    by_contra! h
    obtain ⟨i, hi⟩ := (eventually_all.2 h).exists
    exact hi _ rfl
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop h0
  have h1 (i : ℕ) :
      IsTrajectory D'.isLocalFrameOn D'.field D'.perturbation p.1 p.2.1 (γ (φ i)) := by
    rw [← hφ' i]
    exact hγ (φ i)
  have h2 (i : ℕ) : HasDimension D'.isLocalFrameOn D'.field D'.perturbation (γ (φ i)) p.2.2 := by
    rw [← hφ' i]
    exact hd (φ i)
  obtain ⟨ψ, hψ, -, a', b', γ₀, h3, ⟨g, hg, h4⟩, d, hdp, h5, h6⟩ :=
    hD.exists_subseq_isTrajectory rfl h1 h2
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have h7 (t : ℝ) : 0 < (γ₀ t).radius := by
    obtain ⟨x, y, z, hx, -, hz, rfl⟩ := isTrajectory_iff.1 h3
    exact (isConfiguration_blowUp D.isLocalFrameOn (isSmoothField_slice hz.smooth t)
      (hz.spinor_ne_zero hu hu0 D.isTame hx.isMonopole.spinor_ne_zero t)).2
  refine ⟨φ ∘ ψ, hφ.comp hψ, p.1.1, p.2.1.1, fun i => h1 (ψ i), γ₀,
    ⟨univ, ⟨a'.1, b'.1, h3⟩, .inl rfl, d, by omega, h5⟩, ?_, ⟨g, hg, h4⟩, ?_⟩
  · have hc (i : ℕ) := (h1 (ψ i)).2.1 0
    refine le_of_tendsto (h4.tendsto_rate hu hu0 D.isTame (.of_forall fun i =>
      (hc i).gauge hn (hg i) hu0) (h3.2.1 0)).abs (.of_forall fun i => ?_)
    rw [rate_gauge hu hu0 D.isTame (hg i) (hc i).1]
    exact hR _
  · rintro (⟨-, h8⟩ | ⟨h8, -⟩)
    · obtain rfl := HasDimensionWithin.eq_of_hasDimensionWithin _ _ _ h8 h5
      obtain ⟨rfl, rfl, h9⟩ := h6 (by omega)
      exact ⟨h3, fun h => absurd (h 0) (h7 0).ne', h9⟩
    · exact absurd (h8 0) (h7 0).ne'

end FurtherProofs.MonopoleKnot.SliceDatum
