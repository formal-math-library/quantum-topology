/-
Data of monopole Floer theory with at most one irreducible critical class.
-/
import Canon.Lemmas.Supplements.Monopole.CrossingCounts
import Canon.Lemmas.Supplements.Monopole.CrossingExists
import Canon.Lemmas.Supplements.Monopole.EndFramings
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.Tower.Numbers
import Canon.Lemmas.MonopoleFloer.Tower.SphereDatum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.MonopoleFloer.IntegralHomology

/-!
# Data with no irreducible class and with one

A closed three-manifold that has data with a single reducible zero, as the three-sphere, has regular
data without irreducible critical classes, and others with one.

## Main result

* `MonopoleFloer.HasOneZero.exists_classes`: the classes and the trajectories between them.
-/

open scoped Manifold ContDiff
open Set Manifold Metric
open Supplements.Monopole (exists_framings exists_isCrossed)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- Regular data have orientation data. -/
private theorem nonempty_orientationData
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) : Nonempty (OrientationData he u q) := by
  obtain ⟨r, _, hr⟩ := exists_framings hu hu0 hq ha.1
  exact ⟨⟨hu, hu0, r, fun a => (hr a).1, fun a => .ofFraming (hr a).2⟩⟩

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- Trajectories inside the boundary have no irreducible end. -/
private theorem rigidReducibleTrajectories_eq_empty {x y : CriticalClass he u q}
    (h : x ∈ irreducibleClasses he u q ∨ y ∈ irreducibleClasses he u q) :
    rigidReducibleTrajectories he u q x y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro P ⟨γ, hγ, -, hγ0, -⟩
  have key {z : CriticalClass he u q} {l : Filter ℝ} [l.NeBot]
      (hz : ∃ c, z.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) :
      z ∉ irreducibleClasses he u q := fun ⟨c, hc, h0⟩ => by
    obtain ⟨c', hc', h2⟩ := hz
    refine h0.ne' ?_
    rw [FurtherProofs.MonopoleKnot.radius_eq_of_isRepresentedBy hc hc']
    exact tendsto_nhds_unique h2.2.1 (by simp [hγ0])
  exact h.elim (key hγ.2.2.2.1) (key hγ.2.2.2.2)

/-- Data with a single reducible zero give others with `k` irreducible classes, for `k = 0, 1`. -/
theorem HasOneZero.exists_classes {a : Y → Fin 3 → ℝ} (h : HasOneZero he u q a) {k : ℕ}
    (hk : k ≤ 1) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y)
      (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y),
      IsFloerDatum o s he u q ∧ Nonempty (OrientationData he u q) ∧
      ∃ (p : Y) (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ})
        (M : ℤ → CriticalClass he u q), Function.Injective M ∧
        (irreducibleClasses he u q).encard = k ∧ stableClasses he u q = M '' Ioi 0 ∧
        unstableClasses he u q = M '' Iic 0 ∧
        (∀ x y, rigidReducibleTrajectories he u q x y = ∅) ∧
        (∀ i j, i ≠ j + 1 → cutReducibleTrajectories he u q σ (M i) (M j) = ∅) ∧
        ∀ x ∈ irreducibleClasses he u q, ∀ y ∈ irreducibleClasses he u q ∪ stableClasses he u q,
          rigidTrajectories he u q x y = ∅ ∧ cutTrajectories he u q σ x y = ∅ := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have ha := h.isAdmissiblePerturbation
    obtain ⟨p⟩ : Nonempty Y := inferInstance
    obtain ⟨σ, hσ⟩ := exists_isGenericSection h.contMDiff_field h.field_ne_zero h.isTame ha p
    obtain ⟨F⟩ := h.nonempty_diracBasis
    obtain ⟨N, hN⟩ := h.exists_equiv F
    have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u :=
      ⟨h.contMDiff_field.continuous, h.field_ne_zero, fun x hx => by
        simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    refine ⟨o, .mk u hu, _, he, u, q,
      ⟨e.positive, ⟨hu, rfl⟩, h.contMDiff_field, h.isTame, ha⟩,
      nonempty_orientationData h.contMDiff_field h.field_ne_zero h.isTame ha, p, ⟨σ, hσ⟩,
      fun i => N (i - 1), fun i j hij => by simpa using hij, by
        simp [h.irreducibleClasses_eq_empty], ?_, ?_,
      fun x y => (h.rigidTrajectories_eq_empty x y).2, fun i j hij => ?_, by
        simp [h.irreducibleClasses_eq_empty]⟩
    · ext x
      obtain ⟨i, rfl⟩ := N.surjective x
      rw [h.mem_stableClasses_iff hN]
      exact ⟨fun hi => ⟨i + 1, mem_Ioi.2 (by omega), by simp⟩, fun ⟨j, hj, hj'⟩ => by
        have := mem_Ioi.1 hj
        have := N.injective hj'
        omega⟩
    · ext x
      obtain ⟨i, rfl⟩ := N.surjective x
      rw [h.mem_unstableClasses_iff hN]
      exact ⟨fun hi => ⟨i + 1, mem_Iic.2 (by omega), by simp⟩, fun ⟨j, hj, hj'⟩ => by
        have := mem_Iic.1 hj
        have := N.injective hj'
        omega⟩
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨γ, hγ, -, hm, -⟩
      have h4 := (h.eq_of_hasDimension hN hγ).2 hm
      omega
  · obtain ⟨o, hu, q, p, σ, hd, hσ, b, M, deg, hc⟩ := exists_isCrossed h
    refine ⟨o, .mk u hu, _, he, u, q, hd, nonempty_orientationData hd.2.2.1 hu.2.1 hd.2.2.2.1
      hd.2.2.2.2, p, ⟨σ, hσ⟩, M, hc.injective, by simp [hc.irreducibleClasses_eq],
      hc.stableClasses_eq, hc.unstableClasses_eq, fun x y => ?_,
      fun i j hij => hc.cutReducibleTrajectories_eq_empty σ hij, fun x hx y hy => ?_⟩
    · have hall (x : CriticalClass he u q) : x ∈ irreducibleClasses he u q ∨ ∃ i, M i = x := by
        have hx : x ∈ irreducibleClasses he u q ∪ stableClasses he u q ∪ unstableClasses he u q :=
          union_classes_eq_univ hd.2.2.1 hu.2.1 hd.2.2.2.1 hd.2.2.2.2.1 ▸ mem_univ x
        rw [hc.stableClasses_eq, hc.unstableClasses_eq] at hx
        obtain (hx | ⟨i, -, hi⟩) | ⟨i, -, hi⟩ := hx
        exacts [.inl hx, .inr ⟨i, hi⟩, .inr ⟨i, hi⟩]
      obtain hx | ⟨i, rfl⟩ := hall x
      · exact rigidReducibleTrajectories_eq_empty (.inl hx)
      obtain hy | ⟨j, rfl⟩ := hall y
      · exact rigidReducibleTrajectories_eq_empty (.inr hy)
      exact hc.rigidReducibleTrajectories_eq_empty i j
    · obtain rfl : x = b := by rwa [hc.irreducibleClasses_eq] at hx
      exact ⟨hc.rigidTrajectories_eq_empty hy, hc.cutTrajectories_eq_empty σ hy⟩

end MonopoleFloer
