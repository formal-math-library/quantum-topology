/-
The complexes of monopole Floer homology modulo two are those of the source.
-/
import Canon.Lemmas.MonopoleFloer.ModTwo.Complex
import Canon.Lemmas.MonopoleFloer.SourceOperators

/-!
# The complexes of monopole Floer homology modulo two

For all data, the “to” differential and the map `U` modulo two are the operators of Kronheimer,
Mrowka, Ozsváth and Szabó, as the rows of the matrices of the counts are finite.

## Main results

* `MonopoleFloer.IsFloerDatum.conj_checkMatrix`: the “to” differential.
* `MonopoleFloer.IsFloerDatum.conj_checkMapMatrix`: the map `U`.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer.IsFloerDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (h : IsFloerDatum o s he u q)

include h

/-- Irreducible classes are not stable. -/
theorem disjoint : Disjoint (irreducibleClasses he u q) (stableClasses he u q) := by
  obtain ⟨d⟩ := h.nonempty_orientationData
  exact (disjoint_classes d.contMDiff_field d.field_ne_zero h.2.2.2.1).1

/-- The rows of the matrices of the signed counts are finite. -/
theorem finite_integral (d : OrientationData he u q) {p : Y}
    (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
    (∀ a ∈ irreducibleClasses he u q ∪ unstableClasses he u q,
      {b ∈ irreducibleClasses he u q ∪ stableClasses he u q | integralRigid d a b ≠ 0}.Finite ∧
        {b ∈ irreducibleClasses he u q ∪ stableClasses he u q | integralCut d σ a b ≠ 0}.Finite) ∧
      ∀ a, {b | integralRigidReducible d a b ≠ 0}.Finite ∧
        {b | integralCutReducible d σ a b ≠ 0}.Finite := by
  borelize Y
  obtain ⟨ho, ⟨hu, hs⟩, hus, hq, ha⟩ := id h
  obtain hf | ⟨θ, k, hk, hθ⟩ := hasFlatConnection_or_exists_hasChernValue he ho hu hs hus
  · let D : SliceDatum := ⟨Y, e, he, u, hus, d.field_ne_zero, q, hq, univ, fun _ _ _ _ => trivial⟩
    obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts (D := D) hf ha
    obtain ⟨hn, hm⟩ := SliceDatum.isGradedCount (D := D) hdeg d σ
    obtain ⟨-, hOU, hSU⟩ := SliceDatum.disjoint_classes D
    have hU {b} (hb : b ∈ irreducibleClasses he u q ∪ stableClasses he u q) :
        b ∉ unstableClasses he u q :=
      fun hb' => hb.elim (hOU.le_bot ⟨·, hb'⟩) (hSU.le_bot ⟨·, hb'⟩)
    exact ⟨fun a h0 => ⟨(hdeg.finite (deg a - 1)).subset fun b hb =>
        ⟨hU hb.1, (hn.interior a b h0 hb.1 hb.2).le⟩,
      (hdeg.finite (deg a - 2)).subset fun b hb =>
        ⟨hU hb.1, (hm.interior a b h0 hb.1 hb.2).le⟩⟩,
      fun a => ⟨SliceDatum.finite_setOf_integralRigidReducible_ne_zero (D := D) hdeg d a,
        SliceDatum.finite_setOf_integralCutReducible_ne_zero (D := D) hdeg d σ a⟩⟩
  · let N := FramedSlice.FloerData.ofChernValue hk hθ h d
    have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
    have : Finite (CriticalClass he u q) := .of_equiv _ N.classEquiv
    exact ⟨fun a _ => ⟨toFinite _, toFinite _⟩, fun a => ⟨toFinite _, toFinite _⟩⟩

/-- The rows of the matrices of the counts modulo two are finite. -/
theorem finite_parity {p : Y} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
    (∀ a ∈ irreducibleClasses he u q ∪ unstableClasses he u q,
      {b ∈ irreducibleClasses he u q ∪ stableClasses he u q |
          parity (rigidTrajectories he u q a b) ≠ 0}.Finite ∧
        {b ∈ irreducibleClasses he u q ∪ stableClasses he u q |
          parity (cutTrajectories he u q σ a b) ≠ 0}.Finite) ∧
      ∀ a, {b | parity (rigidReducibleTrajectories he u q a b) ≠ 0}.Finite ∧
        {b | parity (cutReducibleTrajectories he u q σ a b) ≠ 0}.Finite := by
  obtain ⟨d⟩ := h.nonempty_orientationData
  obtain ⟨h1, h2⟩ := h.finite_integral d σ
  obtain ⟨-, -, -, hq, ha⟩ := h
  have key {f : CriticalClass he u q → ℤ} {b} (hb : (f b : ZMod 2) ≠ 0) : f b ≠ 0 :=
    fun h0 => hb (by rw [h0, Int.cast_zero])
  simp only [← intCast_integralRigid hq ha d, ← intCast_integralRigidReducible hq ha d,
    ← intCast_integralCut hq ha d σ, ← intCast_integralCutReducible hq ha d σ]
  exact ⟨fun a ha' => ⟨(h1 a ha').1.subset fun b hb => ⟨hb.1, key hb.2⟩,
    (h1 a ha').2.subset fun b hb => ⟨hb.1, key hb.2⟩⟩,
    fun a => ⟨(h2 a).1.subset fun b hb => key hb, (h2 a).2.subset fun b hb => key hb⟩⟩

variable {O S U : Set (CriticalClass he u q)}
  {n nb m mb : CriticalClass he u q → CriticalClass he u q → ZMod 2}

/-- **The map `U`** modulo two is
`[moo, muo ∂̄su + ∂uo m̄su; mos, m̄ss + mus ∂̄su + ∂us m̄su]`, for the irreducible, stable and
unstable classes and the counts of trajectories. -/
theorem conj_checkMapMatrix {p : Y} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ})
    (hO : O = irreducibleClasses he u q) (hS : S = stableClasses he u q)
    (hU : U = unstableClasses he u q) (hn : ∀ a b, n a b = parity (rigidTrajectories he u q a b))
    (hnb : ∀ a b, nb a b = parity (rigidReducibleTrajectories he u q a b))
    (hm : ∀ a b, m a b = parity (cutTrajectories he u q σ a b))
    (hmb : ∀ a b, mb a b = parity (cutReducibleTrajectories he u q σ a b)) (hOS : Disjoint O S) :
    (splitting (ZMod 2) hOS).conj (matrixEndomorphism (checkMapMatrix O S U n nb m mb)) =
      ((countMap m O O).coprod
          (countMap m U O ∘ₗ countMap nb S U + countMap n U O ∘ₗ countMap mb S U)).prod
        ((countMap m O S).coprod
          (countMap mb S S + countMap m U S ∘ₗ countMap nb S U +
            countMap n U S ∘ₗ countMap mb S U)) := by
  obtain ⟨h1, h2⟩ := h.finite_parity σ
  simp only [← hO, ← hS, ← hU, ← hn, ← hnb, ← hm, ← hmb] at h1 h2
  exact MonopoleFloer.conj_checkMapMatrix hOS (fun a ha => (h1 a (.inr ha)).1)
    (fun a _ => (h2 a).1.subset fun b hb => hb.2) (fun a ha => (h1 a ha).2)
    fun a _ => (h2 a).2.subset fun b hb => hb.2

/-- **The “to” differential** modulo two is `[∂oo, ∂uo ∂̄su; ∂os, ∂̄ss + ∂us ∂̄su]`, for the
irreducible, stable and unstable classes and the counts of trajectories. -/
theorem conj_checkMatrix (hO : O = irreducibleClasses he u q) (hS : S = stableClasses he u q)
    (hU : U = unstableClasses he u q) (hn : ∀ a b, n a b = parity (rigidTrajectories he u q a b))
    (hnb : ∀ a b, nb a b = parity (rigidReducibleTrajectories he u q a b)) (hOS : Disjoint O S) :
    (splitting (ZMod 2) hOS).conj (matrixEndomorphism (checkMatrix O S U n nb)) =
      ((countMap n O O).coprod (countMap n U O ∘ₗ countMap nb S U)).prod
        ((countMap n O S).coprod (countMap nb S S + countMap n U S ∘ₗ countMap nb S U)) := by
  obtain ⟨d⟩ := h.nonempty_orientationData
  obtain ⟨p⟩ := (inferInstance : Nonempty Y)
  obtain ⟨σ, hσ⟩ := exists_isGenericSection d.contMDiff_field d.field_ne_zero h.2.2.2.1 h.2.2.2.2 p
  obtain ⟨h1, h2⟩ := h.finite_parity ⟨σ, hσ⟩
  simp only [← hO, ← hS, ← hU, ← hn, ← hnb] at h1 h2
  exact MonopoleFloer.conj_checkMatrix hOS (fun a ha => (h1 a ha).1)
    fun a _ => (h2 a).1.subset fun b hb => hb.2

end MonopoleFloer.IsFloerDatum
