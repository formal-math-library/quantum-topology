import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.Lemmas.FurtherTheory.StolzTeichner.CubeToSphere
import Canon.Lemmas.HomotopyGroup.BasedMapCube

/-!
# Homotopy groups of the space of based maps out of a sphere

The cube `I^m` with its boundary collapsed is the sphere `S^m`, so that a cube of dimension `d` of
based maps `S^m → V` is a cube of dimension `d + m` of `V`.

## Main results

* `OrthogonalSpectrum.bijective_evalSphere`: `π_d(ΩᵐV) ≅ π_{d+m}(V)`.
-/

open OnePoint FurtherTheory.StableConjugation
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace GenLoop

variable {k m : ℕ} {K T : Type*} [TopologicalSpace K] [TopologicalSpace T] {q : K} {x : T}

/-- A cube is a cube of based maps out of a collapsed cube. -/
theorem exists_evalAlong_eq [LocallyCompactSpace K] [T2Space K] {c : Ω^ (Fin m) K q}
    (hc : IsCollapse c) [Nonempty (Fin m)] (r : Ω^ (Fin (k + m)) T x) :
    ∃ g : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x), evalAlong c g = r := by
  have hr (u : Fin k → I) (v : Fin m → I)
      (h : u ∈ Cube.boundary (Fin k) ∨ v ∈ Cube.boundary (Fin m)) : r (Fin.append u v) = x := by
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h
    exacts [r.2 _ ⟨Fin.castAdd m i, by simpa using hi⟩, r.2 _ ⟨Fin.natAdd k i, by simpa using hi⟩]
  obtain ⟨G, hG⟩ := hc.exists_eq_comp (Z := Fin k → I) (x := x)
    ⟨fun z => r (Fin.append z.1 z.2), r.1.continuous.comp (Fin.continuous_append k m)⟩
    fun u v hv => hr u v (.inr hv)
  have hG₀ (u : Fin k → I) : G.curry u q = x := by
    rw [← c.2 (fun _ => 0) Cube.zero_mem_boundary]
    exact (hG u _).trans (hr u _ (.inr Cube.zero_mem_boundary))
  refine ⟨⟨⟨fun u => ⟨G.curry u, hG₀ u⟩, G.curry.continuous.subtype_mk _⟩, fun u hu =>
    Subtype.ext (ContinuousMap.ext fun y => ?_)⟩, GenLoop.ext _ _ fun w => ?_⟩
  · obtain ⟨v, rfl⟩ := hc.surjective y
    exact (hG u v).trans (hr u v (.inl hu))
  · exact (hG _ _).trans (congrArg r Fin.append_castAdd_natAdd)

end GenLoop

namespace OrthogonalSpectrum

/-- The cube of dimension `m + 1` with its boundary collapsed. -/
def sphereCube (m : ℕ) : Ω^ (Fin (m + 1)) (OnePoint (Fin (m + 1) → ℝ)) ∞ :=
  ⟨cubeToSphere m, fun t ht => (cubeToSphere_eq_infty_iff m t).2 ht⟩

theorem isCollapse_sphereCube (m : ℕ) : GenLoop.IsCollapse (sphereCube m) :=
  ⟨(isQuotientMap_cubeToSphere m).surjective, fun _ _ h => (eq_or_mem_boundary h).symm⟩

variable {V : Type} [TopologicalSpace V] {v : V} {d : ℕ}

/-- The map `π_d(ΩᵐV) → π_{d+m}(V)`, for `m` positive. -/
def evalSphere (m : ℕ) : HomotopyGroup (Fin d) (SphereLoopSpace (m + 1) v)
    (GenLoop.constBased ∞ v) → HomotopyGroup (Fin (d + (m + 1))) V v :=
  Quotient.map' (s₁ := GenLoop.Homotopic.setoid _ _) (s₂ := GenLoop.Homotopic.setoid _ _)
    (GenLoop.evalAlong (sphereCube m)) fun _ _ h => h.evalAlong _

theorem bijective_evalSphere (m : ℕ) : Function.Bijective (evalSphere (v := v) (d := d) m) := by
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · induction a, b using Quotient.inductionOn₂ with
    | h p q => exact Quotient.sound (.of_evalAlong (isCollapse_sphereCube m) (Quotient.exact h))
  · induction b using Quotient.inductionOn with
    | h r =>
      obtain ⟨g, hg⟩ := GenLoop.exists_evalAlong_eq (isCollapse_sphereCube m) r
      exact ⟨Quotient.mk _ g, congrArg (Quotient.mk _) hg⟩

end OrthogonalSpectrum
