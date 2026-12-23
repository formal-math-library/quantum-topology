/-
Mapping classes act on cut systems by the images of their curves.
-/
import Canon.Surface.CutSystem.Action

/-!
# Images of cut systems under mapping classes

The class of a homeomorphism `f` sends the cut system of the curves `c₁, …, c_g` to that of the
curves `f(c₁), …, f(c_g)`, and the action of mapping classes on cut systems is determined by this.

## Main results

* `Surface.CutSystem.curves_mk_smul`: the curves of the image.
* `Surface.CutSystem.eq_instMulActionHomeoMod_iff`: the action is the only one with these images.
-/

open scoped Manifold

namespace Surface.CutSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S]
  {o : Manifold.Orientation I S} {P : Set S} {g : ℕ}

/-- The class of `f` sends the cut system of the curves `c i` to that of their images under `f`. -/
theorem curves_mk_smul (f : homeoGroup o P) {s : CutSystem S g} {c : Fin g → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hs : s.curves = Set.range fun i => CurveClass.mk (c i) (hc i)) :
    ((QuotientGroup.mk f : HomeoMod o P) • s).curves = Set.range fun i =>
      CurveClass.mk ((f : S ≃ₜ S) '' c i) ((hc i).image (f : S ≃ₜ S).isEmbedding) := by
  rw [mk_smul]
  change CurveClass.map _ '' s.curves = _
  rw [hs, ← Set.range_comp]
  rfl

/-- **Mapping classes act on cut systems by the images of their curves**: an action is
`instMulActionHomeoMod` exactly when the class of each `f` sends the cut system of any curves `c i`
to that of their images under `f`. -/
theorem eq_instMulActionHomeoMod_iff (A : MulAction (HomeoMod o P) (CutSystem S g)) :
    A = instMulActionHomeoMod ↔ ∀ (f : homeoGroup o P) (s : CutSystem S g) (c : Fin g → Set S)
      (hc : ∀ i, IsSimpleClosedCurve (c i)),
      s.curves = Set.range (fun i => CurveClass.mk (c i) (hc i)) →
        (A.smul (QuotientGroup.mk f) s).curves = Set.range fun i =>
          CurveClass.mk ((f : S ≃ₜ S) '' c i) ((hc i).image (f : S ≃ₜ S).isEmbedding) := by
  refine ⟨fun h f s c hc hs => h ▸ curves_mk_smul f hc hs, fun h => MulAction.ext ?_⟩
  funext φ s
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨c, hc, -, -, hs⟩ := s.exists_curves
  exact CutSystem.ext ((h f s c hc hs).trans (curves_mk_smul f hc hs).symm)

end Surface.CutSystem
