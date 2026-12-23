/-
Point pushes by diffeomorphisms and by homeomorphisms.
-/
import Canon.Surface.Homeotopy.Push
import Canon.Surface.PointPush.Map
import Canon.Surface.ToHomeoMod

/-!
# Point pushes by diffeomorphisms and by homeomorphisms

A point of a smooth manifold can be dragged around a loop by diffeomorphisms or by homeomorphisms.
`Surface.Mod.pointPush` is the mapping class obtained in the first way, `Surface.HomeoMod.IsPush`
says that a mapping class is obtained in the second.  Forgetting smoothness carries one to the
other, and there is no further push by homeomorphisms.

## Main result

* `SharedLemmasB.PointPushes.isPush_iff`
-/

open scoped Manifold ContDiff unitInterval

namespace SharedLemmasB.PointPushes

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J ∞ S]
  (o : Manifold.Orientation J S) {x : S} (hx : J.IsInteriorPoint x) {γ : FundamentalGroup S x}

include hx in
/-- Two pushes along one class by homeomorphisms have the same mapping class. -/
theorem eq_of_isPush {φ ψ : HomeoMod o {x}} (h : HomeoMod.IsPush o x γ φ)
    (h' : HomeoMod.IsPush o x γ ψ) : φ = ψ := by
  obtain ⟨F, hF, hFb, hF0, h1, q, hq, rfl, rfl⟩ := h
  obtain ⟨G, hG, hGb, hG0, h1', q', hq', rfl, hqq⟩ := h'
  rw [HomeoMod.mk_eq_mk_iff]
  change Homeomorph.IsotopicThrough (homeoGroup o {x}) (F 1) (G 1)
  rw [← homeoGroup_inf_fixing x]
  exact isotopicThrough_fixing_of_homotopic_tracks (diffeoGroup_le_homeoGroup ∅)
    (fun f hf _ hy => isInteriorPoint_of_mem_fixing_boundary hf.2.1 hy) hx
    hF (mem_homeoGroup_of_isotopy hF hF0 hFb) hF0 hG (mem_homeoGroup_of_isotopy hG hG0 hGb) hG0
    hq hq' (FundamentalGroup.fromPath_mk_eq_iff.1 hqq.symm)

/-- **Point pushes by diffeomorphisms and by homeomorphisms agree**: the only push of an interior
point along `γ` by homeomorphisms is the mapping class `Surface.Mod.pointPush` of diffeomorphisms,
seen as a mapping class of homeomorphisms. -/
theorem isPush_iff {φ : HomeoMod o {x}} :
    HomeoMod.IsPush o x γ φ ↔ Mod.toHomeoMod o {x} (Mod.pointPush o x hx γ) = φ := by
  have h : HomeoMod.IsPush o x γ (Mod.toHomeoMod o {x} (Mod.pointPush o x hx γ)) := by
    obtain ⟨F, hF, hFs, hF0, hF1, q, hq, hγ⟩ := (exists_isPushAlong o hx γ).choose_spec
    have h1 : F 1 ∈ homeoGroup o {x} := by
      rw [hF1]
      exact diffeoGroup_le_homeoGroup _ (Subtype.property _)
    exact ⟨fun t => F t,
      hFs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
      fun t => (hF t).1.2, hF0, h1, q, hq, congrArg QuotientGroup.mk (Subtype.ext hF1), hγ⟩
  exact ⟨eq_of_isPush o hx h, fun e => e ▸ h⟩

end SharedLemmasB.PointPushes
