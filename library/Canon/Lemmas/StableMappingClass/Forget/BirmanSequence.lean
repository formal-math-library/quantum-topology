/-
The kernel of the homomorphism that forgets a marked point.
-/
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.StableMappingClass.Forget

/-!
# The Birman exact sequence

For an interior point `x` of a manifold `S` the mapping classes of `S` with the marked point `x`
that become trivial when the point is forgotten are the pushes of `x` along loops, so that
`π₁(S, x) → Mod(S, x) → Mod(S)` is exact.  For a closed surface of genus at least two the first map
is injective.

## Main results

* `StableMappingClass.range_pointPushHom`: the pushes are the kernel of `forgetMarked`.
* `StableMappingClass.pointPushHom_injective`: no push along a non-trivial class is trivial.
-/

open scoped Manifold ContDiff

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {x : S}

/-- **The Birman exact sequence** in the middle: the mapping classes that become trivial when the
marked point is forgotten are the pushes of the point along loops. -/
theorem range_pointPushHom (hx : I.IsInteriorPoint x) :
    (Surface.Mod.pointPushHom o x hx).range = (forgetMarked o ({x} : Set S)).ker := by
  ext φ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [MonoidHom.mem_ker, ← QuotientGroup.mk_one]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨F, hF, hs, h0, h1, -, -, h, -⟩ := Surface.Mod.isPointPush_pointPush o x hx γ
    rw [← hγ, Surface.Mod.pointPushHom_apply, ← h]
    exact (Surface.Mod.mk_eq_mk_iff (f := ⟨F 1, hF 1⟩)).2
      (Surface.SmoothIsotopicThrough.symm ⟨F, hF, hs, h0, rfl⟩)
  · obtain ⟨F, hF, hs, h0, h1⟩ := (Surface.Mod.mk_eq_mk_iff.1 h).symm
    have hx1 : F 1 x = x := by
      rw [h1]
      exact Surface.apply_eq_of_mem_diffeoGroup_singleton f.2
    have hc : Continuous fun t : unitInterval => ((t : ℝ), x) := by fun_prop
    exact ⟨_, (Surface.Mod.IsPointPush.eq_pointPush hx ⟨F, hF, hs, h0, h1 ▸ f.2,
      ⟨⟨fun t => F t x, hs.continuous.comp hc⟩, by simp [h0], by simp [hx1]⟩, fun _ => rfl,
      congrArg _ (Subtype.ext h1), rfl⟩).symm⟩

/-- **The Birman exact sequence** on the left: the push of a point of a closed surface of genus at
least two along a loop is trivial only if the loop is. -/
theorem pointPushHom_injective {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {x : S} (hx : (𝓡 2).IsInteriorPoint x) :
    Function.Injective (Surface.Mod.pointPushHom o x hx) := by
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  obtain ⟨F, -, hs, h0, h1, q, hq, h, rfl⟩ := Surface.Mod.isPointPush_pointPush o x hx γ
  rw [← Subgroup.mem_bot, ← hS.center_fundamentalGroup_eq_bot (by omega) x]
  exact Surface.PointPush.fromPath_mem_center_of_isotopy o hs h0 hq
    (Surface.Mod.mk_eq_mk_iff.1 (h.trans hγ))

end StableMappingClass
