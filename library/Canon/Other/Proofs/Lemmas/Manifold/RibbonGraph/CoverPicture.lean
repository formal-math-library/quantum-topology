import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sublevel
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# What a ribbon graph covers, read off its picture

In any region what a graph covers is its picture there with the rays of the directions, and its
coupons along the identity are those of the picture.

## Main results

* `Canon.EmbeddedRibbonGraph.strandsAlong_id_eq_ribbons`
* `Canon.EmbeddedRibbonGraph.couponsAlong_id_eq_coupons`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- A positive multiple of a vector spans the same open ray. -/
lemma image_smul_smul_Ioi (v : E) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun a : ℝ => a • ρ • v) '' Ioi 0 = (fun a : ℝ => a • v) '' Ioi 0 := by
  simp only [smul_smul]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a * ρ, mul_pos ha hρ, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a / ρ, div_pos ha hρ, by simp only [div_mul_cancel₀ a hρ.ne']⟩

/-- A decorated point with the ray of its direction in place of the direction. -/
def Skein.RibbonPoint.withRay (d : Skein.RibbonPoint κ I M) : κ × TangentBundle I M × Set E :=
  (d.colour, d.framed, (fun a : ℝ => a • (d.direction.2 : E)) '' Ioi 0)

namespace EmbeddedRibbonGraph

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] (T : EmbeddedRibbonGraph κ Coupon I M)

omit [FiniteDimensional ℝ E] in
/-- In a region a graph covers what its picture shows there. -/
theorem strandsAlong_id_eq_ribbons (U : Set M) :
    T.strandsAlong I id U = Skein.RibbonPoint.withRay ''
      {d | d ∈ (Skein.RibbonPicture.ofGraph T).ribbons ∧ d.framed.proj ∈ U} := by
  ext q
  rw [mem_strandsAlong_id]
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    refine ⟨_, ⟨⟨e, t, ht, 1, one_pos, rfl⟩, hU⟩, ?_⟩
    simp [Skein.RibbonPoint.withRay]
    rfl
  · rintro ⟨_, ⟨⟨e, t, ht, ρ, hρ, rfl⟩, hU⟩, rfl⟩
    exact ⟨e, t, ht, hU, Prod.ext rfl (Prod.ext rfl (image_smul_smul_Ioi _ hρ))⟩

omit [FiniteDimensional ℝ E] in
/-- The coupons of a graph are those of its picture. -/
theorem couponsAlong_id_eq_coupons :
    T.couponsAlong id = Prod.swap '' (Skein.RibbonPicture.ofGraph T).coupons :=
  range_comp Prod.swap fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p), T.label c)

end EmbeddedRibbonGraph

end Canon

end
