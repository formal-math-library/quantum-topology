import Canon.Lemmas.LanglandsSpectral.SL.LiftsAlongSquare
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilyEdges

/-!
# Left fibrations with the same lifts are equivalent

A map `c` over `K'` from the base change of a left fibration over `K` to a space over `K'` turns
lifts to the left fibration into lifts to that space.  Two left fibrations whose lifts, up to
homotopy, are those to one space are equivalent over `K`.

## Main results

* `LanglandsSpectral.exists_isEquivalenceOver_of_liftsAlong`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {K K' P₁ P₂ P₁' P₂' Z : SSet.{u}} {f : K' ⟶ K} {q₁ : P₁ ⟶ K} {q₂ : P₂ ⟶ K}
  {q₁' : P₁' ⟶ K'} {q₂' : P₂' ⟶ K'} {g₁ : P₁' ⟶ P₁} {g₂ : P₂' ⟶ P₂}
  (sq₁ : IsPullback g₁ q₁' q₁ f) (sq₂ : IsPullback g₂ q₂' q₂ f) {r : Z ⟶ K'} {c₁ : P₁' ⟶ Z}
  (hc₁ : c₁ ≫ r = q₁') {c₂ : P₂' ⟶ Z} (hc₂ : c₂ ≫ r = q₂')

/-- Points of a space of maps are equal when their maps are. -/
theorem mapOver_vertex_ext {S X B : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B} {x y : (mapOver p r) _⦋0⦌}
    (h : mapOverVertex x = mapOverVertex y) : x = y := by
  rw [← vertexOfMap_mapOverVertex x (mapOverVertex_comp x),
    ← vertexOfMap_mapOverVertex y (mapOverVertex_comp y)]
  exact Subtype.ext (congrArg (fst _ _ ≫ ·) h)

/-- The map of lifts carries the identity to the universal lift. -/
theorem liftsAlong_id : (liftsAlong sq₁ c₁ hc₁ sq₁.w.symm).app _
    (vertexOfMap (𝟙 P₁) (Category.id_comp _)) = vertexOfMap c₁ hc₁ := by
  obtain ⟨l, hl, hl', h⟩ := exists_mapOverVertex_liftsAlong sq₁ c₁ hc₁ sq₁.w.symm
    (vertexOfMap (𝟙 P₁) (Category.id_comp _))
  refine mapOver_vertex_ext (h.trans ?_)
  rw [mapOverVertex_vertexOfMap, Category.comp_id] at hl'
  rw [mapOverVertex_vertexOfMap, sq₁.hom_ext (hl'.trans (Category.id_comp _).symm)
    (hl.trans (Category.id_comp _).symm), Category.id_comp]

/-- Two maps over the base in one component whose target is a left fibration are naturally
equivalent. -/
theorem areNaturallyEquivalentOver_mapOverVertex [Quasicategory K] (h₂ : leftFibrations q₂)
    {x y : (mapOver q₁ q₂) _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    AreNaturallyEquivalentOver q₂ (mapOverVertex x) (mapOverVertex y) := by
  have := h₂.kanComplex_mapOver q₁
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge e
  exact areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk q₁) (Q := Over.mk q₂) h₂ H h₀ h₁ hH

include hc₂ in
/-- Maps of representing fibrations that keep the universal lifts are inverse up to homotopy. -/
theorem π₀_mk_comp_eq_id (h : Function.Injective (mapπ₀ (liftsAlong sq₁ c₁ hc₁ sq₁.w.symm)))
    {x : (mapOver q₁ q₂) _⦋0⦌} {y : (mapOver q₂ q₁) _⦋0⦌}
    (hx : π₀.mk ((liftsAlong sq₂ c₂ hc₂ sq₁.w.symm).app _ x) = π₀.mk (vertexOfMap c₁ hc₁))
    (hy : π₀.mk ((liftsAlong sq₁ c₁ hc₁ sq₂.w.symm).app _ y) = π₀.mk (vertexOfMap c₂ hc₂)) :
    π₀.mk (vertexOfMap (r := q₁) (p := q₁) (mapOverVertex x ≫ mapOverVertex y)
      (by rw [Category.assoc, mapOverVertex_comp, mapOverVertex_comp])) =
      π₀.mk (vertexOfMap (𝟙 P₁) (Category.id_comp _)) := by
  obtain ⟨l, hl, hl', hlx⟩ := exists_mapOverVertex_liftsAlong sq₂ c₂ hc₂ sq₁.w.symm x
  refine h ?_
  rw [mapπ₀_mk, mapπ₀_mk, liftsAlong_id, ← hx]
  have e : vertexOfMap (r := q₁) (p := q₁) (mapOverVertex x ≫ mapOverVertex y)
      (by rw [Category.assoc, mapOverVertex_comp, mapOverVertex_comp]) =
        (mapOver.precomp (mapOverVertex x) (mapOverVertex_comp x) q₁).app _ y :=
    mapOver_vertex_ext (by rw [mapOverVertex_vertexOfMap, mapOverVertex_precomp])
  have n := precomp_liftsAlong sq₁ c₁ hc₁ sq₂.w.symm sq₁.w.symm (mapOverVertex x)
    (mapOverVertex_comp x) l hl hl'
  rw [e, ← NatTrans.comp_app_apply, n, NatTrans.comp_app_apply, ← mapπ₀_mk, hy, mapπ₀_mk]
  refine congrArg π₀.mk (mapOver_vertex_ext ?_)
  rw [hlx, mapOverVertex_precomp, mapOverVertex_vertexOfMap]

/-- **Left fibrations with the same lifts are equivalent.**  Let two left fibrations over `K` have
base changes to `K'` with maps to one space over `K'`, through which their lifts correspond to
lifts to that space.  Then they are equivalent over `K`, compatibly with the maps. -/
theorem exists_isEquivalenceOver_of_liftsAlong [Quasicategory K] (h₁ : leftFibrations q₁)
    (h₂ : leftFibrations q₂)
    (b₁₁ : Function.Injective (mapπ₀ (liftsAlong sq₁ c₁ hc₁ sq₁.w.symm)))
    (b₁₂ : Function.Surjective (mapπ₀ (liftsAlong sq₁ c₁ hc₁ sq₂.w.symm)))
    (b₂₁ : Function.Surjective (mapπ₀ (liftsAlong sq₂ c₂ hc₂ sq₁.w.symm)))
    (b₂₂ : Function.Injective (mapπ₀ (liftsAlong sq₂ c₂ hc₂ sq₂.w.symm))) :
    ∃ (x : (mapOver q₁ q₂) _⦋0⦌), IsEquivalenceOver q₁ q₂ (mapOverVertex x) ∧
      π₀.mk ((liftsAlong sq₂ c₂ hc₂ sq₁.w.symm).app _ x) = π₀.mk (vertexOfMap c₁ hc₁) := by
  obtain ⟨x, hx⟩ := b₂₁ (π₀.mk (vertexOfMap c₁ hc₁))
  obtain ⟨x, rfl⟩ := π₀.mk_surjective x
  obtain ⟨y, hy⟩ := b₁₂ (π₀.mk (vertexOfMap c₂ hc₂))
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  rw [mapπ₀_mk] at hx hy
  refine ⟨x, ⟨mapOverVertex_comp x, mapOverVertex y, mapOverVertex_comp y, ?_, ?_⟩, hx⟩
  · have h := areNaturallyEquivalentOver_mapOverVertex h₁
      (π₀_mk_comp_eq_id sq₁ sq₂ hc₁ hc₂ b₁₁ hx hy).symm
    rwa [mapOverVertex_vertexOfMap, mapOverVertex_vertexOfMap] at h
  · have h := areNaturallyEquivalentOver_mapOverVertex h₂
      (π₀_mk_comp_eq_id sq₂ sq₁ hc₂ hc₁ b₂₂ hy hx)
    rwa [mapOverVertex_vertexOfMap, mapOverVertex_vertexOfMap] at h

end LanglandsSpectral

end
