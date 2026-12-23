import Canon.Lemmas.NormalSurfaces.SeifertClass.SectionGroup
import Canon.Published3.Seifert.BasedFibreClass

/-!
# The class of the fibre through a point of a section

The proofs about normal surfaces parametrise the fibres over an open set with a section by round
coordinates. The class of the fibre that they get in the fundamental group, based at a point of the
section, is the official class of the fibre through this point.

## Main results

* `Published3.Links.SectionFibre.isFibreClassAt_sectionFibre`
-/

open FundamentalGroup Manifold3 NormalSurfaces.SeifertClass

namespace Published3.Links.SectionFibre

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {T : Set (ℂ × Circle → M)}
  {R : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}

/-- A closed curve carries the class of the circle to its own class. -/
theorem mapOfEq_circleClass_id {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) {x : X}
    (h : γ 1 = x) : mapOfEq γ h (circleClass (.id Circle)) =
      fromPath (.mk ((circleLoop γ).cast h.symm h.symm)) := by
  subst h
  exact mapOfEq_rfl _ _

/-- The round coordinate of a direction runs through the whole fibre. -/
theorem exists_dirCoord_eq (hs : IsRoundSection S T R s) (x : directions S T R s) {y : M}
    (hy : S.fibreMk y = directionMap x) : ∃ u, dirCoord x u = y := by
  obtain ⟨ψ, j, hψ, v, hv⟩ := x.2
  have hx := hs.dirCoord_disc hψ (x := x) (v := v) (k := true) (by simpa [turnBy] using hv.symm)
  have h1 : S.fibreMk (ψ (v, 1)) = S.fibreMk y := by
    rw [hy, ← hs.fibreMk_dirCoord x 1, hx, turnBy_one]
  obtain ⟨θ, hθ⟩ := (hψ.isTube.rel_iff (v, 1) y).1 (S.fibreMk_eq_iff.1 h1)
  exact ⟨θ, by rw [hx, hθ]; simp [tubeAct, turnBy]⟩

/-- **The class of the round fibre** is the official class of the fibre through the point of the
section. -/
theorem isFibreClassAt_sectionFibre (hs : IsRoundSection S T R s) (x₀ : directions S T R s) :
    Seifert.IsFibreClassAt (baseMap S R) (sectionFibre hs x₀) := by
  refine ⟨(directionProdMap hs).comp (sliceRight x₀), (directionProd_one hs x₀).symm,
    fun u v h => hs.dirCoord_injective x₀ (congrArg Subtype.val h), ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact (baseMap_directionProd hs (x₀, u)).trans (baseMap_sectionMap hs _).symm
    · intro h
      obtain ⟨u, hu⟩ := exists_dirCoord_eq hs x₀ (y := y.1)
        (congrArg Subtype.val (h.trans (baseMap_sectionMap hs _)))
      exact ⟨u, Subtype.ext hu⟩
  · rw [sectionFibre, circleAt,
      ← Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id]
    exact (mapOfEq_mapOfEq (directionProdMap hs) (sliceRight x₀) rfl _ _).trans
      (mapOfEq_circleClass_id _ _)

end Published3.Links.SectionFibre
