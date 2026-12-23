import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# Transports along composites of transformations

A transport along a transformation followed by one along a second transformation is a transport
along the composite.

## Main results

* `SatakeTheory.IsTransportOf.comp`: the composite of two transports.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {K Y : SSet.{u}} {q : Y ⟶ nerve O}
  {F G L : D ⥤ O} {α : F ⟶ G} {β : G ⟶ L} {t : K ⟶ nerve D} {s m e : K ⟶ Y}

/-- **A transport of a transport** is a transport along the composite. -/
theorem IsTransportOf.comp (hq : InnerFibration q) (h : IsTransportOf q α t s m)
    (h' : IsTransportOf q β t m e) : IsTransportOf q (α ≫ β) t s e := by
  obtain ⟨a, ha, rfl, rfl, hac⟩ := h
  obtain ⟨b, hb, hab, rfl, hbc⟩ := h'
  obtain ⟨σ, hσ₂, hσ₀, hσq⟩ := exists_prism_over a b hab.symm (t ▷ Δ[2] ≫ nervePrism α β)
    (by rw [whisker_exchange_assoc, δ_two_nervePrism, ha])
    (by rw [whisker_exchange_assoc, δ_zero_nervePrism, hb])
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc, hσq, whisker_exchange_assoc, δ_one_nervePrism]
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (ι₁_whiskerLeft_δ_zero _).symm
  · have face : ∀ i : Fin 3, Y.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
        rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have := IsCoCartesianEdge.long_of_triangle hq _
      (by rw [face, hσ₂]; exact hac k) (by rw [face, hσ₀]; exact hbc k)
    rwa [face] at this

end SatakeTheory
