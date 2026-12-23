import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Orbit.IntoSections

/-!
# Transports along a transformation

Objects of a family over a category that lie over the values of a functor are transported along a
transformation to another functor.  Transports are unique up to natural equivalence and are kept by
maps of families that keep coCartesian edges.

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.8 and Corollary 3.2.2.13.

## Main definitions and results

* `SatakeTheory.IsTransportOf`: the ends of a transport.
* `SatakeTheory.IsTransportOf.equivalent`: they are unique.
* `SatakeTheory.IsTransportOf.comp_right`: they are kept by maps of families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {O O' D D' : Type u} [Category.{0} O] [Category.{0} O'] [Category.{0} D] [Category.{0} D']
  {K L Y Y' : SSet.{u}} {q : Y ⟶ nerve O} {q' : Y' ⟶ nerve O'} {F G : D ⥤ O} {α : F ⟶ G}
  {t : K ⟶ nerve D} {s s' e e' : K ⟶ Y}

variable (q α t s e) in
/-- The objects `e` are the ends of a transport of the objects `s` along the transformation `α`. -/
def IsTransportOf : Prop :=
  ∃ H : K ⊗ Δ[1] ⟶ Y, H ≫ q = t ▷ Δ[1] ≫ nerveHomotopy α ∧ ι₀ ≫ H = s ∧ ι₁ ≫ H = e ∧
    ∀ k, IsCoCartesianEdge q
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))

/-- Objects over the values of a functor have a transport. -/
theorem exists_isTransportOf (hq : IsCoCartesianFibration q) (α : F ⟶ G) (s : K ⟶ Y)
    (t : K ⟶ nerve D) (h : s ≫ q = t ≫ nerveMap F) : ∃ e, IsTransportOf q α t s e := by
  obtain ⟨H, hH, hH₀, -, hHe, -⟩ := exists_transport_along hq α s t h
  exact ⟨_, H, hH, hH₀, rfl, hHe⟩

namespace IsTransportOf

/-- The transport lies over the values of the target. -/
theorem comp_eq (h : IsTransportOf q α t s e) : e ≫ q = t ≫ nerveMap G := by
  obtain ⟨H, hH, -, rfl, -⟩ := h
  rw [Category.assoc, hH, ι₁_comp_assoc, ι₁_nerveHomotopy]

/-- **Transports of equivalent objects are equivalent.** -/
theorem equivalent (hq : IsCoCartesianFibration q) (h : IsTransportOf q α t s e)
    (h' : IsTransportOf q α t s' e') (hs : AreNaturallyEquivalentOver q s s') :
    AreNaturallyEquivalentOver q e e' := by
  obtain ⟨H, hH, rfl, rfl, hHe⟩ := h
  obtain ⟨H', hH', rfl, rfl, hHe'⟩ := h'
  exact hq.areNaturallyEquivalentOver_ends H H' (hH.trans hH'.symm) hHe hHe' hs

/-- Transport of the values of a map. -/
theorem comp_left (h : IsTransportOf q α t s e) (f : L ⟶ K) :
    IsTransportOf q α (f ≫ t) (f ≫ s) (f ≫ e) := by
  obtain ⟨H, hH, rfl, rfl, hHe⟩ := h
  refine ⟨f ▷ Δ[1] ≫ H, ?_, ι₀_comp_assoc _ _, ι₁_comp_assoc _ _, fun k => ?_⟩
  · rw [Category.assoc, hH, comp_whiskerRight_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hHe _

/-- **Maps of families that keep coCartesian edges keep transports.** -/
theorem comp_right (h : IsTransportOf q α t s e) {A : O ⥤ O'} {g : Y ⟶ Y'}
    (hg : g ≫ q' = q ≫ nerveMap A)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (g.app _ e)) :
    IsTransportOf q' (Functor.whiskerRight α A) t (s ≫ g) (e ≫ g) := by
  obtain ⟨H, hH, rfl, rfl, hHe⟩ := h
  refine ⟨H ≫ g, ?_, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm, fun k => ?_⟩
  · rw [Category.assoc, hg, reassoc_of% hH, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  · exact hc _ (hHe k)

/-- Maps over the base that keep coCartesian edges keep transports. -/
theorem comp_over {q' : Y' ⟶ nerve O} (h : IsTransportOf q α t s e) {g : Y ⟶ Y'} (hg : g ≫ q' = q)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (g.app _ e)) :
    IsTransportOf q' α t (s ≫ g) (e ≫ g) := by
  obtain ⟨H, hH, rfl, rfl, hHe⟩ := h
  exact ⟨H ≫ g, by rw [Category.assoc, hg, hH], (Category.assoc _ _ _).symm,
    (Category.assoc _ _ _).symm, fun k => hc _ (hHe k)⟩

end IsTransportOf

end SatakeTheory
