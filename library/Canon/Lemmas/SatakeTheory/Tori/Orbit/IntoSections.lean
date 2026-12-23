import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Lift.Fibration

/-!
# Maps of a family into the sections along a fibred category

Let `π : D ⥤ O` be a fibred category.  A map over `N(D)` from the base change of a family over
`N(O)` to a family `p` over `N(D)` is a map to the family of sections of `p` along `π`.  It keeps
coCartesian edges if the values along cartesian arrows do.  Transport along a transformation from
`π` to a functor `w` is such a map to the sections of the base change along `w`.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13 and Proposition 2.4.1.8.

## Main results

* `SatakeTheory.exists_transport_along`: transport along a transformation.
* `SatakeTheory.SectionFamily.isCoCartesianEdge_lift`: when a map to sections keeps a coCartesian
  edge.
* `SatakeTheory.SectionFamily.exists_transport`: transport into the sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace SatakeTheory

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {K E Y : SSet.{u}} {q : Y ⟶ nerve O}
  {p : E ⟶ nerve D}

/-- **Transport along a transformation** `α : F ⟶ G` carries objects over the values of `F` to
objects over the values of `G`, with coCartesian components, and keeps coCartesian edges. -/
theorem exists_transport_along (hq : IsCoCartesianFibration q) {F G : D ⥤ O} (α : F ⟶ G)
    (s : K ⟶ Y) (t : K ⟶ nerve D) (hst : s ≫ q = t ≫ nerveMap F) :
    ∃ H : K ⊗ Δ[1] ⟶ Y, H ≫ q = t ▷ Δ[1] ≫ nerveHomotopy α ∧ ι₀ ≫ H = s ∧
      (ι₁ ≫ H) ≫ q = t ≫ nerveMap G ∧
      (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k)
        (𝟙 Δ[1]) ≫ H))) ∧
      ∀ e, IsCoCartesianEdge q (s.app _ e) → IsCoCartesianEdge q ((ι₁ ≫ H).app _ e) := by
  obtain ⟨H, hH, hH₀, hHe⟩ := hq.exists_coCartesian_homotopy s (t ▷ Δ[1] ≫ nerveHomotopy α)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, hst])
  refine ⟨H, hH, hH₀, by rw [Category.assoc, hH, ι₁_comp_assoc, ι₁_nerveHomotopy], hHe,
    fun e he => isCoCartesianEdge_app_end hq.1 H e ?_ hHe⟩
  rwa [hH₀]

namespace SectionFamily

variable {π w : D ⥤ O} {a : E ⟶ Y}

/-- A map to the sections along a fibred category carries an edge to a coCartesian edge if its
values at the edge and at cartesian arrows are coCartesian. -/
theorem isCoCartesianEdge_lift [π.IsFibered] (hp : IsCoCartesianFibration p)
    (g : (matchedPairs q (nerveMap π) : SSet.{u}) ⟶ E)
    (hg : g ≫ p = (matchedPairs q (nerveMap π)).ι ≫ snd _ _) (e : Y _⦋1⦌)
    (he : ∀ {x y : D} (f : x ⟶ y) (h), π.IsCartesian (π.map f) f →
      IsCoCartesianEdge p (g.app _ ⟨(e, ComposableArrows.mk₁ f), h⟩)) :
    IsCoCartesianEdge (proj (nerveMap π) p) ((lift g hg).app _ e) :=
  IsTransport.isCoCartesianEdge hp fun f h hf =>
    (congrArg (IsCoCartesianEdge p) (eval_lift g hg e (ComposableArrows.mk₁ f) h h.symm)).mpr
      (he f h.symm hf)

/-- **Transport into the sections.**  A transformation from a fibred category to a functor `w`
gives a map from a coCartesian family to the sections of its base change along `w`: its values
are the ends of a homotopy over the transformation with coCartesian components that starts at the
objects of the family, and they keep coCartesian edges. -/
theorem exists_transport (hq : IsCoCartesianFibration q) (α : π ⟶ w)
    (sq : IsPullback a p q (nerveMap w)) :
    ∃ (g : (matchedPairs q (nerveMap π) : SSet.{u}) ⟶ E)
      (H : (matchedPairs q (nerveMap π) : SSet.{u}) ⊗ Δ[1] ⟶ Y),
      g ≫ p = (matchedPairs q (nerveMap π)).ι ≫ snd _ _ ∧
      H ≫ q = ((matchedPairs q (nerveMap π)).ι ≫ snd _ _) ▷ Δ[1] ≫ nerveHomotopy α ∧
      ι₀ ≫ H = (matchedPairs q (nerveMap π)).ι ≫ fst _ _ ∧ ι₁ ≫ H = g ≫ a ∧
      (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k)
        (𝟙 Δ[1]) ≫ H))) ∧
      ∀ z : (matchedPairs q (nerveMap π) : SSet.{u}) _⦋1⦌, IsCoCartesianEdge q z.1.1 →
        IsCoCartesianEdge p (g.app _ z) := by
  obtain ⟨H, hH, hH₀, hH₁, hHe, hc⟩ := exists_transport_along hq α
    ((matchedPairs q (nerveMap π)).ι ≫ fst _ _) ((matchedPairs q (nerveMap π)).ι ≫ snd _ _)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2)
  have ha := sq.lift_fst _ _ hH₁
  refine ⟨sq.lift _ _ hH₁, H, sq.lift_snd _ _ _, hH, hH₀, ha.symm, hHe,
    fun z hz => .of_isPullback sq ?_⟩
  have h := hc z hz
  rwa [← ha] at h

end SectionFamily

end SatakeTheory
