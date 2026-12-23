/-
Figures of decorated cobordisms outside balls.
-/
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Published5.SphereSumUnion

/-!
# Figures outside balls

The part of a figure outside a set, and the arcs in a figure, for the figures of decorated
cobordisms: up to the parametrisations of the coupons, and under embeddings.

* `Published5.IsSphereSum.IsArc.of_isSame`, `Published5.IsSphereSum.outside_isSame`
* `Published5.IsSphereSum.eq_outside_of_isSame`: for ribbon graphs in manifolds, whose coupons come
  with all their parametrisations.
* `Published5.IsSphereSum.outside_map`, `Published5.IsSphereSum.map_outside`
-/

open CGP Metric QuantumGroup.UnrolledSl2 RibbonGraphB Set
open scoped Manifold ContDiff

namespace Published5.IsSphereSum

variable {r : ℕ} {X Y Z : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]

/-- The parts of two figures outside a set are the same up to the parametrisations of the coupons
when the figures are. -/
theorem outside_isSame {T T' : ManifoldFigure r X} (h : T.IsSame T') (K : Set X) (f : X → Y) :
    ManifoldFigure.IsSame (outside (𝓡∂ (2 + 1)) T K f) (outside (𝓡∂ (2 + 1)) T' K f) := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun S => move (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f {z ∈ S | z.1 ∉ K}) h.1
  · rintro _ ⟨w, ⟨hw, hK⟩, rfl⟩
    obtain ⟨w', hw', hc, hs⟩ := h.2.1 w hw
    exact ⟨_, ⟨w', ⟨hw', hs.range_eq ▸ hK⟩, rfl⟩, hc, hs.comp_left f⟩
  · rintro _ ⟨w', ⟨hw', hK⟩, rfl⟩
    obtain ⟨w, hw, hc, hs⟩ := h.2.2 w' hw'
    exact ⟨_, ⟨w, ⟨hw, hs.range_eq ▸ hK⟩, rfl⟩, hc, hs.comp_left f⟩

/-- Whether a figure is an arc in a ball does not depend on the parametrisations of the coupons. -/
theorem IsArc.of_isSame {T T' : ManifoldFigure r X} {i : EuclideanSpace ℝ (Fin 3) → X}
    {V : Option (WeightModuleB r)} {p v : EuclideanSpace ℝ (Fin 3)}
    (ha : IsArc (I := 𝓡∂ (2 + 1)) i T V p v) (h : T.IsSame T') :
    IsArc (I := 𝓡∂ (2 + 1)) i T' V p v := by
  refine ⟨h.1 ▸ ha.1, fun w' hw' => ?_⟩
  obtain ⟨w, hw, -, hs⟩ := h.2.2 w' hw'
  exact hs.range_eq ▸ ha.2 w hw

/-- The image of an arc under an embedding. -/
theorem IsArc.map {T : ManifoldFigure r X} {i : EuclideanSpace ℝ (Fin 3) → X}
    {V : Option (WeightModuleB r)} {p v : EuclideanSpace ℝ (Fin 3)}
    (h : IsArc (I := 𝓡∂ (2 + 1)) i T V p v) (hi : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ i)
    {a : X → Y} (ha : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a)
    (hinj : Function.Injective a) : IsArc (I := 𝓡∂ (2 + 1)) (a ∘ i) (T.map a) V p v := by
  have e : T.map a = outside (𝓡∂ (2 + 1)) T ∅ a ⊔ ⊥ := by
    simp [outside, move, ManifoldFigure.map]
  rw [e]
  exact h.embedding hi ha hinj (by simp [points])

/-- A ribbon graph of a manifold which is, up to the parametrisations of the coupons, the part of
another one outside a set is this part: the coupons of both come with all their parametrisations. -/
theorem eq_outside_of_isSame [NeZero r] [IsManifold (𝓡∂ (2 + 1)) ∞ X] [IsManifold (𝓡∂ (2 + 1)) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {o' : Manifold.Orientation (𝓡∂ (2 + 1)) Y}
    {T : InManifold (WeightModuleB r) o} {T' : InManifold (WeightModuleB r) o'} {K : Set X}
    {f : X → Y} (h : ManifoldFigure.IsSame (outside (𝓡∂ (2 + 1)) T.figure K f) T'.figure) :
    T'.figure = outside (𝓡∂ (2 + 1)) T.figure K f := by
  refine Prod.ext h.1.symm (Subset.antisymm (fun w' hw' => ?_) fun w hw => ?_)
  · obtain ⟨_, ⟨w, ⟨hw, hK⟩, rfl⟩, hc, ρ, hρ, hρ'⟩ := h.2.2 w' hw'
    exact ⟨(w.1 ∘ ρ, w.2), ⟨T.mem_coupons_of_isSameCoupon (f := w.2) hw ⟨ρ, fun _ => rfl, hρ'⟩,
      hK.mono_left (range_comp_subset_range ρ w.1)⟩, Prod.ext (funext hρ).symm hc.symm⟩
  · obtain ⟨w', hw', hc, hs⟩ := h.2.1 w hw
    exact T'.mem_coupons_of_isSameCoupon (f := w.2) (hc ▸ hw' : (w'.1, w.2) ∈ T'.coupons) hs.symm

/-- The part outside a set of the image of a figure under an embedding. -/
theorem outside_map {T : ManifoldFigure r X} {a : X → Y}
    (ha : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) a) (hinj : Function.Injective a) {K : Set X}
    {f : Y → Z} (hf : ∀ x ∉ K, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (a x)) :
    outside (𝓡∂ (2 + 1)) (T.map a) (a '' K) f = outside (𝓡∂ (2 + 1)) T K (f ∘ a) := by
  refine Prod.ext ?_ ?_
  · have e : {z ∈ (T.map a).1 | z.1 ∉ a '' K} =
        move (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) a {z ∈ T.1 | z.1 ∉ K} := by
      ext z
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hK⟩
        exact ⟨z, ⟨hz, fun h => hK ⟨_, h, rfl⟩⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun ⟨x, hx, hxz⟩ => hK (hinj hxz ▸ hx)⟩
    show move _ _ f {z ∈ (T.map a).1 | z.1 ∉ a '' K} = move _ _ (f ∘ a) _
    rw [e]
    exact move_move (fun z _ => ha z.1) fun z hz => hf _ hz.2
  · ext w
    constructor
    · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hK⟩, rfl⟩
      exact ⟨w, ⟨hw, (disjoint_image_iff hinj).1 (range_comp a w.1 ▸ hK)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hK⟩, rfl⟩
      exact ⟨_, ⟨⟨w, hw, rfl⟩, (range_comp a w.1).symm ▸ (disjoint_image_iff hinj).2 hK⟩, rfl⟩

/-- The image of the part of a figure outside a set. -/
theorem map_outside {T : ManifoldFigure r X} {K : Set X} {f : X → Y}
    (hf : ∀ x ∉ K, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x) {b : Y → Z}
    (hb : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) b) :
    ManifoldFigure.map b (outside (𝓡∂ (2 + 1)) T K f) = outside (𝓡∂ (2 + 1)) T K (b ∘ f) :=
  Prod.ext (move_move (fun _ hz => hf _ hz.2) fun _ _ => hb _) (image_image _ _ _)

end Published5.IsSphereSum
