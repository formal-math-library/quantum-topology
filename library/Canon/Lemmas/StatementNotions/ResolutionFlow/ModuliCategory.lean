/-
The flow category made of resolution moduli spaces is a Khovanov flow category.
-/
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.StatementNotions.ResolutionFlow.Relabel

/-!
# The flow category made of resolution moduli spaces

Definition 5.3 of Lipshitz and Sarkar, *A Khovanov stable homotopy type*, makes the Khovanov flow
category of a link diagram of the moduli spaces of its resolution configurations.  It covers the
cube flow category, with one point over an edge where the Khovanov differential has a coefficient,
and with the intervals of the ladybug matching over a face.

## Main results

* `StatementNotions.ResolutionSpaces.IsModuli.isKhovanovFlowCategory`: the flow category made of
  resolution moduli spaces is a Khovanov flow category.
-/

open CategoryTheory Diagram KhovanovB

namespace StatementNotions

variable {D : PD}

/-- Generators over one vertex are equal if one precedes the other. -/
theorem Precedes.eq {y x : EnhancedState D} (h : Precedes y x) (e : y.state = x.state) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hz, h'⟩
  · rfl
  · obtain ⟨c, hc, hz⟩ := LadybugBetween.exists_update_of_incidence_ne_zero hz
    have := Precedes.state_le h' c
    rw [hz, Function.update_self, ← e, hc] at this
    exact absurd this (by decide)

/-- Over an edge of the cube the order is given by the Khovanov differential. -/
theorem precedes_iff_of_edge {y x : EnhancedState D} {c : D.Crossing} (hc : y.state c = false)
    (hx : x.state = Function.update y.state c true) :
    Precedes y x ↔ differentialCoeff D x y ≠ 0 := by
  refine ⟨fun h => ?_, fun h => .single h⟩
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hz, h'⟩
  · rw [hx, Function.update_self] at hc
    exact absurd hc (by decide)
  · obtain ⟨c', hc', hz'⟩ := LadybugBetween.exists_update_of_incidence_ne_zero hz
    have h₁ := Precedes.state_le h' c'
    rw [hz', hx, Function.update_self] at h₁
    by_cases e : c' = c
    · subst e
      exact (show Precedes z x from h').eq (hz'.trans hx.symm) ▸ hz
    · rw [Function.update_of_ne e, hc'] at h₁
      exact absurd h₁ (by decide)

/-- The order preserves the degree. -/
theorem Precedes.qDegree_eq {y x : EnhancedState D} (h : Precedes y x) : x.qDegree = y.qDegree := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (incidence_ne_zero D.isPlanar h).2.trans ih

namespace ResolutionSpaces

variable {M : ResolutionSpaces D} {o : D.Orientation} {J : Set ℤ}

/-- The space of morphisms from `x` to `y` is the space of the configuration if `y ≼ x`. -/
def homHomeomorph {x y : M.FlowCategory o J} (h : Precedes y.1 x.1) :
    (x ⟶ y) ≃ₜ M.Space h.configuration where
  toFun f := f.2
  invFun f := ⟨⟨h⟩, f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_id
  continuous_invFun := continuous_sigmaMk (σ := fun h : PLift (Precedes y.1 x.1) =>
    M.Space h.down.configuration)

/-- The flow category made of the spaces covers the cube flow category. -/
theorem IsCubical.isCubicalFlowCategory (hM : M.IsCubical) :
    IsCubicalFlowCategory (M.toCubeFunctor o J) where
  finite := inferInstanceAs (Finite (KhovanovGenerator D o J))
  compactSpace x y := by
    have := hM.compactSpace
    exact inferInstanceAs
      (CompactSpace (Σ h : PLift (Precedes y.1 x.1), M.Space h.down.configuration))
  continuous_comp x y z := by
    refine continuous_iff_continuousAt.2 fun f => ?_
    have h₁ := f.1.1.down
    have h₂ := f.2.1.down
    have key : Continuous fun f : (x ⟶ y) × (y ⟶ z) => (homHomeomorph (h₂.trans h₁)).symm
        (M.comp (h₂.between h₁) (homHomeomorph h₁ f.1) (homHomeomorph h₂ f.2)) :=
      (homHomeomorph (h₂.trans h₁)).symm.continuous.comp ((hM.continuous_comp (h₂.between h₁)).comp
        (f := Prod.map (homHomeomorph h₁) (homHomeomorph h₂))
        ((homHomeomorph h₁).continuous.prodMap (homHomeomorph h₂).continuous))
    exact key.continuousAt
  eq_id {x y} f h := by
    have e : y.1 = x.1 := f.1.down.eq (congrArg (fun v => v.vertex.vertex) h).symm
    obtain rfl : y = x := Subtype.ext e
    have := (Nat.card_eq_one_iff_unique.1 (hM.card_space (K := f.1.down.configuration)
      (fun c hc => absurd rfl hc))).1
    exact congrArg (Sigma.mk y) ((homHomeomorph f.1.down).injective (Subsingleton.elim _ _))
  isCoveringMap x y := by
    by_cases h : Precedes y.1 x.1
    · exact (hM.isCoveringMap h.configuration).comp_homeomorph (homHomeomorph h)
    · have : IsEmpty (x ⟶ y) := ⟨fun f => h f.1.down⟩
      exact IsCoveringMap.of_isEmpty (f := fun f : x ⟶ y => (M.toCubeFunctor o J).map f)
  existsUnique_comp {x y} f w g h e := by
    obtain ⟨⟨E, f₁, f₂⟩, ⟨hE, hf⟩, hu⟩ := hM.existsUnique_comp (w := w.vertex.vertex) f.2 g h e
    obtain ⟨z, ⟨h₁, h₂, rfl⟩, hz⟩ := existsUnique_between f.1.down E
    have hzJ : z.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J := by
      rw [h₁.qDegree_eq]
      exact y.2
    refine ⟨⟨⟨z, hzJ⟩, ⟨⟨h₂⟩, f₁⟩, ⟨⟨h₁⟩, f₂⟩⟩, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨⟨w⟩, ⟨⟩⟩ := w
      exact congrArg cubeVertex hE
    · exact Sigma.ext rfl (heq_of_eq hf)
    · rintro ⟨⟨z', hzJ'⟩, ⟨⟨h₂'⟩, f₁'⟩, ⟨⟨h₁'⟩, f₂'⟩⟩ ⟨hw, hf'⟩
      have key := hu ⟨h₁'.between h₂', f₁', f₂'⟩
        ⟨congrArg (fun v => v.vertex.vertex) hw, eq_of_heq (Sigma.mk.inj hf').2⟩
      obtain rfl := hz z' ⟨h₁', h₂', congrArg Sigma.fst key⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj key).2)
      rfl

/-- Over an edge of the cube the spaces of morphisms are points or empty, as the Khovanov
differential says. -/
theorem IsCubical.hom_edge (hM : M.IsCubical) {x y : M.FlowCategory o J} {c : D.Crossing}
    (hc : y.1.state c = false) (hx : x.1.state = Function.update y.1.state c true) :
    Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ differentialCoeff D x.1 y.1 ≠ 0) := by
  have h₁ : ∀ h : Precedes y.1 x.1, Nat.card (M.Space h.configuration) = 1 := fun h =>
    hM.card_space fun a ha b hb => by
      have key : ∀ a, y.1.state a ≠ x.1.state a → a = c := fun a ha => by
        by_contra hac
        exact ha ((congrFun hx a).trans (Function.update_of_ne hac _ _)).symm
      exact (key a ha).trans (key b hb).symm
  refine ⟨⟨fun f g => ?_⟩, ?_⟩
  · have := (Nat.card_eq_one_iff_unique.1 (h₁ f.1.down)).1
    exact (homHomeomorph f.1.down).injective (Subsingleton.elim _ _)
  · refine Iff.trans ⟨fun ⟨f⟩ => f.1.down, fun h => ?_⟩ (precedes_iff_of_edge hc hx)
    obtain ⟨-, ⟨f⟩⟩ := Nat.card_eq_one_iff_unique.1 (h₁ h)
    exact ⟨⟨⟨h⟩, f⟩⟩

/-- **The flow category made of resolution moduli spaces is a Khovanov flow category.** -/
theorem IsModuli.isKhovanovFlowCategory (hM : M.IsModuli) :
    IsKhovanovFlowCategory D o J (M.toCubeFunctor o J) (Equiv.refl _) where
  toIsCubicalFlowCategory := hM.isCubicalFlowCategory
  vertex_eq _ := rfl
  hom_edge := hM.hom_edge
  isFlowInterval {s a b} hab ha hb w l l' x z z' y hx hz hz' hy f g f' g' h := by
    have hc : f' ≫ g' ∈ connectedComponent (f ≫ g) := h.symm ▸ mem_connectedComponent
    have key := connectedComponent_eq
      ((homHomeomorph (f ≫ g).1.down).continuous.mapsTo_connectedComponent (f ≫ g) hc)
    obtain ⟨⟨sx, m⟩, hxJ⟩ := x
    obtain ⟨z, hzJ⟩ := z
    obtain ⟨z', hzJ'⟩ := z'
    obtain ⟨y, hyJ⟩ := y
    obtain rfl : sx = _ := hx
    obtain rfl : z = _ := hz
    obtain rfl : z' = _ := hz'
    obtain rfl : y = _ := hy
    exact hM.isFlowInterval hab ha hb g.1.down f.1.down g'.1.down f'.1.down f.2 g.2 f'.2 g'.2 key

end ResolutionSpaces

end StatementNotions
