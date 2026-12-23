/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.ResolutionFlow.Exists
import Canon.Lemmas.StatementNotions.ResolutionFlow.Spectrum

/-!
# The Khovanov functor of a diagram comes from its Khovanov flow category

The Khovanov functor from the cube to the Burnside category is made from the Khovanov flow category,
which consists of resolution moduli spaces.  The library describes the functor by its values.  Here
the description is compared with the construction: the functors of the library are those whose flow
category is the Khovanov flow category.

## Main results

* `StatementNotions.isBurnsideFunctor_iff_exists_isKhovanovFlowCategory`: a functor is a Khovanov
  functor exactly when its flow category is a Khovanov flow category.
* `StatementNotions.isBurnsideFunctor_iff_exists_moduli`: the flow category is the one made of
  resolution moduli spaces.
-/

open CategoryTheory Diagram KhovanovB Finset

namespace StatementNotions

open FlowCategory

variable {D : PD} {o : D.Orientation} {J : Set ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}

/-- An element of a correspondence, as a morphism of the flow category. -/
noncomputable def elementHom {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0}}
    {x y : FlowCategory F} (s : x.Sheet y) : x ⟶ y :=
  (s, ⟨_, KhovanovFlow.faceCenter_mem (empty_subset _)⟩)

/-- Morphisms with one sheet lie in one component. -/
theorem connectedComponent_eq_of_fst_eq {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0}}
    {x y : FlowCategory F} {f g : x ⟶ y} (h : f.1 = g.1) :
    connectedComponent f = connectedComponent g := by
  have hP : PreconnectedSpace (permutohedron (dropped x.vertex y.vertex)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_permutohedron _).isPreconnected
  have hc : Continuous fun p : permutohedron (dropped x.vertex y.vertex) =>
      (show x ⟶ y from (f.1, p)) := continuous_const.prodMk continuous_id
  refine connectedComponent_eq ((isPreconnected_range hc).subset_connectedComponent ⟨f.2, rfl⟩
    ⟨g.2, Prod.ext h rfl⟩)

/-- **Khovanov functors are the functors whose flow category is a Khovanov flow category.** -/
theorem isBurnsideFunctor_iff_exists_isKhovanovFlowCategory : IsBurnsideFunctor D o J F ↔
    ∃ e : FlowCategory F ≃ KhovanovGenerator D o J, IsKhovanovFlowCategory D o J (toCube F) e := by
  refine ⟨exists_isKhovanovFlowCategory_toCube, fun ⟨e, h⟩ => ?_⟩
  have hex (s : D.State) (a : (F.obj ⟨⟨s⟩⟩).carrier) : ∃ l : {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (univ.filter fun c => D.sign o c = 1).card -
        2 * (univ.filter fun c => D.sign o c = -1).card ∈ J},
      (e (.mk ⟨s⟩ a)).1 = ⟨s, l.1⟩ := by
    have hv := h.vertex_eq (.mk ⟨s⟩ a)
    generalize e (.mk ⟨s⟩ a) = g at hv
    obtain ⟨⟨s', l⟩, hl⟩ := g
    obtain rfl : s = s' := congrArg Burnside.Cube.vertex hv
    exact ⟨⟨l, hl⟩, rfl⟩
  choose φ hφ using hex
  have hφb (s : D.State) : Function.Bijective (φ s) := by
    refine ⟨fun a b hab => ?_, fun l => ?_⟩
    · have h1 : e (.mk ⟨s⟩ a) = e (.mk ⟨s⟩ b) := Subtype.ext (by rw [hφ, hφ, hab])
      exact eq_of_heq (Sigma.mk.inj (e.injective h1)).2
    · obtain ⟨⟨v, a⟩, ha⟩ := e.surjective ⟨⟨s, l.1⟩, l.2⟩
      have hv := h.vertex_eq ⟨v, a⟩
      rw [ha] at hv
      obtain rfl : v = ⟨s⟩ := hv
      refine ⟨a, Subtype.ext ?_⟩
      have h1 := (hφ s a).symm.trans (congrArg Subtype.val ha)
      exact eq_of_heq (EnhancedState.mk.inj h1).2
  refine ⟨fun s => .ofBijective _ (hφb s), fun s c hs f x y => ?_,
    fun s a b hL f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ => ?_⟩
  · obtain ⟨⟨⟨f⟩⟩⟩ := f
    have key := h.hom_edge (x := .mk ⟨_⟩ x) (y := .mk ⟨s⟩ y) (c := c)
      (by rw [hφ]; exact hs) (by rw [hφ, hφ])
    rw [hφ, hφ] at key
    obtain ⟨hsub, hne⟩ := key
    let T := {t : (F.map (Quiver.Hom.toLoc ⟨⟨f⟩⟩)).carrier //
      (F.map (Quiver.Hom.toLoc ⟨⟨f⟩⟩)).source t = x ∧
        (F.map (Quiver.Hom.toLoc ⟨⟨f⟩⟩)).target t = y}
    let E : T → (FlowCategory.mk ⟨Function.update s c true⟩ x ⟶ .mk ⟨s⟩ y) := fun t =>
      elementHom ⟨⟨⟨f⟩⟩, t⟩
    have hT : Subsingleton T := ⟨fun t t' =>
      eq_of_heq (Sigma.mk.inj (congrArg Prod.fst (Subsingleton.elim (E t) (E t')))).2⟩
    have hT' : Nonempty T ↔ _ := Iff.trans ⟨fun ⟨t⟩ => ⟨E t⟩, fun ⟨g⟩ => ⟨g.1.2⟩⟩ hne
    change Nat.card T = if _ then 0 else 1
    split_ifs with h0
    · have : IsEmpty T := not_nonempty_iff.1 fun ht => hT'.1 ht h0
      exact Nat.card_of_isEmpty
    · exact Nat.card_eq_one_iff_unique.2 ⟨hT, hT'.2 h0⟩
  · obtain ⟨hab, ha, hb, -⟩ := id hL
    obtain ⟨⟨⟨f₁⟩⟩⟩ := f₁
    obtain ⟨⟨⟨f₂⟩⟩⟩ := f₂
    obtain ⟨⟨⟨g₁⟩⟩⟩ := g₁
    obtain ⟨⟨⟨g₂⟩⟩⟩ := g₂
    set P := F.mapComp (Quiver.Hom.toLoc ⟨⟨f₁⟩⟩) (Quiver.Hom.toLoc ⟨⟨f₂⟩⟩)
    set Q := F.mapComp (Quiver.Hom.toLoc ⟨⟨g₁⟩⟩) (Quiver.Hom.toLoc ⟨⟨g₂⟩⟩)
    have hx := (Q.source_comm q).symm.trans ((congrArg _ hpq.symm).trans (P.source_comm p))
    have hy := (Q.target_comm q).symm.trans ((congrArg _ hpq.symm).trans (P.target_comm p))
    let x : FlowCategory F := .mk _ ((F.map (Quiver.Hom.toLoc ⟨⟨f₁⟩⟩)).source p.1.2)
    let y : FlowCategory F := .mk _ ((F.map (Quiver.Hom.toLoc ⟨⟨f₂⟩⟩)).target p.1.1)
    let z : FlowCategory F := .mk _ ((F.map (Quiver.Hom.toLoc ⟨⟨f₁⟩⟩)).target p.1.2)
    let z' : FlowCategory F := .mk _ ((F.map (Quiver.Hom.toLoc ⟨⟨g₁⟩⟩)).target q.1.2)
    let a₁ : x.Sheet z := ⟨⟨⟨f₁⟩⟩, p.1.2, rfl, rfl⟩
    let b₁ : z.Sheet y := ⟨⟨⟨f₂⟩⟩, p.1.1, p.2.symm, rfl⟩
    let a₂ : x.Sheet z' := ⟨⟨⟨g₁⟩⟩, q.1.2, hx, rfl⟩
    let b₂ : z'.Sheet y := ⟨⟨⟨g₂⟩⟩, q.1.1, q.2.symm, hy⟩
    have key := h.isFlowInterval hab ha hb (x := x) (z := z) (z' := z') (y := y)
      (congrArg EnhancedState.state (hφ _ _)) (hφ _ _) (hφ _ _) (hφ _ _) (elementHom a₁)
      (elementHom b₁) (elementHom a₂) (elementHom b₂)
      (connectedComponent_eq_of_fst_eq (Sheet.mk_eq_mk hpq))
    exact key.2.2.2 hL Z₁ Z₂ hZ

/-- A cubical flow category that is isomorphic to a Khovanov flow category over the cube flow
category is one. -/
theorem IsKhovanovFlowCategory.comp {C C' : Type} [Category.{0} C]
    [∀ x y : C, TopologicalSpace (x ⟶ y)] [Category.{0} C'] [∀ x y : C', TopologicalSpace (x ⟶ y)]
    {P : C' ⥤ CubeFlowCategory.{0} D.numCrossings} {e : C' ≃ KhovanovGenerator D o J}
    (h : IsKhovanovFlowCategory D o J P e) {G : C ⥤ C'} (hG : Function.Bijective G.obj)
    (hG' : ∀ x y : C, IsHomeomorph fun f : x ⟶ y => G.map f)
    (hP : IsCubicalFlowCategory (G ⋙ P)) :
    IsKhovanovFlowCategory D o J (G ⋙ P) ((Equiv.ofBijective _ hG).trans e) where
  toIsCubicalFlowCategory := hP
  vertex_eq x := h.vertex_eq (G.obj x)
  hom_edge {x y c} hc hx := by
    let E : (x ⟶ y) ≃ (G.obj x ⟶ G.obj y) := .ofBijective _ (hG' x y).bijective
    rw [E.subsingleton_congr, E.nonempty_congr]
    exact h.hom_edge hc hx
  isFlowInterval {s a b} hab ha hb w l l' x z z' y hx hz hz' hy f g f' g' hc := by
    have hm : f' ≫ g' ∈ connectedComponent (f ≫ g) := hc.symm ▸ mem_connectedComponent
    have key := connectedComponent_eq
      ((hG' x y).continuous.mapsTo_connectedComponent (f ≫ g) hm)
    simp only [G.map_comp] at key
    exact h.isFlowInterval hab ha hb hx hz hz' hy _ _ _ _ key

/-- **Khovanov functors are those that come from resolution moduli spaces.**  A functor to the
Burnside category is a Khovanov functor of the diagram exactly when its flow category is, over the
cube flow category, the one that Lipshitz and Sarkar make of resolution moduli spaces. -/
theorem isBurnsideFunctor_iff_exists_moduli : IsBurnsideFunctor D o J F ↔
    ∃ M : ResolutionSpaces D, M.IsModuli ∧ ∃ G : FlowCategory F ⥤ M.FlowCategory o J,
      Function.Bijective G.obj ∧ (∀ x y, IsHomeomorph fun f : x ⟶ y => G.map f) ∧
        G ⋙ M.toCubeFunctor o J = toCube F := by
  constructor
  · intro hF
    obtain ⟨M, hM⟩ := exists_isModuli D o
    exact ⟨M, hM, (exists_isFlowSpectrum_iff_moduli hM).1 F hF⟩
  · rintro ⟨M, hM, G, hG, hG', hP⟩
    have h := (hM.isKhovanovFlowCategory (o := o) (J := J)).comp hG hG'
      (hP ▸ isCubicalFlowCategory_toCube F)
    rw [hP] at h
    exact isBurnsideFunctor_iff_exists_isKhovanovFlowCategory.2 ⟨_, h⟩

end StatementNotions
