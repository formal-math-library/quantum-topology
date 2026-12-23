/-
The Khovanov spectrum is the wedge of its parts in the quantum gradings.
-/
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Sheets
import Canon.Lemmas.StatementNotions.KhovanovFlow.Parts
import Canon.StatementNotions.FlowSpectrum

/-!
# The Khovanov spectrum is the wedge of its parts in the quantum gradings

The Khovanov differential preserves the quantum grading. So there are no morphisms between objects
of the Khovanov flow category with different quantum gradings, and a Khovanov spectrum is the wedge
of Khovanov spectra in the single quantum gradings.

## Main results

* `StatementNotions.IsFlowSpectrum.exists_isColimit`: a Khovanov spectrum for the union of disjoint
  sets of quantum gradings is the wedge of Khovanov spectra for these sets.
-/

open CategoryTheory Diagram KhovanovB

namespace StatementNotions

variable {D : PD} {o : D.Orientation} {J : Set ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}

/-- The generators of two objects of the Khovanov flow category with a sheet between them have the
same quantum degree. -/
theorem FlowCategory.qDegree_eq {p : ∀ s : D.State, (D.Circle s → Bool) → Prop}
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l // p s l})
    (he : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if differentialCoeff D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0
          else 1) {x y : FlowCategory F} (γ : x.Sheet y) :
    (EnhancedState.mk x.vertex.vertex (e _ x.element).1).qDegree =
      (EnhancedState.mk y.vertex.vertex (e _ y.element).1).qDegree := by
  induction h : (dropped x.vertex y.vertex).card using Nat.strong_induction_on generalizing y with
  | _ m ih =>
    subst h
    have hw := FlowCategory.card_dropped_add_weight γ.1
    by_cases hxy : dropped x.vertex y.vertex = ∅
    · rw [hxy, Finset.card_empty, zero_add] at hw
      cases Sheet.eq_id γ hw.symm
      rfl
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hxy
      obtain ⟨hy, hx⟩ : y.vertex.vertex i = false ∧ x.vertex.vertex i = true :=
        Bool.lt_iff.1 (Finset.mem_filter.1 hi).2
      obtain ⟨v, hv⟩ : ∃ v : Burnside.Cube D.numCrossings,
        v = ⟨Function.update y.vertex.vertex i true⟩ := ⟨_, rfl⟩
      have g : v ⟶ y.vertex :=
        ⟨⟨hv ▸ le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩⟩⟩
      have f : x.vertex ⟶ v := ⟨⟨hv ▸ update_le_iff.2
        ⟨(hx ▸ le_rfl : true ≤ x.vertex.vertex i), fun k _ => γ.1.down.down k⟩⟩⟩
      obtain ⟨⟨w, a⟩, α, ⟨g', t, ht, ht'⟩, hw', rfl⟩ := Sheet.exists_comp_eq γ f g
      obtain rfl : w = v := hw'
      have h₁ := FlowCategory.card_dropped_add_weight g
      have h₂ : (dropped x.vertex w).card + w.weight = _ := FlowCategory.card_dropped_add_weight α.1
      have h₃ : 0 < (dropped w y.vertex).card :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by simp [hv, hy]⟩⟩
      refine (ih (dropped x.vertex w).card (by omega) α rfl).trans ?_
      subst hv
      have := (F.map g'.toLoc).finite
      have hc : Nat.card {t : (F.map g'.toLoc).carrier //
          (F.map g'.toLoc).source t = a ∧ (F.map g'.toLoc).target t = y.element} ≠ 0 :=
        Nat.card_ne_zero.2 ⟨⟨⟨t, ht, ht'⟩⟩, inferInstance⟩
      rw [he y.vertex.vertex i hy g'.toLoc a y.element] at hc
      exact (incidence_ne_zero D.isPlanar fun h => hc (if_pos h)).2

/-- **The Khovanov functor of a set of quantum gradings.** The objects of the Khovanov flow category
with quantum gradings in one of several disjoint sets belong to a Khovanov functor for this set. -/
theorem exists_isBurnsideFunctor_part {I : Type*} {J : I → Set ℤ}
    (hJ : Pairwise fun i i' => Disjoint (J i) (J i')) (hF : IsBurnsideFunctor D o (⋃ i, J i) F) :
    ∃ (c : FlowCategory F → I) (hc : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → c x = c y),
      ∀ i, IsBurnsideFunctor D o (J i) (FlowCategory.part hc i) := by
  obtain ⟨e, he, hf⟩ := hF
  have h : ∀ x : FlowCategory F, ∃ i, (EnhancedState.mk x.vertex.vertex (e _ x.element).1).qDegree +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J i :=
    fun x => Set.mem_iUnion.1 (e _ x.element).2
  choose c hc using h
  have hci : ∀ (x : FlowCategory F) (i : I), c x = i ↔
      (EnhancedState.mk x.vertex.vertex (e _ x.element).1).qDegree +
        (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J i := fun x i =>
    ⟨fun h => h ▸ hc x, fun h => by_contra fun hn => Set.disjoint_left.1 (hJ hn) (hc x) h⟩
  refine ⟨c, fun x y γ => (hci x _).2 (FlowCategory.qDegree_eq e he γ ▸ hc y), fun i => ?_⟩
  refine ⟨fun s => ((e s).subtypeEquiv fun a => hci (FlowCategory.mk ⟨s⟩ a) i).trans
    (Equiv.subtypeSubtypeEquivSubtype fun h => Set.mem_iUnion.2 ⟨i, h⟩), ?_, ?_⟩
  · intro s c' hs f x y
    refine (Nat.card_congr ?_).trans (he s c' hs f x.1 y.1)
    exact
      { toFun := fun t => ⟨t.1.1, congrArg Subtype.val t.2.1, congrArg Subtype.val t.2.2⟩
        invFun := fun t => ⟨⟨t.1, Set.mem_of_eq_of_mem t.2.1 x.2, Set.mem_of_eq_of_mem t.2.2 y.2⟩,
          Subtype.ext t.2.1, Subtype.ext t.2.2⟩
        left_inv := fun t => rfl
        right_inv := fun t => rfl }
  · intro s a b hab f₁ f₂ g₁ g₂ p q hpq
    exact hf s a b hab f₁ f₂ g₁ g₂ ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩
      ⟨(q.1.1.1, q.1.2.1), congrArg Subtype.val q.2⟩ (congrArg Subtype.val hpq)

/-- **The wedge of the quantum gradings.** A Khovanov spectrum for the union of disjoint sets of
quantum gradings is the wedge of Khovanov spectra for these sets. -/
theorem IsFlowSpectrum.exists_isColimit {I : Type*} {J : I → Set ℤ}
    (hJ : Pairwise fun i i' => Disjoint (J i) (J i')) {X : Topology.FormalSuspension.{0}}
    (h : IsFlowSpectrum D o (⋃ i, J i) X) :
    ∃ (Y : I → PointedTopCat.{0}) (f : ∀ i, Y i ⟶ X.space),
      (∀ i, IsFlowSpectrum D o (J i) ⟨Y i, X.degree⟩) ∧
        Nonempty (Limits.IsColimit (Limits.Cofan.mk X.space f)) := by
  obtain ⟨F, Z, hF, hZ, rfl⟩ := h
  obtain ⟨c, hc, hFc⟩ := exists_isBurnsideFunctor_part hJ hF
  obtain ⟨Y, f, hY, hf⟩ := hZ.exists_isColimit hc
  exact ⟨Y, f, fun i => ⟨_, _, hFc i, hY i, rfl⟩, hf⟩

end StatementNotions
