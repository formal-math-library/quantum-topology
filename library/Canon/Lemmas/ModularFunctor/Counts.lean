import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.DisjointUnion

/-!
# The circles of a disjoint union and of a glued surface

The summands of a disjoint union may be exchanged.  The number of boundary circles and the number
of those with a label other than the trivial one are additive over disjoint unions and invariant
under morphisms; under a gluing both keep their parity, since the glued circles come in pairs with
dual labels.
-/

open ModularFunctor.LabelSet DijkgraafWitten ExtendedSurface
open scoped TensorProduct

namespace PreModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L]

/-- A disjoint union of `Y₁` and `Y₂` is, with the summands exchanged, one of `Y₂` and `Y₁`: so
the symmetry of the isomorphisms is asked at every disjoint union. -/
theorem isDisjointUnionVia_sumComm {Y₁ Y₂ Z : LabeledExtendedSurface L}
    (e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e) :
    Y₂.IsDisjointUnionVia Y₁ Z (e.trans (Homeomorph.sumComm _ _)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hl₁, hl₂⟩ := he
  let A := Y₁.toExtendedSurface.carrier
  let B := Y₂.toExtendedSurface.carrier
  have key : ∀ (X : Type) [TopologicalSpace X] (f : C(X, B ⊕ A)) (f' : C(X, A ⊕ B)),
      (∀ x, (f x).swap = f' x) → ∀ x,
      realH1MapHomeomorph (e.trans (Homeomorph.sumComm A B)).symm (realH1Map f x) =
        realH1MapHomeomorph e.symm (realH1Map f' x) := by
    intro X _ f f' hf x
    show realH1Map _ (realH1Map f x) = realH1Map _ (realH1Map f' x)
    rw [← LinearMap.comp_apply, ← realH1Map_comp, ← LinearMap.comp_apply, ← realH1Map_comp]
    congr 2
    exact ContinuousMap.ext fun y => congrArg e.symm (hf y)
  refine ⟨⟨?_, ?_, ?_, ?_, h6, h5, fun j => ?_, fun i => ?_, fun i => ?_⟩, fun j i h => ?_,
    fun j i h => ?_⟩
  · have hc : (⟨e.trans (Homeomorph.sumComm A B), (e.trans _).continuous⟩ : C(_, B ⊕ A)) =
        (⟨Homeomorph.sumComm A B, (Homeomorph.sumComm A B).continuous⟩ : C(_, _)).comp
          ⟨e, e.continuous⟩ := rfl
    show Submodule.map (realH1Map _) _ = _
    rw [hc, realH1Map_comp, Submodule.map_comp]
    change Submodule.map _ (Submodule.map (realH1Map ⟨e, e.continuous⟩) _) = _
    have h1' : Submodule.map (realH1Map ⟨e, e.continuous⟩) Z.toExtendedSurface.lagrangian =
        disjointUnionLagrangian Y₁.toExtendedSurface Y₂.toExtendedSurface := h1
    rw [h1', disjointUnionLagrangian, disjointUnionLagrangian, Submodule.map_sup,
      ← Submodule.map_comp, ← Submodule.map_comp, ← realH1Map_comp, ← realH1Map_comp, sup_comm]
    rfl
  · intro x y
    rw [key _ _ ⟨Sum.inr, continuous_inr⟩ fun _ => rfl, key _ _ ⟨Sum.inr, continuous_inr⟩
      fun _ => rfl]
    exact h3 x y
  · intro x y
    rw [key _ _ ⟨Sum.inl, continuous_inl⟩ fun _ => rfl, key _ _ ⟨Sum.inl, continuous_inl⟩
      fun _ => rfl]
    exact h2 x y
  · intro x y
    rw [key _ _ ⟨Sum.inr, continuous_inr⟩ fun _ => rfl, key _ _ ⟨Sum.inl, continuous_inl⟩
      fun _ => rfl, ← Z.toExtendedSurface.form_isAlt.neg, h4, neg_zero]
  · rcases (h7 j).symm with ⟨i, h⟩ | ⟨i, h⟩
    · exact .inl ⟨i, fun t => (congrArg Sum.swap (h t) :)⟩
    · exact .inr ⟨i, fun t => (congrArg Sum.swap (h t) :)⟩
  · obtain ⟨j, h⟩ := h9 i
    exact ⟨j, fun t => (congrArg Sum.swap (h t) :)⟩
  · obtain ⟨j, h⟩ := h8 i
    exact ⟨j, fun t => (congrArg Sum.swap (h t) :)⟩
  · exact hl₂ j i fun t => Sum.swap_leftInverse.injective ((h t).trans rfl)
  · exact hl₁ j i fun t => Sum.swap_leftInverse.injective ((h t).trans rfl)

/-- The number of boundary circles. -/
noncomputable def circleCount (Y : LabeledExtendedSurface L) : ℕ :=
  Nat.card Y.toExtendedSurface.boundaryIndex

/-- The number of boundary circles whose label is not the trivial one. -/
noncomputable def chargedCount (Y : LabeledExtendedSurface L) : ℕ :=
  Nat.card {i // Y.label i ≠ one}

/-- The two counts add up over a disjoint union. -/
theorem count_of_isDisjointUnionVia {n : ℕ} [NeZero n] {Y₁ Y₂ Z : LES n}
    {e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier}
    (he : Y₁.IsDisjointUnionVia Y₂ Z e) :
    circleCount Z = circleCount Y₁ + circleCount Y₂ ∧
      chargedCount Z = chargedCount Y₁ + chargedCount Y₂ := by
  obtain ⟨σ, -, -, hl₁, hl₂⟩ := DijkgraafWitten.DisjointUnion.exists_equiv he
  have := (DijkgraafWitten.surfTop Y₁.toExtendedSurface).2.2.2.1
  have := (DijkgraafWitten.surfTop Y₂.toExtendedSurface).2.2.2.1
  refine ⟨(Nat.card_congr σ.symm).trans Nat.card_sum, ?_⟩
  refine (Nat.card_congr ((Equiv.subtypeEquiv (p := fun j => Z.label j ≠ one)
      (q := fun k => Sum.elim Y₁.label Y₂.label k ≠ one) σ.symm fun j => ?_).trans
        Equiv.subtypeSum)).trans
    (Nat.card_sum (α := {i // Y₁.label i ≠ one}) (β := {i // Y₂.label i ≠ one}))
  obtain ⟨k, rfl⟩ := σ.surjective j
  rw [Equiv.symm_apply_apply]
  rcases k with i | i
  · rw [hl₁]; rfl
  · rw [hl₂]; rfl

/-- The two counts do not change along a morphism. -/
theorem count_of_hom {n : ℕ} [NeZero n] {Y Y' : LES n} (f : Y.Hom Y') :
    circleCount Y = circleCount Y' ∧ chargedCount Y = chargedCount Y' := by
  obtain ⟨h, -, hl⟩ := f.exists_preservesLabels
  choose σ hσ hσl using hl
  have hinj : Function.Injective σ := fun i i' hii =>
    DijkgraafWitten.Maps.idx_eq_of_pt (h.toHomeomorph.injective
      ((hσ i (vtx 0)).trans ((congrArg (fun j => Y'.toExtendedSurface.param j (vtx 0)) hii).trans
        (hσ i' (vtx 0)).symm)))
  have hsurj : Function.Surjective σ := fun j => by
    obtain ⟨i, hi⟩ := DijkgraafWitten.homeoBdry _ _ h.toHomeomorph h.map_param j
    exact ⟨i, DijkgraafWitten.Maps.idx_eq_of_param fun t => by
      rw [← hσ, ← hi, Homeomorph.apply_symm_apply]⟩
  exact ⟨Nat.card_congr (Equiv.ofBijective σ ⟨hinj, hsurj⟩),
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective σ ⟨hinj, hsurj⟩) fun i => by
      show _ ↔ Y'.label (σ i) ≠ one
      rw [hσl])⟩

/-- A gluing changes neither count modulo two. -/
theorem count_cast_of_isGluingVia {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LabeledExtendedSurface L} {e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ}
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) (m : Y.GluingLabelings τ Z e) :
    (circleCount (⟨Y, m.1⟩ : LabeledExtendedSurface L) : ZMod 2) = circleCount Z ∧
      (chargedCount (⟨Y, m.1⟩ : LabeledExtendedSurface L) : ZMod 2) = chargedCount Z := by
  classical
  have := (surfTop Y).2.2.2.1
  have := Fintype.ofFinite Y.boundaryIndex
  obtain ⟨σ, hσ⟩ := glueIdx Y τ Z.toExtendedSurface e he
  have key : ∀ p : Y.boundaryIndex → Prop, (∀ i, τ i ≠ i → (p (τ i) ↔ p i)) →
      (Nat.card {i // p i} : ZMod 2) = Nat.card {i : {i // τ i = i} // p i.1} := by
    intro p hp
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ p)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_involution (fun i _ => τ i) (fun i _ => ?_) (fun i _ hi heq => hi ?_)
      (fun _ _ => Finset.mem_univ _) fun i _ => he.1 i
    · by_cases hi : τ i = i
      · simp [hi]
      · have hi' : τ (τ i) ≠ τ i := fun h => hi (τ.injective h)
        simp only [hi, hi', hp i hi, false_and, if_false, sub_zero]
        exact CharTwo.add_self_eq_zero _
    · by_cases hpi : p i <;> simp [heq, hpi]
  refine ⟨?_, ?_⟩
  · have h := key (fun _ => True) fun _ _ => Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at h
    exact h.trans (congrArg Nat.cast (Nat.card_congr σ))
  · refine (key (fun i => m.1 i ≠ one) fun i hi => not_congr ?_).trans (congrArg Nat.cast
      (Nat.card_congr (Equiv.subtypeEquiv σ fun i => ?_)))
    · rw [m.2.1 i hi]
      exact ⟨fun h => by rw [← dual_dual (m.1 i), h, dual_one], fun h => by rw [h, dual_one]⟩
    · rw [← m.2.2 (σ i) i.1 i.2 (hσ i)]

end PreModularFunctor
