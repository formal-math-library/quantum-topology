import Canon.Lemmas.SatakeTheory.Existence.ExteriorValues
import Canon.Lemmas.SatakeTheory.Existence.Joins.PairExchange

/-!
# Commutative algebras over one label

An algebra over one label is commutative if the two orders in which two steps join to a step with
two labels have one universal image, with the same restriction to disjoint labels, and its
restriction to one label exchanges the product.  Then its functor on the tuples with separate
labels has an exchange.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions and results

* `SatakeTheory.StepAlgebra.Exchange A`: an exchange of the algebra `A`.
* `SatakeTheory.StepAlgebra.Exchange.nonempty_pairExchange`.
-/

universe w v u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.StepAlgebra

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} (A : StepAlgebra P)

/-- An exchange of an algebra over one label: both orders of the join of two steps have one
universal image of its pair, with one restriction to disjoint labels.  On one label the exchanged
join gives the product in the other order. -/
structure Exchange where
  /-- The universal image. -/
  obj : 𝒳
  /-- The join in the given order. -/
  join : A.tuple 2 ⟶ obj
  isStronglyCocartesian_join : P.IsStronglyCocartesian (joinSteps 1 (Equiv.refl _)) join
  /-- The join in the other order. -/
  exchange : A.tuple 2 ⟶ obj
  isHomLift_exchange : P.IsHomLift (joinSteps 1 (Equiv.swap 0 1)) exchange
  exchange_separate {F : 𝒳} (ρ : obj ⟶ F) [P.IsHomLift (separateLabels 1) ρ] :
    exchange ≫ ρ = join ≫ ρ
  exchange_merge (δ : obj ⟶ A.obj) [P.IsHomLift (mergeLabels 1) δ] (h : join ≫ δ = A.mul) :
    exchange ≫ δ = A.map (selectSteps (Equiv.swap (0 : Fin 2) 1).toEmbedding) ≫ A.mul

variable {A} {p q : ℕ} {S : SeparateTuple.{w} → 𝒳}
  (s : ∀ X : SeparateTuple.{w}, A.tuple (labelCount X.obj) ⟶ S X)
  [hs : ∀ X, P.IsStronglyCocartesian (joinLabels X.obj) (s X)]

/-- The tuples of an algebra are the values of its functor at steps. -/
theorem exists_tuple_iso : ∃ t : ∀ p, A.tuple p ≅ (A.separateFunctor s).obj (separateSteps p),
    (∀ p, P.IsHomLift (𝟙 (steps p)) (t p).hom) ∧ ∀ {p q : ℕ} (f : steps p ⟶ steps q),
      (t p).hom ≫ (A.separateFunctor s).map (ObjectProperty.homMk (X := separateSteps p)
        (Y := separateSteps q) f) = A.map f ≫ (t q).hom := by
  have hu : ∀ {p q : ℕ} {f f' : steps.{w} p ⟶ steps (labelCount (steps.{w} q))},
      f ≫ joinLabels (steps q) = f' ≫ joinLabels (steps q) → f = f' := fun {p q f f'} h =>
    (existsUnique_comp_joinLabels (f' ≫ joinLabels (steps q)) (separateSteps q).property).unique h
      rfl
  choose g hg using fun p => (existsUnique_comp_joinLabels (𝟙 (steps.{w} p))
    (separateSteps p).property).exists
  have hgj : ∀ p, joinLabels (steps p) ≫ g p = 𝟙 _ := fun p => hu (by
    rw [Category.assoc, hg, Category.comp_id, Category.id_comp])
  choose χ hχ eχ using fun p => exists_factor (g := 𝟙 _) (hs (separateSteps p))
    (ψ := A.map (joinLabels (steps p))) inferInstance
  have ht : ∀ p, P.IsHomLift (𝟙 (steps p)) (A.map (g p) ≫ s (separateSteps p)) := fun p =>
    hg p ▸ comp_isHomLift (A.isHomLift_map (g p)) (hs (separateSteps p)).toIsHomLift
  have h₁ : ∀ p, (A.map (g p) ≫ s (separateSteps p)) ≫ χ p = 𝟙 (A.tuple p) := fun p => by
    rw [Category.assoc, eχ, ← A.map_comp, hg, A.map_id]
  have h₂ : ∀ p, χ p ≫ A.map (g p) ≫ s (separateSteps p) = 𝟙 (S (separateSteps p)) := fun p => by
    have := ht p
    have := hχ p
    have hj : P.IsHomLift (joinLabels (steps p)) (s (separateSteps p)) :=
      (hs (separateSteps p)).toIsHomLift
    refine eq_of_factor (g := 𝟙 _) (hs (separateSteps p)) inferInstance
      (IsHomLift.id (IsHomLift.codomain_eq P (joinLabels (steps p)) (s (separateSteps p)))) ?_
    rw [← Category.assoc, eχ, ← Category.assoc, ← A.map_comp, hgj, A.map_id, Category.id_comp,
      Category.comp_id]
  refine ⟨fun p => (⟨A.map (g p) ≫ s (separateSteps p), χ p, h₁ p, h₂ p⟩ :
    A.tuple p ≅ S (separateSteps p)), ht, fun {p q} f => ?_⟩
  let f' : separateSteps p ⟶ separateSteps q := ObjectProperty.homMk f
  obtain ⟨h, hh, -⟩ := existsUnique_comp_joinLabels (joinLabels (steps p) ≫ f)
    (separateSteps q).property
  have e : g p ≫ h = f ≫ g q := hu (by
    rw [Category.assoc, hh, ← Category.assoc, hg, Category.id_comp, Category.assoc, hg,
      Category.comp_id])
  refine (Category.assoc _ _ _).trans
    ((congrArg (A.map (g p) ≫ ·) (A.comp_separateFunctor_map s f' h hh)).trans ?_)
  change A.map (g p) ≫ A.map h ≫ s (separateSteps q) = A.map f ≫ A.map (g q) ≫ s (separateSteps q)
  rw [← Category.assoc, ← A.map_comp, e, A.map_comp, Category.assoc]

/-- On one label the exchanged join of two steps is their convolution in the other order. -/
theorem joinSteps_swap_mergeLabels : joinSteps.{w} 1 (Equiv.swap 0 1) ≫ mergeLabels 1 =
    selectSteps (Equiv.swap (0 : Fin 2) 1).toEmbedding ≫ convolvePair := by
  have hσ : ∀ a : Fin 2, output (selectSteps.{w} (Equiv.swap (0 : Fin 2) 1).toEmbedding) a =
      some (Equiv.swap 0 1 a) := fun a => output_selectSteps.2 (Equiv.swap_apply_self 0 1 a)
  refine stepsHom_ext_of_imp (fun a => ?_) fun a a' ⟨c, hc⟩ => ?_
  · rw [output_comp (selectSteps _), hσ]
    rfl
  · obtain ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hc
    · rw [precedes_comp]
      exact Or.inr ⟨_, _, hσ a, hσ a', precedes_stepsMap.2 ⟨Subsingleton.elim _ _, h⟩⟩
    · exact h.elim

/-- The exchange of an algebra is one of its functor on separate labels. -/
theorem Exchange.nonempty_pairExchange (E : Exchange A) :
    Nonempty (PairExchange P (A.separateFunctor s)) := by
  obtain ⟨t, ht, hn⟩ := exists_tuple_iso s
  have hinv : ∀ p, P.IsHomLift (𝟙 (steps p)) (t p).inv := fun p =>
    have := ht p
    inferInstance
  have hj := E.isStronglyCocartesian_join
  have hx := E.isHomLift_exchange
  have hc : P.IsStronglyCocartesian (𝟙 _ ≫ joinSteps 1 (Equiv.refl _)) ((t 2).inv ≫ E.join) :=
    inferInstance
  have hx' : P.IsHomLift (𝟙 _ ≫ joinSteps 1 (Equiv.swap 0 1)) ((t 2).inv ≫ E.exchange) :=
    inferInstance
  rw [Category.id_comp] at hc hx'
  refine ⟨⟨E.obj, (t 2).inv ≫ E.join, hc, (t 2).inv ≫ E.exchange, hx', fun κ _ _ => ?_,
    fun κ hκ h => ?_⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg ((t 2).inv ≫ ·) (E.exchange_separate κ)).trans
      (Category.assoc _ _ _).symm)
  · have h₁ : singleStep (0 : Fin 1) = 𝟙 (steps.{w} 1) :=
      (Category.id_comp _).symm.trans (comp_singleStep_zero (𝟙 _))
    have hm : P.IsHomLift (𝟙 (steps 1)) (A.member (0 : Fin 1)) := h₁ ▸ A.isHomLift_member _
    have hδ : P.IsHomLift (mergeLabels 1) (κ ≫ (t 1).inv ≫ A.member (0 : Fin 1)) := inferInstance
    have e : E.join ≫ κ ≫ (t 1).inv ≫ A.member (0 : Fin 1) = A.mul := by
      have h' := (Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans h)
      rw [hn, joinSteps_mergeLabels] at h'
      rw [← Category.assoc, h', Category.assoc, Iso.hom_inv_id_assoc]
      exact A.map_convolvePair_comp
    have e₁ := E.exchange_merge _ e
    have e₂ : E.exchange ≫ κ ≫ (t 1).inv =
        A.map (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1) := by
      have hl : P.IsHomLift (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1)
        (E.exchange ≫ κ ≫ (t 1).inv) := inferInstance
      refine A.hom_ext (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1) fun i => ?_
      obtain rfl : 0 = i := Subsingleton.elim _ _
      rw [joinSteps_swap_mergeLabels, A.map_comp, Category.assoc, Category.assoc, Category.assoc,
        A.map_convolvePair_comp]
      exact e₁
    rw [Category.assoc, Iso.inv_comp_eq, hn, ← e₂, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

end SatakeTheory.StepAlgebra
