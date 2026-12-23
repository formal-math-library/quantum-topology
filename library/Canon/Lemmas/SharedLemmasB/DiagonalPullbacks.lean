import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DiagonalRestriction

/-!
# Pullback along the diagonal and along a projection

A closure map takes a space with one copy of the Borel subgroup `B` to a space with two copies,
along the diagonal `B → B²`; a map of spaces forgets copies, along a projection.  The pullback
functors of the two are compatible: a closure map followed by a map that forgets one of the two
copies is a map of spaces with one copy, and the pullbacks compose to its pullback.

## Main definitions

* `SharedLemmasB.DiagonalPullbacks.comp`: the composite map.

## Main results

* `SharedLemmasB.DiagonalPullbacks.pullbackHomotopy_comp`: the pullback functors compose.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory

namespace SharedLemmasB.DiagonalPullbacks

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S' T : BorelSpace G R₀ n 1}
  {S : BorelSpace G R₀ n 2} (φ : DiagonalMorphism S' S) (hφ : ∀ h, φ.hom h = h.1)
  (ψ : BorelSpace.Morphism S T)

/-- A closure map that is the identity on `G`, followed by a map that forgets one of the two copies
of the Borel subgroup. -/
def comp : BorelSpace.Morphism S' T where
  toFun z := ψ.toFun (φ.toFun z)
  copies := RelEmbedding.refl _
  regular a ha := φ.regular _ (ψ.regular a ha)
  map_smul h z := by
    rw [φ.map_smul, ψ.map_smul]
    congr 1
    exact Prod.ext (hφ h) (Prod.ext (funext fun k => congrArg h.2.1 (Subsingleton.elim _ _)) rfl)

/-- The forms pulled back in two steps. -/
theorem mergeForms_comap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (m : Finset (Root n 1) → T.Point → V) :
    mergeForms φ.toFun (ψ.comap m) = (comp φ hφ ψ).comap m := by
  rw [Morphism.comap, Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono _),
    mergeForms_eq_reindex, Forms.reindex_reindex, Morphism.comap,
    Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono _)]
  congr 2
  funext a
  exact Root.ext' (Subsingleton.elim _ _) rfl rfl

variable {F : T.Point → ℂ}

/-- The pullbacks of a factorization compose. -/
theorem pullbackObj_comp (X : MixedFactorization T F) :
    φ.pullbackObj (fun _ => rfl) (ψ.pullbackObj X) = (comp φ hφ ψ).pullbackObj X := by
  have h : (X.rep.comp (restrictHom G n ψ.copies)).comp φ.groupHom =
      X.rep.comp (restrictHom G n (comp φ hφ ψ).copies) := by
    refine MonoidHom.ext fun g => congrArg X.rep ?_
    exact Prod.ext (hφ g) (Prod.ext (funext fun k => congrArg g.2.1 (Subsingleton.elim _ _)) rfl)
  unfold DiagonalMorphism.pullbackObj Morphism.pullbackObj
  congr 1
  exact mergeForms_comap φ hφ ψ X.diff

/-- The pullback functors compose. -/
theorem pullback_comp :
    ψ.pullback (F := F) ⋙ φ.pullback (fun _ => rfl) = (comp φ hφ ψ).pullback := by
  refine Functor.hext (pullbackObj_comp φ hφ ψ) fun X Y f => ?_
  have key : ∀ {A B A' B' : MixedFactorization S' fun z => F (ψ.toFun (φ.toFun z))}
      (hA : A = A') (hB : B = B') (a : A ⟶ B) (b : A' ⟶ B'), HEq a.field b.field → HEq a b := by
    rintro A B _ _ rfl rfl a b h
    exact heq_of_eq (EquivariantFactorization.Hom.ext (eq_of_heq h))
  exact key (pullbackObj_comp φ hφ ψ X) (pullbackObj_comp φ hφ ψ Y) _ _
    (heq_of_eq (mergeForms_comap φ hφ ψ f.field))

/-- On the homotopy categories the pullback functors compose, with the restriction of the group to
the diagonal between them. -/
theorem pullbackHomotopy_comp :
    ψ.pullbackHomotopy (F := F) ⋙ EquivariantHomotopyCategory.restrictGroup (closingCopies 0) ⋙
      DiagonalMorphism.pullbackHomotopy (φ.toMorphism hφ) (fun _ => rfl) =
      (comp φ hφ ψ).pullbackHomotopy :=
  CategoryTheory.Quotient.lift_unique' _ _ _ <|
    congrArg (· ⋙ CategoryTheory.Quotient.functor _) <|
      (congrArg (ψ.pullback ⋙ ·) (φ.restrictGroup_comp_pullback hφ fun _ => rfl)).trans
        (pullback_comp φ hφ ψ)

end SharedLemmasB.DiagonalPullbacks
