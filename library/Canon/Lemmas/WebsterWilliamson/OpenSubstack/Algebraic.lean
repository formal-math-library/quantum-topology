import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceOpens
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenPoints
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient

/-!
# Open substacks of algebraic quotient stacks are algebraic

An open subspace of a variety is the functor of points of an open subscheme.

## Main results

* `WebsterWilliamson.QuotientStack.mem_openPart_iff`: the points of an open subspace are those that
  avoid its complement.
* `WebsterWilliamson.QuotientStack.isAlgebraic_openSubstack`
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {U : OpenPart S}

/-- A point with values in an algebra lies in an open subspace if and only if the map to the scheme
avoids the complement of the subspace. -/
theorem mem_openPart_iff {X : Over (Spec (.of k))}
    (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X) {A : Type} [CommRing A] [Algebra k A]
    {y : S.Points A} : y ∈ U.1 A ↔ ∀ P, schemePoint e y P ∉ Adic.complement U e := by
  refine ⟨fun h P hP ↦ hP (.of k A) y h ⟨P, rfl⟩, fun h ↦ OpenPart.mem_of_forall_field
    fun L _ _ f ↦ by_contra fun hf ↦ ?_⟩
  have h₁ := (mem_complement_iff e).2 hf
  rw [schemePoint_mapPoint] at h₁
  exact h _ h₁

/-- An open substack of an algebraic quotient stack is algebraic. -/
instance isAlgebraic_openSubstack [S.IsAlgebraic] : (Weil.openSubstack U).IsAlgebraic where
  exists_group := IsAlgebraic.exists_group (S := S)
  exists_space := by
    obtain ⟨X, _, _, _, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
    let V : X.left.Opens := ⟨(Adic.complement U e)ᶜ, (isClosed_complement e).isOpen_compl⟩
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    refine ⟨Over.mk (V.ι ≫ X.hom), inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X.hom)),
      inferInstanceAs (QuasiCompact (V.ι ≫ X.hom)), inferInstanceAs (IsSeparated (V.ι ≫ X.hom)), ?_⟩
    let i : (Weil.openSubstack U).space ⟶ S.space := { app A := ↾fun x ↦ x.1 }
    refine nonempty_iso_of_range_eq (i ≫ e.hom)
      (Functor.whiskerLeft _ (yoneda.map (Over.homMk V.ι))) ?_ ?_ ?_
    · exact fun A ↦ (e.app A).toEquiv.injective.comp Subtype.val_injective
    · exact fun A s t h ↦ Over.OverMorphism.ext ((cancel_mono V.ι).1 congr(($h).left))
    · refine fun A ↦ Set.ext fun (t : (algSpec (.of k)).obj (op A) ⟶ X) ↦ ?_
      have ht : e.hom.app A (e.inv.app A t) = t := congr($(e.inv_hom_id_app A) t)
      have h₁ : t ∈ Set.range ((i ≫ e.hom).app A) ↔ (e.inv.app A t : S.Points A) ∈ U.1 A := by
        refine ⟨?_, fun h ↦ ⟨⟨_, h⟩, ht⟩⟩
        rintro ⟨x, rfl⟩
        exact Eq.mpr (congrArg (· ∈ U.1 A) congr($(e.hom_inv_id_app A) x.1)) x.2
      have h₂ : (∀ P, schemePoint (A := A) e (e.inv.app A t) P ∉ Adic.complement U e) ↔
          ∀ P, t.left P ∈ V :=
        forall_congr' fun P ↦ not_congr
          (congrArg (· ∈ Adic.complement U e) congr(($ht).left P)).to_iff
      refine h₁.trans ((mem_openPart_iff e).trans (h₂.trans ⟨fun h ↦ ?_, ?_⟩))
      · have h₃ : Set.range t.left ⊆ Set.range V.ι := by
          rintro _ ⟨P, rfl⟩
          exact ⟨⟨_, h P⟩, rfl⟩
        exact ⟨(Over.homMk (IsOpenImmersion.lift V.ι t.left h₃)
          ((IsOpenImmersion.lift_fac_assoc _ _ h₃ _).trans (Over.w t)) :
            (algSpec (.of k)).obj (op A) ⟶ Over.mk (V.ι ≫ X.hom)),
          Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h₃)⟩
      · rintro ⟨s, rfl⟩ P
        exact (s.left P).2

end WebsterWilliamson.QuotientStack
