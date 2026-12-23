import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.NegatedPullback

/-!
# Direct images of negated crystals

Let a map of prestacks in groupoids be compatible with involutions of their points.  The direct
image of a crystal that is negated by the one involution is negated by the other.

## Main result

* `MainEquivalence.isNegatedBy_of_counit`
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace MainEquivalence

/-- An endomorphism is minus one when its image is minus one on an arrow that sees it. -/
theorem eq_neg_id_of_injective_comp {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (Φ : C ⥤ D) [Φ.Additive] {M : C} {N : D} {c : Φ.obj M ⟶ N}
    (hc : Function.Injective fun t : M ⟶ M => Φ.map t ≫ c) {b : M ⟶ M} {b' : N ⟶ N}
    (hb : Φ.map b ≫ c = c ≫ b') (hb' : b' = -𝟙 N) : b = -𝟙 M :=
  hc (by simp [hb, hb'])

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {β : A.baseCenter} {γ : B.baseCenter}

/-- **Negation of direct images**: a crystal is negated by an involution when its endomorphisms are
seen on an arrow from its pullback to a negated crystal. -/
theorem isNegatedBy_of_counit (hβ : β * β = 1) (hγ : γ * γ = 1)
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    {M : (Prestack.QCoh B.deRham : SSet.{u + 1}) _⦋0⦌}
    {N : (Prestack.QCoh A.deRham : SSet.{u + 1}) _⦋0⦌}
    (c : (hoPullback F).obj (hoObj M) ⟶ hoObj N)
    (hc : Function.Injective fun t : hoObj M ⟶ hoObj M => (hoPullback F).map t ≫ c)
    (hN : ∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy _ N e) :
    ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy _ M e := by
  have hA := Prestack.isStableCategory_qcoh A.deRham
  have hB := Prestack.isStableCategory_qcoh B.deRham
  have := hA.quasicategory
  have := hB.quasicategory
  let _ := hoPreadditive hA
  let _ := hoPreadditive hB
  have : (hoPullback F).Additive :=
    additive_hoFunctor_map.{u} hB hA (Prestack.isCocomplete_qcoh B.deRham)
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have e₁ : (hoPullback F).map ((B.hoCentre γ).app (hoObj M)) =
      (A.hoCentre β).app ((hoPullback F).obj (hoObj M)) :=
    sheafPullback_map_hoCentre_app F β γ h (hoObj M)
  exact (ClassicalPrestack.hoCentre_app_eq_neg_iff B γ hγ M).1 (eq_neg_id_of_injective_comp
    (hoPullback F) hc ((congrArg (· ≫ c) e₁).trans ((A.hoCentre β).naturality c).symm)
      ((ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ N).2 hN))

end MainEquivalence

end
