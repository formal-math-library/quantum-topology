import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LineSumClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion

/-!
# The classes on a sum of line bundles without its zero section

If the products with the Chern classes of some characters are injective, then the classes on the sum
of their line bundles without the zero section are the classes on the quotient stack, modulo the
multiples of the product of the Chern classes.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.nonzeroPart`: the sum without its zero section.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.mapExtAddHom_nonzeroPart`: the classes.
-/

universe w

open CategoryTheory Limits Abelian Matrix StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts Chart

namespace lineSum

section Part

variable {k : Type} [CommRing k] {S : QuotientStack k} {n : ℕ} (χ : Fin n → Character S)

/-- The vectors whose coordinates have no common zero. -/
def nonzeroPart : OpenPart (lineSum χ) := by
  refine ⟨fun A _ _ ↦ ⟨{x | ∃ w : Fin n → A, w ⬝ᵥ x.2 = 1}, fun g x ⟨w, hw⟩ ↦ ?_⟩,
    fun A _ _ x ↦ ⟨.span (Set.range (x.2 : Fin n → A)), fun B _ _ f ↦ ?_⟩⟩
  · refine ⟨fun i ↦ w i * ((χ i).value A g)⁻¹.1, Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hw⟩
    exact (mul_assoc _ _ _).trans (congrArg _ (Units.inv_mul_cancel_left ..))
  · rw [Ideal.map_span, ← Set.range_comp, Ideal.eq_top_iff_one]
    exact (Submodule.mem_span_range_iff_exists_fun B).symm

end Part

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {n : ℕ} (χ : Fin n → Character S)

/-- The charts in the sum without its zero section. -/
theorem imagePart_nonzeroPart (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] :
    imagePart F (nonzeroPart χ).inclusion = nonzeroCharts F χ := by
  ext q
  refine (imagePart_iff_of_bijective fun _ _ _ ↦ Function.bijective_id).trans ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := x.2
    exact ⟨w, (congrArg (fun y : (lineSum χ).Points q.ring ↦ w ⬝ᵥ y.2) hx.symm).trans hw⟩
  · exact ⟨⟨q.point, h⟩, rfl⟩

variable {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (C : ChernClasses k F ℓ) (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  (hχ : ∀ (i : Fin n) {b b' : ℤ} (hb : b + 1 = b') {n : ℕ} (y : Ext X (constantSheaf F ℓ ∅ b) n),
    y.comp (C.chern (χ i) hb) rfl = 0 → y = 0) [IsAlgClosed F]
  {π : Map (Weil.openSubstack (nonzeroPart χ)) S} (hπ : π.IsSmooth)
  (h : (projection χ).comp (nonzeroPart χ).inclusion = π) (b : ℤ) (m : ℕ)

include hχ h

/-- The classes on the sum without its zero section. -/
theorem mapExtAddHom_nonzeroPart :
    Function.Surjective ((inverseImage hπ ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) m) ∧
      ∀ x : Ext X (constantSheaf F ℓ ∅ b) m,
        x.mapExactFunctor (inverseImage hπ ℤ_[ℓ]) = 0 ↔ x ∈ C.multiples X χ b m := by
  have hρ : (projection χ).IsSmooth := (isAffineBundle_projection χ).isSmooth
  have hj : (nonzeroPart χ).inclusion.IsSmooth := (nonzeroPart χ).isSmooth_inclusion
  obtain ⟨Z, t, ht, h'⟩ := exists_thomQuotient C X χ hχ hρ rfl
  have ht' : IsOpenQuotient (imagePart_of_hom (F := F) (φ := (nonzeroPart χ).inclusion)) t := by
    convert ht
    exact imagePart_nonzeroPart χ F
  have hb := bijective_extMap hρ (.refl _)
    (bijective_mapExtAddHom_constantSheaf (isAffineBundle_projection χ) X ∅) b m
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ])
    (inverseImage_comp (F := F) hρ hj hπ ℤ_[ℓ] h) (.refl _) (constantIso F hρ ℓ b) m
  have h₁ (A : Type) [CommRing A] [Algebra k A] :
    Function.Bijective ((nonzeroPart χ).inclusion.onGroup A) := Function.bijective_id
  have h₂ (A : Type) [CommRing A] [Algebra k A] :
    Function.Injective ((nonzeroPart χ).inclusion.onPoints (A := A)) := Subtype.val_injective
  constructor
  · intro y
    obtain ⟨x, hx⟩ := (injective_precomp_iff_of_isOpenQuotient hj ht' h₁ h₂).1 (h' b (m + 1)).1 (E y)
    obtain ⟨x, rfl⟩ := hb.2 x
    exact ⟨x, E.injective ((hE x).symm.trans hx)⟩
  · intro x
    rw [← (h' b m).2, ← mapExactFunctor_eq_zero_iff_of_isOpenQuotient hj ht' h₁ h₂, hE,
      EmbeddingLike.map_eq_zero_iff]

end lineSum

end WebsterWilliamson.QuotientStack
