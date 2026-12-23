import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection

/-!
# Strata detect sheaves near tuples of points

The strata of `B_{X^ι}` are the tuples of distinct points indexed by the quotients of `ι`.  A sheaf
whose restrictions to all strata vanish is zero, and a map that is invertible on all strata is so.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.isZero_of_strata`, `MainEquivalence.isIso_of_strata`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral LanglandsTheory.Kashiwara SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {ι : Type u}

/-- **Strata detect sheaves.** -/
theorem isZero_of_strata [Fintype ι] {Z : qcohHo.obj (op (spreadPrestack X B ι))}
    (hZ : ∀ (κ : Type u) [Finite κ] (φ : ι → κ), Function.Surjective φ → IsZero ((sheafPullback
      (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B φ)).obj Z)) : IsZero Z := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with | h n ih => ?_
  have hS : ∀ r : Setoid ι, ⊥ < r → IsZero ((restrictTo (spreadProj X B ι ≫ tuplesToPower X ι)
      (cutOut_constantOn r)).obj Z) := fun r hr => by
    have := Fintype.ofFinite (Quotient r)
    obtain ⟨E, hE, e⟩ := exists_sheafPullback_spreadDiagonal_eq (X := X) B r
    refine IsZero.of_full_of_faithful_of_isZero E _ ?_
    refine (congrArg (fun F : _ ⥤ _ => F.obj Z) e) ▸ ih _ ?_ (fun κ _ φ hφ => ?_) rfl
    · exact h ▸ Fintype.card_lt_of_surjective_not_injective _ Quotient.mk_surjective fun hinj =>
        hr.not_ge fun _ _ hij => hinj (Quotient.sound hij)
    · have h' := hZ κ (φ ∘ Quotient.mk r) (hφ.comp Quotient.mk_surjective)
      rw [spreadDiagonal_comp, ← Category.assoc, sheafPullback_comp] at h'
      exact h'
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage (spreadProj X B ι)
  have h₁ := @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ Z
    fun K f hK => eq_zero_of_isZero_distinct X hψ hS hK f
  have h₂ : IsZero ((sheafPullback (distinctSpreadInclusion X B ι)).obj Z) := by
    have h' := hZ ι id Function.surjective_id
    rwa [spreadDiagonal_id, Category.comp_id] at h'
  exact (IsZero.iff_id_eq_zero Z).2 ((asIso (adj.unit.app Z)).homToEquiv.injective
    ((adj.homEquiv _ _).symm.injective (h₂.eq_of_src _ _)))

/-- **Strata detect isomorphisms.** -/
theorem isIso_of_strata [Finite ι] {Z Z' : qcohHo.obj (op (spreadPrestack X B ι))} (w : Z ⟶ Z')
    (hw : ∀ (κ : Type u) [Finite κ] (φ : ι → κ), Function.Surjective φ → IsIso ((sheafPullback
      (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B φ)).map w)) : IsIso w := by
  have := Fintype.ofFinite ι
  obtain ⟨_, _, _, _, _, _, -, _, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨C, g, d, hT⟩ := distinguished_cocone_triangle w
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_strata X fun κ _ φ hφ => ?_)
  exact (Triangle.isZero₃_iff_isIso₁ _ ((sheafPullback _).map_distinguished _ hT)).2 (hw κ φ hφ)

end MainEquivalence
