import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Criterion
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Picard.GroupScheme.Proper
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve

/-!
# The translation criterion for classes

Let `f : X ⟶ J` be a morphism from a smooth projective curve to a commutative group variety such
that every rational point of `J` is a sum of `#I` values of `f`. Then the sum map `X^I ⟶ J` is a
surjection from a proper variety. If moreover its fibres over a non-empty open are permutation
classes, a class on `J × T` trivial at the origin and invariant under translation by the values
of `f` is trivial.

## Main results

* `AlgebraicGeometry.surjective_powerSum`: the sum map is surjective.
* `AlgebraicGeometry.Scheme.LineClass.eq_one_of_translate`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Limits
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.BeilinsonDrinfeld
  SatakeTheory.RankOne.AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X J : Over (Spec (CommRingCat.of k))}

/-- The powers of a proper scheme are proper. -/
theorem BeilinsonDrinfeld.isProper_power [IsProper X.hom] (I : Type u) [Finite I] :
    IsProper (power X I).hom :=
  power_induction (P := fun T : Over _ => IsProper T.hom)
    (fun {a b} e h => by
      have := h
      have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
      exact (Over.w e.inv) ▸ (inferInstance : IsProper (e.inv.left ≫ a.hom)))
    (inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of k)))))
    (fun {T} h => inferInstanceAs (IsProper (pullback.fst X.hom T.hom ≫ X.hom))) I

variable [IsAlgClosed k] [GrpObj J] [IsCommMonObj J] (f : X ⟶ J)

/-- If every rational point is the sum of `n` values of `f`, the sum map on `X^I`, `#I = n`, is
surjective. -/
theorem surjective_powerSum [IsProper X.hom] [LocallyOfFiniteType J.hom] {n : ℕ}
    (hgen : ∀ b : 𝟙_ _ ⟶ J, ∃ a : Fin n → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ a i ≫ f).prod = b)
    (I : Type u) [Fintype I] (hI : Fintype.card I = n) : Surjective (powerSum f I).left := by
  have := isProper_power (X := X) I
  refine ⟨surjective_of_forall_point_lift (powerSum f I) fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hgen b
  let e : I ≃ Fin n := Fintype.equivFinOfCardEq hI
  refine ⟨tuple fun i ↦ a (e i), ?_⟩
  let φ : (power X I ⟶ J) →* (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ J) :=
    { toFun := fun g ↦ (tuple fun i ↦ a (e i)) ≫ g
      map_one' := comp_one _
      map_mul' := comp_mul _ }
  rw [List.prod_ofFn, ← e.prod_comp]
  change φ (∏ i, coord (𝟙 (power X I)) i ≫ f) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (tuple fun i ↦ a (e i)) ≫ coord (𝟙 (power X I)) i ≫ f = _
  rw [← Category.assoc, ← coord_comp, Category.comp_id, coord_tuple]

namespace Scheme.LineClass

open _root_.AlgebraicGeometry.Scheme.LineClass

/-- A class on `J × T` trivial at the origin and invariant under translation by the values of `f`
is trivial, when the sums of the values cover and generically determine their summands. -/
theorem eq_one_of_translate [CharZero k] [IsProper J.hom] [Smooth J.hom]
    [AlgebraicGeometry.IsIntegral J.left]
    {I : Type u} [Fintype I] [IsProper (power X I).hom]
    [AlgebraicGeometry.IsIntegral (power X I).left]
    (hsurj : Surjective (powerSum f I).left) (U : J.left.Opens) (hU : Nonempty U)
    (htrans : ∀ z₁ z₂ : 𝟙_ _ ⟶ power X I, z₁ ≫ powerSum f I = z₂ ≫ powerSum f I →
      (∀ p, (z₁ ≫ powerSum f I).left p ∈ U) → ∃ e : Equiv.Perm I, z₁ ≫ powerMap X e = z₂)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (T : Over (Spec (CommRingCat.of k)))
    (L : (J ⊗ T).left.LineClass) (h0 : along (lift (toUnit T ≫ η[J]) (𝟙 T)) L = 1)
    (hm : along (lift ((fst X (J ⊗ T) ≫ f) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)) L =
      along (snd X (J ⊗ T)) L) : L = 1 := by
  obtain ⟨M, hM, rfl⟩ := mk_surjective L
  exact mk_eq_one_iff.2 (nonempty_iso_unit_of_translate f hsurj U hU htrans x hM
    (mk_eq_one_iff.1 h0) (mk_eq_mk_iff.1 hm))

/-- The criterion for a smooth projective curve whose values generate `J` in `n` steps. -/
theorem eq_one_of_translate_of_forall_exists_prod_eq [CharZero k] [IsProper J.hom] [Smooth J.hom]
    [AlgebraicGeometry.IsIntegral J.left] [IsSmoothProjectiveCurve X.hom] {n : ℕ}
    (hgen : ∀ b : 𝟙_ _ ⟶ J, ∃ a : Fin n → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ a i ≫ f).prod = b)
    {I : Type u} [Fintype I] (hI : Fintype.card I = n) (U : J.left.Opens) (hU : Nonempty U)
    (htrans : ∀ z₁ z₂ : 𝟙_ _ ⟶ power X I, z₁ ≫ powerSum f I = z₂ ≫ powerSum f I →
      (∀ p, (z₁ ≫ powerSum f I).left p ∈ U) → ∃ e : Equiv.Perm I, z₁ ≫ powerMap X e = z₂)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (T : Over (Spec (CommRingCat.of k)))
    (L : (J ⊗ T).left.LineClass) (h0 : along (lift (toUnit T ≫ η[J]) (𝟙 T)) L = 1)
    (hm : along (lift ((fst X (J ⊗ T) ≫ f) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)) L =
      along (snd X (J ⊗ T)) L) : L = 1 := by
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : IsProper (power X I).hom := isProper_power I
  have : AlgebraicGeometry.IsIntegral (power X I).left := isIntegral_power
  exact eq_one_of_translate f (surjective_powerSum f hgen I hI) U hU htrans x T L h0 hm

end Scheme.LineClass

end SatakeTheory.RankOne.AlgebraicGeometry
