import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.DividedPowerClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedEnveloping.Presentation
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.K0Category

/-!
# The classical decategorification functor of a 2-Kac–Moody algebra

The classes of divided power 1-arrows are values for the divided letters of the integral
idempotented enveloping algebra in the decategorified 2-Kac–Moody algebra. The relations of each
half are the images of those of the ring of classes of the quiver Hecke category under the maps to
upward and to downward strands, so with the rule for moving an `E` past an `F` they give a functor.

## Main definitions

* `Canon.twoKacMoodyDividedFamily R P`: the values.

## Main statements

* `Canon.TwoPresentation.LetterMap.k0Map_letterWord`: words of divided powers go to values.
* `Canon.exists_twoKacMoody_functor`: the functor.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe u v

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type*} [CommRing k]
  {C : GeneralizedCartanMatrix I}

open TwoPresentation SignedIndex DividedPresentation
open RootDatum (DividedWordList upperLetters lowerLetters)

/-- The classes of the divided power 1-arrows as values for the divided letters. -/
def twoKacMoodyDividedFamily (R : GeneralizedRootDatum C X) (P : TwoKacMoodyParameters C k) :
    R.DividedFamily (K0Category (twoKacMoody R P)) where
  obj lam := lam
  hom _ _ s a h := K0.of (twoKacMoodyDividedPower R P s a h)

variable (R : GeneralizedRootDatum C X) (P : TwoKacMoodyParameters C k)
  {σ : I → SignedIndex I} (Φ : LetterMap (quiverHeckeCategory P) (twoKacMoody R P))
  (hσ : Φ.letter = σ) (hΦ : Φ.Respects)
  (hclass : ∀ (lam mu : X) (i : I) (r : ℕ)
    (h : lam + R.seqWeight (List.replicate r (σ i)) = mu),
    LetterMap.k0Map hΦ lam mu (K0.of (quiverHeckeDividedPower P i r)) =
      K0.of (twoKacMoodyDividedPower R P (σ i) r h))

include hσ hclass in
/-- The class of a word of divided powers goes to its value. -/
theorem TwoPresentation.LetterMap.k0Map_letterWord (lam : X) :
    ∀ (mu : X) (w : List (I × ℕ)),
      LetterMap.k0Map hΦ lam mu (w.map fun p => quiverHeckeDividedClass P p.1 p.2).prod =
        (twoKacMoodyDividedFamily R P).value lam mu (w.map fun p => (σ p.1, p.2))
  | mu, [] => by
    by_cases h : lam = mu
    · subst h
      exact (LetterMap.k0Map_one hΦ lam).trans
        ((twoKacMoodyDividedFamily R P).value_nil lam).symm
    · rw [List.map_nil, List.map_nil, GeneralizedRootDatum.DividedFamily.value, dif_neg h]
      refine LetterMap.k0Map_of_eq_zero hΦ _ fun _ hl => h ?_
      change lam + (twoKacMoody R P).quiver.pathWeight [] = mu at hl
      simpa using hl
  | mu, (i, a) :: w => by
    simp only [List.map_cons, List.prod_cons]
    rw [GeneralizedRootDatum.DividedFamily.value]
    set ν := mu - R.seqWeight (List.replicate a (σ i))
    have hν : ν + R.seqWeight (List.replicate a (σ i)) = mu := sub_add_cancel _ _
    refine (LetterMap.k0Map_mul_of_left hΦ (quiverHeckeDividedPower P i a) (mu := ν) (fun _ => ?_)
      _).trans ?_
    · show ν + (twoKacMoody R P).quiver.pathWeight ((List.replicate a i).map Φ.letter) = mu
      rw [List.map_replicate, hσ]
      exact hν
    · rw [hclass ν mu i a hν, TwoPresentation.LetterMap.k0Map_letterWord lam ν w]
      rfl

include hσ hclass in
/-- The relations of the algebra on divided powers go to relations among the values. -/
theorem sum_value_eq_zero_of_letterWord (hB : C.IsDividedFamily (quiverHeckeDividedClass P))
    (c : List (I × ℕ) →₀ ℤ) (hc : letterWord C c = 0) (lam mu : X) :
    c.sum (fun w t => t • (twoKacMoodyDividedFamily R P).value lam mu
      (w.map fun p => (σ p.1, p.2))) = 0 := by
  let φ : (quiverHeckeCategory P).MonoidalK0Ring →+ (twoKacMoody R P).K0 lam mu :=
    LetterMap.k0Map hΦ lam mu
  have h := congrArg (DividedPresentation.lift (R := ℤ) (quiverHeckeDividedClass P) hB) hc
  rw [map_zero, letterWord, Finsupp.linearCombination_apply, map_finsuppSum] at h
  simp only [map_zsmul, map_list_prod, List.map_map, Function.comp_def,
    DividedPresentation.lift_x] at h
  have h' : c.sum (fun w t => φ (t • (w.map fun p => quiverHeckeDividedClass P p.1 p.2).prod)) =
      φ 0 := by
    rw [← h]
    exact (map_finsuppSum φ c _).symm
  rw [map_zero] at h'
  refine Eq.trans (Finsupp.sum_congr fun w _ => ?_) h'
  exact ((map_zsmul φ _ _).trans
    (congrArg _ (LetterMap.k0Map_letterWord R P Φ hσ hΦ hclass lam mu w))).symm

/-- The decategorification functor on the integral idempotented enveloping algebra, from the
injectivity of the algebra on divided powers, the relations among the classes of the quiver Hecke
category, the images of the divided powers on the two sorts of strands, and straightening. -/
theorem exists_twoKacMoody_functor (hinj : Function.Injective (toEnveloping C))
    (hB : C.IsDividedFamily (quiverHeckeDividedClass P))
    (hup : ∀ (lam mu : X) (i : I) (r : ℕ) (h : lam + R.seqWeight (List.replicate r (pos i)) = mu),
      LetterMap.k0Map (TwoKacMoody.respects_upwardMap (Q := P.Q) (R := R)
          (TwoKacMoody.isStrandGrading_zero (Γ := PUnit.{1}))) lam mu
          (K0.of (quiverHeckeDividedPower P i r)) =
        K0.of (twoKacMoodyDividedPower R P (pos i) r h))
    (hdown : ∀ (lam mu : X) (i : I) (r : ℕ)
      (h : lam + R.seqWeight (List.replicate r (neg i)) = mu),
      LetterMap.k0Map (TwoKacMoody.respects_downwardMap (Q := P.Q) (R := R)
          (TwoKacMoody.isStrandGrading_zero (Γ := PUnit.{1})) P.Q_swap) lam mu
          (K0.of (quiverHeckeDividedPower P i r)) =
        K0.of (twoKacMoodyDividedPower R P (neg i) r h))
    (hstr : ∀ (lam mu : X) (i j : I) (a b : ℕ),
      (twoKacMoodyDividedFamily R P).value lam mu [(pos i, a), (neg j, b)] =
        ∑ t ∈ Finset.range (a + 1), R.straighteningCoeff lam i j a b t •
          (twoKacMoodyDividedFamily R P).value lam mu [(neg j, b - t), (pos i, a - t)]) :
    ∃ F : IntegralIdempotentedEnvelopingAlgebra R ⥤ K0Category (twoKacMoody R P),
      (∀ lam : X, (F.obj lam : X) = lam) ∧ F.Additive ∧
      ∀ (lam mu : X) (s : SignedIndex I) (r : ℕ) (_ : 1 ≤ r)
        (h : lam + R.seqWeight (List.replicate r s) = mu),
        HEq (F.map (X := lam) (Y := mu) (R.envelopingDividedPower s r h))
          (K0.of (twoKacMoodyDividedPower R P s r h)) := by
  have hG : (twoKacMoodyDividedFamily R P).Respects :=
    ⟨sum_value_eq_zero_of_letterWord R P (TwoKacMoody.upwardMap P.Q _) rfl _ hup hB,
      sum_value_eq_zero_of_letterWord R P (TwoKacMoody.downwardMap P.Q _) rfl _ hdown hB, hstr⟩
  exact ⟨(twoKacMoodyDividedFamily R P).functor hG hinj, fun _ => rfl,
    GeneralizedRootDatum.DividedFamily.functor_additive _ hG hinj, fun lam mu s r _ h =>
      heq_of_eq ((twoKacMoodyDividedFamily R P).functor_map_envelopingDividedPower hG hinj s r h)⟩

end Canon

end
