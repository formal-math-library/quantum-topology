import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody.DividedPower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.LetterMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.GradedPositive
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedPresentation

/-!
# Values for the idempotented quantum group in a graded 2-Kac–Moody algebra

The classes of the divided power 1-arrows are values for the divided letters of `_A U̇`. A map
from a graded quiver Hecke category that sends divided powers to divided power 1-arrows carries
the relations of `_A f` over to them. With the straightening rule this gives the functor from
`_A U̇` to the Grothendieck groups.

## Main definitions

* `Canon.gradedTwoKacMoodyFamily R P`: the values.

## Main statements

* `Canon.sum_smul_value_eq_zero_of_letterMap`: relations transported along a letter map.
* `Canon.gradedTwoKacMoodyFamily_respects`: the values satisfy the relations of `_A U̇` when the
  strand maps send divided powers to divided powers and the straightening rule holds.
* `Canon.exists_functor_of_respects`: the functor.
-/

noncomputable section

open CategoryTheory

namespace Canon

open TwoPresentation RootDatum KLR

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : CartanDatum I} (R : RootDatum D X) {k : Type w} [CommRing k] (P : KLRParameters D k)

/-- The classes of the divided power 1-arrows, as values for the divided letters. -/
def gradedTwoKacMoodyFamily : R.DividedFamily (K0Category (gradedTwoKacMoody R P)) where
  obj lam := lam
  hom _ _ s a h := TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P s a h)

variable {R P} {P' : KLRParameters D k}
  {F : LetterMap (gradedQuiverHeckeCategory P') (gradedTwoKacMoody R P)} (hF : F.Respects)

variable {σ : I → SignedIndex I} (hletter : ∀ i, F.letter i = σ i)
  (hpow : ∀ (i : I) (r : ℕ) (lam mu : X) (h : lam + R.seqWeight (List.replicate r (σ i)) = mu),
    F.k0Map hF lam mu (gradedQuiverHeckeDividedClass P' i r) =
      TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P (σ i) r h))

include hletter hpow in
/-- The product of the classes of a word goes to the value of the word. -/
lemma k0Map_dividedWordClass : ∀ (w : List (I × ℕ)) (lam mu : X),
    F.k0Map hF lam mu (dividedWordClass P' w) =
      (gradedTwoKacMoodyFamily R P).value lam mu (w.map fun p => (σ p.1, p.2))
  | [], lam, mu => by
    by_cases h : lam = mu
    · subst h
      rw [List.map_nil, DividedFamily.value_nil]
      exact F.k0Map_one hF lam
    · rw [List.map_nil, DividedFamily.value_of_ne _ (by simpa [lettersWeight] using h)]
      refine F.k0Map_of_eq_zero hF _ fun _ hl => h ?_
      change lam + (gradedTwoKacMoody R P).quiver.pathWeight (([] : List I).map F.letter) = mu at hl
      simpa using hl
  | (i, r) :: w, lam, mu => by
    have hA : ∀ j, F.Lands (mu - R.seqWeight (List.replicate r (σ i))) mu
        ((gradedQuiverHeckeDividedPower P' i r).X.X j).path := fun _ => by
      show _ + (gradedTwoKacMoody R P).quiver.pathWeight ((List.replicate r i).map F.letter) = _
      rw [List.map_replicate, hletter, pathWeight_gradedTwoKacMoody, sub_add_cancel]
    have h1 : (dividedWordClass P' ((i, r) :: w) :
        TwoPresentation.K0 (gradedQuiverHeckeCategory P') PUnit.unit PUnit.unit) =
        TwoPresentation.K0.mul (gradedQuiverHeckeCategory P') PUnit.unit PUnit.unit PUnit.unit
          (TwoPresentation.K0.of (gradedQuiverHeckeDividedPower P' i r))
          (dividedWordClass P' w) := rfl
    have h2 := F.k0Map_mul_of_left hF (lam := lam) (gradedQuiverHeckeDividedPower P' i r) hA
      (dividedWordClass P' w)
    have h3 : (gradedTwoKacMoodyFamily R P).value lam mu
        ((σ i, r) :: w.map fun p => (σ p.1, p.2)) =
      TwoPresentation.K0.mul (gradedTwoKacMoody R P) lam _ mu
        (TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P (σ i) r (sub_add_cancel mu _)))
        ((gradedTwoKacMoodyFamily R P).value lam (mu - R.seqWeight (List.replicate r (σ i)))
          (w.map fun p => (σ p.1, p.2))) := rfl
    rw [← k0Map_dividedWordClass w lam] at h3
    rw [← hpow i r] at h3
    exact ((congrArg (F.k0Map hF lam mu) h1).trans h2).trans h3.symm

include hF hletter hpow in
/-- A relation among the classes of words in `B•` holds among their values. -/
theorem sum_smul_value_eq_zero_of_letterMap (hdeg : ∀ n, F.degree n = n)
    {c : List (I × ℕ) →₀ LaurentPolynomial ℤ}
    (hc : Finsupp.linearCombination (LaurentPolynomial ℤ) (dividedWordClass P') c = 0)
    (lam mu : X) :
    c.sum (fun w t => DividedFamily.laurentScalar t •
      (gradedTwoKacMoodyFamily R P).value lam mu (w.map fun p => (σ p.1, p.2))) = 0 := by
  let φ : (gradedQuiverHeckeCategory P').MonoidalK0Ring →+
      ((gradedTwoKacMoodyFamily R P).obj lam ⟶ (gradedTwoKacMoodyFamily R P).obj mu) :=
    { toFun := fun x => F.k0Map hF lam mu x
      map_zero' := map_zero (F.k0Map hF lam mu)
      map_add' := map_add (F.k0Map hF lam mu) }
  refine Eq.trans ?_ ((congrArg φ hc).trans (map_zero φ))
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show DividedFamily.laurentScalar (c w) • _ = φ (c w • dividedWordClass P' w)
  rw [← k0Map_dividedWordClass hF hletter hpow w lam mu]
  refine ((TwoPresentation.K0.map_smul_of_map_T_one (F.k0Map hF lam mu)
    (fun x => (LetterMap.k0Map_T_smul hF 1 x).trans (by rw [hdeg])) _ _).trans ?_).symm
  rfl

omit hF in
/-- The value of two divided letters is the product of their classes. -/
lemma gradedTwoKacMoodyFamily_value_pair {lam ν mu : X} (s s' : SignedIndex I) (a b : ℕ)
    (h' : lam + R.seqWeight (List.replicate b s') = ν)
    (h : ν + R.seqWeight (List.replicate a s) = mu) :
    (gradedTwoKacMoodyFamily R P).value lam mu [(s, a), (s', b)] =
      TwoPresentation.K0.mul (gradedTwoKacMoody R P) lam ν mu
        (TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P s a h))
        (TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P s' b h')) := by
  refine ((gradedTwoKacMoodyFamily R P).value_append lam ν [(s', b)]
    (by simpa [lettersWeight] using h') mu [(s, a)]).trans ?_
  rw [DividedFamily.value_single _ lam ν s' b h', DividedFamily.value_single _ ν mu s a h]
  rfl

omit hF in
variable (R P) in
/-- The values satisfy the relations of `_A U̇` when the strand maps send the classes of divided
powers to those of divided powers and an `E` moves past an `F` by the straightening rule. -/
theorem gradedTwoKacMoodyFamily_respects
    (hup : ∀ (i : I) (r : ℕ) (lam mu : X)
      (h : lam + R.seqWeight (List.replicate r (.pos i)) = mu),
      (TwoKacMoody.upwardMap P.Q (TwoKacMoody.isStrandGrading_degree R)).k0Map
          (TwoKacMoody.respects_upwardMap _) lam mu (gradedQuiverHeckeDividedClass P i r) =
        TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P (.pos i) r h))
    (hdown : ∀ (i : I) (r : ℕ) (lam mu : X)
      (h : lam + R.seqWeight (List.replicate r (.neg i)) = mu),
      (TwoKacMoody.downwardMap P.Q (TwoKacMoody.isStrandGrading_degree R)).k0Map
          (TwoKacMoody.respects_downwardMap _ P.Q_swap) lam mu
          (gradedQuiverHeckeDividedClass P i r) =
        TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P (.neg i) r h))
    (hstr : ∀ (lam mu : X) (i j : I) (a b : ℕ),
      lam + R.lettersWeight [(.pos i, a), (.neg j, b)] = mu →
      (gradedTwoKacMoodyFamily R P).value lam mu [(.pos i, a), (.neg j, b)] =
        ∑ t ∈ Finset.range (a + 1), R.straighteningCoeff lam i j a b t •
          (gradedTwoKacMoodyFamily R P).value lam mu [(.neg j, b - t), (.pos i, a - t)]) :
    (gradedTwoKacMoodyFamily R P).Respects where
  upper c hc lam mu :=
    sum_smul_value_eq_zero_of_letterMap _ (σ := .pos) (fun _ => rfl) hup (fun _ => rfl)
      (sum_dividedWordClass_eq_zero P (wordsToK0_eq_zero P hc)) lam mu
  lower c hc lam mu :=
    sum_smul_value_eq_zero_of_letterMap _ (σ := .neg) (fun _ => rfl) hdown (fun _ => rfl)
      (sum_dividedWordClass_eq_zero P (wordsToK0_eq_zero P hc)) lam mu
  straighten lam mu i j a b := by
    by_cases h : lam + R.lettersWeight [(.pos i, a), (.neg j, b)] = mu
    · exact hstr lam mu i j a b h
    rw [DividedFamily.value_of_ne _ h]
    refine (Finset.sum_eq_zero fun t ht => ?_).symm
    by_cases h0 : R.straighteningCoeff lam i j a b t = 0
    · rw [h0, zero_smul]
    have htb : t ≤ b ∧ (i = j ∨ t = 0) := by
      unfold straighteningCoeff at h0
      split_ifs at h0 <;> simp_all
    rw [DividedFamily.value_of_ne, smul_zero]
    intro hw
    apply h
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le htb.1
    rw [← hw]
    rcases htb.2 with rfl | rfl
    · simp [lettersWeight, add_smul]; abel
    · simp [lettersWeight]; abel

/-- The values give a functor on `_A U̇` once they satisfy its relations. -/
theorem exists_functor_of_respects (h : (gradedTwoKacMoodyFamily R P).Respects) :
    ∃ (F : IntegralIdempotentedQuantumGroup R ⥤ K0Category (gradedTwoKacMoody R P))
      (_ : F.Additive),
      (∀ lam : X, (F.obj lam : X) = lam) ∧ F.Linear integralLaurent ∧
      ∀ (lam mu : X) (s : SignedIndex I) (r : ℕ) (_ : 1 ≤ r)
          (h : lam + R.seqWeight (List.replicate r s) = mu),
        HEq (F.map (X := lam) (Y := mu) (R.integralDividedPower s r h))
          (TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P s r h)) :=
  have := (gradedTwoKacMoodyFamily R P).functor_additive h
  ⟨(gradedTwoKacMoodyFamily R P).functor h, this, fun _ => rfl,
    (gradedTwoKacMoodyFamily R P).functor_linear h,
    fun lam mu s r _ hw =>
      heq_of_eq ((gradedTwoKacMoodyFamily R P).functor_map_integralDividedPower h lam mu s r hw)⟩

end Canon

end
