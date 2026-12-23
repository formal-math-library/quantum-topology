import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.ColourTransport
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.RankOneRouquier
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Straightening

/-!
# Straightening within one colour

Rouquier's graded 2-Kac–Moody algebra of `sl₂` over the integers satisfies the straightening rule,
and the map into one colour carries it to every 2-Kac–Moody algebra over every commutative ring:
in the graded algebra `q` becomes `q ^ d i`, in the ungraded one it becomes `1`.

## Main statements

* `Canon.gradedTwoKacMoodyFamily_straighten_self`: the rule in the graded algebra.
* `Canon.twoKacMoodyDividedFamily_straighten_self`: the rule in the ungraded algebra.
-/

noncomputable section

open CategoryTheory

namespace Canon

open TwoPresentation SignedIndex
open RootDatum (qFalling)

universe u v w

/-- A ring map takes a falling product of quantum integers to that of the image parameter. -/
lemma map_qFalling {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (q : Aˣ) (N : ℤ)
    (t : ℕ) : φ (qFalling q N t) = qFalling (Units.map (φ : A →* B) q) N t := by
  simp [qFalling, map_prod, map_qInt]

/-- A Laurent polynomial that is `[N] ⋯ [N - t + 1] / [t]!` in the rational functions satisfies the
cleared equation at every unit of every ring. -/
lemma eval₂_mul_qFactorial {p : LaurentPolynomial ℤ} {N : ℤ} {t : ℕ}
    (hp : integralLaurentHom p = qFalling qVar N t / qFactorial qVar t)
    {A : Type*} [CommRing A] (u : Aˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom A) u p * qFactorial u t = qFalling u N t := by
  have hq : ∀ {B : Type} [CommRing B] (v : Bˣ), Units.map (LaurentPolynomial.eval₂
      (Int.castRingHom B) v : LaurentPolynomial ℤ →* B) (KLR.qUnit 1) = v := fun v =>
    Units.ext (by simp [KLR.qUnit])
  have hne : qFactorial qVar t ≠ 0 := by
    simpa [CartanDatum.typeA] using
      NegativeHalf.qFactorial_qVar_pow_ne_zero (D := CartanDatum.typeA 1) 0 t
  have e : p * qFactorial (KLR.qUnit 1) t = qFalling (KLR.qUnit 1) N t := by
    refine integralLaurentHom_injective ?_
    rw [map_mul, hp, map_qFactorial, map_qFalling, integralLaurentHom, hq qVar,
      div_mul_cancel₀ _ hne]
  have hu : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom A) u :
      LaurentPolynomial ℤ →* A) (KLR.qUnit 1) = u := Units.ext (by simp [KLR.qUnit])
  have e' := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom A) u) e
  rwa [map_mul, map_qFactorial, map_qFalling, hu] at e'

/-- Equal subtracted multiples cancel in a difference of two multiples. -/
lemma add_sub_smul_sub {X : Type*} [AddCommGroup X] {x r : X} {a b t : ℕ} (ha : t ≤ a)
    (hb : t ≤ b) : x + (a - t) • r + -((b - t) • r) = x + (a • r + -(b • r)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  simp [add_smul]
  abel

/-- At `q = 1` a quantum integer is the integer. -/
lemma qInt_one_int (n : ℤ) : qInt (1 : ℤˣ) n = n := by
  unfold qInt qNat
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

/-- The coefficient of the straightening rule of `sl₂` at `q = 1` is a binomial coefficient. -/
lemma eval₂_one_eq_choose {p : LaurentPolynomial ℤ} {N : ℤ} {t : ℕ}
    (hp : integralLaurentHom p = qFalling qVar N t / qFactorial qVar t) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1 p = Ring.choose N t := by
  have e := eval₂_mul_qFactorial hp (1 : ℤˣ)
  have hfac : qFactorial (1 : ℤˣ) t = (t.factorial : ℤ) := by
    simp only [qFactorial, qInt_one_int]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial t
  have hfall : qFalling (1 : ℤˣ) N t = t.factorial * Ring.choose N t := by
    simp only [qFalling, qInt_one_int]
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      ← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range]
  rw [hfac, hfall, mul_comm] at e
  exact mul_left_cancel₀ (by exact_mod_cast t.factorial_ne_zero) e

/-- The Laurent polynomial of the coefficient of `F^(b-t) E^(a-t)` for `sl₂`. -/
lemma integralLaurentHom_straighteningCoeff_sl2 (n : ℤ) {a b t : ℕ} (ht : t ≤ b) :
    integralLaurentHom (K0.laurentIso.symm (sl2RootDatum.straighteningCoeff n 0 0 a b t)) =
      qFalling qVar ((a : ℤ) - b + n) t / qFactorial qVar t := by
  refine ((congrArg Subtype.val (K0.laurentIso.apply_symm_apply
    (sl2RootDatum.straighteningCoeff n 0 0 a b t))).trans
      (sl2RootDatum.straighteningCoeff_self n 0 ht)).trans ?_
  simp [sl2RootDatum, CartanDatum.typeA]

namespace TwoPresentation.LetterMap

variable {k k' L L' X X' Γ' : Type*} [CommRing k] [CommRing k'] [Algebra k k'] [AddCommGroup X]
  [AddCommGroup X'] [AddCommGroup Γ'] {S : TwoPresentation k L X ℤ} {lam mu : X'}

/-- When the image degrees are `d` times the degrees, the variable becomes `q ^ d`. -/
lemma k0Map_smul_of_degree_eq_mul {T : TwoPresentation k' L' X' ℤ} {F : LetterMap S T}
    (hF : F.Respects) (d : ℤ) (hdeg : ∀ n, F.degree n = d * n) (c : integralLaurent)
    (x : K0 S (F.obj lam) (F.obj mu)) :
    F.k0Map hF lam mu (c • x) = LaurentPolynomial.eval₂ (Int.castRingHom _) (KLR.qUnit d)
      (K0.laurentIso.symm c) • F.k0Map hF lam mu x := by
  show F.k0Map hF lam mu (K0.laurentIso.symm c • x) = _
  induction K0.laurentIso.symm c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, KLR.qUnit_zpow,
      eq_intCast LaurentPolynomial.C a, eq_intCast (Int.castRingHom (LaurentPolynomial ℤ)) a,
      mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul,
      F.k0Map_T_smul hF n x, hdeg]

/-- When the image degrees vanish, the variable becomes `1`. -/
lemma k0Map_smul_of_degree_eq_zero {T : TwoPresentation k' L' X' Γ'} {F : LetterMap S T}
    (hF : F.Respects) (hdeg : ∀ n, F.degree n = 0) (c : integralLaurent)
    (x : K0 S (F.obj lam) (F.obj mu)) :
    F.k0Map hF lam mu (c • x) = LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1
      (K0.laurentIso.symm c) • F.k0Map hF lam mu x := by
  show F.k0Map hF lam mu (K0.laurentIso.symm c • x) = _
  induction K0.laurentIso.symm c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one,
      mul_one, eq_intCast LaurentPolynomial.C a, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul,
      F.k0Map_T_smul_of_degree_eq_zero hF (hdeg n)]
    rfl

end TwoPresentation.LetterMap

namespace TwoKacMoody

variable {I : Type u} {X k : Type*} [AddCommGroup X] [CommRing k]
  {C : GeneralizedCartanMatrix I}

/-- The coroot takes the weight of a power of a colour to that of the power. -/
lemma coroot_add_replicate (R : GeneralizedRootDatum C X) {i : I} {lam mu : X}
    (s : SignedIndex (Fin 1)) {m : ℕ}
    (h : lam + R.seqWeight (List.replicate m (SignedIndex.ofColour i s)) = mu) :
    R.coroot i lam + sl2RootDatum.seqWeight (List.replicate m s) = R.coroot i mu := by
  subst h
  cases s <;>
    simp [SignedIndex.ofColour, GeneralizedRootDatum.seqWeight, RootDatum.seqWeight,
      R.coroot_root, C.a_self, sl2RootDatum]

/-- The straightening rule of `sl₂` over the integers with any middle weights equal to the
expected ones. -/
lemma sl2_straighten {n m ν : ℤ} {a b : ℕ} {ν' : Fin (min a b + 1) → ℤ}
    (hb : n + sl2RootDatum.seqWeight (List.replicate b (neg 0)) = ν)
    (ha : ν + sl2RootDatum.seqWeight (List.replicate a (pos 0)) = m)
    (ha' : ∀ t : Fin (min a b + 1),
      n + sl2RootDatum.seqWeight (List.replicate (a - t) (pos 0)) = ν' t)
    (hb' : ∀ t : Fin (min a b + 1),
      ν' t + sl2RootDatum.seqWeight (List.replicate (b - t) (neg 0)) = m) :
    let P₀ := KLRParameters.khovanovLauda (CartanDatum.typeA 1) ℤ
    K0.mul (gradedTwoKacMoody sl2RootDatum P₀) n ν m
        (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ (pos 0) a ha))
        (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ (neg 0) b hb)) =
      ∑ t : Fin (min a b + 1), sl2RootDatum.straighteningCoeff n 0 0 a b t •
        K0.mul (gradedTwoKacMoody sl2RootDatum P₀) n (ν' t) m
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ (neg 0) (b - t) (hb' t)))
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ (pos 0) (a - t) (ha' t))) := by
  obtain rfl : ν = n - 2 * b := by rw [← hb]; simp; ring
  obtain rfl : ν' = fun t : Fin (min a b + 1) => n + 2 * ((a - t : ℕ) : ℤ) := funext fun t => by
    rw [← ha' t]; simp; ring
  exact mul_of_dividedPower_pos_neg_eq_sum a b (by rw [← ha]; simp; ring)

variable {Γ : Type*} [AddCommGroup Γ] {R : GeneralizedRootDatum C X}
  {deg : X → TwoKacMoody.Generator I → Γ} {Q : I → I → MvPolynomial (Fin 2) k} {i : I}
  {e : ℤ →+ Γ}

/-- The product of two divided powers goes to the product of their images. -/
lemma k0Map_colourMap_mul (hg : IsColourGrading R deg i e) (hdeg : IsBalanced R deg)
    (hQ : ∀ j, Q j j = 0) (s s' : SignedIndex (Fin 1)) (a b : ℕ) {lam ν mu : X}
    (h : lam + R.seqWeight (List.replicate b (SignedIndex.ofColour i s')) = ν)
    (h' : ν + R.seqWeight (List.replicate a (SignedIndex.ofColour i s)) = mu) :
    let P₀ := KLRParameters.khovanovLauda (CartanDatum.typeA 1) ℤ
    LetterMap.k0Map (respects_colourMap Q P₀ hg (hQ i)) lam mu
        (K0.mul (gradedTwoKacMoody sl2RootDatum P₀) _ (R.coroot i ν) _
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ s a
            (coroot_add_replicate R s h')))
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ s' b
            (coroot_add_replicate R s' h)))) =
      K0.mul (presentation R deg Q) lam ν mu
        (K0.of (dividedSummand hdeg hQ (SignedIndex.ofColour i s) a (e (a.choose 2 : ℤ)) h'))
        (K0.of (dividedSummand hdeg hQ (SignedIndex.ofColour i s') b (e (b.choose 2 : ℤ)) h)) := by
  intro P₀
  have hd : ∀ (σ : SignedIndex (Fin 1)) (m : ℕ),
      ((CartanDatum.typeA 1).d σ.index : ℤ) * m.choose 2 = m.choose 2 := fun σ m => by
    simp [CartanDatum.typeA]
  refine (LetterMap.k0Map_mul_of (respects_colourMap Q P₀ hg (hQ i)) (mu := ν)
    (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ s a (coroot_add_replicate R s h'))
    (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ s' b (coroot_add_replicate R s' h))
    fun _ => ?_).trans ?_
  · show lam + (quiver R deg).pathWeight
      ((List.replicate b s').map (SignedIndex.ofColour i)) = ν
    rw [List.map_replicate]
    exact h
  · rw [← hd s a, ← hd s' b]
    exact congrArg₂ (fun x y => K0.mul (presentation R deg Q) lam ν mu x y)
      (k0Map_colourMap_dividedSummand P₀ hg hdeg hQ s a _ _ h')
      (k0Map_colourMap_dividedSummand P₀ hg hdeg hQ s' b _ _ h)

end TwoKacMoody

open TwoKacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k]

/-- In the graded 2-Kac–Moody algebra over any commutative ring `E_i^(a)` moves past `F_i^(b)` by
the straightening rule at `q ^ d i`. -/
theorem gradedTwoKacMoodyFamily_straighten_self [Module.Free ℤ X] [Module.Finite ℤ X]
    {D : CartanDatum I} (R : RootDatum D X) (P : KLRParameters D k) (lam mu : X) (i : I) (a b : ℕ)
    (h : lam + R.lettersWeight [(pos i, a), (neg i, b)] = mu) :
    (gradedTwoKacMoodyFamily R P).value lam mu [(pos i, a), (neg i, b)] =
      ∑ t : Fin (min a b + 1), R.straighteningCoeff lam i i a b t •
        (gradedTwoKacMoodyFamily R P).value lam mu [(neg i, b - t), (pos i, a - t)] := by
  set P₀ := KLRParameters.khovanovLauda (CartanDatum.typeA 1) ℤ
  have hg := isColourGrading_degree R i
  have hR : ∀ w, R.seqWeight w = R.toGeneralized.seqWeight w := fun w =>
    (R.toGeneralized_seqWeight w).symm
  have hF := respects_colourMap P.Q P₀ hg (P.Q_self i)
  set ν := lam + R.seqWeight (List.replicate b (neg i))
  set ν' : Fin (min a b + 1) → X := fun t => lam + R.seqWeight (List.replicate (a - t) (pos i))
  have ha : ν + R.seqWeight (List.replicate a (pos i)) = mu := by
    rw [← h]; simp [ν, RootDatum.lettersWeight]; abel
  have hb' : ∀ t, ν' t + R.seqWeight (List.replicate (b - t) (neg i)) = mu := fun t => by
    have := t.2
    rw [← h]
    simp [ν', RootDatum.lettersWeight]
    rw [add_sub_smul_sub (show (t : ℕ) ≤ a by omega) (show (t : ℕ) ≤ b by omega)]
  have hpair : ∀ (σ σ' : SignedIndex (Fin 1)) (c d : ℕ) {ρ : X}
      (h₁ : lam + R.seqWeight (List.replicate d (SignedIndex.ofColour i σ')) = ρ)
      (h₂ : ρ + R.seqWeight (List.replicate c (SignedIndex.ofColour i σ)) = mu),
      (gradedTwoKacMoodyFamily R P).value lam mu
          [(SignedIndex.ofColour i σ, c), (SignedIndex.ofColour i σ', d)] =
        LetterMap.k0Map hF lam mu (K0.mul (gradedTwoKacMoody sl2RootDatum P₀) _
          (R.toGeneralized.coroot i ρ) _
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ σ c
            (coroot_add_replicate R.toGeneralized σ (hR _ ▸ h₂))))
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ σ' d
            (coroot_add_replicate R.toGeneralized σ' (hR _ ▸ h₁))))) := by
    intro σ σ' c d ρ h₁ h₂
    refine (gradedTwoKacMoodyFamily_value_pair _ _ c d h₁ h₂).trans ?_
    refine Eq.trans ?_ (k0Map_colourMap_mul (Q := P.Q) hg (isBalanced_degree R) P.Q_self σ σ' c d
      (hR _ ▸ h₁) (hR _ ▸ h₂)).symm
    cases σ <;> cases σ' <;> rfl
  refine (hpair (pos 0) (neg 0) a b (ρ := ν) rfl ha).trans ?_
  refine (congrArg (LetterMap.k0Map hF lam mu) (sl2_straighten
    (ν' := fun t => R.toGeneralized.coroot i (ν' t)) _ _
    (fun t => coroot_add_replicate R.toGeneralized (i := i) (pos 0) (mu := ν' t) (hR _ ▸ rfl))
    fun t => coroot_add_replicate R.toGeneralized (i := i) (neg 0) (hR _ ▸ hb' t))).trans ?_
  refine (map_sum _ _ _).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Eq.trans ?_ (congrArg (_ • ·) (hpair (neg 0) (pos 0) (b - t) (a - t) rfl (hb' t))).symm
  refine (LetterMap.k0Map_smul_of_degree_eq_mul hF (D.d i : ℤ) (fun _ => rfl) _ _).trans ?_
  refine congrArg (· • _) (integralLaurentHom_injective ?_)
  refine Eq.trans ?_ ((congrArg Subtype.val (K0.laurentIso.apply_symm_apply _)).trans
    (R.straighteningCoeff_self lam i (show (t : ℕ) ≤ b by have := t.2; omega))).symm
  have hp := eval₂_mul_qFactorial (integralLaurentHom_straighteningCoeff_sl2
    (R.toGeneralized.coroot i lam) (a := a) (show (t : ℕ) ≤ b by have := t.2; omega))
    (KLR.qUnit (D.d i : ℤ))
  have hq : Units.map (integralLaurentHom : LaurentPolynomial ℤ →* RatFunc ℚ)
      (KLR.qUnit (D.d i : ℤ)) = qVar ^ D.d i := Units.ext (by simp [KLR.qUnit])
  have hp' := congrArg integralLaurentHom hp
  rw [map_mul, map_qFactorial, map_qFalling, hq] at hp'
  rw [eq_div_iff (NegativeHalf.qFactorial_qVar_pow_ne_zero _ _)]
  exact hp'

/-- In the 2-Kac–Moody algebra over any commutative ring `E_i^(a)` moves past `F_i^(b)` by the
straightening rule at `q = 1`. -/
theorem twoKacMoodyDividedFamily_straighten_self {C : GeneralizedCartanMatrix I}
    (R : GeneralizedRootDatum C X) (P : TwoKacMoodyParameters C k) (lam mu : X) (i : I) (a b : ℕ)
    (h : lam + R.lettersWeight [(pos i, a), (neg i, b)] = mu) :
    (twoKacMoodyDividedFamily R P).value lam mu [(pos i, a), (neg i, b)] =
      ∑ t : Fin (min a b + 1), Ring.choose ((a : ℤ) - b + R.coroot i lam) (t : ℕ) •
        (twoKacMoodyDividedFamily R P).value lam mu [(neg i, b - t), (pos i, a - t)] := by
  set P₀ := KLRParameters.khovanovLauda (CartanDatum.typeA 1) ℤ
  have hg := isColourGrading_zero (Γ := PUnit.{1}) R i
  have hF := respects_colourMap P.Q P₀ hg (P.Q_self i)
  set ν := lam + R.seqWeight (List.replicate b (neg i))
  set ν' : Fin (min a b + 1) → X := fun t => lam + R.seqWeight (List.replicate (a - t) (pos i))
  have ha : ν + R.seqWeight (List.replicate a (pos i)) = mu := by
    rw [← h]; simp [ν, GeneralizedRootDatum.lettersWeight, GeneralizedRootDatum.seqWeight]; abel
  have hb' : ∀ t, ν' t + R.seqWeight (List.replicate (b - t) (neg i)) = mu := fun t => by
    have := t.2
    rw [← h]
    simp [ν', GeneralizedRootDatum.lettersWeight, GeneralizedRootDatum.seqWeight]
    rw [add_sub_smul_sub (show (t : ℕ) ≤ a by omega) (show (t : ℕ) ≤ b by omega)]
  have hpair : ∀ (σ σ' : SignedIndex (Fin 1)) (c d : ℕ) {ρ : X}
      (h₁ : lam + R.seqWeight (List.replicate d (SignedIndex.ofColour i σ')) = ρ)
      (h₂ : ρ + R.seqWeight (List.replicate c (SignedIndex.ofColour i σ)) = mu),
      (twoKacMoodyDividedFamily R P).value lam mu
          [(SignedIndex.ofColour i σ, c), (SignedIndex.ofColour i σ', d)] =
        LetterMap.k0Map hF lam mu (K0.mul (gradedTwoKacMoody sl2RootDatum P₀) _
          (R.coroot i ρ) _
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ σ c (coroot_add_replicate R σ h₂)))
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P₀ σ' d
            (coroot_add_replicate R σ' h₁)))) := by
    intro σ σ' c d ρ h₁ h₂
    refine (twoKacMoodyDividedFamily_value_pair R P _ _ c d h₁ h₂).trans ?_
    exact (k0Map_colourMap_mul (Q := P.Q) hg isBalanced_zero P.Q_self σ σ' c d h₁ h₂).symm
  refine (hpair (pos 0) (neg 0) a b (ρ := ν) rfl ha).trans ?_
  refine (congrArg (LetterMap.k0Map hF lam mu) (sl2_straighten
    (ν' := fun t => R.coroot i (ν' t)) _ _
    (fun t => coroot_add_replicate R (i := i) (pos 0) (mu := ν' t) rfl)
    fun t => coroot_add_replicate R (i := i) (neg 0) (hb' t))).trans ?_
  refine (map_sum _ _ _).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Eq.trans ?_ (congrArg (_ • ·) (hpair (neg 0) (pos 0) (b - t) (a - t) rfl (hb' t))).symm
  refine (LetterMap.k0Map_smul_of_degree_eq_zero hF (fun _ => rfl) _ _).trans ?_
  exact congrArg (· • _) (eval₂_one_eq_choose (integralLaurentHom_straighteningCoeff_sl2
    (R.coroot i lam) (a := a) (show (t : ℕ) ≤ b by have := t.2; omega)))

end Canon

end
