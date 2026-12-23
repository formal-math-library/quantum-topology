import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Eigenvalues

/-!
# The A-polynomial of the group of a twist knot

The eigenvalue pairs of the longitude of a twist knot group and of its first generator cut out
`L - 1` and one further curve, irreducible over `ℤ` of degree `rileyDegree n` in `L`; so do
those of the inverse of the longitude.

## Main result

* `Canon.CharacterVariety.TwistKnot.exists_isAPolynomialOf`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.TwistKnot

/-- The reverse of an irreducible polynomial with non-zero constant coefficient is
irreducible. -/
theorem irreducible_reverse {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : Irreducible p)
    (hd : 0 < p.natDegree) (h0 : p.coeff 0 ≠ 0) : Irreducible p.reverse := by
  have hp0 : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (.inr h0)
  have hrd : p.reverse.natDegree = p.natDegree := by rw [reverse_natDegree, hp0, Nat.sub_zero]
  have hrr : p.reverse.reverse = p := by
    rw [reverse, hrd, reverse, reflect_reflect]
  refine ⟨fun h => ?_, fun f g hfg => ?_⟩
  · have := natDegree_eq_zero_of_isUnit h
    omega
  have hc : f.coeff 0 * g.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero, ← hfg, coeff_zero_reverse, leadingCoeff_ne_zero]
    exact hp.ne_zero
  -- a factor of which the reverse is a unit is that unit
  have hu : ∀ q : R[X], q.coeff 0 ≠ 0 → IsUnit q.reverse → IsUnit q := fun q hq h => by
    have h' := natDegree_eq_zero_of_isUnit h
    rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr hq), Nat.sub_zero] at h'
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 h'
    rwa [reverse_C] at h
  rcases hp.isUnit_or_isUnit (by rw [← hrr, hfg, reverse_mul_of_domain]) with h | h
  · exact .inl (hu f (left_ne_zero_of_mul hc) h)
  · exact .inr (hu g (right_ne_zero_of_mul hc) h)

variable {G : Type*} [Group G] {x y lam : G}

/-- An irreducible curve over `ℤ` whose points, up to finitely many values of `m`, are the
eigenvalue pairs off `l = 1` gives the A-polynomial, with the factor `L - 1`. -/
theorem isAPolynomialOf_sub_one_mul {B : ℤ[X][X]} (hB : B.IsPrimitive)
    (hirr : Irreducible (B.map (mapRingHom (Int.castRingHom ℂ)))) (hd : 0 < B.natDegree)
    (h0 : B.coeff 0 ≠ 0)
    (h1 : (B.map (mapRingHom (Int.castRingHom ℂ))).evalEval 1 1 ≠ 0)
    (hsub : ∀ l m : ℂ, (l, m) ∈ eigenvalueSet x lam →
      l = 1 ∨ (B.map (mapRingHom (Int.castRingHom ℂ))).evalEval m l = 0)
    (hline : ∀ m : ℂ, m ≠ 0 → (1, m) ∈ eigenvalueSet x lam)
    (hcurve : ∀ l m : ℂ, l ≠ 0 → m ≠ 0 → m ^ 4 ≠ 1 →
      (B.map (mapRingHom (Int.castRingHom ℂ))).evalEval m l = 0 →
      (l, m) ∈ eigenvalueSet x lam) :
    IsAPolynomialOf x lam ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := by
  have hι : Function.Injective (mapRingHom (Int.castRingHom ℂ)) :=
    map_injective _ Int.cast_injective
  set A := B.map (mapRingHom (Int.castRingHom ℂ))
  have hAd : A.natDegree = B.natDegree := natDegree_map_eq_of_injective hι B
  have hA0 : A.coeff 0 ≠ 0 := by rwa [coeff_map, map_ne_zero_iff _ hι]
  have hX1 : Prime (X - 1 : ℂ[X][X]) := by simpa using prime_X_sub_C (1 : ℂ[X])
  refine ⟨squarefree_mul_iff.2 ⟨hX1.irreducible.isRelPrime_iff_not_dvd.2 fun ⟨c, hc⟩ => h1 ?_,
    hX1.squarefree, hirr.squarefree⟩, ?_, fun h => ?_, fun p hp hnm => ⟨fun hpA => ?_,
    fun h => ?_⟩, ?_⟩
  · simp [A, hc]
  · simp [X_dvd_iff, mul_coeff_zero, hA0]
  · rcases (prime_C_iff.2 prime_X).dvd_or_dvd h with h | h
    · have := (C_dvd_iff_dvd_coeff _ _).1 h 1
      simp [coeff_one, X_dvd_iff] at this
    · have hass := (prime_C_iff.2 (prime_X (R := ℂ))).irreducible.associated_of_dvd hirr h
      have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hass)
      rw [natDegree_C] at this
      omega
  · rintro ⟨l, m⟩ ⟨hl, hm, hz⟩ q hq
    rcases hp.prime.dvd_or_dvd hpA with hpX | hpX
    · have hqz : (X - 1 : ℂ[X][X]) ∣ q := by
        refine PlaneCurve.dvd_of_torus_zeros_subset hX1.irreducible (fun ⟨e, he⟩ => ?_) ?_
        · have := congrArg (evalEval 1 1) he
          simp [evalEval_C] at this
        · intro m' l' hm' _ h'
          rw [evalEval_sub, evalEval_X, evalEval_one, sub_eq_zero] at h'
          exact h' ▸ hq _ (hline m' hm')
      obtain ⟨e, rfl⟩ := hp.associated_of_dvd hX1.irreducible hpX |>.dvd.trans hqz
      rw [evalEval_mul, hz, zero_mul]
    · have hqA : A ∣ q * C (X ^ 4 - 1) := by
        refine PlaneCurve.dvd_of_torus_zeros_subset hirr (fun hd' => ?_) fun m' l' hm' hl' h' => ?_
        · rcases hirr.prime.dvd_or_dvd hd' with hd' | hd'
          · have hass := hirr.associated_of_dvd irreducible_X hd'
            have : X ∣ A := hass.symm.dvd
            rw [X_dvd_iff] at this
            exact hA0 this
          · have := natDegree_le_of_dvd hd' (C_ne_zero.2 X_ne_zero)
            rw [natDegree_C] at this
            omega
        rw [evalEval_mul, evalEval_C, eval_sub, eval_pow, eval_X, eval_one]
        rcases eq_or_ne (m' ^ 4) 1 with h4 | h4
        · simp [h4]
        · simp [hq _ (hcurve l' m' hl' hm' h4 h')]
      have hAq : A ∣ q := (hirr.prime.dvd_or_dvd hqA).resolve_right fun hd' => by
        have h0' : (C (X ^ 4 - 1) : ℂ[X][X]) ≠ 0 := C_ne_zero.2 fun h => by
          have := congrArg (coeff · 4) h
          simp [coeff_one] at this
        have := natDegree_le_of_dvd hd' h0'
        rw [natDegree_C] at this
        omega
      obtain ⟨e, rfl⟩ := hpX.trans hAq
      rw [evalEval_mul, hz, zero_mul]
  · refine PlaneCurve.dvd_of_torus_zeros_subset hp hnm fun m l hm hl hpz => ?_
    refine h (show (l, m) ∈ torusZeroLocus p from ⟨hl, hm, hpz⟩) _ fun ⟨l', m'⟩ hy => ?_
    rcases hsub l' m' hy with h' | h' <;> simp [h']
  · refine ⟨(X - 1) * B, by simp [A], fun k hk => ?_⟩
    have hp : ((X - 1) * B).IsPrimitive := by
      have : NormalizedGCDMonoid ℤ[X] := Nonempty.some inferInstance
      exact (show (X - 1 : ℤ[X][X]).IsPrimitive by
        simpa using (monic_X_sub_C (1 : ℤ[X])).isPrimitive).mul hB
    exact isUnit_C.1 (hp (C k) hk)

/-- The group of a twist knot has as A-polynomial `L - 1` times a polynomial that is irreducible
over `ℤ` of degree `rileyDegree n` in `L`, with either direction of the longitude. -/
theorem exists_isAPolynomialOf {n : ℤ} (hn : n ≠ 0)
    (hrel : word x y ^ n * x = y * word x y ^ n)
    (hlift : ∀ a b : SL(2, ℂ), word a b ^ n * a = b * word a b ^ n →
      ∃ f : G →* SL(2, ℂ), f x = a ∧ f y = b)
    (hlam : lam = longitude n x y ∨ lam = (longitude n x y)⁻¹) :
    ∃ B : ℤ[X][X], Irreducible B ∧ B.natDegree = rileyDegree n ∧
      IsAPolynomialOf x lam ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := by
  obtain ⟨B, hB, hprim, hdeg, hirr, hzero⟩ := exists_irreducible_curve hn
  set ι : ℤ[X] →+* ℂ[X] := mapRingHom (Int.castRingHom ℂ)
  have hι : Function.Injective ι := map_injective _ Int.cast_injective
  have hd : 0 < B.natDegree := by rw [hdeg, rileyDegree]; split_ifs <;> omega
  have h0 : B.coeff 0 ≠ 0 := fun h => by
    have h' := (hzero 1 0 one_ne_zero).1 (by
      rw [evalEval, C_0, ← coeff_zero_eq_eval_zero, coeff_map, h, map_zero, eval_zero])
    rw [eval₂_clearedRiley hn one_ne_zero (by simp)] at h'
    norm_num [riley_two_zero] at h'
  have h1 : (B.map ι).evalEval 1 1 ≠ 0 := fun h => by
    have h' := (hzero 1 1 one_ne_zero).1 h
    rw [eval₂_clearedRiley hn one_ne_zero (by norm_num)] at h'
    norm_num [riley_two_zero] at h'
  have hsub : ∀ l m : ℂ, (l, m) ∈ eigenvalueSet x (longitude n x y) →
      l ≠ 0 ∧ m ≠ 0 ∧ (l = 1 ∨ (B.map ι).evalEval m l = 0) := fun l m h => by
    obtain ⟨hl, hm, h'⟩ := eigenvalueSet_subset hn hrel h
    exact ⟨hl, hm, h'.imp_right (hzero m l hm).2⟩
  rcases hlam with rfl | rfl
  · exact ⟨B, hB, hdeg, isAPolynomialOf_sub_one_mul hprim hirr hd h0 h1
      (fun l m h => (hsub l m h).2.2) (fun m hm => mem_eigenvalueSet hn hlift hm (.inl rfl))
      fun l m _ hm h4 h => mem_eigenvalueSet hn hlift hm (.inr ⟨h4, (hzero m l hm).1 h⟩)⟩
  -- the inverse of the longitude inverts `l`, which reverses the polynomial
  have hinv : ∀ (g : G) (l m : ℂ), (l, m) ∈ eigenvalueSet x g →
      (l⁻¹, m) ∈ eigenvalueSet x g⁻¹ := by
    rintro g l m ⟨ρ, v, hv, hl, hm⟩
    have hl0 := TrefoilGroup.eigenvalue_ne_zero hv hl
    refine ⟨ρ, v, hv, ?_, hm⟩
    have e := congrArg ((ρ g)⁻¹.1.mulVec ·) hl
    simp only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at e
    rw [map_inv, eq_inv_smul_iff₀ hl0]
    exact e.symm
  have hrev : B.reverse.map ι = (B.map ι).reverse := by
    ext1 i
    rw [coeff_map, coeff_reverse, coeff_reverse, coeff_map, natDegree_map_eq_of_injective hι]
  have hev : ∀ l m : ℂ, l ≠ 0 →
      ((B.reverse.map ι).evalEval m l⁻¹ = 0 ↔ (B.map ι).evalEval m l = 0) := fun l m hl => by
    have : Invertible l := invertibleOfNonzero hl
    rw [hrev, ← eval₂_evalRingHom, ← invOf_eq_inv l]
    exact eval₂_reverse_eq_zero_iff _ _ _
  have hrd : B.reverse.natDegree = B.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr h0), Nat.sub_zero]
  refine ⟨B.reverse, irreducible_reverse hB hd h0, hrd.trans hdeg,
    isAPolynomialOf_sub_one_mul (fun r hr => ?_) ?_ (hrd ▸ hd) ?_ ?_ (fun l m h => ?_)
      (fun m hm => ?_) fun l m hl hm h4 h => ?_⟩
  · refine hprim r ((C_dvd_iff_dvd_coeff _ _).2 fun i => ?_)
    have := (C_dvd_iff_dvd_coeff _ _).1 hr (revAt B.natDegree i)
    rwa [coeff_reverse, revAt_invol] at this
  · rw [hrev]
    refine irreducible_reverse hirr (by rwa [natDegree_map_eq_of_injective hι]) ?_
    rwa [coeff_map, map_ne_zero_iff _ hι]
  · rw [coeff_zero_reverse, leadingCoeff_ne_zero]
    exact hB.ne_zero
  · have := hev 1 1 one_ne_zero
    rw [inv_one] at this
    exact fun h => h1 (this.1 h)
  · have h' := hinv _ _ _ h
    rw [inv_inv] at h'
    obtain ⟨hl, -, h''⟩ := hsub _ _ h'
    rcases h'' with h'' | h''
    · exact .inl (inv_eq_one.1 h'')
    · right
      simpa only [inv_inv] using (hev l⁻¹ m hl).2 h''
  · simpa using hinv _ _ _ (mem_eigenvalueSet hn hlift hm (.inl rfl))
  · have hl' := inv_ne_zero hl
    rw [← inv_inv l] at h
    simpa using hinv _ _ _
      (mem_eigenvalueSet hn hlift hm (.inr ⟨h4, (hzero m _ hm).1 ((hev _ m hl').1 h)⟩))

end Canon.CharacterVariety.TwistKnot

end
