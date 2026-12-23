import Canon.Other.Proofs.CharacterVariety.DeformationVariety
import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneCurve
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The one-dimensional part of a plane variety

The one-dimensional components of a proper closed subset of the plane are the zero sets of the
irreducible polynomials that divide everything vanishing on it. For the eigenvalue pairs of a group
with A-polynomial `A` they make up the zero set of `A`.

## Main results

* `Canon.CharacterVariety.mem_curvePart_iff`
* `Canon.CharacterVariety.IsAPolynomialOf.curvePart_eigenvalueSet`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

/-- Membership of the vanishing ideal. -/
theorem mem_planeVanishingIdeal {S : Set (ℂ × ℂ)} {p : ℂ[X][X]} :
    p ∈ planeVanishingIdeal S ↔ ∀ x ∈ S, p.evalEval x.2 x.1 = 0 := Iff.rfl

/-- Taking the Zariski closure does not change the vanishing ideal. -/
theorem planeVanishingIdeal_planeZariskiClosure (S : Set (ℂ × ℂ)) :
    planeVanishingIdeal (planeZariskiClosure S) = planeVanishingIdeal S :=
  le_antisymm (fun _ hp x hx => hp x fun _ hq => hq x hx) fun _ hp _ hx => hx _ hp

/-- Taking the Zariski closure does not change the one-dimensional part. -/
theorem curvePart_planeZariskiClosure (S : Set (ℂ × ℂ)) :
    curvePart (planeZariskiClosure S) = curvePart S := by
  simp only [curvePart, planeVanishingIdeal_planeZariskiClosure]

/-- A polynomial in two variables that vanishes at every point is zero. -/
theorem eq_zero_of_evalEval {p : ℂ[X][X]} (h : ∀ m l : ℂ, p.evalEval m l = 0) : p = 0 := by
  refine Polynomial.ext fun n => Polynomial.funext fun m => ?_
  have hm : p.map (evalRingHom m) = 0 := Polynomial.funext fun l => by
    rw [eval_zero, map_evalRingHom_eval]
    exact h m l
  simpa using congrArg (Polynomial.coeff · n) hm

/-- Every zero of a non-zero polynomial in two variables is a zero of an irreducible factor. -/
theorem exists_irreducible_factor {A : ℂ[X][X]} (hA : A ≠ 0) {l m : ℂ}
    (h : A.evalEval m l = 0) : ∃ p, Irreducible p ∧ p ∣ A ∧ p.evalEval m l = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hA
  | h₂ a hu =>
    have := hu.map (evalEvalRingHom m l)
    simp [h] at this
  | h₃ a p ha hp ih =>
    rw [evalEval_mul, mul_eq_zero] at h
    rcases h with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, hr0⟩ := ih ha h
      exact ⟨r, hr, hra.mul_left p, hr0⟩

/-- An irreducible factor of a constant in `L` is a constant in `L`, given by a linear polynomial
in `M`. -/
theorem exists_root_of_dvd_C {p : ℂ[X][X]} (hp : Irreducible p) {c : ℂ[X]} (hc : c ≠ 0)
    (hpc : p ∣ C c) : ∃ a : ℂ, c.eval a = 0 ∧ Associated p (C (X - C a)) := by
  have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd hpc (C_ne_zero.2 hc)).trans (natDegree_C c).le)
  obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 h0
  have hr : r.degree ≠ 0 := fun hd =>
    hp.not_isUnit ((Polynomial.isUnit_iff_degree_eq_zero.2 hd).map C)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r hr
  have hdvd : (C (X - C a) : ℂ[X][X]) ∣ C r := _root_.map_dvd C (dvd_iff_isRoot.2 ha)
  have hi : Irreducible (C (X - C a) : ℂ[X][X]) :=
    (Polynomial.prime_C_iff.2 (prime_X_sub_C a)).irreducible
  refine ⟨a, ?_, (hi.associated_of_dvd hp hdvd).symm⟩
  obtain ⟨g, hg⟩ := hdvd.trans hpc
  have := congrArg (evalEval a 0) hg
  simpa [evalEval_C] using this

/-- The quotient by an irreducible polynomial in two variables has Krull dimension at most one. -/
theorem ringKrullDim_quotient_span_le {p : ℂ[X][X]} (hp : Irreducible p) :
    ringKrullDim (ℂ[X][X] ⧸ Ideal.span {p}) ≤ 1 := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add] at h
  revert h
  generalize ringKrullDim (ℂ[X][X] ⧸ Ideal.span {p}) = d
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe d =>
    intro h
    exact_mod_cast (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).1
      (WithBot.coe_le_coe.1 (by
        rw [WithBot.coe_add, WithBot.coe_add, WithBot.coe_one]; exact h))

/-- The point where an irreducible polynomial vanishes lies in a strictly larger maximal ideal. -/
theorem one_le_ringKrullDim_quotient_span {p : ℂ[X][X]} (hp : Irreducible p) :
    1 ≤ ringKrullDim (ℂ[X][X] ⧸ Ideal.span {p}) := by
  obtain ⟨m, l, hml⟩ : ∃ m l, p.evalEval m l = 0 := by
    by_contra! h
    exact hp.not_isUnit (isUnit_of_dvd_one (PlaneCurve.dvd_of_zeros_subset hp
      fun x y hxy => absurd hxy (h x y)))
  have hle : Ideal.span {p} ≤ planeVanishingIdeal {(l, m)} :=
    (Ideal.span_singleton_le_iff_mem _).2 (by rintro x rfl; exact hml)
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
  by_contra! hlt
  have : Ring.KrullDimLE 0 (ℂ[X][X] ⧸ Ideal.span {p}) :=
    Ring.krullDimLE_iff.2 (by
      revert hlt
      generalize ringKrullDim (ℂ[X][X] ⧸ Ideal.span {p}) = d
      induction d using WithBot.recBotCoe with
      | bot => simp
      | coe d => exact fun h => by exact_mod_cast (Order.lt_one_iff.1 (by exact_mod_cast h)).le)
  have hmax : (Ideal.span {p}).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _
      (Ring.KrullDimLE.isField_of_isDomain (R := ℂ[X][X] ⧸ Ideal.span {p}))
  have htop : planeVanishingIdeal {(l, m)} ≠ ⊤ := fun h => by
    simpa using mem_planeVanishingIdeal.1
      (show (1 : ℂ[X][X]) ∈ planeVanishingIdeal {(l, m)} by rw [h]; trivial) _ rfl
  have heq := hmax.eq_of_le htop hle
  have h1 : p ∣ C (X - C m) := Ideal.mem_span_singleton.1 (heq ▸ by
    rintro x rfl; simp [evalEval_C])
  have h2 : p ∣ X - C (C l) := Ideal.mem_span_singleton.1 (heq ▸ by
    rintro x rfl; simp [evalEval_C])
  obtain ⟨a, -, hpa⟩ := exists_root_of_dvd_C hp (X_sub_C_ne_zero m) h1
  have h3 := congrArg (Polynomial.coeff · 1) (dvd_iff_exists_eq_mul_left.1
    (hpa.symm.dvd.trans h2)).choose_spec
  rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, coeff_mul_C] at h3
  exact not_isUnit_X_sub_C a (IsUnit.of_mul_eq_one_right _ h3.symm)

/-- A prime ideal of coheight one above a principal prime ideal of coheight at most one equals
it. -/
theorem eq_span_of_ringKrullDim {R : Type*} [CommRing R] {p : R} {P : Ideal R}
    [hp : (Ideal.span {p}).IsPrime] (hle : Ideal.span {p} ≤ P)
    (hp1 : ringKrullDim (R ⧸ Ideal.span {p}) ≤ 1) (hP1 : ringKrullDim (R ⧸ P) = 1) :
    Ideal.span {p} = P := by
  by_contra hne
  obtain ⟨r, hrP, hr⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  have hle' : Ideal.span {Ideal.Quotient.mk (Ideal.span {p}) r} ≤
      P.map (Ideal.Quotient.mk (Ideal.span {p})) :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hrP)
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (x := Ideal.Quotient.mk (Ideal.span {p}) r)
      (mt Ideal.Quotient.eq_zero_iff_mem.1 hr))
  have h2 := ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle')
  rw [← (DoubleQuot.quotQuotEquivQuotOfLE hle).ringKrullDim] at hP1
  rw [hP1] at h2
  have h3 := ((add_le_add_left h2 1).trans h1).trans hp1
  norm_num at h3

/-- If some non-zero polynomial vanishes on `S`, the one-dimensional components of the closure of
`S` are the zero sets of the irreducible polynomials dividing all that vanish on `S`. -/
theorem mem_curvePart_iff {S : Set (ℂ × ℂ)} (hS : planeVanishingIdeal S ≠ ⊥) {x : ℂ × ℂ} :
    x ∈ curvePart S ↔ ∃ p, Irreducible p ∧ (∀ f ∈ planeVanishingIdeal S, p ∣ f) ∧
      p.evalEval x.2 x.1 = 0 := by
  constructor
  · rintro ⟨P, hP, hdim, hx⟩
    have hP0 : P ≠ ⊥ := fun h => hS (le_bot_iff.1 (h ▸ hP.1.2))
    have hPp : P.IsPrime := hP.1.1
    obtain ⟨p, hpP, hp⟩ := hPp.exists_mem_prime_of_ne_bot hP0
    have hle : Ideal.span {p} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hpP
    have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    have := eq_span_of_ringKrullDim hle
      (ringKrullDim_quotient_span_le hp.irreducible) hdim
    exact ⟨p, hp.irreducible, fun f hf => Ideal.mem_span_singleton.1 (this ▸ hP.1.2 hf), hx p hpP⟩
  · rintro ⟨p, hp, hdvd, hx⟩
    have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
    refine ⟨Ideal.span {p}, ⟨⟨this, fun f hf => Ideal.mem_span_singleton.2 (hdvd f hf)⟩,
      fun Q hQ hle => ?_⟩, le_antisymm (ringKrullDim_quotient_span_le hp)
        (one_le_ringKrullDim_quotient_span hp), fun f hf => ?_⟩
    · have hQp : Q.IsPrime := hQ.1
      obtain ⟨r, hrQ, hr⟩ := hQp.exists_mem_prime_of_ne_bot
        (fun h => hS (le_bot_iff.1 (h ▸ hQ.2)))
      exact (Ideal.span_singleton_le_iff_mem _).2 (Q.mem_of_dvd
        ((hp.associated_of_dvd hr.irreducible
          (Ideal.mem_span_singleton.1 (hle hrQ))).symm.dvd) hrQ)
    · obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
      simp [hx]

/-- An irreducible polynomial dividing all that vanish on a set avoiding the axes is none of the
two variables. -/
theorem not_dvd_axes {S : Set (ℂ × ℂ)} (hS : ∀ x ∈ S, x.1 ≠ 0 ∧ x.2 ≠ 0)
    (h0 : planeVanishingIdeal S ≠ ⊥) {p : ℂ[X][X]} (hp : Irreducible p)
    (hdvd : ∀ f ∈ planeVanishingIdeal S, p ∣ f) : ¬p ∣ X * C X := by
  intro hd
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨g, hfg, hg⟩ := FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd
    (FiniteMultiplicity.of_prime_left hp.prime hf0)
  refine hg (hdvd g fun x hx => ?_)
  obtain ⟨c, hc⟩ := hd
  have hpx : p.evalEval x.2 x.1 ≠ 0 := fun h => by
    have := congrArg (evalEval x.2 x.1) hc
    simp [evalEval_C, h, hS x hx] at this
  have := hf x hx
  rw [hfg] at this
  simpa [evalEval_pow, hpx] using this

variable {G : Type*} [Group G] {μ lam : G} {A : ℂ[X][X]}

/-- An A-polynomial has no factor `L` or `M`. -/
theorem IsAPolynomialOf.not_dvd_axes_of_dvd (hA : IsAPolynomialOf μ lam A) {p : ℂ[X][X]}
    (hp : Irreducible p) (hpA : p ∣ A) : ¬p ∣ X * C X := fun hd => by
  rcases hp.prime.dvd_or_dvd hd with h | h
  · exact hA.2.1 ((hp.associated_of_dvd irreducible_X h).symm.dvd.trans hpA)
  · exact hA.2.2.1 ((hp.associated_of_dvd (Polynomial.prime_C_iff.2 (prime_X (R :=
        ℂ))).irreducible h).symm.dvd.trans
      hpA)

/-- A group with an A-polynomial has eigenvalue pairs that are not dense. -/
theorem IsAPolynomialOf.planeVanishingIdeal_ne_bot (hA : IsAPolynomialOf μ lam A) :
    planeVanishingIdeal (eigenvalueSet μ lam) ≠ ⊥ := fun h => by
  have hA0 : A ≠ 0 := hA.1.ne_zero
  refine Set.infinite_univ.mono (fun (a : ℂ) _ => ?_)
    ((A.roots.toFinset.finite_toSet.preimage (C_injective.injOn)).insert 0)
  rcases eq_or_ne a 0 with rfl | ha
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ ?_
  rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hA0, ← dvd_iff_isRoot]
  have hp : Irreducible (X - C (C a) : ℂ[X][X]) := irreducible_X_sub_C _
  refine (hA.2.2.2.1 _ hp fun hd => ?_).2 fun x _ f hf => ?_
  · obtain ⟨g, hg⟩ := hd
    have := congrArg (evalEval 1 a) hg
    simp [evalEval_C, ha] at this
  · have : f = 0 := (Submodule.eq_bot_iff _).1 h f hf
    simp [this]

/-- The eigenvalue pairs have non-zero coordinates. -/
theorem ne_zero_of_mem_eigenvalueSet {x : ℂ × ℂ} (h : x ∈ eigenvalueSet μ lam) :
    x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  obtain ⟨ρ, v, hv, hl, hm⟩ := h
  have key : ∀ (g : G) (a : ℂ), (ρ g).1.mulVec v = a • v → a ≠ 0 := fun g a hg ha => hv <| by
    have := congrArg ((ρ g⁻¹).1.mulVec) (hg.trans (by rw [ha, zero_smul]))
    rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel,
      map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact ⟨key lam _ hl, key μ _ hm⟩

/-- The one-dimensional part of the closure of the eigenvalue pairs is the zero set of the
A-polynomial. -/
theorem IsAPolynomialOf.curvePart_eigenvalueSet (hA : IsAPolynomialOf μ lam A) :
    curvePart (eigenvalueSet μ lam) = {x | A.evalEval x.2 x.1 = 0} := by
  ext x
  rw [mem_curvePart_iff hA.planeVanishingIdeal_ne_bot]
  constructor
  · rintro ⟨p, hp, hdvd, hx⟩
    obtain ⟨g, rfl⟩ := (hA.2.2.2.1 p hp (not_dvd_axes (fun _ => ne_zero_of_mem_eigenvalueSet)
      hA.planeVanishingIdeal_ne_bot hp hdvd)).2 fun y hy f hf => by
        obtain ⟨g, rfl⟩ := hdvd f hf
        simp [hy.2.2]
    simp [hx]
  · intro hx
    obtain ⟨p, hp, hpA, hpx⟩ := exists_irreducible_factor hA.1.ne_zero hx
    have hax := hA.not_dvd_axes_of_dvd hp hpA
    exact ⟨p, hp, fun f hf => PlaneCurve.dvd_of_torus_zeros_subset hp hax fun m l hm hl hml =>
      (hA.2.2.2.1 p hp hax).1 hpA (show (l, m) ∈ torusZeroLocus p from ⟨hl, hm, hml⟩) f hf, hpx⟩

end Canon.CharacterVariety
