/-
Saturated lattices over the Laurent polynomials with integer coefficients are free.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Free saturated lattices over `ℤ[T, T⁻¹]`

A submodule of a module over a domain is saturated when it contains every vector that has, for
every prime element, a multiple in it by a scalar prime to that element. Over `ℤ[T, T⁻¹]` a
finitely generated saturated submodule of a vector space over the field of fractions is free:
over `ℚ[T, T⁻¹]` it is free, and each prime number is then removed from the index by the
division algorithm of polynomials over the field with that number of elements.

## Main results

* `StandardForms.SkeinBaseChange.saturation`, `saturation_saturation`, `map_saturation_le`.
* `StandardForms.SkeinBaseChange.free_of_saturated`.
-/

open scoped LaurentPolynomial

noncomputable section

namespace StandardForms.SkeinBaseChange

section Saturation

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {V' : Type*} [AddCommGroup V'] [Module k V']

/-- The vectors which, for every prime element, have a multiple in the submodule by a scalar
prime to that element. -/
def saturation (M : Submodule k V) : Submodule k V where
  carrier := {x | ∀ π : k, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M}
  zero_mem' π hπ := ⟨1, fun h => hπ.not_dvd_one h, by simp⟩
  add_mem' {x y} hx hy π hπ := by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨b, hb, hby⟩ := hy π hπ
    refine ⟨a * b, fun h => (hπ.dvd_or_dvd h).elim ha hb, ?_⟩
    have h₁ : b • a • x ∈ M := M.smul_mem b hax
    have h₂ : a • b • y ∈ M := M.smul_mem a hby
    rw [smul_add, mul_smul a b y]
    refine M.add_mem ?_ h₂
    rwa [mul_smul, smul_comm]
  smul_mem' c x hx π hπ := by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [smul_comm]; exact M.smul_mem c hax⟩

/-- A submodule lies in its saturation. -/
theorem le_saturation (M : Submodule k V) : M ≤ saturation M :=
  fun x hx π hπ => ⟨1, fun h => hπ.not_dvd_one h, by simpa using hx⟩

/-- Saturating twice adds nothing. -/
theorem saturation_saturation (M : Submodule k V) :
    saturation (saturation M) = saturation M := by
  refine le_antisymm (fun x hx π hπ => ?_) (le_saturation _)
  obtain ⟨a, ha, hax⟩ := hx π hπ
  obtain ⟨b, hb, hbx⟩ := hax π hπ
  exact ⟨b * a, fun h => (hπ.dvd_or_dvd h).elim hb ha, by rwa [mul_smul]⟩

/-- A linear map that carries a submodule into another carries saturation into saturation. -/
theorem map_saturation_le (f : V →ₗ[k] V') {M : Submodule k V} {M' : Submodule k V'}
    (h : M.map f ≤ M') : (saturation M).map f ≤ saturation M' := by
  rintro _ ⟨x, hx, rfl⟩ π hπ
  obtain ⟨a, ha, hax⟩ := hx π hπ
  exact ⟨a, ha, by rw [← map_smul]; exact h ⟨_, hax, rfl⟩⟩

/-- In a unique factorisation domain the saturation of the span of an independent family is
that span, for vectors with a nonzero multiple in it. -/
theorem mem_span_range_of_mem_saturation [IsDomain k] [UniqueFactorizationMonoid k]
    [Module.IsTorsionFree k V] {ι : Type*} {b : ι → V} (hb : LinearIndependent k b) {x : V}
    (hx : x ∈ saturation (Submodule.span k (Set.range b))) {c : k} (hc : c ≠ 0)
    (hcx : c • x ∈ Submodule.span k (Set.range b)) : x ∈ Submodule.span k (Set.range b) := by
  induction c using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hc
  | h₂ u hu => exact (Submodule.smul_mem_iff_of_isUnit _ hu).1 hcx
  | h₃ a π ha hπ ih =>
    refine ih ha ?_
    obtain ⟨s, hs, hsx⟩ := hx π hπ
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hcx hsx ⊢
    obtain ⟨f, hf⟩ := hcx
    obtain ⟨g, hg⟩ := hsx
    have hf' : Finsupp.linearCombination k b (s • f) = (π * a) • s • x := by
      rw [map_smul, Finsupp.linearCombination_apply, hf, smul_comm]
    have hg' : Finsupp.linearCombination k b ((π * a) • g) = (π * a) • s • x := by
      rw [map_smul, Finsupp.linearCombination_apply, hg]
    have he : s • f = (π * a) • g := hb (hf'.trans hg'.symm)
    have hdvd : ∀ i, ∃ d, f i = π * d := fun i => by
      have h := DFunLike.congr_fun he i
      simp only [Finsupp.smul_apply, smul_eq_mul] at h
      exact (hπ.dvd_or_dvd ⟨a * g i, h.trans (mul_assoc _ _ _)⟩).resolve_left hs
    choose d hd using hdvd
    refine ⟨Finsupp.onFinset f.support d fun i hi => Finsupp.mem_support_iff.2 fun h =>
      hi ((mul_eq_zero.1 ((hd i).symm.trans h)).resolve_left hπ.ne_zero), ?_⟩
    refine smul_right_injective V hπ.ne_zero ?_
    have hfd : π • Finsupp.onFinset f.support d (fun i hi => Finsupp.mem_support_iff.2 fun h =>
        hi ((mul_eq_zero.1 ((hd i).symm.trans h)).resolve_left hπ.ne_zero)) = f := by
      ext i
      simp [hd i]
    simp only [← Finsupp.linearCombination_apply] at hf ⊢
    rw [← map_smul, hfd, hf, mul_smul]

end Saturation

section Coordinates

/-- The coefficients of a polynomial read as a Laurent polynomial. -/
theorem coeff_toLaurent_natCast {R : Type*} [Semiring R] (g : Polynomial R) (i : ℕ) :
    (Polynomial.toLaurent g).coeff (i : ℤ) = g.coeff i := by
  rw [Polynomial.toLaurent_apply]
  exact Finsupp.mapDomain_apply Nat.cast_injective g.toFinsupp.coeff i

/-- Reduction of the coefficients modulo `p`. -/
def reduceMod (p : ℕ) : ℤ[T;T⁻¹] →+* (ZMod p)[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))

/-- A Laurent polynomial is divisible by `p` exactly when its reduction modulo `p` vanishes. -/
theorem reduceMod_eq_zero_iff (p : ℕ) (f : ℤ[T;T⁻¹]) :
    reduceMod p f = 0 ↔ (p : ℤ[T;T⁻¹]) ∣ f := by
  constructor
  · intro h
    obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow f
    have hg0 : reduceMod p (Polynomial.toLaurent g) = 0 := by rw [hg, map_mul, h, zero_mul]
    have hdvd : Polynomial.C (p : ℤ) ∣ g := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (fun r : (ZMod p)[T;T⁻¹] => r.coeff (i : ℤ)) hg0
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [reduceMod, AddMonoidAlgebra.coeff_mapRingHom, coeff_toLaurent_natCast, map_zero,
        eq_intCast, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.mapRange_apply] using this
    obtain ⟨e, he⟩ := hdvd
    refine ⟨Polynomial.toLaurent e * LaurentPolynomial.T (-n), ?_⟩
    have hf : f = Polynomial.toLaurent g * LaurentPolynomial.T (-n) := by
      rw [hg, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        mul_one]
    rw [hf, he, map_mul, mul_assoc]
    simp
  · rintro ⟨e, rfl⟩
    rw [map_mul, map_natCast, ← map_natCast (LaurentPolynomial.C (R := ZMod p)) p,
      ZMod.natCast_self, map_zero, zero_mul]

/-- A prime number is a prime of `ℤ[T, T⁻¹]`. -/
theorem prime_natCast {p : ℕ} (hp : p.Prime) : Prime (p : ℤ[T;T⁻¹]) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h => ?_, fun h => ?_, fun a b h => ?_⟩
  · have h0 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 0) h
    rw [← map_natCast (LaurentPolynomial.C (R := ℤ)) p] at h0
    simp [hp.ne_zero] at h0
  · have h1 : reduceMod p 1 = 0 := (reduceMod_eq_zero_iff p 1).2 (isUnit_iff_dvd_one.1 h)
    exact one_ne_zero ((map_one (reduceMod p)).symm.trans h1)
  · rw [← reduceMod_eq_zero_iff, map_mul, mul_eq_zero] at h
    rwa [← reduceMod_eq_zero_iff, ← reduceMod_eq_zero_iff]

variable {n : ℕ} {p : ℕ}

/-- A submodule of the coordinates that contains the multiples of `p` and is saturated for
scalars prime to `p`. -/
def IsSaturatedModPrime (p : ℕ) (W : Submodule ℤ[T;T⁻¹] (Fin n → ℤ[T;T⁻¹])) : Prop :=
  (∀ v, (p : ℤ[T;T⁻¹]) • v ∈ W) ∧
    ∀ (g : ℤ[T;T⁻¹]) (v : Fin n → ℤ[T;T⁻¹]), ¬(p : ℤ[T;T⁻¹]) ∣ g → g • v ∈ W → v ∈ W

/-- A change of coordinates keeps saturation. -/
theorem IsSaturatedModPrime.map {W : Submodule ℤ[T;T⁻¹] (Fin n → ℤ[T;T⁻¹])}
    (hW : IsSaturatedModPrime p W)
    (e : (Fin n → ℤ[T;T⁻¹]) ≃ₗ[ℤ[T;T⁻¹]] (Fin n → ℤ[T;T⁻¹])) :
    IsSaturatedModPrime p (W.map e.toLinearMap) := by
  constructor
  · intro v
    exact ⟨_, hW.1 (e.symm v), by simp⟩
  · rintro g v hg ⟨w, hw, hwv⟩
    refine ⟨e.symm v, hW.2 g _ hg ?_, by simp⟩
    have : e.symm (g • v) = w := by rw [← hwv]; exact e.symm_apply_apply w
    rwa [← map_smul, this]

/-- The sum of the degrees plus one of the reductions modulo `p` that do not vanish. -/
def degreeSum (p : ℕ) (v : Fin n → Polynomial ℤ) : ℕ :=
  ∑ i, if (v i).map (Int.castRingHom (ZMod p)) = 0 then 0
    else ((v i).map (Int.castRingHom (ZMod p))).natDegree + 1

/-- The division algorithm modulo `p` moves a basis vector into a saturated submodule that is
larger than the multiples of `p`. -/
theorem exists_single_mem [hp : Fact p.Prime] (N : ℕ)
    (W : Submodule ℤ[T;T⁻¹] (Fin n → ℤ[T;T⁻¹])) (hW : IsSaturatedModPrime p W)
    (v : Fin n → Polynomial ℤ) (hN : degreeSum p v < N)
    (hv : (fun i => Polynomial.toLaurent (v i)) ∈ W)
    (hne : ∃ i, (v i).map (Int.castRingHom (ZMod p)) ≠ 0) :
    ∃ (e : (Fin n → ℤ[T;T⁻¹]) ≃ₗ[ℤ[T;T⁻¹]] (Fin n → ℤ[T;T⁻¹])) (i : Fin n),
      Pi.single i 1 ∈ W.map e.toLinearMap := by
  induction N generalizing W v with
  | zero => exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    classical
    let r : Polynomial ℤ →+* Polynomial (ZMod p) :=
      Polynomial.mapRingHom (Int.castRingHom (ZMod p))
    have hcomp : ∀ f : Polynomial ℤ,
        r f = 0 → (p : ℤ[T;T⁻¹]) ∣ Polynomial.toLaurent f := fun f hf => by
      have : Polynomial.C (p : ℤ) ∣ f := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [r] using congrArg (fun q : Polynomial (ZMod p) => q.coeff i) hf
      obtain ⟨g, rfl⟩ := this
      exact ⟨Polynomial.toLaurent g, by simp⟩
    obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun i => r (v i) ≠ 0).exists_min_image
      (fun i => (r (v i)).natDegree)
      (by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
    by_cases hj : ∃ j, j ≠ i ∧ r (v j) ≠ 0
    · obtain ⟨j, hji, hj⟩ := hj
      let d := (r (v j)).natDegree - (r (v i)).natDegree
      let a : ZMod p := (r (v j)).leadingCoeff / (r (v i)).leadingCoeff
      let c : Polynomial ℤ := Polynomial.C (a.val : ℤ) * Polynomial.X ^ d
      have hrc : r c = Polynomial.C a * Polynomial.X ^ d := by
        show Polynomial.map _ c = _
        simp only [c, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
        simp
      have ha : a ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hj)
        (Polynomial.leadingCoeff_ne_zero.2 hi)
      let v' : Fin n → Polynomial ℤ := Function.update v j (v j - c * v i)
      let f : Module.Dual ℤ[T;T⁻¹] (Fin n → ℤ[T;T⁻¹]) :=
        (-Polynomial.toLaurent c) • LinearMap.proj i
      have hf : f (Pi.single j 1) = 0 := by simp [f, Pi.single_eq_of_ne hji.symm]
      let e := LinearEquiv.transvection hf
      have hev : e (fun l => Polynomial.toLaurent (v l)) =
          fun l => Polynomial.toLaurent (v' l) := by
        funext l
        simp only [e, f, LinearEquiv.transvection.apply, Pi.add_apply, Pi.smul_apply,
          LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        by_cases hl : l = j
        · subst hl
          simp [v', sub_eq_add_neg]
        · simp [v', hl]
      have hlt : (r (v j) - r c * r (v i)) = 0 ∨
          (r (v j) - r c * r (v i)).natDegree < (r (v j)).natDegree := by
        by_cases h0 : r (v j) - r c * r (v i) = 0
        · exact Or.inl h0
        refine Or.inr ?_
        have hdeg : (Polynomial.C a * Polynomial.X ^ d * r (v i)).natDegree =
            (r (v j)).natDegree := by
          rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.2 ha)
            (pow_ne_zero _ Polynomial.X_ne_zero)) hi, Polynomial.natDegree_C_mul_X_pow _ _ ha]
          exact Nat.sub_add_cancel (hmin j hj)
        have hlc : (Polynomial.C a * Polynomial.X ^ d * r (v i)).leadingCoeff =
            (r (v j)).leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C_mul_X_pow,
            div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 hi)]
        rw [hrc] at h0 ⊢
        have hne' : Polynomial.C a * Polynomial.X ^ d * r (v i) ≠ 0 := fun h => by
          rw [h, Polynomial.leadingCoeff_zero] at hlc
          exact Polynomial.leadingCoeff_ne_zero.2 hj hlc.symm
        refine Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_sub_lt_left ?_ hj hlc.symm)
        rw [Polynomial.degree_eq_natDegree hj, Polynomial.degree_eq_natDegree hne', hdeg]
      have hv'j : r (v' j) = r (v j) - r c * r (v i) := by simp [v']
      have hsum : degreeSum p v' < degreeSum p v := by
        refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
        · by_cases hl : l = j
          · subst hl
            change (if r (v' l) = 0 then 0 else (r (v' l)).natDegree + 1) ≤
              if r (v l) = 0 then 0 else (r (v l)).natDegree + 1
            rw [if_neg hj, hv'j]
            rcases hlt with h | h
            · simp [h]
            · split_ifs <;> omega
          · simp [v', hl]
        · change (if r (v' j) = 0 then 0 else (r (v' j)).natDegree + 1) <
            if r (v j) = 0 then 0 else (r (v j)).natDegree + 1
          rw [if_neg hj, hv'j]
          rcases hlt with h | h
          · simp [h]
          · split_ifs <;> omega
      obtain ⟨e', l, hl⟩ := ih (W.map e.toLinearMap) (hW.map e) v' (by omega)
        ⟨_, hv, hev⟩ ⟨i, by simpa [v', hji.symm, r] using hi⟩
      refine ⟨e.trans e', l, ?_⟩
      rwa [LinearEquiv.coe_trans, Submodule.map_comp]
    · simp only [not_exists, not_and, not_not] at hj
      refine ⟨LinearEquiv.refl _ _, i, Pi.single i 1, ?_, rfl⟩
      refine hW.2 (Polynomial.toLaurent (v i)) _ (fun h => ?_) ?_
      · rw [← reduceMod_eq_zero_iff] at h
        refine hi (Polynomial.ext fun m => ?_)
        simpa only [r, reduceMod, AddMonoidAlgebra.coeff_mapRingHom, coeff_toLaurent_natCast,
          map_zero, eq_intCast, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.mapRange_apply,
          Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] using
          congrArg (fun q : (ZMod p)[T;T⁻¹] => q.coeff (m : ℤ)) h
      · have hd : ∀ l, ∃ d, (fun l => Polynomial.toLaurent (v l)) l -
            (Polynomial.toLaurent (v i) • Pi.single i (1 : ℤ[T;T⁻¹])) l = (p : ℤ[T;T⁻¹]) * d :=
          fun l => by
          by_cases hl : l = i
          · exact ⟨0, by simp [hl]⟩
          · obtain ⟨d, hd⟩ := hcomp _ (hj l hl)
            exact ⟨d, by simp [hd, Pi.single_eq_of_ne hl]⟩
        choose d hd using hd
        have : Polynomial.toLaurent (v i) • Pi.single i (1 : ℤ[T;T⁻¹]) =
            (fun l => Polynomial.toLaurent (v l)) - (p : ℤ[T;T⁻¹]) • d :=
          funext fun l => by
            rw [Pi.sub_apply, Pi.smul_apply (p : ℤ[T;T⁻¹]) d, smul_eq_mul, ← hd l, sub_sub_cancel]
        rw [this]
        exact W.sub_mem hv (hW.1 d)

/-- A saturated submodule of the coordinates that contains the multiples of `p` is free. -/
theorem free_of_isSaturatedModPrime [hp : Fact p.Prime] :
    ∀ {n : ℕ} (W : Submodule ℤ[T;T⁻¹] (Fin n → ℤ[T;T⁻¹])), IsSaturatedModPrime p W →
      Module.Free ℤ[T;T⁻¹] W := by
  intro n
  induction n with
  | zero => intro W _; exact Module.Free.of_subsingleton _ _
  | succ n ih =>
    intro W hW
    classical
    by_cases hall : ∀ w ∈ W, ∀ i, (p : ℤ[T;T⁻¹]) ∣ w i
    · let m : (Fin (n + 1) → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] W :=
        LinearMap.codRestrict W ((p : ℤ[T;T⁻¹]) • LinearMap.id) fun v => hW.1 v
      refine Module.Free.of_equiv (LinearEquiv.ofBijective m ⟨fun v w h => ?_, fun w => ?_⟩)
      · exact smul_right_injective (Fin (n + 1) → ℤ[T;T⁻¹]) (prime_natCast hp.out).ne_zero
          (congrArg Subtype.val h)
      · choose d hd using hall w w.2
        exact ⟨d, Subtype.ext (funext fun i => (hd i).symm)⟩
    · simp only [not_forall] at hall
      obtain ⟨w, hw, i, hi⟩ := hall
      choose m g hg using fun l => LaurentPolynomial.exists_T_pow (w l)
      let M := ∑ l, m l
      let v : Fin (n + 1) → Polynomial ℤ := fun l => Polynomial.X ^ (M - m l) * g l
      have hv : (fun l => Polynomial.toLaurent (v l)) =
          (LaurentPolynomial.T (M : ℤ) : ℤ[T;T⁻¹]) • w := funext fun l => by
        have hle : m l ≤ M :=
          Finset.single_le_sum (fun a _ => Nat.zero_le (m a)) (Finset.mem_univ l)
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Polynomial.toLaurent_X, hg,
          LaurentPolynomial.T_pow, mul_comm (w l), ← mul_assoc, ← LaurentPolynomial.T_add]
        congr 2
        push_cast [hle]
        ring
      have hne : ∃ i, (v i).map (Int.castRingHom (ZMod p)) ≠ 0 := ⟨i, fun h => hi <| by
        have h1 : (p : ℤ[T;T⁻¹]) ∣ Polynomial.toLaurent (v i) := by
          rw [← reduceMod_eq_zero_iff]
          have h2 : Polynomial.C (p : ℤ) ∣ v i := by
            rw [Polynomial.C_dvd_iff_dvd_coeff]
            intro j
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa using congrArg (fun q : Polynomial (ZMod p) => q.coeff j) h
          obtain ⟨d, hd⟩ := h2
          rw [hd, reduceMod_eq_zero_iff]
          exact ⟨Polynomial.toLaurent d, by simp⟩
        rw [congr_fun hv i, Pi.smul_apply, smul_eq_mul] at h1
        exact (IsUnit.dvd_mul_left (LaurentPolynomial.isUnit_T _)).1 h1⟩
      obtain ⟨e, l, hl⟩ := exists_single_mem _ W hW v (Nat.lt_succ_self _)
        (by rw [hv]; exact W.smul_mem _ hw) hne
      let W' := W.map e.toLinearMap
      have hW' : IsSaturatedModPrime p W' := hW.map e
      let ins : (Fin n → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (Fin (n + 1) → ℤ[T;T⁻¹]) :=
        { toFun := fun u => l.insertNth 0 u
          map_add' := fun a b => by simp [← Fin.insertNth_add]
          map_smul' := fun c a => by
            funext j
            refine l.succAboveCases ?_ (fun k => ?_) j <;> simp }
      let W'' := W'.comap ins
      have hW'' : IsSaturatedModPrime p W'' :=
        ⟨fun u => by simpa [W''] using hW'.1 (ins u),
          fun c u hc hu => hW'.2 c (ins u) hc (by simpa [W''] using hu)⟩
      have := ih W'' hW''
      let out : W' → ℤ[T;T⁻¹] × W'' := fun x =>
        ⟨x.1 l, fun j => x.1 (l.succAbove j), by
          show ins _ ∈ W'
          have : ins (fun j => x.1 (l.succAbove j)) = x.1 - x.1 l • Pi.single l 1 := by
            funext j
            refine l.succAboveCases ?_ (fun k => ?_) j <;> simp [ins]
          rw [this]
          exact W'.sub_mem x.2 (W'.smul_mem _ hl)⟩
      let back : ℤ[T;T⁻¹] × W'' →ₗ[ℤ[T;T⁻¹]] W' :=
        LinearMap.codRestrict W' ((LinearMap.toSpanSingleton _ _ (Pi.single l 1)).coprod
          (ins ∘ₗ W''.subtype)) fun x => W'.add_mem (W'.smul_mem _ hl) x.2.2
      have hins : ∀ (a : ℤ[T;T⁻¹]) (u : W''),
          (back (a, u)).1 = a • Pi.single l 1 + l.insertNth 0 (u : Fin n → ℤ[T;T⁻¹]) :=
        fun _ _ => rfl
      have : Module.Free ℤ[T;T⁻¹] W' := by
        refine Module.Free.of_equiv (LinearEquiv.ofBijective back ⟨?_, fun x => ⟨out x, ?_⟩⟩)
        · refine Function.LeftInverse.injective (g := out) fun x => ?_
          refine Prod.ext ?_ (Subtype.ext (funext fun j => ?_)) <;> simp [out, hins x.1 x.2]
        · refine Subtype.ext (funext fun j => ?_)
          refine l.succAboveCases ?_ (fun k => ?_) j <;> simp [out, hins]
      exact Module.Free.of_equiv (e.submoduleMap W).symm

end Coordinates

/-- A localisation of a principal ideal ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isLocalization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsPrincipalIdealRing R] (M : Submonoid R) [IsLocalization M S] :
    IsPrincipalIdealRing S := by
  refine ⟨fun I => ?_⟩
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (I.comap (algebraMap R S))).1
  refine ⟨⟨algebraMap R S a, ?_⟩⟩
  rw [← IsLocalization.map_under M S I, Ideal.under, ha]
  simp [Ideal.submodule_span_eq, Ideal.map_span]

section Free

variable {V : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V]
  [Module (FractionRing ℤ[T;T⁻¹]) V] [IsScalarTower ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) V]

/-- A saturated submodule with an independent family in it whose span has a positive integer as
exponent in it is free. -/
theorem free_of_smul_le_span (H : Submodule ℤ[T;T⁻¹] V) (hH : saturation H ≤ H) :
    ∀ (m : ℕ), m ≠ 0 → ∀ {n : ℕ} (b : Fin n → V), LinearIndependent ℤ[T;T⁻¹] b →
      (∀ i, b i ∈ H) → (∀ x ∈ H, (m : ℤ[T;T⁻¹]) • x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range b)) →
      Module.Free ℤ[T;T⁻¹] H := by
  intro m
  have : Module.IsTorsionFree ℤ[T;T⁻¹] V :=
    Module.IsTorsionFree.trans_faithfulSMul _ (FractionRing ℤ[T;T⁻¹]) _
  induction m using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ n b hb hbH hm
    have he : H = Submodule.span ℤ[T;T⁻¹] (Set.range b) :=
      le_antisymm (fun x hx => by simpa using hm x hx)
        (Submodule.span_le.2 (Set.range_subset_iff.2 hbH))
    rw [he]
    exact Module.Free.of_basis (Module.Basis.span hb)
  | prime_mul p m hp ih =>
    intro h n b hb hbH hm
    have : Fact p.Prime := ⟨hp⟩
    have hπ := prime_natCast hp
    let φ := Fintype.linearCombination ℤ[T;T⁻¹] b
    let W := (H.map ((p : ℤ[T;T⁻¹]) • LinearMap.id)).comap φ
    have hφH : ∀ v, φ v ∈ H := fun v => by
      rw [Fintype.linearCombination_apply]
      exact H.sum_mem fun i _ => H.smul_mem _ (hbH i)
    have hW : IsSaturatedModPrime p W := by
      refine ⟨fun v => ⟨φ v, hφH v, by simp⟩, fun g v hg hv => ?_⟩
      obtain ⟨x, hx, hxv⟩ := hv
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hxv
      let y := (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) p)⁻¹ • φ v
      have hy : (p : ℤ[T;T⁻¹]) • y = φ v := by
        rw [← algebraMap_smul (FractionRing ℤ[T;T⁻¹]), smul_inv_smul₀]
        exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hπ.ne_zero
      refine ⟨y, hH fun π hπ' => ?_, by simpa using hy⟩
      by_cases hd : π ∣ (p : ℤ[T;T⁻¹])
      · refine ⟨g, fun hdg => hg ((hπ'.associated_of_dvd hπ hd).symm.dvd.trans hdg), ?_⟩
        have : g • y = x := smul_right_injective V hπ.ne_zero (by
          show (p : ℤ[T;T⁻¹]) • g • y = (p : ℤ[T;T⁻¹]) • x
          rw [smul_comm, hy, hxv])
        rwa [this]
      · exact ⟨(p : ℤ[T;T⁻¹]), hd, hy ▸ hφH v⟩
    have := free_of_isSaturatedModPrime W hW
    have : IsNoetherianRing ℤ[T;T⁻¹] :=
      IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
    let c := Module.Free.chooseBasis ℤ[T;T⁻¹] W
    choose x hx hxc using fun i => (c i).2
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hxc
    let b'' := fun i => x ((Fintype.equivFin _).symm i)
    refine ih (fun h0 => h (by rw [h0, mul_zero])) b'' ?_ (fun i => hx _) fun y hy => ?_
    · refine LinearIndependent.comp ?_ _ (Equiv.injective _)
      refine LinearIndependent.of_comp ((p : ℤ[T;T⁻¹]) • LinearMap.id) ?_
      rw [show ⇑((p : ℤ[T;T⁻¹]) • LinearMap.id) ∘ x = ⇑(φ ∘ₗ W.subtype) ∘ c from
        funext fun i => by simpa using hxc i]
      exact c.linearIndependent.map' _ (LinearMap.ker_eq_bot.2
        (hb.fintypeLinearCombination_injective.comp Subtype.val_injective))
    · have hmem := hm y hy
      rw [← Fintype.range_linearCombination] at hmem
      obtain ⟨v, hv⟩ := hmem
      rw [Nat.cast_mul, mul_smul] at hv
      have hvW : v ∈ W := ⟨(m : ℤ[T;T⁻¹]) • y, H.smul_mem _ hy, hv.symm⟩
      have he : (m : ℤ[T;T⁻¹]) • y = ∑ i, c.repr ⟨v, hvW⟩ i • x i := by
        refine smul_right_injective V hπ.ne_zero ?_
        show (p : ℤ[T;T⁻¹]) • _ = (p : ℤ[T;T⁻¹]) • _
        rw [← hv, Finset.smul_sum]
        simp only [smul_comm (p : ℤ[T;T⁻¹]), hxc, ← map_smul, ← map_sum]
        congr 1
        exact (congrArg Subtype.val (c.sum_repr ⟨v, hvW⟩)).symm.trans
          (AddSubmonoidClass.coe_finsetSum _ _)
      rw [he]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨Fintype.equivFin _ i, by simp [b'']⟩

/-- A finitely generated saturated submodule of a vector space over the field of fractions of
`ℤ[T, T⁻¹]` is free. -/
theorem free_of_saturated (H : Submodule ℤ[T;T⁻¹] V) (hfg : H.FG) (hH : saturation H ≤ H) :
    Module.Free ℤ[T;T⁻¹] H := by
  classical
  let F := FractionRing ℤ[T;T⁻¹]
  let ι' : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  have hι'T : ∀ a : ℤ, ι' (LaurentPolynomial.T a) = LaurentPolynomial.T a := fun a =>
    (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)
  have : CharZero F := charZero_of_injective_ringHom
    (f := (algebraMap ℤ[T;T⁻¹] F).comp LaurentPolynomial.C)
    ((IsFractionRing.injective ℤ[T;T⁻¹] F).comp fun (a b : ℤ) h => by
      have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 0) h
      exact (Finsupp.single_eq_same (a := (0 : ℤ))).symm.trans (h'.trans Finsupp.single_eq_same))
  let u : Fˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit.map
    (algebraMap ℤ[T;T⁻¹] F).toMonoidHom
  let ψ : ℚ[T;T⁻¹] →+* F := LaurentPolynomial.eval₂ (algebraMap ℚ F) u
  have hψ : ∀ a, ψ (ι' a) = algebraMap ℤ[T;T⁻¹] F a := by
    intro a
    induction a using LaurentPolynomial.induction_on' with
    | add x y hx hy => simp [map_add, hx, hy]
    | C_mul_T n a =>
      have hT : ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ n : (ℤ[T;T⁻¹])ˣ) =
          (LaurentPolynomial.isUnit_T (R := ℤ) n).unit := by
        induction n using Int.induction_on with
        | zero => exact Units.ext (by simp)
        | succ i hi => rw [zpow_add_one, hi]; exact Units.ext (LaurentPolynomial.T_add _ _).symm
        | pred i hi =>
          rw [zpow_sub_one, hi, mul_inv_eq_iff_eq_mul]
          refine Units.ext ((congrArg LaurentPolynomial.T ?_).trans (LaurentPolynomial.T_add _ _))
          ring
      rw [map_mul, map_mul, map_mul, hι'T, LaurentPolynomial.eval₂_T, eq_intCast, map_intCast,
        map_intCast, map_intCast, ← map_zpow, hT]
      rfl
  let _ : Module ℚ[T;T⁻¹] V := Module.compHom V ψ
  have hsmul : ∀ (a : ℤ[T;T⁻¹]) (x : V), ι' a • x = a • x := fun a x => by
    show ψ (ι' a) • x = a • x
    rw [hψ, algebraMap_smul]
  have hclear : ∀ r : ℚ[T;T⁻¹], ∃ (m : ℕ) (a : ℤ[T;T⁻¹]), m ≠ 0 ∧ ι' a = m * r := fun r => by
    induction r using LaurentPolynomial.induction_on' with
    | add x y hx hy =>
      obtain ⟨m, a, hm, ha⟩ := hx
      obtain ⟨m', a', hm', ha'⟩ := hy
      refine ⟨m * m', m' * a + m * a', mul_ne_zero hm hm', ?_⟩
      rw [map_add, map_mul, map_mul, ha, ha', map_natCast, map_natCast]
      push_cast
      ring
    | C_mul_T n q =>
      refine ⟨q.den, LaurentPolynomial.C q.num * LaurentPolynomial.T n, q.den_nz, ?_⟩
      rw [map_mul, hι'T, ← mul_assoc, ← map_natCast (LaurentPolynomial.C (R := ℚ)) q.den,
        ← map_mul, mul_comm (q.den : ℚ), Rat.mul_den_eq_num, eq_intCast, map_intCast,
        map_intCast]
  have : IsPrincipalIdealRing ℚ[T;T⁻¹] :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial ℚ))
  have hψinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun r hr => by
    obtain ⟨m, a, hm, ha⟩ := hclear r
    have h0 : a = 0 := IsFractionRing.injective ℤ[T;T⁻¹] F (by
      rw [← hψ, ha, map_mul, hr, mul_zero, map_zero])
    rw [h0, map_zero] at ha
    rcases mul_eq_zero.1 ha.symm with h | h
    · exact absurd h (by
        rw [← map_natCast (LaurentPolynomial.C (R := ℚ))]
        exact fun h => hm (by simpa using congrArg (fun f : ℚ[T;T⁻¹] => f.coeff 0) h))
    · exact h
  have : Module.IsTorsionFree ℚ[T;T⁻¹] V := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rcases smul_eq_zero.1 (show ψ r • x = 0 from h) with h | h
    · exact Or.inl ((map_eq_zero_iff ψ hψinj).1 h)
    · exact Or.inr h
  let Hq := Submodule.span ℚ[T;T⁻¹] (H : Set V)
  obtain ⟨s, hs⟩ := hfg
  have hHq : Hq = Submodule.span ℚ[T;T⁻¹] (s : Set V) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_)
      (Submodule.span_mono (hs ▸ Submodule.subset_span))
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy => exact hsmul a y ▸ Submodule.smul_mem _ _ hy
  have : Module.Finite ℚ[T;T⁻¹] Hq := Module.Finite.iff_fg.2 (hHq ▸ ⟨s, rfl⟩)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℚ[T;T⁻¹]) (M := Hq)
  have hmult : ∀ x ∈ Hq, ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ[T;T⁻¹]) • x ∈ H := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simpa using hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm, hmy⟩ := hy
      obtain ⟨m', hm', hmz⟩ := hz
      refine ⟨m * m', mul_ne_zero hm hm', ?_⟩
      rw [Nat.cast_mul, smul_add]
      refine H.add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact H.smul_mem _ hmy
      · rw [mul_smul]; exact H.smul_mem _ hmz
    | smul r y _ hy =>
      obtain ⟨m, hm, hmy⟩ := hy
      obtain ⟨m', a, hm', ha⟩ := hclear r
      refine ⟨m * m', mul_ne_zero hm hm', ?_⟩
      have h : (m' : ℤ[T;T⁻¹]) • r • y = a • y := by
        rw [← hsmul, ← hsmul a, smul_smul, ha, map_natCast]
      rw [Nat.cast_mul, mul_smul, h, smul_comm]
      exact H.smul_mem _ hmy
  choose m hm hmb using fun i => hmult (b i : V) (b i).2
  let m₀ := ∏ i, m i
  have hm₀ : m₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hm i
  let b' : Fin n → V := fun i => (m₀ : ℤ[T;T⁻¹]) • (b i : V)
  have hb' : ∀ i, b' i ∈ H := fun i => by
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    show ((m₀ : ℕ) : ℤ[T;T⁻¹]) • (b i : V) ∈ H
    rw [show m₀ = m i * d from hd, mul_comm, Nat.cast_mul, mul_smul]
    exact H.smul_mem _ (hmb i)
  have hm₀' : (m₀ : ℚ[T;T⁻¹]) ≠ 0 := fun h => hm₀ (by
    rw [← map_natCast (LaurentPolynomial.C (R := ℚ))] at h
    simpa using congrArg (fun f : ℚ[T;T⁻¹] => f.coeff 0) h)
  have hli : LinearIndependent ℤ[T;T⁻¹] b' := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => ι' (g i) * m₀) ?_ i
    · rcases mul_eq_zero.1 h with h | h
      · exact IsFractionRing.injective ℤ[T;T⁻¹] F (by rw [← hψ, h, map_zero, map_zero])
      · exact absurd h hm₀'
    · refine Subtype.ext ?_
      rw [Submodule.coe_zero, ← hg, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, mul_smul, hsmul, ← map_natCast ι', hsmul]
  have hall : ∀ x ∈ H, ∃ M : ℕ, M ≠ 0 ∧
      (M : ℤ[T;T⁻¹]) • x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range b') := fun x hx => by
    let x' : Hq := ⟨x, Submodule.subset_span hx⟩
    choose d a hd ha using fun i => hclear (b.repr x' i)
    refine ⟨m₀ * ∏ i, d i, mul_ne_zero hm₀ (Finset.prod_ne_zero_iff.2 fun i _ => hd i), ?_⟩
    have hx' := congrArg Subtype.val (b.sum_repr x')
    rw [AddSubmonoidClass.coe_finsetSum] at hx'
    conv in x => rw [show x = x'.1 from rfl, ← hx']
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have : ((m₀ * ∏ i, d i : ℕ) : ℤ[T;T⁻¹]) • (b.repr x' i • b i : Hq).1 =
        (e * a i : ℤ[T;T⁻¹]) • b' i := by
      rw [Submodule.coe_smul, ← hsmul, ← hsmul (e * a i), smul_smul, map_natCast, map_mul, ha i,
        map_natCast, show b' i = (m₀ : ℤ[T;T⁻¹]) • (b i : V) from rfl, ← hsmul (m₀ : ℤ[T;T⁻¹]),
        smul_smul, map_natCast, he]
      push_cast
      ring_nf
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose M hM hMs using fun x : s => hall x.1 (hs ▸ Submodule.subset_span x.2)
  refine free_of_smul_le_span H hH (∏ x, M x) (Finset.prod_ne_zero_iff.2 fun x _ => hM x) b'
    hli hb' fun x hx => ?_
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ (⟨y, hy⟩ : s))
    rw [he, mul_comm, Nat.cast_mul, mul_smul]
    exact Submodule.smul_mem _ _ (hMs ⟨y, hy⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy

end Free

end StandardForms.SkeinBaseChange
