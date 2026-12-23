import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraph.CommutantSteps
import Canon.Lemmas.Subfactor.Intermediate.Tower

/-!
# An orthogonal family of words of the third level

In a Jones tower with the projections of an intermediate algebra, the three atoms `e₁`, `f₁ - e₁`
and `1 - f₁` of the second level give nine words `a e₂ b` of the third, and two more words
orthogonal to these lie under `1 - f₁`. The eleven are orthogonal for the conditional expectation
onto the second level, with scalar values on their right atoms.

## Main definitions

* `FarTopology.Subfactor.secondAtom`, `FarTopology.Subfactor.thirdWord`

## Main results

* `FarTopology.Subfactor.thirdWord_mem`, `FarTopology.Subfactor.thirdWord_mul_secondAtom`
* `FarTopology.Subfactor.cexp_star_thirdWord_mul`
-/

open Subfactor Subfactor.Tower Subfactor.Intermediate SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B} {ρ : ℕ → ℂ}

/-- The atoms of the words of the second level. -/
def secondAtom (e f : ℕ → B) : Fin 3 → B :=
  ![e 1, f 1 - e 1, 1 - f 1]

/-- Their traces. -/
def secondWeight (τ : ℂ) (ρ : ℕ → ℂ) : Fin 3 → ℂ :=
  ![τ, ρ 0 - τ, 1 - ρ 0]

/-- The atom to the right of a word of the third level. -/
def rightAtom : (Fin 3 × Fin 3) ⊕ Fin 2 → Fin 3 :=
  Sum.elim Prod.snd fun _ => 2

/-- Eleven words of the third level. -/
noncomputable def thirdWord (τ : ℂ) (ρ : ℕ → ℂ) (e f : ℕ → B) : (Fin 3 × Fin 3) ⊕ Fin 2 → B :=
  Sum.elim (fun p => secondAtom e f p.1 * e 2 * secondAtom e f p.2)
    ![secondAtom e f 2 * (1 - f 2), secondAtom e f 2 * f 2 -
      (secondWeight τ ρ 2)⁻¹ • (secondAtom e f 2 * e 2 * secondAtom e f 2)]

/-- The values of the expectation of their squares on their right atoms. -/
noncomputable def thirdWeight (τ : ℂ) (ρ : ℕ → ℂ) : (Fin 3 × Fin 3) ⊕ Fin 2 → ℂ :=
  Sum.elim (fun p => secondWeight τ ρ p.1 * τ) ![1 - ρ 1, ρ 1 - (secondWeight τ ρ 2)⁻¹ * τ]

variable (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
include h hs

/-- The atoms are orthogonal projections. -/
theorem secondAtom_mul (i j : Fin 3) :
    secondAtom e f i * secondAtom e f j = if i = j then secondAtom e f i else 0 := by
  have hF := hs.isFamily h 1
  have h1 : e 1 * e 1 = e 1 := hF.e_mul_e 0 one_pos
  have h2 : f 1 * f 1 = f 1 := hF.f_mul_f 0 one_pos
  have h3 : e 1 * f 1 = e 1 := hF.e_mul_f 0 one_pos
  have h4 : f 1 * e 1 = e 1 := hF.f_mul_e 0 one_pos
  fin_cases i <;> fin_cases j <;> simp [secondAtom, mul_sub, sub_mul, h1, h2, h3, h4]

/-- The atoms are self-adjoint. -/
theorem star_secondAtom (i : Fin 3) : star (secondAtom e f i) = secondAtom e f i := by
  have hf := (hs.isStarProjection h 0).isSelfAdjoint.star_eq
  fin_cases i <;> simp [secondAtom, h.star_e 0, hf]

/-- The atoms lie in the second relative commutant. -/
theorem secondAtom_mem (i : Fin 3) : secondAtom e f i ∈ relativeCommutant (T 0) (T 2) := by
  obtain ⟨he, hf⟩ := e_f_mem_relativeCommutant h hs (j := 1) le_rfl
  fin_cases i
  exacts [he, sub_mem hf he, sub_mem (one_mem _) hf]

/-- The atom lies in `T 2`. -/
theorem secondAtom_mem_level (i : Fin 3) : secondAtom e f i ∈ T 2 :=
  (mem_relativeCommutant_iff.1 (secondAtom_mem h hs i)).1

/-- An atom between two copies of `e₂`. -/
theorem e_secondAtom_e (i : Fin 3) :
    e 2 * secondAtom e f i * e 2 = secondWeight (tr (e 1)) ρ i • e 2 := by
  have hF := hs.isFamily h 2
  have h1 : e 2 * e 1 * e 2 = tr (e 1) • e 2 := hF.e_e_e 0 one_lt_two
  have h2 : e 2 * f 1 * e 2 = ρ 0 • e 2 := hF.e_f_e 0 one_lt_two
  have h3 : e 2 * e 2 = e 2 := hF.e_mul_e 1 one_lt_two
  fin_cases i <;>
    simp [secondAtom, secondWeight, mul_sub, sub_mul, sub_smul, h1, h2, h3]

/-- The atom `1 - f₁` commutes with `f₂`. -/
theorem commute_secondAtom_two_f_two : Commute (secondAtom e f 2) (f 2) :=
  (Commute.one_left _).sub_left ((hs.isFamily h 2).f_comm 0 one_lt_two)

/-- The second exceptional word times `e₂` vanishes. -/
theorem secondAtom_two_relations :
    e 2 * (1 - f 2) = 0 ∧ (1 - f 2) * e 2 = 0 ∧ e 2 * (secondAtom e f 2 * f 2) =
      e 2 * secondAtom e f 2 ∧ secondAtom e f 2 * f 2 * e 2 = secondAtom e f 2 * e 2 := by
  have hF := hs.isFamily h 2
  have h1 : e 2 * f 2 = e 2 := hF.e_mul_f 1 one_lt_two
  have h2 : f 2 * e 2 = e 2 := hF.f_mul_e 1 one_lt_two
  refine ⟨by rw [mul_sub, mul_one, h1, sub_self], by rw [sub_mul, one_mul, h2, sub_self], ?_, ?_⟩
  · rw [(commute_secondAtom_two_f_two h hs).eq, ← mul_assoc, h1]
  · rw [mul_assoc, h2]

/-- The words lie in the third relative commutant. -/
theorem thirdWord_mem (k : (Fin 3 × Fin 3) ⊕ Fin 2) :
    thirdWord (tr (e 1)) ρ e f k ∈ relativeCommutant (T 0) (T 3) := by
  obtain ⟨he, hf⟩ := e_f_mem_relativeCommutant h hs (j := 2) one_le_two
  have ha : ∀ i, secondAtom e f i ∈ relativeCommutant (T 0) (T 3) := fun i =>
    relativeCommutant_le_of_le h (by norm_num) (secondAtom_mem h hs i)
  rcases k with ⟨i, j⟩ | k
  · exact mul_mem (mul_mem (ha i) he) (ha j)
  · fin_cases k
    exacts [mul_mem (ha 2) (sub_mem (one_mem _) hf), sub_mem (mul_mem (ha 2) hf)
      ((relativeCommutant (T 0) (T 3)).smul_mem (mul_mem (mul_mem (ha 2) he) (ha 2)) _)]

/-- Each word ends in its right atom. -/
theorem thirdWord_mul_secondAtom (k : (Fin 3 × Fin 3) ⊕ Fin 2) :
    thirdWord (tr (e 1)) ρ e f k * secondAtom e f (rightAtom k) =
      thirdWord (tr (e 1)) ρ e f k := by
  have hc := commute_secondAtom_two_f_two h hs
  have haa : ∀ i, secondAtom e f i * secondAtom e f i = secondAtom e f i := fun i => by
    rw [secondAtom_mul h hs, if_pos rfl]
  rcases k with ⟨i, j⟩ | k
  · simp [thirdWord, rightAtom, mul_assoc, haa]
  · fin_cases k
    · simp [thirdWord, rightAtom, mul_sub, sub_mul, mul_assoc, haa, ← hc.eq]
      rw [← mul_assoc, haa]
    · simp [thirdWord, rightAtom, sub_mul, mul_assoc, haa, ← hc.eq]
      rw [← mul_assoc, haa]

/-- The adjoint of a word of the first kind. -/
theorem star_thirdWord_inl (i j : Fin 3) :
    star (thirdWord (tr (e 1)) ρ e f (.inl (i, j))) =
      secondAtom e f j * e 2 * secondAtom e f i := by
  simp [thirdWord, star_mul, star_secondAtom h hs, h.star_e 1, mul_assoc]

/-- The words of the second kind are projections under the last atom that `e₂` annihilates on
either side, behind that atom. -/
theorem exceptionalWord_relations (hw : secondWeight (tr (e 1)) ρ 2 ≠ 0) (k : Fin 2) (i : Fin 3) :
    let p := thirdWord (tr (e 1)) ρ e f (.inr k)
    star p = p ∧ p * p = p ∧ e 2 * secondAtom e f i * p = 0 := by
  obtain ⟨r1, r2, r3, r4⟩ := secondAtom_two_relations h hs
  have hc := commute_secondAtom_two_f_two h hs
  have haa := secondAtom_mul h hs 2 2
  rw [if_pos rfl] at haa
  have hf := (hs.isStarProjection h 1)
  have hff : f 2 * f 2 = f 2 := hf.isIdempotentElem.eq
  have hfs : star (f 2) = f 2 := hf.isSelfAdjoint.star_eq
  have hea : e 2 * secondAtom e f 2 * e 2 = secondWeight (tr (e 1)) ρ 2 • e 2 :=
    e_secondAtom_e h hs 2
  have hws : star (secondWeight (tr (e 1)) ρ 2) = secondWeight (tr (e 1)) ρ 2 := by
    obtain ⟨n, a, b, hb, hab⟩ := (hs.intermediate 0).exists_basis
    obtain ⟨r, -, hr⟩ := (hs.projection 0).exists_rho_pos h hb hab
    simp [secondWeight, hr]
  set g : B := secondAtom e f 2 * f 2 with hg
  set s : B := (secondWeight (tr (e 1)) ρ 2)⁻¹ •
    (secondAtom e f 2 * e 2 * secondAtom e f 2) with hs'
  have hge : e 2 * g = e 2 * secondAtom e f 2 := r3
  have heg : g * e 2 = secondAtom e f 2 * e 2 := r4
  have hgg : g * g = g := by
    rw [hg, hc.symm.mul_mul_mul_comm, haa, hff]
  have hag : secondAtom e f 2 * g = g := by rw [hg, ← mul_assoc, haa]
  have hga : g * secondAtom e f 2 = g := by rw [hg, mul_assoc, ← hc.eq, ← mul_assoc, haa]
  have hsg : s * g = s := by
    rw [hs', smul_mul_assoc, mul_assoc, hag, mul_assoc (secondAtom e f 2) (e 2) g, hge,
      ← mul_assoc]
  have hgs : g * s = s := by
    rw [hs', mul_smul_comm, ← mul_assoc, ← mul_assoc, hga, heg]
  have hss : s * s = s := by
    rw [hs', smul_mul_smul_comm, show secondAtom e f 2 * e 2 * secondAtom e f 2 *
        (secondAtom e f 2 * e 2 * secondAtom e f 2) =
        secondAtom e f 2 * (e 2 * (secondAtom e f 2 * secondAtom e f 2) * e 2) *
          secondAtom e f 2 by simp only [mul_assoc], haa, hea, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_assoc _ _ (secondWeight (tr (e 1)) ρ 2), inv_mul_cancel₀ hw, mul_one]
  have hes : e 2 * secondAtom e f 2 * s = e 2 * secondAtom e f 2 := by
    rw [hs', mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc (e 2) (secondAtom e f 2)
      (secondAtom e f 2), haa, hea, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hw, one_smul]
  fin_cases k
  · refine ⟨?_, ?_, ?_⟩
    · simp only [thirdWord, Sum.elim_inr, Fin.mk_zero, Matrix.cons_val_zero, star_mul, star_sub,
        star_one, hfs, star_secondAtom h hs]
      exact ((Commute.one_right _).sub_right hc).symm.eq
    · simp only [thirdWord, Sum.elim_inr, Fin.mk_zero, Matrix.cons_val_zero]
      rw [((Commute.one_right _).sub_right hc).symm.mul_mul_mul_comm, haa,
        (IsIdempotentElem.one_sub hf.isIdempotentElem).eq]
    · simp only [thirdWord, Sum.elim_inr, Fin.mk_zero, Matrix.cons_val_zero]
      rw [mul_assoc, ← mul_assoc (secondAtom e f i), secondAtom_mul h hs]
      split_ifs with hi
      · subst hi
        rw [((Commute.one_right _).sub_right hc).eq, ← mul_assoc, r1, zero_mul]
      · rw [zero_mul, mul_zero]
  · simp only [thirdWord, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [star_sub, star_mul, star_smul, star_mul, star_mul, hfs, star_secondAtom h hs,
        h.star_e 1, star_inv₀, hws, ← hc.eq]
      simp only [mul_assoc]
    · rw [sub_mul, mul_sub, mul_sub, hgg, hgs, hsg, hss, sub_self, sub_zero]
    · by_cases hi : i = 2
      · subst hi
        rw [mul_sub, hes, mul_assoc, hag, hge, sub_self]
      · have h0 : secondAtom e f i * secondAtom e f 2 = 0 := by
          rw [secondAtom_mul h hs, if_neg hi]
        rw [mul_sub, mul_smul_comm]
        simp only [← mul_assoc, mul_assoc (e 2) (secondAtom e f i) (secondAtom e f 2), h0]
        simp

/-- Different words of the second kind are orthogonal. -/
theorem exceptionalWord_mul_eq_zero :
    thirdWord (tr (e 1)) ρ e f (.inr 0) * thirdWord (tr (e 1)) ρ e f (.inr 1) = 0 := by
  obtain ⟨r1, r2, r3, r4⟩ := secondAtom_two_relations h hs
  have hc := commute_secondAtom_two_f_two h hs
  have haa := secondAtom_mul h hs 2 2
  rw [if_pos rfl] at haa
  simp only [thirdWord, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := (Commute.one_right _).sub_right hc
  have h1 : (1 - f 2) * secondAtom e f 2 * (secondAtom e f 2 * f 2) = 0 := by
    rw [← mul_assoc, mul_assoc (1 - f 2), haa, mul_assoc, hc.eq, ← mul_assoc, sub_mul, one_mul,
      (hs.isStarProjection h 1).isIdempotentElem.eq, sub_self, zero_mul]
  have h2 : (1 - f 2) * secondAtom e f 2 *
      (secondAtom e f 2 * e 2 * secondAtom e f 2) = 0 := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (1 - f 2), haa, ← hd.eq,
      mul_assoc (secondAtom e f 2) (1 - f 2), r2, mul_zero, zero_mul]
  rw [hd.eq, mul_sub, mul_smul_comm, h1, h2, smul_zero, sub_zero]

/-- **The words are orthogonal** for the expectation onto the second level. -/
theorem cexp_star_thirdWord_mul (hw : secondWeight (tr (e 1)) ρ 2 ≠ 0)
    (k l : (Fin 3 × Fin 3) ⊕ Fin 2) :
    cexp T tr 2 (star (thirdWord (tr (e 1)) ρ e f k) * thirdWord (tr (e 1)) ρ e f l) =
      if k = l then thirdWeight (tr (e 1)) ρ k • secondAtom e f (rightAtom k) else 0 := by
  have ha := secondAtom_mem_level h hs
  have hmem : ∀ k, thirdWord (tr (e 1)) ρ e f k ∈ T 3 := fun k =>
    (mem_relativeCommutant_iff.1 (thirdWord_mem h hs k)).1
  have hEf : cexp T tr 2 (f 2) = ρ 1 • (1 : B) :=
    cexp_eq h (hs.projection 1).mem ((T 2).smul_mem (one_mem _) _) fun z hz => by
      rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← hs.tr_mul h 1 hz,
        h.tr_mul_comm 3 (f 2) (hs.projection 1).mem z (h.mono 2 hz)]
  have hEg : cexp T tr 2 (secondAtom e f 2 * f 2) = ρ 1 • secondAtom e f 2 := by
    rw [cexp_mul_left h (ha 2) (hs.projection 1).mem, hEf, mul_smul_comm, mul_one]
  have hzero : cexp T tr 2 (0 : B) = 0 :=
    cexp_eq h (zero_mem _) (zero_mem _) fun z _ => rfl
  have hE : ∀ x y : B, x ∈ T 2 → y ∈ T 2 →
      cexp T tr 2 (x * e 2 * y) = tr (e 1) • (x * y) := fun x y hx hy => cexp_mul_e_mul h hx hy
  have huv : ∀ i j p, star (thirdWord (tr (e 1)) ρ e f (.inl (i, j))) *
      thirdWord (tr (e 1)) ρ e f (.inr p) = 0 := fun i j p => by
    rw [star_thirdWord_inl h hs, mul_assoc (secondAtom e f j), mul_assoc (secondAtom e f j),
      (exceptionalWord_relations h hs hw p i).2.2, mul_zero]
  rcases k with ⟨i, j⟩ | k <;> rcases l with ⟨i', j'⟩ | l
  · have hprod : star (thirdWord (tr (e 1)) ρ e f (.inl (i, j))) *
        thirdWord (tr (e 1)) ρ e f (.inl (i', j')) = if i = i' then secondWeight (tr (e 1)) ρ i •
          (secondAtom e f j * e 2 * secondAtom e f j') else 0 := by
      rw [star_thirdWord_inl h hs]
      show _ * (secondAtom e f i' * e 2 * secondAtom e f j') = _
      rw [show secondAtom e f j * e 2 * secondAtom e f i * (secondAtom e f i' * e 2 *
          secondAtom e f j') = secondAtom e f j * (e 2 * (secondAtom e f i * secondAtom e f i') *
            e 2) * secondAtom e f j' by simp only [mul_assoc], secondAtom_mul h hs]
      split_ifs with hi
      · rw [e_secondAtom_e h hs, mul_smul_comm, smul_mul_assoc]
      · simp
    rw [hprod]
    by_cases hi : i = i'
    · subst hi
      rw [if_pos rfl, cexp_smul h _ (mul_mem (mul_mem (h.mono 2 (ha j)) (h.e_mem 1))
        (h.mono 2 (ha j'))), hE _ _ (ha j) (ha j'), secondAtom_mul h hs]
      by_cases hj : j = j'
      · subst hj
        simp [thirdWeight, rightAtom, smul_smul]
      · simp [hj]
    · simp [hi, hzero]
  · simp [huv, hzero]
  · rw [← star_star (thirdWord (tr (e 1)) ρ e f (.inl (i', j'))), ← star_mul, huv, star_zero,
      hzero, if_neg (by simp)]
  · obtain ⟨hks, hkk, -⟩ := exceptionalWord_relations h hs hw k 0
    rw [hks]
    by_cases hkl : k = l
    · subst hkl
      rw [hkk, if_pos rfl]
      fin_cases k
      · simp only [thirdWord, thirdWeight, rightAtom, Sum.elim_inr, Fin.mk_zero,
          Matrix.cons_val_zero]
        rw [mul_sub, mul_one, sub_eq_add_neg, ← neg_one_smul ℂ (_ * f 2),
          cexp_add h (h.mono 2 (ha 2)) ((T 3).smul_mem (mul_mem (h.mono 2 (ha 2))
            (hs.projection 1).mem) _), cexp_of_mem h (ha 2), cexp_smul h _ (mul_mem
            (h.mono 2 (ha 2)) (hs.projection 1).mem), hEg]
        module
      · simp only [thirdWord, thirdWeight, rightAtom, Sum.elim_inr, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        have hm : secondAtom e f 2 * e 2 * secondAtom e f 2 ∈ T 3 :=
          mul_mem (mul_mem (h.mono 2 (ha 2)) (h.e_mem 1)) (h.mono 2 (ha 2))
        rw [sub_eq_add_neg, ← neg_smul, cexp_add h (mul_mem (h.mono 2 (ha 2))
            (hs.projection 1).mem) ((T 3).smul_mem hm _), cexp_smul h _ hm, hEg,
          hE _ _ (ha 2) (ha 2), secondAtom_mul h hs, if_pos rfl]
        module
    · have h01 := exceptionalWord_mul_eq_zero h hs
      obtain ⟨h0s, -, -⟩ := exceptionalWord_relations h hs hw 0 0
      obtain ⟨h1s, -, -⟩ := exceptionalWord_relations h hs hw 1 0
      have h10 := congrArg star h01
      rw [star_mul, h0s, h1s, star_zero] at h10
      rw [if_neg (by simpa using hkl)]
      fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | simp_all

end FarTopology.Subfactor
