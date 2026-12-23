import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.KoszulMaps

/-!
# The image of the top vector in low degree

Between Koszul factorizations without internal variables, the source with regular second column
without constant terms, a cycle whose image of the top vector can only have constants is up to
homotopy these constants: they are any cycle modulo the ideal of the column, they vanish on null
maps of low degree, and a cycle where they vanish is null-homotopic by a homogeneous map.

## Main results

* `exists_homotopy_of_constants`, `constants_eq_zero_of_homotopy`: null maps are those without
  constants at the top;
* `exists_map_of_constants`, `differential_top_mem`: the constants are the cycles modulo the ideal.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

variable {ι σ : Type}

/-- The rational constant term of a polynomial in both kinds of variables. -/
def constantTerm : MvPolynomial ι (MvPolynomial σ ℚ) →+* ℚ :=
  (constantCoeff (R := ℚ) (σ := σ)).comp constantCoeff

lemma constantTerm_C_C (c : ℚ) :
    constantTerm (C (C c) : MvPolynomial ι (MvPolynomial σ ℚ)) = c := by
  simp [constantTerm]

lemma constantTerm_eq_coeff (r : MvPolynomial ι (MvPolynomial σ ℚ)) :
    constantTerm r = (r.coeff 0).coeff 0 := rfl

/-- A polynomial of degree at most zero is its constant term. -/
lemma HasTotalDegree.eq_constant {r : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hr : HasTotalDegree r d) (hd : d ≤ 0) : r = C (C (constantTerm r)) := by
  classical
  refine MvPolynomial.ext _ _ fun a => MvPolynomial.ext _ _ fun c => ?_
  by_cases h : a = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [constantTerm_eq_coeff]
  · have hz : (r.coeff a).coeff c = 0 := by
      by_contra h0
      have := hr a c h0
      have hac : a.degree = 0 ∧ c.degree = 0 := by omega
      exact h ⟨(Finsupp.degree_eq_zero_iff a).1 hac.1, (Finsupp.degree_eq_zero_iff c).1 hac.2⟩
    rw [hz, coeff_C]
    split_ifs with ha
    · rw [coeff_C, if_neg fun hc => h ⟨ha.symm, hc.symm⟩]
    · rw [coeff_zero]

/-- Nothing constant is a combination of entries without constant term. -/
lemma constantTerm_eq_zero {m : ℕ} {b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)}
    (hb : ∀ i, constantTerm (b i) = 0) {r : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hr : r ∈ Ideal.span (Set.range b)) : constantTerm r = 0 :=
  (Ideal.span_le (I := RingHom.ker (constantTerm (ι := ι) (σ := σ)))).2
    (by rintro _ ⟨i, rfl⟩; exact hb i) hr

/-- The degree of a set of rows. -/
abbrev rowsDegree {m : ℕ} (offset : ℤ) (shift : Fin m → ℤ) (S : Finset (Fin m)) : ℤ :=
  offset + ∑ i ∈ S, shift i

section ShiftPart

variable {M N : GradedFreeModule σ}

/-- Taking the part of one shift respects a sign. -/
lemma shiftPart_neg_one_pow_smul (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (j : ℕ) (k : ℤ)
    (p : ZMod 2) : shiftPart ((-1 : MvPolynomial σ ℚ) ^ j • f) k p =
      (-1 : MvPolynomial σ ℚ) ^ j • shiftPart f k p := by
  refine ext_repr fun x y e => ?_
  rw [show (-1 : MvPolynomial σ ℚ) ^ j = C ((-1 : ℚ) ^ j) by rw [map_pow, map_neg, map_one]]
  simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, repr_shiftPart,
    coeff_C_mul, coeff_shiftEntry]
  split_ifs <;> simp

end ShiftPart

/-- A coordinate of the image of the vector of a set of rows. -/
lemma repr_apply_basis {m m' : ℕ} (deg : Finset (Fin m) → ℤ) (deg' : Finset (Fin m') → ℤ)
    (f : RowMap ι σ m m') (S : Finset (Fin m))
    (T : Finset (Fin m')) :
    (koszulModule ι σ deg').basis.repr (f ((koszulModule ι σ deg).basis ⟨S, 0⟩)) ⟨T, 0⟩ =
      (f (Pi.single S 1) T).coeff 0 := by
  refine (repr_koszulModule deg' _ T 0).trans (congrArg (fun v : RowVector ι σ m' => (v T).coeff 0)
    (congrArg f ?_))
  refine (basis_koszulModule deg S 0).trans ?_
  rw [monomial_zero', C_1]

/-- The Koszul differential has degree `n + 1` and is odd. -/
lemma isHomogeneousMap_externalDifferential {n m : ℕ} {w : MvPolynomial σ ℚ}
    {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)} {shift : Fin m → ℤ}
    (hw : ∑ i, a i * b i = C w) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)) (offset : ℤ) :
    IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset shift)) (externalDifferential a b) (n + 1) 1 :=
  (koszulFactorization a b shift offset hw ha hb).differential_isHomogeneous

variable [IsEmpty ι] {n m m' : ℕ} {w : MvPolynomial σ ℚ}
  {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)} {shift : Fin m → ℤ} {offset : ℤ}
  (hw : ∑ i, a i * b i = C w) (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
  (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i))
  {a' b' : Fin m' → MvPolynomial ι (MvPolynomial σ ℚ)} {shift' : Fin m' → ℤ} {offset' : ℤ}
  (hw' : ∑ i, a' i * b' i = C w) (ha' : ∀ i, HasTotalDegree (a' i) (n + 1 - shift' i))
  (hb' : ∀ i, HasTotalDegree (b' i) (n + 1 + shift' i))
  {k : ℤ} {p : ZMod 2}

/-- The entries of a homogeneous map have its parity and its degree. -/
lemma isHomogeneousMap_entry {f : RowMap ι σ m m'}
    (hf : IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) f k p) :
    HasRowParity f p ∧ ∀ S T, HasTotalDegree (f (Pi.single S 1) T)
      (offset + ∑ i ∈ S, shift i + k - (offset' + ∑ i ∈ T, shift' i)) := by
  have key : ∀ S T e, ((f (Pi.single S 1) T).coeff 0).coeff e ≠ 0 →
      (T.card : ZMod 2) = S.card + p ∧
        2 * (e.degree : ℤ) + (offset' + ∑ i ∈ T, shift' i + 2 * ((0 : ι →₀ ℕ).degree : ℤ)) =
          offset + ∑ i ∈ S, shift i + 2 * ((0 : ι →₀ ℕ).degree : ℤ) + k := by
    intro S T e he
    refine hf ⟨S, 0⟩ ⟨T, 0⟩ e fun h0 => he ?_
    exact (congrArg (fun r => coeff e r) (repr_apply_basis _ _ f S T)).symm.trans h0
  refine ⟨fun S T h => ?_, fun S T x e he => ?_⟩
  · obtain ⟨c, hc⟩ := exists_coeff_ne_zero h
    obtain ⟨e, he⟩ := exists_coeff_ne_zero hc
    exact (key S T e (by rwa [Subsingleton.elim c 0] at he)).1
  · have := (key S T e (by rwa [Subsingleton.elim x 0] at he)).2
    simp only [map_zero, Nat.cast_zero, mul_zero, add_zero, Subsingleton.elim x 0] at this ⊢
    omega

/-- The constants of the image of the top vector. -/
def topConstants (f : RowMap ι σ m m')
    (T : Finset (Fin m')) : ℚ :=
  constantTerm (f (Pi.single Finset.univ 1) T)

/-- Where the image of the top vector can only have constants it is its constants. -/
lemma top_eq_constants {f : RowMap ι σ m m'}
    (hf : IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) f k p)
    (hlow : ∀ T : Finset (Fin m'), (T.card : ZMod 2) = m + p →
      offset + ∑ i, shift i + k ≤ offset' + ∑ i ∈ T, shift' i) :
    f (Pi.single Finset.univ 1) = fun T => C (C (topConstants f T)) := by
  funext T
  by_cases hT : f (Pi.single Finset.univ 1) T = 0
  · simp [topConstants, hT]
  · obtain ⟨hp, hd⟩ := isHomogeneousMap_entry hf
    refine (hd Finset.univ T).eq_constant ?_
    have := hlow T (by simpa using hp _ _ hT)
    omega

variable (hreg : IsRegularColumn b)

include hw ha hb hw' ha' hb' hreg in
/-- A cycle of low degree without constants at the top is null-homotopic. -/
theorem exists_homotopy_of_constants {f : RowMap ι σ m m'}
    (hf : IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) f k p)
    (hlow : ∀ T : Finset (Fin m'), (T.card : ZMod 2) = m + p →
      offset + ∑ i, shift i + k ≤ offset' + ∑ i ∈ T, shift' i)
    (hc : externalDifferential a' b' ∘ₗ f =
      (-1 : MvPolynomial σ ℚ) ^ p.val • (f ∘ₗ externalDifferential a b))
    (h0 : topConstants f = 0) :
    ∃ h : RowMap ι σ m m',
      IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) h
        (k - (n + 1)) (p + 1) ∧
      f = externalDifferential a' b' ∘ₗ h +
        (-1 : MvPolynomial σ ℚ) ^ p.val • (h ∘ₗ externalDifferential a b) := by
  obtain ⟨h, he⟩ := exists_homotopy_of_top (a := a) (b := b) (a' := a') (b' := b') hreg
    (hw.trans hw'.symm) (isHomogeneousMap_entry hf).1 hc fun T => by
      rw [top_eq_constants hf hlow, h0]
      simp
  refine ⟨shiftPart (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) h
    (k - (n + 1)) (p + 1), isHomogeneousMap_shiftPart _ _ _, ?_⟩
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have key := congrArg
    (fun g => shiftPart (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) g k p) he
  have h₁ := shiftPart_comp_left (M := koszulModule ι σ (rowsDegree offset shift)) h
    (isHomogeneousMap_externalDifferential hw' ha' hb' offset') (k - (n + 1)) (p + 1)
  rw [sub_add_cancel, add_assoc, h2, add_zero] at h₁
  have h₂ := shiftPart_comp_right (P := koszulModule ι σ (rowsDegree offset' shift'))
    (isHomogeneousMap_externalDifferential hw ha hb offset) h
    (k - (n + 1)) (p + 1)
  rw [add_sub_cancel, add_comm (1 : ZMod 2), add_assoc, h2, add_zero] at h₂
  refine (IsHomogeneousMap.shiftPart_eq hf).symm.trans (key.trans ?_)
  exact (shiftPart_add _ _ _ _).trans (congrArg₂ (· + ·) h₁
    ((shiftPart_neg_one_pow_smul _ _ _ _).trans (congrArg _ h₂)))

variable (hb0 : ∀ i, constantTerm (b i) = 0)

/-- The image of the top vector under the differential lies in the ideal of the column. -/
lemma apply_differential_top_mem (g : RowMap ι σ m m')
    (T : Finset (Fin m')) :
    g (externalDifferential a b (Pi.single Finset.univ 1)) T ∈ Ideal.span (Set.range b) := by
  show g (koszulDifferential a b (Pi.single Finset.univ 1)) T ∈ _
  rw [koszulDifferential_single, map_sum, Finset.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [if_pos (Finset.mem_univ i), apply_single]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

include hb0 in
/-- A homotopy of degree too low to reach the top leaves no constants there. -/
theorem constants_eq_zero_of_homotopy {f h : RowMap ι σ m m'}
    (hh : IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) h
      (k - (n + 1)) (p + 1))
    (hlow : ∀ T : Finset (Fin m'), (T.card : ZMod 2) = m + (p + 1) →
      offset + ∑ i, shift i + (k - (n + 1)) < offset' + ∑ i ∈ T, shift' i)
    (he : f = externalDifferential a' b' ∘ₗ h +
      (-1 : MvPolynomial σ ℚ) ^ p.val • (h ∘ₗ externalDifferential a b)) :
    topConstants f = 0 := by
  have h0 : h (Pi.single Finset.univ 1) = 0 := funext fun T => by
    by_contra hT
    obtain ⟨hp, hd⟩ := isHomogeneousMap_entry hh
    obtain ⟨c, hc⟩ := exists_coeff_ne_zero hT
    obtain ⟨e, hce⟩ := exists_coeff_ne_zero hc
    have := hd _ _ c e hce
    have := hlow T (by simpa using hp _ _ hT)
    omega
  funext T
  show constantTerm (f (Pi.single Finset.univ 1) T) = 0
  simp only [he, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, Pi.add_apply,
    Pi.smul_apply, h0, smul_eq_C_mul, map_add, map_mul,
    constantTerm_eq_zero hb0 (apply_differential_top_mem h T)]
  simp

/-- The constants at the top of a cycle form a cycle modulo the ideal. -/
theorem differential_top_mem {f : RowMap ι σ m m'}
    (hf : IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) f k p)
    (hlow : ∀ T : Finset (Fin m'), (T.card : ZMod 2) = m + p →
      offset + ∑ i, shift i + k ≤ offset' + ∑ i ∈ T, shift' i)
    (hc : externalDifferential a' b' ∘ₗ f =
      (-1 : MvPolynomial σ ℚ) ^ p.val • (f ∘ₗ externalDifferential a b))
    (T : Finset (Fin m')) :
    koszulDifferential a' b' (fun T => C (C (topConstants f T))) T ∈
      Ideal.span (Set.range b) := by
  rw [← top_eq_constants hf hlow]
  have h := congrFun (LinearMap.congr_fun hc (Pi.single Finset.univ 1)) T
  change koszulDifferential a' b' (f (Pi.single Finset.univ 1)) T =
    (-1 : MvPolynomial σ ℚ) ^ p.val • f (externalDifferential a b (Pi.single Finset.univ 1)) T at h
  rw [h, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (apply_differential_top_mem f T)

include hw ha hb hw' ha' hb' hreg hb0 in
/-- Constants in the right degree that form a cycle modulo the ideal are those of a cycle. -/
theorem exists_map_of_constants (c : Finset (Fin m') → ℚ)
    (hc : ∀ T, c T ≠ 0 → (T.card : ZMod 2) = m + p ∧
      offset + ∑ i, shift i + k = offset' + ∑ i ∈ T, shift' i)
    (hd : ∀ T, koszulDifferential a' b' (fun T => C (C (c T))) T ∈ Ideal.span (Set.range b)) :
    ∃ f : RowMap ι σ m m',
      IsHomogeneousMap (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) f k p ∧
      externalDifferential a' b' ∘ₗ f =
        (-1 : MvPolynomial σ ℚ) ^ p.val • (f ∘ₗ externalDifferential a b) ∧
      topConstants f = c := by
  obtain ⟨f, -, hfc, hft⟩ := exists_map_of_top (a := a) (b := b) (a' := a') (b' := b') (p := p) hreg
    (hw.trans hw'.symm) (fun T => C (C (c T)))
    (fun T hT => (hc T fun h => hT (by simp [h])).1) hd
  refine ⟨shiftPart (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) f k p,
    isHomogeneousMap_shiftPart _ _ _, ?_, funext fun T => ?_⟩
  · have h := congrArg (fun g => shiftPart (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) g (k + (n + 1)) (p + 1)) hfc
    have h₁ := shiftPart_comp_left (M := koszulModule ι σ (rowsDegree offset shift)) f
      (isHomogeneousMap_externalDifferential hw' ha' hb' offset') k p
    have h₂ := shiftPart_comp_right (P := koszulModule ι σ (rowsDegree offset' shift'))
      (isHomogeneousMap_externalDifferential hw ha hb offset) f k p
    rw [add_comm ((n : ℤ) + 1) k, add_comm (1 : ZMod 2) p] at h₂
    have h₃ := shiftPart_neg_one_pow_smul (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) (f ∘ₗ externalDifferential a b)
      p.val (k + (n + 1)) (p + 1)
    exact h₁.symm.trans (h.trans (h₃.trans (congrArg _ h₂)))
  · have h0 : constantTerm (f (Pi.single Finset.univ 1) T) = c T := by
      have := constantTerm_eq_zero hb0 (hft T)
      rwa [map_sub, constantTerm_C_C, sub_eq_zero] at this
    refine ((congrArg (fun r => coeff (0 : σ →₀ ℕ) r) (repr_apply_basis
      (fun S => offset + ∑ i ∈ S, shift i) (fun T => offset' + ∑ i ∈ T, shift' i) _
      Finset.univ T)).symm.trans ((congrArg (fun r => coeff (0 : σ →₀ ℕ) r)
        (repr_shiftPart (M := koszulModule ι σ (rowsDegree offset shift))
      (N := koszulModule ι σ (rowsDegree offset' shift')) f k p
          ⟨Finset.univ, 0⟩ ⟨T, 0⟩)).trans ((coeff_shiftEntry _ _ _ _ _ _).trans ?_)))
    change (if (T.card : ZMod 2) = ((Finset.univ : Finset (Fin m)).card : ZMod 2) + p ∧
      2 * ((0 : σ →₀ ℕ).degree : ℤ) + (offset' + ∑ i ∈ T, shift' i + 2 * ((0 : ι →₀ ℕ).degree : ℤ))
        = offset + ∑ i, shift i + 2 * ((0 : ι →₀ ℕ).degree : ℤ) + k then
      ((koszulModule ι σ (fun T => offset' + ∑ i ∈ T, shift' i)).basis.repr
        (f ((koszulModule ι σ (fun S => offset + ∑ i ∈ S, shift i)).basis ⟨Finset.univ, 0⟩))
        ⟨T, 0⟩).coeff 0 else 0) = c T
    rw [repr_apply_basis]
    simp only [map_zero, Nat.cast_zero, mul_zero, zero_add, add_zero, Finset.card_univ,
      Fintype.card_fin]
    split_ifs with hcond
    · exact h0
    · by_contra hne
      obtain ⟨h₁, h₂⟩ := hc T (Ne.symm hne)
      exact hcond ⟨h₁, h₂.symm⟩

end Canon.LinkHomology.KhovanovRozansky

end
