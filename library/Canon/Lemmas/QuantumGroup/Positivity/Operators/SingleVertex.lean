/-
The word with one letter: copies of the object of a divided power.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.SymmetricFree
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Graded
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Shift
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Words with one letter

For a weight supported at one vertex the entry product is `1`, every map linear over the
symmetric polynomials is an operator, and a homogeneous basis of the polynomials over the
symmetric ones splits the identity into `n!` shifts of one idempotent.  The generating function of
the shifts is, up to a power of `q`, the quantum factorial.

## Main results

* `QuantumGroup.PositivityRoute.prod_geom_sum_eq_qFactorial`
* `QuantumGroup.PositivityRoute.exists_singleVertex_splitting`
-/

open MvPolynomial

namespace QuantumGroup

namespace PositivityRoute

/-- The generating function of the staircase, in `v²`, is a quantum factorial up to a power
of `v`. -/
theorem prod_geom_sum_eq_qFactorial {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ) :
    ∏ j ∈ Finset.range n, ∑ t ∈ Finset.range (j + 1), ((v : R) ^ 2) ^ t =
      (v : R) ^ n.choose 2 * qFactorial v n := by
  induction n with
  | zero => simp [qFactorial]
  | succ n ih =>
    have h : ∑ t ∈ Finset.range (n + 1), ((v : R) ^ 2) ^ t =
        (v : R) ^ n * qInt v ((n : ℤ) + 1) := by
      have h3 := qInt_natCast v (n + 1)
      push_cast at h3
      rw [h3, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun t ht => ?_
      have := Finset.mem_range.1 ht
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 2
      push_cast
      omega
    rw [Finset.prod_range_succ, ih, h, qFactorial_succ, Nat.choose_succ_succ' n 1,
      Nat.choose_one_right, pow_add]
    ring

/-- A polynomial homogeneous of an integer degree is zero or homogeneous of that natural
degree. -/
theorem eq_zero_or_isHomogeneous {R σ : Type*} [CommRing R] {f : MvPolynomial σ R} {m : ℤ}
    (h : IsWeightedHomogeneous (1 : σ → ℤ) f m) :
    f = 0 ∨ ∃ l : ℕ, (l : ℤ) = m ∧ f.IsHomogeneous l := by
  rw [or_iff_not_imp_left]
  intro hf
  obtain ⟨d, hd⟩ := ne_zero_iff.1 hf
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (1 : σ → ℤ) d = (Finsupp.weight (1 : σ → ℕ) d : ℕ) :=
    fun d => by simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine ⟨Finsupp.weight (1 : σ → ℕ) d, by rw [← hw]; exact h hd, fun e he => ?_⟩
  have := (h he).trans (h hd).symm
  rw [hw, hw] at this
  exact_mod_cast this

/-- A natural degree is an integer degree. -/
theorem isWeightedHomogeneous_of_isHomogeneous {R σ : Type*} [CommRing R] {f : MvPolynomial σ R}
    {l : ℕ} (h : f.IsHomogeneous l) : IsWeightedHomogeneous (1 : σ → ℤ) f l := fun d hd => by
  rw [← h hd]
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

/-- A map that shifts the polynomial degree has the corresponding degree in `q`. -/
theorem mem_shiftMaps_of_shiftsDegree (w w' : Word ν) {f : Module.End ℝ (Pol ν)} {m : ℤ}
    (hf : ShiftsDegree f m) : f ∈ shiftMaps C ν w w' (operatorDegree C ν w w' m) := by
  intro k p hp
  rcases hf k p hp with h | ⟨l, hl, h⟩
  · rw [h]; exact zero_mem _
  · refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem ?_ h)
    rw [hl, add_sub_cancel_left]

/-- For a weight supported at one vertex the entry product is `1`. -/
theorem entryProduct_eq_one {i : I} (hν : ∀ k, k ≠ i → ν k = 0) (w : Word ν)
    (t : Polynomial (Pol ν)) : entryProduct C ν w t = 1 := by
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_
  by_cases ha : a = i
  · by_cases hb : b = i
    · rw [ha, hb, arrows, if_neg (lt_irrefl i), pow_zero]
    · rw [Finset.prod_eq_one fun r _ => ?_, one_pow]
      exact Finset.prod_eq_one fun s _ => absurd s.2 (by simp [hν b hb])
  · rw [Finset.prod_eq_one fun r _ => absurd r.2 (by simp [hν a ha]), one_pow]

/-- For a weight supported at one vertex every map linear over the symmetric polynomials is an
operator. -/
theorem mem_operators_of_singleVertex {i : I} (hν : ∀ k, k ≠ i → ν k = 0) (w w' : Word ν)
    {f : Module.End ℝ (Pol ν)} (hf : ∀ s ∈ symmetricPart ν, ∀ p, f (s * p) = s * f p) :
    f ∈ operators C ν w w' := by
  have hrel : ∀ u : Word ν, relation C ν u = Polynomial.X := fun u => by
    rw [relation, entryProduct_eq_one C hν, mul_one]
  let G : Polynomial (Pol ν) →ₗ[ℝ] Module' C ν w' :=
    (((Ideal.Quotient.mkₐ ℝ (Ideal.span {relation C ν w'})).toLinearMap.comp
      (Polynomial.CAlgHom (R := ℝ) (A := Pol ν)).toLinearMap).comp f).comp
        ((Polynomial.lcoeff (Pol ν) 0).restrictScalars ℝ)
  have hG : ∀ g, G g = Ideal.Quotient.mk _ (Polynomial.C (f (g.coeff 0))) := fun _ => rfl
  have hker : (Ideal.span {relation C ν w}).restrictScalars ℝ ≤ LinearMap.ker G := by
    intro g hg
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton, hrel] at hg
    rw [LinearMap.mem_ker, hG, Polynomial.X_dvd_iff.1 hg, map_zero, map_zero, map_zero]
  refine ⟨(Submodule.liftQ _ G hker).comp
    (Submodule.Quotient.restrictScalarsEquiv ℝ _).symm.toLinearMap, ?_, ?_,
    fun g => ⟨Polynomial.C (f (g.coeff 0)), rfl, Polynomial.coeff_C_zero⟩⟩
  · intro m
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
    change G (Polynomial.X * g) = _ * G g
    rw [hG, hG, ← map_mul, Polynomial.coeff_X_mul_zero, map_zero, map_zero, map_zero, eq_comm,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hrel]
    exact dvd_mul_right _ _
  · intro s hs m
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
    change G (Polynomial.C s * g) = _ * G g
    rw [hG, hG, ← map_mul, ← map_mul, Polynomial.coeff_C_mul, hf s hs]

/-- For a weight `n` at one vertex the identity of a word is the sum over an index set of size
`n!` of composites through one idempotent of degree `0`; the generating function of the degrees
is `∏ (1 + q + ⋯ + q ^ j)`, up to the degree of the idempotent's own index. -/
theorem exists_singleVertex_splitting {i : I} (hν : ∀ k, k ≠ i → ν k = 0) (w : Word ν) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (d : ι → ℕ) (d₀ : ℕ)
      (e : Module.End ℝ (Pol ν)) (a b : ι → Module.End ℝ (Pol ν)),
      e ∈ gradedOperators C ν w w 0 ∧ e * e = e ∧
      (∀ j, a j ∈ gradedOperators C ν w w (2 * ((d j : ℤ) - d₀))) ∧
      (∀ j, b j ∈ gradedOperators C ν w w (2 * ((d₀ : ℤ) - d j))) ∧
      (∀ j, a j * e = a j ∧ e * b j = b j) ∧
      (∀ j j', b j * a j' = if j = j' then e else 0) ∧ ∑ j, a j * b j = 1 ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ d j = ∏ j ∈ Finset.range (ν i), ∑ t ∈ Finset.range (j + 1), q ^ t := by
  classical
  obtain ⟨ι, _, _, U, d, c, h1, h2, h3, h4, h5, h6, h7⟩ := exists_symmetric_basis ν
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    have := h1 1
    rw [Fintype.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨j₀⟩ := hne
  let M : ι → ι → Module.End ℝ (Pol ν) := fun j j' => LinearMap.mulLeft ℝ (U j) * c j'
  have hM : ∀ j j' f, M j j' f = U j * c j' f := fun _ _ _ => rfl
  have hcU : ∀ j j' k f, c j (U k * c j' f) = if j = k then c j' f else 0 := fun j j' k f => by
    rw [mul_comm, h4 j _ (h3 j' f), h2]; split_ifs <;> simp
  have hMM : ∀ j j' k k', M j j' * M k k' = if j' = k then M j k' else 0 := fun j j' k k' =>
    LinearMap.ext fun f => by
      rw [Module.End.mul_apply, hM, hM, hcU]
      split_ifs <;> simp [hM]
  have hop : ∀ j j', M j j' ∈ gradedOperators C ν w w (2 * ((d j : ℤ) - d j')) := fun j j' => by
    refine ⟨mem_operators_of_singleVertex C hν w w fun s hs p => ?_, ?_⟩
    · rw [hM, hM, h4 j' s hs, mul_left_comm]
    · rw [show 2 * ((d j : ℤ) - d j') = operatorDegree C ν w w ((d j : ℤ) - d j') by
        rw [operatorDegree, entryProduct_eq_one C hν]; simp]
      refine mem_shiftMaps_of_shiftsDegree C w w fun k f hf => ?_
      have := (h5 j).mul (h6 j' f k (isWeightedHomogeneous_of_isHomogeneous hf))
      rw [← hM] at this
      rcases eq_zero_or_isHomogeneous this with h | ⟨l, hl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, by rw [hl]; ring, h⟩
  refine ⟨ι, inferInstance, inferInstance, d, d j₀, M j₀ j₀, fun j => M j j₀, fun j => M j₀ j,
    ?_, ?_, fun j => hop j j₀, fun j => hop j₀ j, fun j => ⟨?_, ?_⟩, fun j j' => ?_, ?_,
    fun S _ q => ?_⟩
  · simpa using hop j₀ j₀
  · rw [hMM, if_pos rfl]
  · rw [hMM, if_pos rfl]
  · rw [hMM, if_pos rfl]
  · rw [hMM]
  · refine LinearMap.ext fun f => ?_
    simp only [hMM, if_pos, LinearMap.sum_apply, hM, Module.End.one_apply, h1]
  · rw [h7 S q, Finset.prod_eq_single i (fun k _ hk => by simp [hν k hk]) (by simp)]

end PositivityRoute

end QuantumGroup
