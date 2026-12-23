/-
The commuting Cartan generators on modules on which `c^{1/2}` is the identity.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.QuantumGroup.QuantumAffineModule

/-!
# The Cartan generators on type 1 modules

On a module over the quantum affine algebra on which `c^{1/2}` is the identity the `k_i^{±1}`
and the `h_{i,r}` commute, so the `φ^±_{i,n}` commute with them and with each other.

## Main statements

* `QuantumAffine.commute_lsmul_k_phi`, `QuantumAffine.commute_lsmul_phi_phi`.
-/

namespace QuantumGroup

namespace QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- The exponential coefficients of elements of a subalgebra lie in it. -/
theorem expCoeff_mem {A : Type*} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A) {a : ℕ → A}
    (ha : ∀ m, a m ∈ S) (n : ℕ) : expCoeff a n ∈ S := by
  refine sum_mem fun l _ => S.smul_mem ?_ _
  clear ‹l ∈ _›
  induction l generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    exacts [one_mem S, zero_mem S]
  | succ l ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine sum_mem fun p _ => mul_mem (ih p.1) ?_
    rw [PowerSeries.coeff_mk]
    split_ifs
    exacts [zero_mem S, ha _]

/-- The free `φ^s_{i,n}` is a polynomial in the Cartan generators. -/
theorem freePhi_mem_adjoin (s : ℤˣ) (i : I) (n : ℤ) :
    freePhi C q s i n ∈ Algebra.adjoin ℂ
      (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
        Set.range (fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)) := by
  unfold freePhi
  split_ifs
  · refine mul_mem (Algebra.subset_adjoin (.inl ⟨(s, i), rfl⟩)) (expCoeff_mem _ (fun m => ?_) _)
    split_ifs
    exacts [zero_mem _, Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨(i, _), rfl⟩)) _]
  · exact zero_mem _

/-- `k_i` commutes with `h_{j,r}`. -/
theorem k_mul_h_comm (i j : I) (r : {r : ℤ // r ≠ 0}) :
    k C q 1 i * h C q j r = h C q j r * k C q 1 i := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK 1 i * freeH j r)
    (v := freeH j r * freeK 1 i) (.inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, rfl, rfl⟩)
  rwa [map_mul, map_mul] at this

/-- An element that commutes with `k_i` commutes with `k_i^s`. -/
theorem commute_k_of_commute {a : QuantumAffine C q} {i : I} (ha : Commute (k C q 1 i) a)
    (s : ℤˣ) : Commute (k C q s i) a := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ha
  · exact (Commute.units_inv_left (u := kUnit C q i) ha)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

omit [Module ℂ V] [IsScalarTower ℂ (QuantumAffine C q) V] in
/-- If `c^{1/2}` acts as the identity, so does each of its integer powers. -/
theorem cHalfPow_smul (hc : ∀ v : V, cHalf C q 1 • v = v) (n : ℤ) (v : V) :
    cHalfPow C q n • v = v := by
  have hneg : ∀ v : V, cHalf C q (-1) • v = v := fun v => by
    have h := mk_eq_of_rel (C := C) (q := q) (u := freeC (-1) * freeC (- -1)) (v := 1)
      (.inl ⟨-1, rfl, rfl⟩)
    rw [neg_neg, map_mul, map_one] at h
    conv_lhs => rw [← hc v, ← mul_smul, show cHalf C q (-1) * cHalf C q 1 = 1 from h, one_smul]
  have hpow : ∀ (a : QuantumAffine C q), (∀ v : V, a • v = v) → ∀ (m : ℕ) (v : V), a ^ m • v = v :=
    fun a ha m => by
      induction m with
      | zero => simp
      | succ m ih => intro v; rw [pow_succ, mul_smul, ha, ih]
  unfold cHalfPow freeCPow
  split_ifs <;> rw [map_pow]
  exacts [hpow _ hc _ v, hpow _ hneg _ v]

/-- The `h_{i,r}` commute on a module on which `c^{1/2}` is the identity. -/
theorem h_smul_comm (hc : ∀ v : V, cHalf C q 1 • v = v) (i j : I) (r t : {r : ℤ // r ≠ 0})
    (v : V) : h C q i r • h C q j t • v = h C q j t • h C q i r • v := by
  have := congrArg (· • v) (mk_eq_of_rel (C := C) (q := q)
    (u := freeH i r * freeH j t - freeH j t * freeH i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, t, rfl, rfl⟩))
  rw [← mul_smul, ← mul_smul, ← sub_eq_zero, ← sub_smul]
  simp only [map_sub, map_mul] at this
  refine this.trans ?_
  split_ifs
  · rw [map_smul, map_sub, smul_assoc, sub_smul]
    simp only [← cHalfPow.eq_1, cHalfPow_smul hc, sub_self, smul_zero]
  · simp

/-- The images of the Cartan generators in the endomorphisms of a module on which `c^{1/2}` is
the identity commute, and with them everything they generate. -/
theorem commute_lsmul_of_mem_adjoin (hc : ∀ v : V, cHalf C q 1 • v = v)
    {a b : FreeAlgebra ℂ (Gen I)}
    (ha : a ∈ Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
      Set.range (fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)))
    (hb : b ∈ Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
      Set.range (fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2))) :
    Commute ((Algebra.lsmul ℂ ℂ V).comp (mk C q) a) ((Algebra.lsmul ℂ ℂ V).comp (mk C q) b) := by
  set ρ := (Algebra.lsmul ℂ ℂ V).comp (mk C q)
  set S := Set.range (fun p : ℤˣ × I => (freeK p.1 p.2 : FreeAlgebra ℂ (Gen I))) ∪
      Set.range (fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)
  have hkk : ∀ s t i j, Commute (ρ (freeK s i)) (ρ (freeK t j)) := fun s t i j =>
    (commute_k_of_commute (commute_k_of_commute (k_mul_k_comm j i) t).symm s).map
      (Algebra.lsmul ℂ ℂ V)
  have hkh : ∀ s i j r, Commute (ρ (freeK s i)) (ρ (freeH j r)) := fun s i j r =>
    (commute_k_of_commute (k_mul_h_comm i j r) s).map (Algebra.lsmul ℂ ℂ V)
  have hgen : ∀ x ∈ S, ∀ y ∈ S, Commute (ρ x) (ρ y) := by
    rintro _ (⟨⟨s, i⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) _ (⟨⟨t, j⟩, rfl⟩ | ⟨⟨j, t⟩, rfl⟩)
    · exact hkk s t i j
    · exact hkh s i j t
    · exact (hkh t j i r).symm
    · exact LinearMap.ext fun v => h_smul_comm hc i j r t v
  have ha' : ρ a ∈ Algebra.adjoin ℂ (ρ '' S) := ρ.map_adjoin S ▸ ⟨a, ha, rfl⟩
  have hb' : ρ b ∈ Algebra.adjoin ℂ (ρ '' S) := ρ.map_adjoin S ▸ ⟨b, hb, rfl⟩
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb' ?_
  rintro _ ⟨y, hy, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha' ?_).symm
  rintro _ ⟨x, hx, rfl⟩
  exact hgen y hy x hx

/-- On a module on which `c^{1/2}` is the identity `k_i` commutes with every `φ^s_{j,n}`. -/
theorem commute_lsmul_k_phi (hc : ∀ v : V, cHalf C q 1 • v = v) (i : I) (s : ℤˣ) (j : I)
    (n : ℤ) :
    Commute (Algebra.lsmul ℂ ℂ V (k C q 1 i)) (Algebra.lsmul ℂ ℂ V (phi C q s j n)) :=
  commute_lsmul_of_mem_adjoin hc (Algebra.subset_adjoin (.inl ⟨(1, i), rfl⟩))
    (freePhi_mem_adjoin s j n)

/-- On a module on which `c^{1/2}` is the identity the `φ^s_{i,n}` commute. -/
theorem commute_lsmul_phi_phi (hc : ∀ v : V, cHalf C q 1 • v = v) (s t : ℤˣ) (i j : I)
    (m n : ℤ) :
    Commute (Algebra.lsmul ℂ ℂ V (phi C q s i m)) (Algebra.lsmul ℂ ℂ V (phi C q t j n)) :=
  commute_lsmul_of_mem_adjoin hc (freePhi_mem_adjoin s i m) (freePhi_mem_adjoin t j n)

end QuantumAffine

end QuantumGroup
