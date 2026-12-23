import Canon.Lemmas.Skein.QuantumTorus

/-!
# Leading terms in a quantum torus

Let `ℓ : Λ →+ ℤ` be a degree function on the lattice of a quantum torus.  The elements of degree
at most `m` are the combinations of the generators `e a` with `ℓ a ≤ m`; they form a filtration
of the algebra.  An element has the leading term `e a` when it is a unit multiple of `e a` plus
terms of smaller degree.  Leading terms multiply, and a family of elements whose leading terms
are pairwise different is linearly independent.

## Main results

* `Skein.QuantumTorus.degreeLE`: the filtration.
* `Skein.QuantumTorus.HasLeading.mul`, `Skein.QuantumTorus.HasLeading.pow`: leading terms of
  products and powers.
* `Skein.QuantumTorus.linearIndependent_of_hasLeading`: linear independence of a family with
  pairwise different leading terms.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {ℓ : Λ →+ ℤ}

variable (q ω ℓ) in
/-- The elements of degree at most `m` of the quantum torus, for the degree function `ℓ` on the
lattice: the span of the generators `e a` with `ℓ a ≤ m`. -/
def degreeLE (m : ℤ) : Submodule R (QuantumTorus R q ω) :=
  Submodule.span R (e q ω '' {a | ℓ a ≤ m})

/-- The generator `e a` has degree at most `m` when `ℓ a ≤ m`. -/
theorem e_mem_degreeLE {a : Λ} {m : ℤ} (h : ℓ a ≤ m) : e q ω a ∈ degreeLE (R := R) q ω ℓ m :=
  Submodule.subset_span ⟨a, h, rfl⟩

/-- The filtration by degree is increasing. -/
theorem degreeLE_mono {m m' : ℤ} (h : m ≤ m') :
    degreeLE (R := R) q ω ℓ m ≤ degreeLE q ω ℓ m' :=
  Submodule.span_mono (Set.image_mono fun _ ha => le_trans ha h)

/-- The filtration by degree is multiplicative. -/
theorem mul_mem_degreeLE {x y : QuantumTorus R q ω} {m m' : ℤ}
    (hx : x ∈ degreeLE q ω ℓ m) (hy : y ∈ degreeLE q ω ℓ m') :
    x * y ∈ degreeLE q ω ℓ (m + m') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [degreeLE, degreeLE, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  show e q ω a * e q ω b ∈ degreeLE q ω ℓ (m + m')
  rw [e_mul_e]
  refine Submodule.smul_mem _ _ (e_mem_degreeLE ?_)
  rw [map_add]
  exact add_le_add ha hb

/-- An element of degree at most `m` has no coefficient at a generator of degree above `m`. -/
theorem repr_eq_zero_of_mem_degreeLE {x : QuantumTorus R q ω} {m : ℤ}
    (hx : x ∈ degreeLE q ω ℓ m) {a : Λ} (h : m < ℓ a) : (basis q ω).repr x a = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [repr_e, Finsupp.single_eq_of_ne]
    rintro rfl
    exact absurd hb (not_le.2 h)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, Finsupp.smul_apply, hx, smul_zero]

variable (ℓ) in
/-- The element `x` of the quantum torus has the leading term `e a`, for the degree function
`ℓ`: it is a unit multiple of `e a` plus an element of degree less than `ℓ a`. -/
def HasLeading (x : QuantumTorus R q ω) (a : Λ) : Prop :=
  ∃ c : R, IsUnit c ∧ x - c • e q ω a ∈ degreeLE q ω ℓ (ℓ a - 1)

/-- A generator is its own leading term. -/
theorem hasLeading_e (a : Λ) : HasLeading ℓ (e q ω a : QuantumTorus R q ω) a :=
  ⟨1, isUnit_one, by rw [one_smul, sub_self]; exact Submodule.zero_mem _⟩

/-- The unit has the leading term `e 0`. -/
theorem hasLeading_one : HasLeading ℓ (1 : QuantumTorus R q ω) 0 := by
  rw [← e_zero (q := q) (ω := ω)]
  exact hasLeading_e 0

/-- An element with leading term `e a` has degree at most `ℓ a`. -/
theorem HasLeading.mem_degreeLE {x : QuantumTorus R q ω} {a : Λ} (h : HasLeading ℓ x a) :
    x ∈ degreeLE q ω ℓ (ℓ a) := by
  obtain ⟨c, -, hc⟩ := h
  have h1 : x = (x - c • e q ω a) + c • e q ω a := by abel
  rw [h1]
  exact Submodule.add_mem _ (degreeLE_mono (by omega) hc)
    (Submodule.smul_mem _ _ (e_mem_degreeLE le_rfl))

/-- Leading terms multiply. -/
theorem HasLeading.mul {x y : QuantumTorus R q ω} {a b : Λ} (hx : HasLeading ℓ x a)
    (hy : HasLeading ℓ y b) : HasLeading ℓ (x * y) (a + b) := by
  have hy' := hy.mem_degreeLE
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨c', hc', hyc⟩ := hy
  refine ⟨c * c' * ((q ^ ω a b : Rˣ) : R), (hc.mul hc').mul (Units.isUnit _), ?_⟩
  have h1 : x * y - (c * c' * ((q ^ ω a b : Rˣ) : R)) • e q ω (a + b) =
      (x - c • e q ω a) * y + (c • e q ω a) * (y - c' • e q ω b) := by
    rw [mul_sub, sub_mul, smul_mul_smul_comm, e_mul_e, smul_smul]
    abel
  rw [h1, map_add]
  refine Submodule.add_mem _ ?_ ?_
  · have := mul_mem_degreeLE hxc hy'
    rwa [show ℓ a - 1 + ℓ b = ℓ a + ℓ b - 1 by ring] at this
  · have := mul_mem_degreeLE (Submodule.smul_mem _ c (e_mem_degreeLE (le_refl (ℓ a)))) hyc
    rwa [show ℓ a + (ℓ b - 1) = ℓ a + ℓ b - 1 by ring] at this

/-- Leading terms of powers. -/
theorem HasLeading.pow {x : QuantumTorus R q ω} {a : Λ} (hx : HasLeading ℓ x a) (n : ℕ) :
    HasLeading ℓ (x ^ n) (n • a) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact hasLeading_one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul hx

/-- The coefficient of an element at its leading term is a unit. -/
theorem HasLeading.isUnit_repr {x : QuantumTorus R q ω} {a : Λ} (h : HasLeading ℓ x a) :
    IsUnit ((basis q ω).repr x a) := by
  obtain ⟨c, hc, hxc⟩ := h
  have h0 := repr_eq_zero_of_mem_degreeLE hxc (a := a) (by omega)
  rw [map_sub, map_smul, repr_e, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, sub_eq_zero] at h0
  rwa [h0]

/-- An element with leading term `e a` has no coefficient at another generator of degree at
least `ℓ a`. -/
theorem HasLeading.repr_eq_zero {x : QuantumTorus R q ω} {a b : Λ} (h : HasLeading ℓ x a)
    (hab : ℓ a ≤ ℓ b) (hne : b ≠ a) : (basis q ω).repr x b = 0 := by
  obtain ⟨c, -, hxc⟩ := h
  have h0 := repr_eq_zero_of_mem_degreeLE hxc (a := b) (by omega)
  rwa [map_sub, map_smul, repr_e, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne hne, smul_zero, sub_zero] at h0

/-- **Linear independence by leading terms.**  A family of elements of a quantum torus whose
leading terms, for a degree function on the lattice, are pairwise different is linearly
independent. -/
theorem linearIndependent_of_hasLeading {ι : Type*} (v : ι → QuantumTorus R q ω) (a : ι → Λ)
    (h : ∀ i, HasLeading ℓ (v i) (a i)) (ha : Function.Injective a) : LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  obtain ⟨i₀, hi₀, hmax⟩ := (s.filter fun j => g j ≠ 0).exists_max_image (fun j => ℓ (a j))
    ⟨i, Finset.mem_filter.2 ⟨hi, hne⟩⟩
  rw [Finset.mem_filter] at hi₀
  have h1 := congrArg (fun x => (basis q ω).repr x (a i₀)) hg
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    map_zero, Finsupp.zero_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single i₀] at h1
  · exact hi₀.2 ((h i₀).isUnit_repr.mul_left_eq_zero.1 h1)
  · intro j hj hji
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · rw [(h j).repr_eq_zero (hmax j (Finset.mem_filter.2 ⟨hj, hgj⟩))
        (fun hab => hji (ha hab).symm), mul_zero]
  · intro hi₀'
    exact absurd hi₀.1 hi₀'

end QuantumTorus

end Skein
