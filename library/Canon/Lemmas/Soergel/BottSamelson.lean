import Canon.Lemmas.Soergel.Crossing

/-!
# Hochschild cohomology of the bimodule `B_i` on `n` strands

On the bimodule `B_i = R ⊗ R` over the invariants of the transposition of the variables `x_lo`
and `x_hi`, the operators `m ↦ x_j m - m x_j` vanish for the other variables and are `±ξ` for
these two, where `ξ = x_lo ⊗ 1 - 1 ⊗ x_lo`. The Koszul complex of `B_i` is therefore a sum of
copies of `ξ : B_i → B_i`, whose kernel consists of the multiples of `x_lo ⊗ 1 - 1 ⊗ x_hi` and
whose cokernel is `R` by the multiplication map. This gives

* `Soergel.BottSamelson.hochschildCohomologyEquiv`: the Hochschild cohomology of `B_i` in
  Hochschild degree `j` and internal degree `a` consists of the families of polynomials indexed
  by the `j`-element sets `I` of variables, of degree `a + 2 j + 1` if `x_lo ∈ I` and
  `a + 2 j - 1` otherwise;
* `Soergel.BottSamelson.finrank_hochschildCohomology_succ` and its companions: its ranks, the
  coefficients of `(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BottSamelson

open MvPolynomial BimoduleComplex Crossing

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- A variable other than the two exchanged by the transposition is invariant. -/
theorem X_mem_invariants {j : Fin n} (h1 : j ≠ lo n i) (h2 : j ≠ hi n i) :
    (X j : MvPolynomial (Fin n) k) ∈ invariants k n i := by
  rw [mem_invariants, swapVar, rename_X, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The left and the right action of a variable other than the two exchanged by the transposition
agree on `R ⊗ R` over the invariants. -/
theorem xi_eq_zero {j : Fin n} (h1 : j ≠ lo n i) (h2 : j ≠ hi n i) : xi k n i j = 0 := by
  rw [xi, tmul_one_eq_one_tmul k n i _ (X_mem_invariants k n i h1 h2), sub_self]

/-- The upper variable acts by the opposite of the lower one. -/
theorem xi_hi : xi k n i (hi n i) = -xi k n i (lo n i) :=
  eq_neg_of_add_eq_zero_right (xi_lo_add_xi_hi k n i)

/-- The map `ν` after the map `c ↦ c (x_lo ⊗ 1 - 1 ⊗ x_hi)` is the identity. -/
theorem nu_unitMap (c : MvPolynomial (Fin n) k) : nu k n i (unitMap k n i c) = c := by
  rw [unitMap_apply, unitElement, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, map_sub, nu_tmul, nu_tmul, mul_one, one_mul,
    demazure_one (lo_ne_hi n i), demazure_X_right (lo_ne_hi n i)]
  ring

/-- An element killed by the multiplication map is a multiple of `x_lo ⊗ 1 - 1 ⊗ x_lo`. -/
theorem eq_neg_xi_mul_of_mulMap_eq_zero
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : mulMap k n i t = 0) : t = -(xi k n i (lo n i) * incl k n i (nu k n i t)) := by
  have h := eq_incl_mulMap_sub k n i t
  rw [ht, map_zero, zero_sub] at h
  exact h

/-- An element killed by `x_lo ⊗ 1 - 1 ⊗ x_lo` and by the map `ν` is zero. -/
theorem eq_zero_of_xi_mul_eq_zero_of_nu
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : xi k n i (lo n i) * t = 0) (hν : nu k n i t = 0) : t = 0 := by
  rw [← unitMap_nu_of_xi_mul_eq_zero k n i ht, hν, map_zero]

variable {n}

/-- The Koszul sign is a square root of one. -/
theorem koszulSign_mul_self (I : Finset (Fin n)) (j : Fin n) :
    koszulSign I j * koszulSign I j = 1 := by
  rw [koszulSign, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- The cast of the Koszul sign to a ring is a square root of one. -/
theorem cast_koszulSign_mul_self {A : Type*} [Ring A] (I : Finset (Fin n)) (j : Fin n) :
    ((koszulSign I j : ℤ) : A) * ((koszulSign I j : ℤ) : A) = 1 := by
  rw [← Int.cast_mul, koszulSign_mul_self, Int.cast_one]

/-- The Koszul sign of an index only depends on the smaller elements of the set. -/
theorem koszulSign_congr {I I' : Finset (Fin n)} {j : Fin n}
    (h : ∀ x, x < j → (x ∈ I ↔ x ∈ I')) : koszulSign I j = koszulSign I' j := by
  rw [koszulSign, koszulSign]
  congr 2
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hlt⟩
    exact ⟨(h x hlt).mp hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨(h x hlt).mpr hx, hlt⟩

/-- The lower variable is smaller than the upper one. -/
theorem lo_lt_hi : lo n i < hi n i := by
  rw [Fin.lt_def]
  simp only [lo, hi]
  omega

/-- The Koszul signs of the two adjacent variables differ by the sign `-1` exactly when the
lower one belongs to the set. -/
theorem koszulSign_hi (I : Finset (Fin n)) :
    koszulSign I (hi n i) = (if lo n i ∈ I then -1 else 1) * koszulSign I (lo n i) := by
  have h : (I.filter fun x => x < hi n i) =
      if lo n i ∈ I then insert (lo n i) (I.filter fun x => x < lo n i)
      else I.filter fun x => x < lo n i := by
    ext x
    have hx : x < hi n i ↔ x < lo n i ∨ x = lo n i := by
      rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]
      simp only [lo, hi]
      omega
    split_ifs with hI
    · simp only [Finset.mem_filter, Finset.mem_insert, hx]
      constructor
      · rintro ⟨hxI, h | h⟩
        · exact Or.inr ⟨hxI, h⟩
        · exact Or.inl h
      · rintro (h | ⟨hxI, h⟩)
        · exact ⟨h ▸ hI, Or.inr h⟩
        · exact ⟨hxI, Or.inl h⟩
    · simp only [Finset.mem_filter, hx]
      constructor
      · rintro ⟨hxI, h | h⟩
        · exact ⟨hxI, h⟩
        · exact absurd (h ▸ hxI) hI
      · rintro ⟨hxI, h⟩
        exact ⟨hxI, Or.inl h⟩
  rw [koszulSign, koszulSign, h]
  split_ifs with hI
  · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
    ring
  · rw [one_mul]

/-- Exchanging the upper variable for the lower one in a set does not change the Koszul sign of
the lower variable. -/
theorem koszulSign_insert_lo_erase_hi (I : Finset (Fin n)) :
    koszulSign (insert (lo n i) (I.erase (hi n i))) (lo n i) = koszulSign I (lo n i) := by
  refine koszulSign_congr fun x hx => ?_
  have h1 : x ≠ lo n i := ne_of_lt hx
  have h2 : x ≠ hi n i := ne_of_lt (lt_trans hx (lo_lt_hi i))
  simp [h1, h2]

variable (n)

/-- An element of the bimodule `B_i`, as an element of `R ⊗ R` over the invariants. -/
def toTensor : (soergel k n i).carrier ≃ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  (ofTensor i).symm

/-- The two identifications of the bimodule `B_i` with the tensor product of two copies of the
polynomial ring over the invariants are inverse to each other. -/
theorem toTensor_ofTensor
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    toTensor k n i (ofTensor i t) = t :=
  (ofTensor i).symm_apply_apply t

/-- On the bimodule `B_i`, the operator `m ↦ x_j m - m x_j` is the multiplication by
`x_j ⊗ 1 - 1 ⊗ x_j`. -/
theorem toTensor_theta (j : Fin n) (m : (soergel k n i).carrier) :
    toTensor k n i ((soergel k n i).theta j m) = xi k n i j * toTensor k n i m :=
  soergel_theta k n i j m

/-- The part of internal degree `a` of `B_i` consists of the tensors of polynomial degree
`a + 1`. -/
theorem mem_piece_iff (a : ℤ) (m : (soergel k n i).carrier) :
    m ∈ (soergel k n i).piece a 0 ↔ toTensor k n i m ∈ soergelPiece k n i (a + 1) := by
  rw [soergel_piece_zero]
  rfl

/-- The combination of the values of a family on the sets `I ∖ lo` and `I ∖ hi` which the Koszul
differential of `B_i` multiplies by `x_lo ⊗ 1 - 1 ⊗ x_lo`. -/
def comb (φ : Finset (Fin n) → (soergel k n i).carrier) (I : Finset (Fin n)) :
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  (if lo n i ∈ I then toTensor k n i (φ (I.erase (lo n i))) else 0) +
    (if hi n i ∈ I then
      (if lo n i ∈ I then toTensor k n i (φ (I.erase (hi n i)))
        else -toTensor k n i (φ (I.erase (hi n i))))
      else 0)

/-- The Koszul differential of `B_i`: up to a sign it multiplies one combination of values by
`x_lo ⊗ 1 - 1 ⊗ x_lo`. -/
theorem toTensor_koszulD (φ : Finset (Fin n) → (soergel k n i).carrier) (I : Finset (Fin n)) :
    toTensor k n i ((soergel k n i).koszulD φ I) =
      koszulSign I (lo n i) • (xi k n i (lo n i) * comb k n i φ I) := by
  rw [koszulD_apply, map_sum]
  have hterm : ∀ j ∈ I,
      toTensor k n i (koszulSign I j • (soergel k n i).theta j (φ (I.erase j))) =
      (if j = lo n i then
        koszulSign I (lo n i) • (xi k n i (lo n i) * toTensor k n i (φ (I.erase (lo n i))))
        else 0) +
      (if j = hi n i then
        -(koszulSign I (hi n i) • (xi k n i (lo n i) * toTensor k n i (φ (I.erase (hi n i)))))
        else 0) := by
    intro j _
    rw [map_zsmul, toTensor_theta]
    by_cases h1 : j = lo n i
    · subst h1
      rw [if_pos rfl, if_neg (lo_ne_hi n i), add_zero]
    · by_cases h2 : j = hi n i
      · subst h2
        rw [if_neg h1, if_pos rfl, zero_add, xi_hi, zsmul_eq_mul, zsmul_eq_mul]
        ring
      · rw [if_neg h1, if_neg h2, xi_eq_zero k n i h1 h2, zero_mul, smul_zero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    comb, koszulSign_hi]
  by_cases hlo : lo n i ∈ I <;> by_cases hhi : hi n i ∈ I
  · rw [if_pos hlo, if_pos hhi, if_pos hlo, if_pos hlo, if_pos hhi, if_pos hlo, zsmul_eq_mul,
      zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  · rw [if_pos hlo, if_neg hhi, if_pos hlo, if_neg hhi]
    simp only [add_zero]
  · rw [if_neg hlo, if_pos hhi, if_neg hlo, if_pos hhi, if_neg hlo, if_neg hlo, zsmul_eq_mul,
      zsmul_eq_mul]
    push_cast
    ring
  · rw [if_neg hlo, if_neg hhi, if_neg hlo, if_neg hhi]
    simp only [add_zero, mul_zero, smul_zero]

/-- A family is killed by the Koszul differential of `B_i` at the set `I` exactly when its
combination at `I` is killed by `x_lo ⊗ 1 - 1 ⊗ x_lo`. -/
theorem koszulD_apply_eq_zero_iff (φ : Finset (Fin n) → (soergel k n i).carrier)
    (I : Finset (Fin n)) :
    (soergel k n i).koszulD φ I = 0 ↔ xi k n i (lo n i) * comb k n i φ I = 0 := by
  rw [← (toTensor k n i).map_eq_zero_iff, toTensor_koszulD]
  constructor
  · intro h
    have h' := congrArg (fun t => koszulSign I (lo n i) • t) h
    beta_reduce at h'
    rwa [smul_smul, koszulSign_mul_self, one_smul, smul_zero] at h'
  · intro h
    rw [h, smul_zero]

/-- The family of polynomials attached to a family of elements of `B_i`: the image under the
multiplication map of the value at a set containing `x_lo`, and the image under `ν` of the value
at a set not containing `x_lo`, corrected by the value at the set with `x_hi` exchanged for
`x_lo` when the set contains `x_hi`. On the Koszul cocycles it separates the cohomology
classes. -/
def classMap : (Finset (Fin n) → (soergel k n i).carrier) →ₗ[k]
    (Finset (Fin n) → MvPolynomial (Fin n) k) :=
  LinearMap.pi fun I =>
    if lo n i ∈ I then
      mulMap k n i ∘ₗ (toTensor k n i).toLinearMap ∘ₗ
        LinearMap.proj (R := k) (φ := fun _ : Finset (Fin n) => (soergel k n i).carrier) I
    else if hi n i ∈ I then
      nu k n i ∘ₗ (toTensor k n i).toLinearMap ∘ₗ
        (LinearMap.proj (R := k) (φ := fun _ : Finset (Fin n) => (soergel k n i).carrier) I +
          LinearMap.proj (R := k) (φ := fun _ : Finset (Fin n) => (soergel k n i).carrier)
            (insert (lo n i) (I.erase (hi n i))))
    else
      nu k n i ∘ₗ (toTensor k n i).toLinearMap ∘ₗ
        LinearMap.proj (R := k) (φ := fun _ : Finset (Fin n) => (soergel k n i).carrier) I

/-- The polynomial attached to a cochain at a set that contains `x_lo`: the product of the two
tensor factors of its value there. -/
theorem classMap_apply_of_lo {I : Finset (Fin n)} (h : lo n i ∈ I)
    (φ : Finset (Fin n) → (soergel k n i).carrier) :
    classMap k n i φ I = mulMap k n i (toTensor k n i (φ I)) := by
  rw [classMap, LinearMap.pi_apply, if_pos h]
  rfl

/-- The polynomial attached to a cochain at a set that contains `x_hi` and not `x_lo`: the map
`nu` applied to the sum of its values at the set and at the set with `x_hi` replaced by
`x_lo`. -/
theorem classMap_apply_of_hi {I : Finset (Fin n)} (h1 : lo n i ∉ I) (h2 : hi n i ∈ I)
    (φ : Finset (Fin n) → (soergel k n i).carrier) :
    classMap k n i φ I = nu k n i (toTensor k n i (φ I) +
      toTensor k n i (φ (insert (lo n i) (I.erase (hi n i))))) := by
  rw [classMap, LinearMap.pi_apply, if_neg h1, if_pos h2, ← map_add]
  rfl

/-- The polynomial attached to a cochain at a set that contains neither `x_lo` nor `x_hi`: the
map `nu` applied to its value there. -/
theorem classMap_apply_of_not {I : Finset (Fin n)} (h1 : lo n i ∉ I) (h2 : hi n i ∉ I)
    (φ : Finset (Fin n) → (soergel k n i).carrier) :
    classMap k n i φ I = nu k n i (toTensor k n i (φ I)) := by
  rw [classMap, LinearMap.pi_apply, if_neg h1, if_neg h2]
  rfl

/-- The family of polynomials attached to a Koszul coboundary vanishes. -/
theorem classMap_koszulD (ψ : Finset (Fin n) → (soergel k n i).carrier) :
    classMap k n i ((soergel k n i).koszulD ψ) = 0 := by
  funext I
  rw [Pi.zero_apply]
  by_cases hlo : lo n i ∈ I
  · rw [classMap_apply_of_lo k n i hlo, toTensor_koszulD, map_zsmul, mulMap_xi_mul, smul_zero]
  · by_cases hhi : hi n i ∈ I
    · have hlo' : lo n i ∈ insert (lo n i) (I.erase (hi n i)) := Finset.mem_insert_self _ _
      have hhi' : hi n i ∉ insert (lo n i) (I.erase (hi n i)) := by
        simp [(lo_ne_hi n i).symm]
      have herase : (insert (lo n i) (I.erase (hi n i))).erase (lo n i) = I.erase (hi n i) :=
        Finset.erase_insert (fun h => hlo (Finset.mem_of_mem_erase h))
      have hc1 : comb k n i ψ I = -toTensor k n i (ψ (I.erase (hi n i))) := by
        rw [comb, if_neg hlo, if_pos hhi, if_neg hlo, zero_add]
      have hc2 : comb k n i ψ (insert (lo n i) (I.erase (hi n i))) =
          toTensor k n i (ψ (I.erase (hi n i))) := by
        rw [comb, if_pos hlo', if_neg hhi', add_zero, herase]
      have hsum : koszulSign I (lo n i) •
          (xi k n i (lo n i) * -toTensor k n i (ψ (I.erase (hi n i)))) +
          koszulSign I (lo n i) •
            (xi k n i (lo n i) * toTensor k n i (ψ (I.erase (hi n i)))) = 0 := by
        rw [zsmul_eq_mul, zsmul_eq_mul]
        ring
      rw [classMap_apply_of_hi k n i hlo hhi, toTensor_koszulD, toTensor_koszulD, hc1, hc2,
        koszulSign_insert_lo_erase_hi, hsum, map_zero]
    · rw [classMap_apply_of_not k n i hlo hhi, toTensor_koszulD, comb, if_neg hlo, if_neg hhi,
        add_zero, mul_zero, smul_zero, map_zero]

/-- The degree of the polynomial attached to the set `I` by a cochain of internal degree `a` and
Hochschild degree `j`. -/
def classDegree (a j : ℤ) (I : Finset (Fin n)) : ℤ :=
  if lo n i ∈ I then a + 2 * j + 1 else a + 2 * j - 1

/-- The polynomials attached to a Koszul cochain are homogeneous. -/
theorem classMap_mem {a j : ℤ} {φ : Finset (Fin n) → (soergel k n i).carrier}
    (hφ : φ ∈ (soergel k n i).hochschildCochain a j 0) (I : Finset (Fin n)) :
    classMap k n i φ I ∈ polyPiece k n (classDegree n i a j I) := by
  have hmem : ∀ J, toTensor k n i (φ J) ∈ soergelPiece k n i (a + 2 * j + 1) := fun J =>
    (mem_piece_iff k n i _ _).mp (hφ J).1
  by_cases hlo : lo n i ∈ I
  · rw [classMap_apply_of_lo k n i hlo, classDegree, if_pos hlo]
    exact mulMap_mem_polyPiece k n i (hmem I)
  · by_cases hhi : hi n i ∈ I
    · rw [classMap_apply_of_hi k n i hlo hhi, classDegree, if_neg hlo]
      have h := nu_mem k n i (add_mem (hmem I) (hmem (insert (lo n i) (I.erase (hi n i)))))
      rwa [show a + 2 * j + 1 - 2 = a + 2 * j - 1 by ring] at h
    · rw [classMap_apply_of_not k n i hlo hhi, classDegree, if_neg hlo]
      have h := nu_mem k n i (hmem I)
      rwa [show a + 2 * j + 1 - 2 = a + 2 * j - 1 by ring] at h

/-- The polynomials attached to a Koszul cochain of Hochschild degree `j` vanish away from the
`j`-element sets. -/
theorem classMap_apply_eq_zero {a j : ℤ} {φ : Finset (Fin n) → (soergel k n i).carrier}
    (hφ : φ ∈ (soergel k n i).hochschildCochain a j 0) {I : Finset (Fin n)}
    (hI : (I.card : ℤ) ≠ j) : classMap k n i φ I = 0 := by
  by_cases hlo : lo n i ∈ I
  · rw [classMap_apply_of_lo k n i hlo, (hφ I).2 hI, map_zero, map_zero]
  · by_cases hhi : hi n i ∈ I
    · have hcard : ((insert (lo n i) (I.erase (hi n i))).card : ℤ) ≠ j := by
        rw [Finset.card_insert_of_notMem (fun h => hlo (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hhi,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hhi⟩)]
        exact hI
      rw [classMap_apply_of_hi k n i hlo hhi, (hφ I).2 hI, (hφ _).2 hcard, map_zero, add_zero,
        map_zero]
    · rw [classMap_apply_of_not k n i hlo hhi, (hφ I).2 hI, map_zero, map_zero]

/-- A Koszul cochain whose differential is a given cocycle with vanishing family of
polynomials. -/
def primitive (φ : Finset (Fin n) → (soergel k n i).carrier) (K : Finset (Fin n)) :
    (soergel k n i).carrier :=
  ofTensor i
    (if hi n i ∈ K then 0
    else if lo n i ∈ K then
      -(koszulSign (insert (hi n i) K) (lo n i) •
        incl k n i (nu k n i (toTensor k n i (φ (insert (hi n i) K)))))
    else
      -(koszulSign (insert (lo n i) K) (lo n i) •
        incl k n i (nu k n i (toTensor k n i (φ (insert (lo n i) K))))))

/-- The values of the cochain `primitive φ` in the tensor product: zero at the sets that contain
`x_hi`, and elsewhere a signed image of a value of `φ` under `nu` followed by the inclusion of
the first factor. -/
theorem toTensor_primitive (φ : Finset (Fin n) → (soergel k n i).carrier) (K : Finset (Fin n)) :
    toTensor k n i (primitive k n i φ K) =
      if hi n i ∈ K then 0
      else if lo n i ∈ K then
        -(koszulSign (insert (hi n i) K) (lo n i) •
          incl k n i (nu k n i (toTensor k n i (φ (insert (hi n i) K)))))
      else
        -(koszulSign (insert (lo n i) K) (lo n i) •
          incl k n i (nu k n i (toTensor k n i (φ (insert (lo n i) K))))) :=
  toTensor_ofTensor k n i _

/-- A Koszul cocycle of `B_i` whose family of polynomials vanishes is a coboundary. -/
theorem mem_hochschildCoboundary_of_classMap_eq_zero {a j : ℤ}
    {φ : Finset (Fin n) → (soergel k n i).carrier}
    (hφ : φ ∈ (soergel k n i).hochschildCocycle a j 0) (h0 : ∀ I, classMap k n i φ I = 0) :
    φ ∈ (soergel k n i).hochschildCoboundary a j 0 := by
  have hc : φ ∈ (soergel k n i).hochschildCochain a j 0 := (Submodule.mem_inf.mp hφ).1
  have hk : (soergel k n i).koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  have hmem : ∀ J, toTensor k n i (φ J) ∈ soergelPiece k n i (a + 2 * j + 1) := fun J =>
    (mem_piece_iff k n i _ _).mp (hc J).1
  -- consequences of the cocycle condition
  have g1 : ∀ I, lo n i ∉ I → hi n i ∉ I →
      xi k n i (lo n i) * toTensor k n i (φ I) = 0 := by
    intro I hlo hhi
    have h := (koszulD_apply_eq_zero_iff k n i φ (insert (lo n i) I)).mp (by rw [hk]; rfl)
    have hhi' : hi n i ∉ insert (lo n i) I := by
      simp [hhi, (lo_ne_hi n i).symm]
    rwa [comb, if_pos (Finset.mem_insert_self _ _), if_neg hhi', add_zero,
      Finset.erase_insert hlo] at h
  have g2 : ∀ I, lo n i ∉ I → hi n i ∈ I → xi k n i (lo n i) *
      (toTensor k n i (φ I) + toTensor k n i (φ (insert (lo n i) (I.erase (hi n i))))) = 0 := by
    intro I hlo hhi
    have h := (koszulD_apply_eq_zero_iff k n i φ (insert (lo n i) I)).mp (by rw [hk]; rfl)
    have hhi' : hi n i ∈ insert (lo n i) I := Finset.mem_insert_of_mem hhi
    have he : (insert (lo n i) I).erase (hi n i) = insert (lo n i) (I.erase (hi n i)) :=
      Finset.erase_insert_of_ne (lo_ne_hi n i)
    rwa [comb, if_pos (Finset.mem_insert_self _ _), if_pos hhi',
      if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hlo, he] at h
  -- consequences of the vanishing of the family of polynomials
  have z1 : ∀ I, lo n i ∉ I → hi n i ∉ I → toTensor k n i (φ I) = 0 := by
    intro I hlo hhi
    have h := h0 I
    rw [classMap_apply_of_not k n i hlo hhi] at h
    exact eq_zero_of_xi_mul_eq_zero_of_nu k n i (g1 I hlo hhi) h
  have z2 : ∀ I, lo n i ∉ I → hi n i ∈ I →
      toTensor k n i (φ I) + toTensor k n i (φ (insert (lo n i) (I.erase (hi n i)))) = 0 := by
    intro I hlo hhi
    have h := h0 I
    rw [classMap_apply_of_hi k n i hlo hhi] at h
    exact eq_zero_of_xi_mul_eq_zero_of_nu k n i (g2 I hlo hhi) h
  have z3 : ∀ I, lo n i ∈ I → toTensor k n i (φ I) =
      -(xi k n i (lo n i) * incl k n i (nu k n i (toTensor k n i (φ I)))) := by
    intro I hlo
    have h := h0 I
    rw [classMap_apply_of_lo k n i hlo] at h
    exact eq_neg_xi_mul_of_mulMap_eq_zero k n i h
  refine ⟨primitive k n i φ, fun K => ⟨?_, fun hK => ?_⟩, ?_⟩
  · -- the values of the primitive are homogeneous
    rw [mem_piece_iff, toTensor_primitive]
    have key : ∀ J, -(koszulSign J (lo n i) •
        incl k n i (nu k n i (toTensor k n i (φ J)))) ∈
        soergelPiece k n i (a + 2 * (j - 1) + 1) := by
      intro J
      have h := incl_mem k n i (nu_mem k n i (hmem J))
      rw [show a + 2 * j + 1 - 2 = a + 2 * (j - 1) + 1 by ring] at h
      exact neg_mem (zsmul_mem h _)
    split_ifs
    · exact zero_mem _
    · exact key _
    · exact key _
  · -- the primitive vanishes away from the sets with `j - 1` elements
    apply (toTensor k n i).injective
    rw [toTensor_primitive, map_zero]
    have hzero : ∀ J, (J.card : ℤ) ≠ j → -(koszulSign J (lo n i) •
        incl k n i (nu k n i (toTensor k n i (φ J)))) = 0 := by
      intro J hJ
      rw [(hc J).2 hJ, map_zero, map_zero, map_zero, smul_zero, neg_zero]
    split_ifs with h1 h2
    · rfl
    · refine hzero _ ?_
      rw [Finset.card_insert_of_notMem h1]
      push_cast
      intro h
      exact hK (by omega)
    · refine hzero _ ?_
      rw [Finset.card_insert_of_notMem h2]
      push_cast
      intro h
      exact hK (by omega)
  · -- the Koszul differential of the primitive is the given cocycle
    funext I
    apply (toTensor k n i).injective
    rw [toTensor_koszulD]
    have hs := cast_koszulSign_mul_self
      (A := MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) I (lo n i)
    by_cases hlo : lo n i ∈ I
    · have hcomb : comb k n i (primitive k n i φ) I = -(koszulSign I (lo n i) •
          incl k n i (nu k n i (toTensor k n i (φ I)))) := by
        by_cases hhi : hi n i ∈ I
        · rw [comb, if_pos hlo, if_pos hhi, if_pos hlo, toTensor_primitive, toTensor_primitive,
            if_pos (Finset.mem_erase.mpr ⟨(lo_ne_hi n i).symm, hhi⟩),
            if_neg (Finset.notMem_erase _ _),
            if_pos (Finset.mem_erase.mpr ⟨lo_ne_hi n i, hlo⟩),
            Finset.insert_erase hhi, zero_add]
        · rw [comb, if_pos hlo, if_neg hhi, add_zero, toTensor_primitive,
            if_neg (fun h => hhi (Finset.mem_of_mem_erase h)),
            if_neg (Finset.notMem_erase _ _),
            Finset.insert_erase hlo]
      have h3 := z3 I hlo
      rw [hcomb, zsmul_eq_mul, zsmul_eq_mul]
      linear_combination (exp := 1)
        (-(xi k n i (lo n i) * incl k n i (nu k n i (toTensor k n i (φ I))))) * hs - h3
    · by_cases hhi : hi n i ∈ I
      · have hcomb : comb k n i (primitive k n i φ) I = koszulSign I (lo n i) •
            incl k n i (nu k n i
              (toTensor k n i (φ (insert (lo n i) (I.erase (hi n i)))))) := by
          rw [comb, if_neg hlo, if_pos hhi, if_neg hlo, zero_add, toTensor_primitive,
            if_neg (Finset.notMem_erase _ _),
            if_neg (fun h => hlo (Finset.mem_of_mem_erase h)),
            koszulSign_insert_lo_erase_hi, neg_neg]
        have h3 := z3 (insert (lo n i) (I.erase (hi n i))) (Finset.mem_insert_self _ _)
        have h2 := z2 I hlo hhi
        rw [hcomb, zsmul_eq_mul, zsmul_eq_mul]
        linear_combination (exp := 1)
          (xi k n i (lo n i) * incl k n i (nu k n i
            (toTensor k n i (φ (insert (lo n i) (I.erase (hi n i))))))) * hs - h2 + h3
      · rw [comb, if_neg hlo, if_neg hhi, add_zero, mul_zero, smul_zero, z1 I hlo hhi]

/-- A Koszul cocycle of `B_i` with a given family of polynomials: `g(I) ⊗ 1` on the sets
containing `x_lo`, and the multiple of `x_lo ⊗ 1 - 1 ⊗ x_hi` by `g(I)` on the other sets,
corrected on the sets containing `x_hi`. -/
def lift (g : Finset (Fin n) → MvPolynomial (Fin n) k) (I : Finset (Fin n)) :
    (soergel k n i).carrier :=
  ofTensor i
    (if lo n i ∈ I then incl k n i (g I)
    else if hi n i ∈ I then
      unitMap k n i (g I) - incl k n i (g (insert (lo n i) (I.erase (hi n i))))
    else unitMap k n i (g I))

/-- The values of the cochain `lift g` in the tensor product. -/
theorem toTensor_lift (g : Finset (Fin n) → MvPolynomial (Fin n) k) (I : Finset (Fin n)) :
    toTensor k n i (lift k n i g I) =
      if lo n i ∈ I then incl k n i (g I)
      else if hi n i ∈ I then
        unitMap k n i (g I) - incl k n i (g (insert (lo n i) (I.erase (hi n i))))
      else unitMap k n i (g I) :=
  toTensor_ofTensor k n i _

/-- The family `lift g` is a Koszul cocycle when the polynomials `g(I)` are homogeneous of the
right degrees and vanish away from the `j`-element sets. -/
theorem lift_mem_hochschildCocycle {a j : ℤ} {g : Finset (Fin n) → MvPolynomial (Fin n) k}
    (hg : ∀ I, g I ∈ polyPiece k n (classDegree n i a j I))
    (hg0 : ∀ I : Finset (Fin n), (I.card : ℤ) ≠ j → g I = 0) :
    lift k n i g ∈ (soergel k n i).hochschildCocycle a j 0 := by
  have hlo_deg : ∀ J, lo n i ∈ J → g J ∈ polyPiece k n (a + 2 * j + 1) := by
    intro J hJ
    have h := hg J
    rwa [classDegree, if_pos hJ] at h
  have hunit : ∀ J, lo n i ∉ J →
      unitMap k n i (g J) ∈ soergelPiece k n i (a + 2 * j + 1) := by
    intro J hJ
    have h := hg J
    rw [classDegree, if_neg hJ] at h
    have h' := unitMap_mem_soergelPiece k n i h
    rwa [show a + 2 * j - 1 + 2 = a + 2 * j + 1 by ring] at h'
  refine Submodule.mem_inf.mpr ⟨fun I => ⟨?_, fun hI => ?_⟩, ?_⟩
  · rw [mem_piece_iff, toTensor_lift]
    split_ifs with h1 h2
    · exact incl_mem k n i (hlo_deg I h1)
    · exact sub_mem (hunit I h1) (incl_mem k n i (hlo_deg _ (Finset.mem_insert_self _ _)))
    · exact hunit I h1
  · apply (toTensor k n i).injective
    rw [toTensor_lift, map_zero]
    split_ifs with h1 h2
    · rw [hg0 I hI, map_zero]
    · have hcard : ((insert (lo n i) (I.erase (hi n i))).card : ℤ) ≠ j := by
        rw [Finset.card_insert_of_notMem (fun h => h1 (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem h2, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, h2⟩)]
        exact hI
      rw [hg0 I hI, hg0 _ hcard, map_zero, map_zero, sub_zero]
    · rw [hg0 I hI, map_zero]
  · rw [LinearMap.mem_ker]
    funext I
    rw [Pi.zero_apply, koszulD_apply_eq_zero_iff]
    by_cases hlo : lo n i ∈ I
    · by_cases hhi : hi n i ∈ I
      · have he : insert (lo n i) ((I.erase (lo n i)).erase (hi n i)) = I.erase (hi n i) := by
          rw [Finset.erase_right_comm,
            Finset.insert_erase (Finset.mem_erase.mpr ⟨lo_ne_hi n i, hlo⟩)]
        rw [comb, if_pos hlo, if_pos hhi, if_pos hlo, toTensor_lift, toTensor_lift,
          if_neg (Finset.notMem_erase _ _),
          if_pos (Finset.mem_erase.mpr ⟨(lo_ne_hi n i).symm, hhi⟩),
          if_pos (Finset.mem_erase.mpr ⟨lo_ne_hi n i, hlo⟩), he, sub_add_cancel,
          xi_mul_unitMap]
      · rw [comb, if_pos hlo, if_neg hhi, add_zero, toTensor_lift,
          if_neg (Finset.notMem_erase _ _), if_neg (fun h => hhi (Finset.mem_of_mem_erase h)),
          xi_mul_unitMap]
    · by_cases hhi : hi n i ∈ I
      · have h := xi_mul_unitMap k n i (lo n i) (g (I.erase (hi n i)))
        rw [comb, if_neg hlo, if_pos hhi, if_neg hlo, zero_add, toTensor_lift,
          if_neg (fun h => hlo (Finset.mem_of_mem_erase h)), if_neg (Finset.notMem_erase _ _)]
        linear_combination (exp := 1) -h
      · rw [comb, if_neg hlo, if_neg hhi, add_zero, mul_zero]

/-- The family of polynomials attached to `lift g` is `g`. -/
theorem classMap_lift (g : Finset (Fin n) → MvPolynomial (Fin n) k) (I : Finset (Fin n)) :
    classMap k n i (lift k n i g) I = g I := by
  by_cases hlo : lo n i ∈ I
  · rw [classMap_apply_of_lo k n i hlo, toTensor_lift, if_pos hlo, mulMap_incl]
  · by_cases hhi : hi n i ∈ I
    · rw [classMap_apply_of_hi k n i hlo hhi, toTensor_lift, toTensor_lift, if_neg hlo,
        if_pos hhi, if_pos (Finset.mem_insert_self _ _), sub_add_cancel, nu_unitMap]
    · rw [classMap_apply_of_not k n i hlo hhi, toTensor_lift, if_neg hlo, if_neg hhi,
        nu_unitMap]

/-- The family of polynomials attached to a Koszul cocycle of `B_i`, as a linear map to the
families of homogeneous polynomials indexed by the `j`-element sets. -/
def classHom (a j : ℤ) : (soergel k n i).hochschildCocycle a j 0 →ₗ[k]
    ((I : {I : Finset (Fin n) // (I.card : ℤ) = j}) →
      polyPiece k n (classDegree n i a j I.1)) :=
  LinearMap.pi fun I =>
    LinearMap.codRestrict (polyPiece k n (classDegree n i a j I.1))
      (LinearMap.proj (R := k) (φ := fun _ : Finset (Fin n) => MvPolynomial (Fin n) k) I.1 ∘ₗ
        classMap k n i ∘ₗ ((soergel k n i).hochschildCocycle a j 0).subtype)
      (fun φ => classMap_mem k n i (Submodule.mem_inf.mp φ.2).1 I.1)

/-- The polynomial attached to a cocycle by `classHom` is the one given by `classMap`. -/
theorem classHom_apply (a j : ℤ) (φ : (soergel k n i).hochschildCocycle a j 0)
    (I : {I : Finset (Fin n) // (I.card : ℤ) = j}) :
    (classHom k n i a j φ I : MvPolynomial (Fin n) k) = classMap k n i φ.1 I.1 :=
  rfl

/-- A Koszul cocycle of `B_i` is a coboundary exactly when its family of polynomials
vanishes. -/
theorem classHom_eq_zero_iff {a j : ℤ} (φ : (soergel k n i).hochschildCocycle a j 0) :
    classHom k n i a j φ = 0 ↔ φ.1 ∈ (soergel k n i).hochschildCoboundary a j 0 := by
  constructor
  · intro h
    refine mem_hochschildCoboundary_of_classMap_eq_zero k n i φ.2 (fun I => ?_)
    by_cases hI : (I.card : ℤ) = j
    · exact congrArg Subtype.val (congrFun h ⟨I, hI⟩)
    · exact classMap_apply_eq_zero k n i (Submodule.mem_inf.mp φ.2).1 hI
  · rintro ⟨ψ, -, hψ⟩
    funext I
    apply Subtype.ext
    rw [classHom_apply, ← hψ, classMap_koszulD]
    rfl

/-- Every family of homogeneous polynomials of the right degrees is attached to a Koszul
cocycle. -/
theorem classHom_surjective (a j : ℤ) : Function.Surjective (classHom k n i a j) := by
  intro y
  let g : Finset (Fin n) → MvPolynomial (Fin n) k := fun I =>
    if h : (I.card : ℤ) = j then (y ⟨I, h⟩ : MvPolynomial (Fin n) k) else 0
  have hg : ∀ I, g I ∈ polyPiece k n (classDegree n i a j I) := by
    intro I
    by_cases h : (I.card : ℤ) = j
    · simp only [g, dif_pos h]
      exact (y ⟨I, h⟩).2
    · simp only [g, dif_neg h]
      exact zero_mem _
  have hg0 : ∀ I : Finset (Fin n), (I.card : ℤ) ≠ j → g I = 0 := fun I h => dif_neg h
  refine ⟨⟨lift k n i g, lift_mem_hochschildCocycle k n i hg hg0⟩, ?_⟩
  funext I
  apply Subtype.ext
  rw [classHom_apply, classMap_lift]
  exact dif_pos I.2

/-- The Hochschild cohomology of `B_i` on `n` strands: in Hochschild degree `j` and internal
degree `a` it consists of the families of polynomials indexed by the `j`-element sets `I` of
variables, homogeneous of degree `a + 2 j + 1` if `x_lo ∈ I` and of degree `a + 2 j - 1`
otherwise. -/
def hochschildCohomologyEquiv (a j : ℤ) :
    (soergel k n i).hochschildCohomology a j 0 ≃ₗ[k]
      ((I : {I : Finset (Fin n) // (I.card : ℤ) = j}) →
        polyPiece k n (classDegree n i a j I.1)) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ (classHom k n i a j) (fun φ hφ =>
      LinearMap.mem_ker.mpr ((classHom_eq_zero_iff k n i φ).mpr hφ)))
    ⟨by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ (fun φ hφ =>
        (classHom_eq_zero_iff k n i φ).mp (LinearMap.mem_ker.mp hφ)),
    by
      rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
      exact classHom_surjective k n i a j⟩

/-- The number of `j`-element sets of variables that do not contain a given variable. -/
theorem card_filter_notMem (j : ℕ) (x : Fin n) :
    (Finset.univ.filter
      fun I : {I : Finset (Fin n) // (I.card : ℤ) = (j : ℤ)} => x ∉ I.1).card =
      (n - 1).choose j := by
  have h : (Finset.univ.filter
      fun I : {I : Finset (Fin n) // (I.card : ℤ) = (j : ℤ)} => x ∉ I.1).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      Finset.powersetCard j (Finset.univ.erase x) := by
    ext I
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨J, hJ⟩, hx, rfl⟩
      exact ⟨fun y hy => Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hy), Finset.mem_univ _⟩,
        by exact_mod_cast hJ⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨I, by exact_mod_cast hcard⟩,
        fun hx => (Finset.mem_erase.mp (hsub hx)).1 rfl, rfl⟩
  rw [← Finset.card_map, h, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The ranks of the Hochschild cohomology of `B_i` on `n` strands, in terms of the ranks of the
graded parts of the polynomial ring. -/
theorem finrank_hochschildCohomology [Nontrivial k] (a : ℤ) (j : ℕ) :
    Module.finrank k ((soergel k n i).hochschildCohomology a j 0) =
      (n.choose j - (n - 1).choose j) * Module.finrank k (polyPiece k n (a + 2 * j + 1)) +
        (n - 1).choose j * Module.finrank k (polyPiece k n (a + 2 * j - 1)) := by
  have := free_polyPiece k n
  have := finite_polyPiece k n
  rw [(hochschildCohomologyEquiv k n i a j).finrank_eq, Module.finrank_pi_fintype]
  have hterm : ∀ I : {I : Finset (Fin n) // (I.card : ℤ) = (j : ℤ)},
      Module.finrank k (polyPiece k n (classDegree n i a j I.1)) =
        if lo n i ∈ I.1 then Module.finrank k (polyPiece k n (a + 2 * j + 1))
        else Module.finrank k (polyPiece k n (a + 2 * j - 1)) := by
    intro I
    rw [classDegree]
    by_cases h : lo n i ∈ I.1
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun I : {I : Finset (Fin n) // (I.card : ℤ) = (j : ℤ)} => lo n i ∈ I.1)
  rw [Finset.card_univ, card_finset_card_eq, card_filter_notMem] at htot
  have hcount : (Finset.univ.filter
      fun I : {I : Finset (Fin n) // (I.card : ℤ) = (j : ℤ)} => lo n i ∈ I.1).card =
      n.choose j - (n - 1).choose j := by
    omega
  rw [Finset.sum_congr rfl (fun I _ => hterm I), Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, card_filter_notMem, hcount]

/-- The centre of `B_i`: the Hochschild cohomology of degree zero consists of the multiples of
`x_lo ⊗ 1 - 1 ⊗ x_hi` by the polynomials, so that its part of internal degree `2 d + 1` has the
rank of the part of ordinary degree `d` of the polynomial ring. This is the coefficient of
`Q ^ (2 d + 1)` in `(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)`. -/
theorem finrank_hochschildCohomology_zero [Nontrivial k] (d : ℕ) :
    Module.finrank k ((soergel k n i).hochschildCohomology (2 * (d : ℤ) + 1) 0 0) =
      Nat.multichoose n d := by
  have h := finrank_hochschildCohomology k n i (2 * (d : ℤ) + 1) 0
  rw [Nat.cast_zero, Nat.choose_zero_right, Nat.choose_zero_right, Nat.sub_self, zero_mul,
    zero_add, one_mul, show 2 * (d : ℤ) + 1 + 2 * 0 - 1 = 2 * (d : ℤ) by ring,
    finrank_polyPiece] at h
  exact h

/-- The ranks of the Hochschild cohomology of `B_i` on `n` strands in positive Hochschild
degree: the coefficient of `Q ^ (2 d - 1 - 2 j) A ^ (j + 1)` in
`(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)`, the sum of the contribution
`C(n - 1, j + 1) Q ^ (-1 - 2 j) A ^ (j + 1) · Q ^ (2 d)` of the summand `Q` and of the
contribution `C(n - 1, j) Q ^ (-3 - 2 j) A ^ (j + 1) · Q ^ (2 d + 2)` of the summand `Q⁻³ A`. -/
theorem finrank_hochschildCohomology_succ [Nontrivial k] (j d : ℕ) :
    Module.finrank k
        ((soergel k n i).hochschildCohomology (2 * (d : ℤ) - 1 - 2 * (j : ℤ))
          ((j : ℤ) + 1) 0) =
      (n - 1).choose (j + 1) * Nat.multichoose n d +
        (n - 1).choose j * Nat.multichoose n (d + 1) := by
  have h := finrank_hochschildCohomology k n i (2 * (d : ℤ) - 1 - 2 * (j : ℤ)) (j + 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  rw [Nat.cast_succ, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.add_sub_cancel,
    show 2 * (d : ℤ) - 1 - 2 * (j : ℤ) + 2 * ((j : ℤ) + 1) + 1 = 2 * ((d + 1 : ℕ) : ℤ) by
      push_cast; ring,
    show 2 * (d : ℤ) - 1 - 2 * (j : ℤ) + 2 * ((j : ℤ) + 1) - 1 = 2 * (d : ℤ) by ring,
    finrank_polyPiece, finrank_polyPiece] at h
  rw [h, Nat.add_sub_cancel]
  ring

/-- The lowest internal degree of the Hochschild cohomology of `B_i` in Hochschild degree
`j + 1`: the classes of `1 ⊗ 1` on the sets of `j + 1` variables containing `x_lo`, the
coefficient `C(n - 1, j)` of `Q ^ (-3 - 2 j) A ^ (j + 1)`. -/
theorem finrank_hochschildCohomology_bottom [Nontrivial k] (j : ℕ) :
    Module.finrank k
        ((soergel k n i).hochschildCohomology (-3 - 2 * (j : ℤ)) ((j : ℤ) + 1) 0) =
      (n - 1).choose j := by
  have h := finrank_hochschildCohomology k n i (-3 - 2 * (j : ℤ)) (j + 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  have h0 : Module.finrank k (polyPiece k (m + 1) (-3 - 2 * (j : ℤ) + 2 * ((j : ℤ) + 1) + 1)) =
      1 := by
    have e : -3 - 2 * (j : ℤ) + 2 * ((j : ℤ) + 1) + 1 = 2 * ((0 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, finrank_polyPiece, Nat.multichoose_zero_right]
  have h1 : Module.finrank k (polyPiece k (m + 1) (-3 - 2 * (j : ℤ) + 2 * ((j : ℤ) + 1) - 1)) =
      0 := by
    rw [polyPiece_eq_bot_of_neg k (m + 1) (by omega)]
    exact finrank_bot k _
  rw [Nat.cast_succ, h0, h1, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.add_sub_cancel,
    mul_one, mul_zero, add_zero] at h
  rw [h, Nat.add_sub_cancel]

/-- The Hochschild cohomology of `B_i` vanishes in even internal degrees. -/
theorem finrank_hochschildCohomology_of_even [Nontrivial k] {a : ℤ} (ha : Even a) (j : ℕ) :
    Module.finrank k ((soergel k n i).hochschildCohomology a j 0) = 0 := by
  have h1 : Odd (a + 2 * (j : ℤ) + 1) := (ha.add (even_two_mul _)).add_one
  have h2 : Odd (a + 2 * (j : ℤ) - 1) := (ha.add (even_two_mul _)).sub_odd odd_one
  rw [finrank_hochschildCohomology, polyPiece_eq_bot_of_odd k n h1,
    polyPiece_eq_bot_of_odd k n h2, finrank_bot, mul_zero, mul_zero, add_zero]

end BottSamelson

end Soergel
