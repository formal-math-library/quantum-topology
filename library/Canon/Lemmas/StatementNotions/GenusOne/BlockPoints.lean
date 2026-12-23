import Canon.Lemmas.StatementNotions.GenusOne.TorusEtale

/-!
# Points of a product of rings of germs

Let the points `c i` of a torus lie in different orbits of a finite group.  A homomorphism from the
product of their rings of germs to a domain is known to factor through one of them by its values at
the invariant functions.

## Main result

* `StatementNotions.GenusOne.apply_single_eq_one`
-/

open IsLocalRing Multiplicative

namespace StatementNotions.GenusOne

variable {k Λ : Type*} [Field k] [AddCommGroup Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {m : ℕ}
  {ι : Type*} [Finite ι] [DecidableEq ι] {c : ι → Multiplicative Λ →* kˣ}

/-- **The points of a product of rings of germs.** A homomorphism to a domain in which the invariant
functions take their values at the point `c i` factors through the germs at this point. -/
theorem apply_single_eq_one (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j) {E : Type*}
    [CommRing E] [IsDomain E] [Algebra k E] (φ : (∀ i, stableGerms W (c i)) →+* E) {i : ι}
    (hφ : ∀ f : torusInvariants k W, φ (fun j => expandInvariants W (c j) m f) =
      algebraMap k E (torusValue (c i) f)) : φ (Pi.single i 1) = 1 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ : ∃ j, φ (Pi.single j 1) ≠ 0 := by
    by_contra! h
    refine one_ne_zero (α := E) ?_
    rw [← map_one φ, ← Finset.univ_sum_single (1 : ∀ i, stableGerms W (c i)), map_sum]
    exact Finset.sum_eq_zero fun j _ => h j
  have hj1 : φ (Pi.single j 1) = 1 := by
    refine mul_left_cancel₀ hj ?_
    rw [← map_mul, ← Pi.single_mul, mul_one, mul_one]
  have h1 (x) : φ x = φ (Pi.single j (x j)) := by
    rw [← mul_one (φ x), ← hj1, ← map_mul]
    congr 1
    refine funext fun d => ?_
    obtain rfl | hd := eq_or_ne d j
    · simp
    · simp [hd]
  suffices hij : ∃ w ∈ W, movePoint w (c i) = c j by
    obtain ⟨w, hw, h⟩ := hij
    rw [hinj i j w hw h, hj1]
  refine exists_movePoint_eq fun f hf h => ?_
  by_contra h2
  have h3 := mt (expandInvariants_mem_maximalIdeal W (c j) (m := m) (f := ⟨f, hf⟩)).1 h2
  obtain ⟨u, hu⟩ := notMem_maximalIdeal.1 h3
  have h4 := hφ ⟨f, hf⟩
  rw [h, map_zero, h1, ← hu] at h4
  refine one_ne_zero (α := E) ?_
  rw [← hj1, ← u.mul_inv, Pi.single_mul, map_mul, h4, zero_mul]

end StatementNotions.GenusOne
