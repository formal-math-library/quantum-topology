/-
The iterated twist turns the generators of the braid representation into R-matrices.
-/
import Canon.Lemmas.Lie.Cabling.Units
import Canon.Lemmas.StrandChord.BraidRepTwist

/-!
# The iterated twist

Let `F` be an invertible series over `U(g) ⊗ U(g)` whose counit in the first factor is `1`, `Φ`
one over the third tensor power with invariant coefficients that the twist by `F⁻¹` carries to
`1`, and `E` an invariant symmetric one over the square.  On `n` factors let `G` be
`F₀ F₁ ⋯ F_{n-1}`, `F_j` being `F` with its first factor spread over the factors `0, …, j - 1`
and its second placed in the factor `j`.  In the semidirect product with the permutations, the
conjugate by `G` of `Φᵢ⁻¹ (Eᵢ sᵢ) Φᵢ` is `sᵢ` followed by `R = F₂₁ E F⁻¹` on the factors
`i`, `i + 1` (`UniversalEnvelopingAlgebra.conj_twistPower_gen`).
-/

open scoped TensorProduct
open SemidirectProduct StrandChord StrandChord.BraidRep Braid Braid.BraidGroup

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The product `F₀ F₁ ⋯ F_{m-1}` on `n` factors, `F_j` being `F` with its first factor spread
over the factors `0, …, j - 1` and its second placed in the factor `j`. -/
noncomputable def twistPower
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (n : ℕ) :
    ℕ → (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
  | 0 => 1
  | m + 1 => twistPower F n m * seriesPullU k g (nest n m) F

variable {F E : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  {Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ} {n : ℕ}

/-- The condition that the twist by `F⁻¹` carries `Φ` to `1`, as `F₁₂ (Δ ⊗ id)F = F₂₃ (id ⊗ Δ)F Φ`
in the group of units. -/
theorem seriesPullU_twist_eq (hJ : twistedAssociator k g F⁻¹ Φ.val = 1) :
    seriesPullU k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) F *
        seriesPullU k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) F =
      seriesPullU k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) F *
        seriesPullU k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) F * Φ := by
  rw [twistedAssociator_inv, legs_succEmb_two, comulAt_one_two, comulAt_zero_two,
    legs_castSuccEmb_two] at hJ
  have h1 : seriesPullU k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) F *
        seriesPullU k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) F * Φ *
      (seriesPullU k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) F)⁻¹ *
      (seriesPullU k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) F)⁻¹ = 1 := by
    apply Units.ext
    rw [← map_inv, ← map_inv]
    exact hJ
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  exact h1.symm

/-- The factors `F_i F_{i+1}` are `F_{i,i+1} F_{(<i),(i,i+1)} Φ_i`. -/
theorem seriesPullU_nest_mul_nest (hJ : twistedAssociator k g F⁻¹ Φ.val = 1) (i : ℕ) :
    seriesPullU k g (nest n i) F * seriesPullU k g (nest n (i + 1)) F =
      seriesPullU k g (pair n i) F * seriesPullU k g (nestPair n i) F *
        seriesPullU k g (cab n i) Φ := by
  have h := congrArg (seriesPullU k g (cab n i)) (seriesPullU_twist_eq hJ)
  rw [map_mul, map_mul, map_mul] at h
  rwa [seriesPullU_seriesPullU k g _ _ (c := nest n i) (fun a => by
      unfold cab nest; split_ifs <;> first | omega | rfl),
    seriesPullU_seriesPullU k g _ _ (c := nest n (i + 1)) (fun a => by
      unfold cab nest; split_ifs <;> first | omega | rfl),
    seriesPullU_seriesPullU k g _ _ (c := pair n i) (fun a => by
      unfold cab pair; split_ifs <;> first | omega | rfl),
    seriesPullU_seriesPullU k g _ _ (c := nestPair n i) (fun a => by
      unfold cab nestPair; split_ifs <;> first | omega | rfl)] at h

/-- The product `F₀ ⋯ F_{m-1}` with `m ≤ i` commutes with what lies on the factors `i`, `i + 1`
and the transposition of these factors. -/
theorem commute_inl_twistPower (F x : (PowerSeries (⨂[k] (_ : Fin 2),
    UniversalEnvelopingAlgebra k g))ˣ) (i : Fin (n - 1)) {m : ℕ} (hm : m ≤ i.val) :
    Commute (inl (twistPower k g F n m) :
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
          ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n))
      (inr (adjSwap n i) * inl (seriesPullU k g (pair n i.val) x)) := by
  induction m with
  | zero => rw [twistPower, map_one]; exact Commute.one_left _
  | succ m ih =>
    rw [twistPower, map_mul]
    refine (ih (by omega)).mul_left (Commute.mul_right ?_ ?_)
    · show inl _ * inr (adjSwap n i) = inr (adjSwap n i) * inl _
      rw [inr_mul_inl, seriesPermAut_seriesPullU k g _ _ _ (nest_adjSwap n i (Or.inl (by omega)))]
    · exact (commute_seriesPullU_of_disjoint k g _ _
        (nest_eq_none_or_pair_eq_none n i (by omega)) F x).map inl

/-- The product up to `m ≥ i + 2` conjugates a generator as the product up to `i + 2` does. -/
theorem conj_twistPower_succ (hEinv : ∀ d, PowerSeries.coeff d E.val ∈ invariantsOn k g (Fin 2))
    (hΦinv : ∀ d, PowerSeries.coeff d Φ.val ∈ invariantsOn k g (Fin 3)) (i : Fin (n - 1))
    {m : ℕ} (hm : i.val + 2 ≤ m) :
    Commute (inl (seriesPullU k g (nest n m) F) :
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
          ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n))
      ((inl (seriesPullU k g (cab n i.val) Φ))⁻¹ *
        (inl (seriesPullU k g (pair n i.val) E) * inr (adjSwap n i)) *
        inl (seriesPullU k g (cab n i.val) Φ)) := by
  have h1 : Commute (inl (seriesPullU k g (nest n m) F) :
      (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
        ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n))
      (inl (seriesPullU k g (cab n i.val) Φ)) :=
    (commute_seriesPullU_of_fibre k g _ _ 0
      (nest_eq_some_zero_of_cab_ne_none n i hm) F hΦinv).map inl
  exact (h1.inv_right.mul_right (commute_inl_mul_inr
    (commute_seriesPullU_of_fibre k g _ _ 0
      (nest_eq_some_zero_of_pair_ne_none n i hm) F hEinv)
    (seriesPermAut_seriesPullU k g _ _ _ (nest_adjSwap n i (Or.inr hm)) F))).mul_right h1

/-- **The iterated twist.**  The conjugate by `F₀ ⋯ F_{m-1}`, for `m ≥ i + 2`, of the generator
`Φᵢ⁻¹ (Eᵢ sᵢ) Φᵢ` is `sᵢ` followed by `F₂₁ E F⁻¹` on the factors `i` and `i + 1`. -/
theorem conj_twistPower_gen (hJ : twistedAssociator k g F⁻¹ Φ.val = 1)
    (hΦinv : ∀ d, PowerSeries.coeff d Φ.val ∈ invariantsOn k g (Fin 3))
    (hEinv : ∀ d, PowerSeries.coeff d E.val ∈ invariantsOn k g (Fin 2))
    (hEsymm : seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) E = E)
    (i : Fin (n - 1)) {m : ℕ} (hm : i.val + 2 ≤ m) :
    (inl (twistPower k g F n m) :
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
          ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n)) *
      ((inl (seriesPullU k g (cab n i.val) Φ))⁻¹ *
        (inl (seriesPullU k g (pair n i.val) E) * inr (adjSwap n i)) *
        inl (seriesPullU k g (cab n i.val) Φ)) * (inl (twistPower k g F n m))⁻¹ =
      inr (adjSwap n i) * inl (seriesPullU k g (pair n i.val)
        (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F * E * F⁻¹)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [twistPower, twistPower, mul_assoc (twistPower k g F n i.val),
      seriesPullU_nest_mul_nest hJ]
    have hB : Commute (inl (seriesPullU k g (nestPair n i.val) F) :
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
          ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n))
        (inl (seriesPullU k g (pair n i.val) E) * inr (adjSwap n i)) :=
      commute_inl_mul_inr
        (commute_seriesPullU_of_fibre k g _ _ 1 (nestPair_eq_some_one_of_pair_ne_none n i) F hEinv)
        (seriesPermAut_seriesPullU k g _ _ _ (nestPair_adjSwap n i) F)
    have hswap : ∀ x, seriesPermAut k g (Fin n) (adjSwap n i) (seriesPullU k g (pair n i.val) x) =
        seriesPullU k g (pair n i.val)
          (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) x) := by
      intro x
      rw [seriesPermAut_seriesPullU k g _ _ _ (pair_adjSwap n i) x,
        seriesPullU_seriesPullU k g _ _ (fun a => rfl)]
    have key : (inl (seriesPullU k g (pair n i.val) F) :
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
          ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n)) *
        (inl (seriesPullU k g (pair n i.val) E) * inr (adjSwap n i)) *
        (inl (seriesPullU k g (pair n i.val) F))⁻¹ =
        inr (adjSwap n i) * inl (seriesPullU k g (pair n i.val)
          (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F * E * F⁻¹)) := by
      have hswap2 : seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
          (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F) = F := by
        rw [seriesPullU_seriesPullU k g _ _ (c := some) (by decide)]
        exact Units.ext (map_pull_some k g F.val)
      have hR : seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
          (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F * E * F⁻¹) =
          F * E * (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F)⁻¹ := by
        rw [map_mul (seriesPullU k g _), map_mul (seriesPullU k g _),
          map_inv (seriesPullU k g _), hswap2, hEsymm]
      rw [inr_mul_inl, hswap, hR, mul_assoc, mul_assoc, ← map_inv inl, inr_mul_inl,
        map_inv (seriesPermAut k g (Fin n) (adjSwap n i)), hswap]
      simp only [map_mul, map_inv, mul_assoc]
    calc _ = inl (twistPower k g F n i.val) *
          (inl (seriesPullU k g (pair n i.val) F) *
            (inl (seriesPullU k g (nestPair n i.val) F) *
              (inl (seriesPullU k g (pair n i.val) E) * inr (adjSwap n i)) *
              (inl (seriesPullU k g (nestPair n i.val) F))⁻¹) *
            (inl (seriesPullU k g (pair n i.val) F))⁻¹) *
          (inl (twistPower k g F n i.val))⁻¹ := by simp only [map_mul]; group
      _ = _ := by
        rw [hB.mul_inv_cancel, key, (commute_inl_twistPower F _ i le_rfl).mul_inv_cancel]
  | succ m hm ih =>
    rw [twistPower, map_mul, mul_inv_rev]
    calc _ = inl (twistPower k g F n m) * (inl (seriesPullU k g (nest n m) F) *
          ((inl (seriesPullU k g (cab n i.val) Φ))⁻¹ *
            (inl (seriesPullU k g (pair n i.val) E) * inr (adjSwap n i)) *
            inl (seriesPullU k g (cab n i.val) Φ)) *
          (inl (seriesPullU k g (nest n m) F))⁻¹) *
          (inl (twistPower k g F n m))⁻¹ := by group
      _ = _ := by rw [(conj_twistPower_succ hEinv hΦinv i hm).mul_inv_cancel, ih]

end UniversalEnvelopingAlgebra
