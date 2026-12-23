/-
The ratio of the square lengths of the long and the short roots: general facts, the table of the
Cartan matrices of finite type, and the types `A₁`, `A₂`, `B₂` and `G₂`.
-/
import Canon.RootSystem.LacingNumber
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.RootNormTable

/-!
# The ratio of the root lengths

For an indecomposable Cartan datum `C` the number `C.rootLengthRatio` is the integer part of the
quotient of the greatest by the least symmetrizer, and it depends on the Cartan matrix alone.
This file proves these facts, computes the ratio for every Cartan datum on one of the Cartan
matrices `CartanMatrix.A n`, `B n`, `C n`, `D n`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂` of Mathlib, and
for the Cartan data `typeA 1`, `typeA 2`, `typeB2` and `typeG2`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

section List

variable {C} {L : List (I → ℤ)} (hL : ∀ β, β ∈ C.roots ↔ β ∈ L)

include hL

/-- The ratio of the root lengths of an indecomposable Cartan datum whose roots are the elements of
the list `L`: the quotient of the square lengths of a longest root `β` and a shortest root `γ`. -/
theorem rootLengthRatio_eq_of_forall_mem (hC : C.IsIndecomposable) {β γ : I → ℤ} (hβ : β ∈ L)
    (hγ : γ ∈ L) (hmax : ∀ δ ∈ L, C.rootNorm δ ≤ C.rootNorm β)
    (hmin : ∀ δ ∈ L, C.rootNorm γ ≤ C.rootNorm δ) :
    C.rootLengthRatio = (C.rootNorm β / C.rootNorm γ).toNat := by
  have h1 : IsGreatest (C.rootNorm '' C.roots) (C.rootNorm β) :=
    ⟨⟨β, (hL β).2 hβ, rfl⟩, by rintro _ ⟨δ, hδ, rfl⟩; exact hmax δ ((hL δ).1 hδ)⟩
  have h2 : IsLeast (C.rootNorm '' C.roots) (C.rootNorm γ) :=
    ⟨⟨γ, (hL γ).2 hγ, rfl⟩, by rintro _ ⟨δ, hδ, rfl⟩; exact hmin δ ((hL δ).1 hδ)⟩
  rw [rootLengthRatio, if_pos hC, h1.csSup_eq, h2.csInf_eq]

end List

/-! ### General facts -/

section General

variable {C}

/-- The ratio of the root lengths of an indecomposable Cartan datum is the integer part of the
quotient of the greatest by the least square length of a root. -/
theorem IsIndecomposable.rootLengthRatio_eq (hC : C.IsIndecomposable) :
    C.rootLengthRatio = (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat :=
  if_pos hC

/-- The ratio of the root lengths of a Cartan datum that is not indecomposable is `0`. -/
theorem rootLengthRatio_of_not_isIndecomposable (hC : ¬ C.IsIndecomposable) :
    C.rootLengthRatio = 0 :=
  if_neg hC

/-- The ratio of the root lengths of an indecomposable Cartan datum is the integer part of the
quotient of the greatest symmetrizer `d i₀` by the least symmetrizer `d j₀`. -/
theorem IsIndecomposable.rootLengthRatio_eq_div (hC : C.IsIndecomposable) {i₀ j₀ : I}
    (hmax : ∀ i, C.d i ≤ C.d i₀) (hmin : ∀ i, C.d j₀ ≤ C.d i) :
    C.rootLengthRatio = C.d i₀ / C.d j₀ := by
  rw [hC.rootLengthRatio_eq, C.sSup_div_sInf_rootNorm_roots hmax hmin]

/-- The ratio of the root lengths of an indecomposable Cartan datum can be read off any positive
family `D` with `D i * a i j = D j * a j i`: it is the integer part of the quotient of the greatest
member `D i₀` by the least member `D j₀`. -/
theorem IsIndecomposable.rootLengthRatio_eq_div_of_symmetrizer (hC : C.IsIndecomposable)
    (D : I → ℕ) (hD0 : ∀ i, 0 < D i)
    (hD : ∀ i j, (D i : ℤ) * C.cartan i j = D j * C.cartan j i) {i₀ j₀ : I}
    (hmax : ∀ i, D i ≤ D i₀) (hmin : ∀ i, D j₀ ≤ D i) : C.rootLengthRatio = D i₀ / D j₀ := by
  rw [hC.rootLengthRatio_eq, hC.sSup_div_sInf_rootNorm_roots D hD0 hD hmax hmin]

/-- Two Cartan data with the same Cartan matrix have the same ratio of root lengths. -/
theorem rootLengthRatio_eq_of_cartan_eq {C' : CartanDatum I} (h : C'.cartan = C.cartan) :
    C'.rootLengthRatio = C.rootLengthRatio := by
  have hiff : C'.IsIndecomposable ↔ C.IsIndecomposable := by
    unfold IsIndecomposable
    rw [h]
  by_cases hC : C.IsIndecomposable
  · have : Nonempty I := hC.1
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
    rw [hC.rootLengthRatio_eq_div hi₀ hj₀]
    exact (hiff.mpr hC).rootLengthRatio_eq_div_of_symmetrizer C.d C.d_pos
      (fun i j => h ▸ C.symm i j) hi₀ hj₀
  · rw [rootLengthRatio_of_not_isIndecomposable hC,
      rootLengthRatio_of_not_isIndecomposable (fun h' => hC (hiff.mp h'))]

/-- The ratio of the root lengths of an indecomposable Cartan datum is positive. -/
theorem IsIndecomposable.rootLengthRatio_pos (hC : C.IsIndecomposable) : 0 < C.rootLengthRatio := by
  have : Nonempty I := hC.1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
  rw [hC.rootLengthRatio_eq_div hi₀ hj₀]
  exact Nat.div_pos (hj₀ i₀) (C.d_pos j₀)

/-- The ratio of the root lengths of an indecomposable Cartan datum whose Cartan matrix is symmetric
is `1`. -/
theorem IsIndecomposable.rootLengthRatio_of_isSymm (hC : C.IsIndecomposable)
    (h : C.cartan.IsSymm) : C.rootLengthRatio = 1 := by
  rw [hC.rootLengthRatio_eq, hC.sSup_div_sInf_rootNorm_roots_of_isSymm h]

/-- In an indecomposable Cartan datum the square length of a root is less than the ratio of
the root lengths plus one, times the square length of any root. -/
theorem IsIndecomposable.rootNorm_lt_succ_rootLengthRatio_mul (hC : C.IsIndecomposable)
    {β γ : I → ℤ} (hβ : β ∈ C.roots) (hγ : γ ∈ C.roots) :
    C.rootNorm β < (C.rootLengthRatio + 1) * C.rootNorm γ := by
  have : Nonempty I := hC.1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
  rw [hC.rootLengthRatio_eq_div hi₀ hj₀, hi, hj]
  have h1 : C.d i₀ < (C.d i₀ / C.d j₀ + 1) * C.d j₀ := by
    have := Nat.lt_div_mul_add (a := C.d i₀) (C.d_pos j₀)
    rw [add_mul, one_mul]
    exact this
  have h2 : (C.d i₀ / C.d j₀ + 1) * C.d j₀ ≤ (C.d i₀ / C.d j₀ + 1) * C.d j :=
    Nat.mul_le_mul_left _ (hj₀ j)
  have h3 : C.d i < (C.d i₀ / C.d j₀ + 1) * C.d j := lt_of_le_of_lt (hi₀ i) (lt_of_lt_of_le h1 h2)
  have h4 : ((C.d i : ℕ) : ℤ) < (((C.d i₀ / C.d j₀ + 1) * C.d j : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at h4 ⊢
  nlinarith [h4]

/-- In an indecomposable Cartan datum some root has at least the ratio of the root lengths times the
square length of some root: a longest and a shortest simple root. -/
theorem IsIndecomposable.exists_rootLengthRatio_mul_rootNorm_le (hC : C.IsIndecomposable) :
    ∃ β ∈ C.roots, ∃ γ ∈ C.roots, C.rootLengthRatio * C.rootNorm γ ≤ C.rootNorm β := by
  classical
  have : Nonempty I := hC.1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
  refine ⟨Pi.single i₀ 1, C.single_mem_roots i₀, Pi.single j₀ 1, C.single_mem_roots j₀, ?_⟩
  rw [hC.rootLengthRatio_eq_div hi₀ hj₀, rootNorm_single, rootNorm_single]
  have h : C.d i₀ / C.d j₀ * C.d j₀ ≤ C.d i₀ := Nat.div_mul_le_self _ _
  have h' : ((C.d i₀ / C.d j₀ * C.d j₀ : ℕ) : ℤ) ≤ (C.d i₀ : ℤ) := by exact_mod_cast h
  push_cast at h' ⊢
  nlinarith [h']

end General

/-! ### The table

Mathlib's Cartan matrices follow Bourbaki, `A i j = ⟨α_i, α_j^∨⟩`, while a Cartan datum has
`a i j = ⟨α_j, α_i^∨⟩`: a datum on `CartanMatrix.B n` is of type `C_n`, and a datum on
`CartanMatrix.C n` is of type `B_n`. -/

/-- Type `A_n`, `n ≥ 1`: every Cartan datum on `CartanMatrix.A` has ratio `1`. -/
theorem rootLengthRatio_of_cartan_eq_A {n : ℕ} {C : CartanDatum (Fin (n + 1))}
    (h : C.cartan = CartanMatrix.A (n + 1)) : C.rootLengthRatio = 1 := by
  rw [(isIndecomposable_of_cartan_eq_A h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_A h]

/-- Every Cartan datum on `CartanMatrix.B`, of rank at least two, has ratio `2`. -/
theorem rootLengthRatio_of_cartan_eq_B {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.B (n + 2)) : C.rootLengthRatio = 2 := by
  rw [(isIndecomposable_of_cartan_eq_B h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_B h]

/-- Every Cartan datum on `CartanMatrix.C`, of rank at least two, has ratio `2`. -/
theorem rootLengthRatio_of_cartan_eq_C {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.C (n + 2)) : C.rootLengthRatio = 2 := by
  rw [(isIndecomposable_of_cartan_eq_C h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_C h]

/-- Type `D_n`, `n ≥ 3`: every Cartan datum on `CartanMatrix.D` has ratio `1`. -/
theorem rootLengthRatio_of_cartan_eq_D {n : ℕ} {C : CartanDatum (Fin (n + 3))}
    (h : C.cartan = CartanMatrix.D (n + 3)) : C.rootLengthRatio = 1 := by
  rw [(isIndecomposable_of_cartan_eq_D h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_D h]

/-- Type `E₆`: every Cartan datum on `CartanMatrix.E₆` has ratio `1`. -/
theorem rootLengthRatio_of_cartan_eq_E₆ {C : CartanDatum (Fin 6)}
    (h : C.cartan = CartanMatrix.E₆) : C.rootLengthRatio = 1 := by
  rw [(isIndecomposable_of_cartan_eq_E₆ h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₆ h]

/-- Type `E₇`: every Cartan datum on `CartanMatrix.E₇` has ratio `1`. -/
theorem rootLengthRatio_of_cartan_eq_E₇ {C : CartanDatum (Fin 7)}
    (h : C.cartan = CartanMatrix.E₇) : C.rootLengthRatio = 1 := by
  rw [(isIndecomposable_of_cartan_eq_E₇ h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₇ h]

/-- Type `E₈`: every Cartan datum on `CartanMatrix.E₈` has ratio `1`. -/
theorem rootLengthRatio_of_cartan_eq_E₈ {C : CartanDatum (Fin 8)}
    (h : C.cartan = CartanMatrix.E₈) : C.rootLengthRatio = 1 := by
  rw [(isIndecomposable_of_cartan_eq_E₈ h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₈ h]

/-- Type `F₄`: every Cartan datum on `CartanMatrix.F₄` has ratio `2`. -/
theorem rootLengthRatio_of_cartan_eq_F₄ {C : CartanDatum (Fin 4)}
    (h : C.cartan = CartanMatrix.F₄) : C.rootLengthRatio = 2 := by
  rw [(isIndecomposable_of_cartan_eq_F₄ h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_F₄ h]

/-- Type `G₂`: every Cartan datum on `CartanMatrix.G₂` has ratio `3`. -/
theorem rootLengthRatio_of_cartan_eq_G₂ {C : CartanDatum (Fin 2)}
    (h : C.cartan = CartanMatrix.G₂) : C.rootLengthRatio = 3 := by
  rw [(isIndecomposable_of_cartan_eq_G₂ h).rootLengthRatio_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_G₂ h]

/-! ### The types of rank at most two -/

/-- The root length ratio of the Cartan datum of type `A₁` is `1`. -/
theorem typeA1_rootLengthRatio : (typeA 1).rootLengthRatio = 1 := by
  rw [rootLengthRatio_eq_of_forall_mem mem_roots_typeA1 (isIndecomposable_of_cartan_eq_A rfl)
    (β := ![1]) (γ := ![1]) (by decide) (by decide) (by decide) (by decide)]
  decide

/-- The root length ratio of the Cartan datum of type `A₂` is `1`. -/
theorem typeA2_rootLengthRatio : (typeA 2).rootLengthRatio = 1 := by
  rw [rootLengthRatio_eq_of_forall_mem mem_roots_typeA2 (isIndecomposable_of_cartan_eq_A rfl)
    (β := ![1, 0]) (γ := ![1, 0]) (by decide) (by decide) (by decide) (by decide)]
  decide

/-- The root length ratio of the Cartan datum of type `B₂` is `2`. -/
theorem typeB2_rootLengthRatio : typeB2.rootLengthRatio = 2 := by
  rw [rootLengthRatio_eq_of_forall_mem mem_roots_typeB2
    (isIndecomposable_of_cartan_eq_B (n := 0) rfl) (β := ![0, 1]) (γ := ![1, 0]) (by decide)
    (by decide) (by decide) (by decide)]
  decide

/-- The root length ratio of the Cartan datum of type `G₂` is `3`. -/
theorem typeG2_rootLengthRatio : typeG2.rootLengthRatio = 3 := by
  rw [rootLengthRatio_eq_of_forall_mem mem_roots_typeG2 (isIndecomposable_of_cartan_eq_G₂ rfl)
    (β := ![0, 1]) (γ := ![1, 0]) (by decide) (by decide) (by decide) (by decide)]
  decide

end CartanDatum

end QuantumGroup
