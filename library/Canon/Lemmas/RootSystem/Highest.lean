/-
Greatest roots, and the highest roots, Coxeter numbers and lacing numbers of the types `A₁`,
`A₂`, `B₂` and `G₂`.
-/
import Canon.RootSystem.Highest
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.RootNormTable

/-!
# Highest roots of the Cartan data of rank at most two

The value of `greatestRoot S` is the greatest element of `S`, if there is one.  For a Cartan
datum whose roots are the elements of a list, this gives criteria for the highest root, the
highest short root and the lacing number that are checked by evaluation, and with them the
values for the Cartan data `typeA 1`, `typeA 2`, `typeB2` and `typeG2`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*}

/-- The greatest element of a set of root lattice elements, if there is one, is the value of
`greatestRoot`. -/
theorem greatestRoot_eq_of_isGreatest {S : Set (I → ℤ)} {θ : I → ℤ} (h : IsGreatest S θ) :
    greatestRoot S = θ := by
  classical
  exact dite_choose_eq_of_isGreatest h

/-- If a set of root lattice elements has no greatest element, the value of `greatestRoot` is
`0`. -/
theorem greatestRoot_eq_zero {S : Set (I → ℤ)} (h : ¬ ∃ θ, IsGreatest S θ) :
    greatestRoot S = 0 := by
  rw [greatestRoot, dif_neg]
  rintro ⟨θ, h1, h2⟩
  exact h ⟨θ, h1, fun β hβ => h2 β hβ⟩

/-- If a set of root lattice elements has a greatest element, `greatestRoot` is that element. -/
theorem isGreatest_greatestRoot {S : Set (I → ℤ)} (h : ∃ θ, IsGreatest S θ) :
    IsGreatest S (greatestRoot S) := by
  obtain ⟨θ, hθ⟩ := h
  rw [greatestRoot_eq_of_isGreatest hθ]
  exact hθ

variable [Fintype I] (C : CartanDatum I)

/-- The highest root is the greatest root, if there is one. -/
theorem highestRoot_eq_of_isGreatest {θ : I → ℤ} (h : IsGreatest C.roots θ) :
    C.highestRoot = θ :=
  greatestRoot_eq_of_isGreatest h

/-- The highest short root is the greatest short root, if there is one. -/
theorem highestShortRoot_eq_of_isGreatest {φ : I → ℤ} (h : IsGreatest C.shortRoots φ) :
    C.highestShortRoot = φ :=
  greatestRoot_eq_of_isGreatest h

/-- If all roots have the same square length, every root is short. -/
theorem shortRoots_eq_roots (h : ∀ β ∈ C.roots, ∀ γ ∈ C.roots, C.rootNorm β = C.rootNorm γ) :
    C.shortRoots = C.roots :=
  Set.ext fun β => ⟨fun hβ => hβ.1, fun hβ => ⟨hβ, fun γ hγ => (h β hβ γ hγ).le⟩⟩

/-- If all roots have the same square length, the highest short root is the highest root. -/
theorem highestShortRoot_eq_highestRoot
    (h : ∀ β ∈ C.roots, ∀ γ ∈ C.roots, C.rootNorm β = C.rootNorm γ) :
    C.highestShortRoot = C.highestRoot := by
  rw [highestShortRoot, C.shortRoots_eq_roots h, highestRoot]

section List

variable {C} {L : List (I → ℤ)} (hL : ∀ β, β ∈ C.roots ↔ β ∈ L)

include hL

/-- The highest root of a Cartan datum whose roots are the elements of the list `L`. -/
theorem highestRoot_eq_of_forall_mem {θ : I → ℤ} (hθ : θ ∈ L)
    (h : ∀ β ∈ L, ∀ i, β i ≤ θ i) : C.highestRoot = θ :=
  C.highestRoot_eq_of_isGreatest ⟨(hL θ).2 hθ, fun β hβ i => h β ((hL β).1 hβ) i⟩

/-- The highest short root of a Cartan datum whose roots are the elements of the list `L`. -/
theorem highestShortRoot_eq_of_forall_mem {φ : I → ℤ} (hφ : φ ∈ L)
    (hshort : ∀ γ ∈ L, C.rootNorm φ ≤ C.rootNorm γ)
    (h : ∀ β ∈ L, (∀ γ ∈ L, C.rootNorm β ≤ C.rootNorm γ) → ∀ i, β i ≤ φ i) :
    C.highestShortRoot = φ :=
  C.highestShortRoot_eq_of_isGreatest
    ⟨⟨(hL φ).2 hφ, fun γ hγ => hshort γ ((hL γ).1 hγ)⟩, fun β hβ i =>
      h β ((hL β).1 hβ.1) (fun γ hγ => hβ.2 γ ((hL γ).2 hγ)) i⟩

/-- The lacing number of an indecomposable Cartan datum whose roots are the elements of the list
`L`: the quotient of the square lengths of a longest root `β` and a shortest root `γ`. -/
theorem lacingNumber_eq_of_forall_mem (hC : C.IsIndecomposable) {β γ : I → ℤ} (hβ : β ∈ L)
    (hγ : γ ∈ L) (hmax : ∀ δ ∈ L, C.rootNorm δ ≤ C.rootNorm β)
    (hmin : ∀ δ ∈ L, C.rootNorm γ ≤ C.rootNorm δ) :
    C.lacingNumber = (C.rootNorm β / C.rootNorm γ).toNat := by
  have h1 : IsGreatest (C.rootNorm '' C.roots) (C.rootNorm β) :=
    ⟨⟨β, (hL β).2 hβ, rfl⟩, by rintro _ ⟨δ, hδ, rfl⟩; exact hmax δ ((hL δ).1 hδ)⟩
  have h2 : IsLeast (C.rootNorm '' C.roots) (C.rootNorm γ) :=
    ⟨⟨γ, (hL γ).2 hγ, rfl⟩, by rintro _ ⟨δ, hδ, rfl⟩; exact hmin δ ((hL δ).1 hδ)⟩
  rw [lacingNumber, if_pos hC, h1.csSup_eq, h2.csInf_eq]

end List

/-! ### The lacing number -/

section Lacing

variable {C}

/-- The lacing number of an indecomposable Cartan datum is the integer part of the quotient of
the greatest by the least square length of a root. -/
theorem IsIndecomposable.lacingNumber_eq (hC : C.IsIndecomposable) :
    C.lacingNumber = (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat :=
  if_pos hC

/-- The lacing number of a Cartan datum that is not indecomposable is `0`. -/
theorem lacingNumber_of_not_isIndecomposable (hC : ¬ C.IsIndecomposable) : C.lacingNumber = 0 :=
  if_neg hC

/-- The lacing number of an indecomposable Cartan datum is the integer part of the quotient of
the greatest symmetrizer `d i₀` by the least symmetrizer `d j₀`. -/
theorem IsIndecomposable.lacingNumber_eq_div (hC : C.IsIndecomposable) {i₀ j₀ : I}
    (hmax : ∀ i, C.d i ≤ C.d i₀) (hmin : ∀ i, C.d j₀ ≤ C.d i) :
    C.lacingNumber = C.d i₀ / C.d j₀ := by
  rw [hC.lacingNumber_eq, C.sSup_div_sInf_rootNorm_roots hmax hmin]

/-- The lacing number of an indecomposable Cartan datum can be read off any positive family `D`
with `D i * a i j = D j * a j i`: it is the integer part of the quotient of the greatest member
`D i₀` by the least member `D j₀`. -/
theorem IsIndecomposable.lacingNumber_eq_div_of_symmetrizer (hC : C.IsIndecomposable)
    (D : I → ℕ) (hD0 : ∀ i, 0 < D i)
    (hD : ∀ i j, (D i : ℤ) * C.cartan i j = D j * C.cartan j i) {i₀ j₀ : I}
    (hmax : ∀ i, D i ≤ D i₀) (hmin : ∀ i, D j₀ ≤ D i) : C.lacingNumber = D i₀ / D j₀ := by
  rw [hC.lacingNumber_eq, hC.sSup_div_sInf_rootNorm_roots D hD0 hD hmax hmin]

/-- Two Cartan data with the same Cartan matrix have the same lacing number. -/
theorem lacingNumber_eq_of_cartan_eq {C' : CartanDatum I} (h : C'.cartan = C.cartan) :
    C'.lacingNumber = C.lacingNumber := by
  have hiff : C'.IsIndecomposable ↔ C.IsIndecomposable := by
    unfold IsIndecomposable
    rw [h]
  by_cases hC : C.IsIndecomposable
  · have : Nonempty I := hC.1
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
    rw [hC.lacingNumber_eq_div hi₀ hj₀]
    exact (hiff.mpr hC).lacingNumber_eq_div_of_symmetrizer C.d C.d_pos
      (fun i j => h ▸ C.symm i j) hi₀ hj₀
  · rw [lacingNumber_of_not_isIndecomposable hC,
      lacingNumber_of_not_isIndecomposable (fun h' => hC (hiff.mp h'))]

/-- The lacing number of an indecomposable Cartan datum is positive. -/
theorem IsIndecomposable.lacingNumber_pos (hC : C.IsIndecomposable) : 0 < C.lacingNumber := by
  have : Nonempty I := hC.1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
  rw [hC.lacingNumber_eq_div hi₀ hj₀]
  exact Nat.div_pos (hj₀ i₀) (C.d_pos j₀)

/-- The lacing number of an indecomposable Cartan datum whose Cartan matrix is symmetric
is `1`. -/
theorem IsIndecomposable.lacingNumber_of_isSymm (hC : C.IsIndecomposable)
    (h : C.cartan.IsSymm) : C.lacingNumber = 1 := by
  rw [hC.lacingNumber_eq, hC.sSup_div_sInf_rootNorm_roots_of_isSymm h]

/-- In an indecomposable Cartan datum the square length of a root is less than the lacing number
plus one, times the square length of any root. -/
theorem IsIndecomposable.rootNorm_lt_succ_lacingNumber_mul (hC : C.IsIndecomposable)
    {β γ : I → ℤ} (hβ : β ∈ C.roots) (hγ : γ ∈ C.roots) :
    C.rootNorm β < (C.lacingNumber + 1) * C.rootNorm γ := by
  have : Nonempty I := hC.1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
  rw [hC.lacingNumber_eq_div hi₀ hj₀, hi, hj]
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

/-- In an indecomposable Cartan datum some root has at least the lacing number times the square
length of some root: a longest and a shortest simple root. -/
theorem IsIndecomposable.exists_lacingNumber_mul_rootNorm_le (hC : C.IsIndecomposable) :
    ∃ β ∈ C.roots, ∃ γ ∈ C.roots, C.lacingNumber * C.rootNorm γ ≤ C.rootNorm β := by
  classical
  have : Nonempty I := hC.1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max C.d
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min C.d
  refine ⟨Pi.single i₀ 1, C.single_mem_roots i₀, Pi.single j₀ 1, C.single_mem_roots j₀, ?_⟩
  rw [hC.lacingNumber_eq_div hi₀ hj₀, rootNorm_single, rootNorm_single]
  have h : C.d i₀ / C.d j₀ * C.d j₀ ≤ C.d i₀ := Nat.div_mul_le_self _ _
  have h' : ((C.d i₀ / C.d j₀ * C.d j₀ : ℕ) : ℤ) ≤ (C.d i₀ : ℤ) := by exact_mod_cast h
  push_cast at h' ⊢
  nlinarith [h']

end Lacing

/-! ### The table of lacing numbers

Mathlib's Cartan matrices follow Bourbaki, `A i j = ⟨α_i, α_j^∨⟩`, while a Cartan datum has
`a i j = ⟨α_j, α_i^∨⟩`: a datum on `CartanMatrix.B n` is of type `C_n`, and a datum on
`CartanMatrix.C n` is of type `B_n`. -/

/-- Type `A_n`, `n ≥ 1`: every Cartan datum on `CartanMatrix.A` has lacing number `1`. -/
theorem lacingNumber_of_cartan_eq_A {n : ℕ} {C : CartanDatum (Fin (n + 1))}
    (h : C.cartan = CartanMatrix.A (n + 1)) : C.lacingNumber = 1 := by
  rw [(isIndecomposable_of_cartan_eq_A h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_A h]

/-- Every Cartan datum on `CartanMatrix.B`, of rank at least two, has lacing number `2`. -/
theorem lacingNumber_of_cartan_eq_B {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.B (n + 2)) : C.lacingNumber = 2 := by
  rw [(isIndecomposable_of_cartan_eq_B h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_B h]

/-- Every Cartan datum on `CartanMatrix.C`, of rank at least two, has lacing number `2`. -/
theorem lacingNumber_of_cartan_eq_C {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.C (n + 2)) : C.lacingNumber = 2 := by
  rw [(isIndecomposable_of_cartan_eq_C h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_C h]

/-- Type `D_n`, `n ≥ 3`: every Cartan datum on `CartanMatrix.D` has lacing number `1`. -/
theorem lacingNumber_of_cartan_eq_D {n : ℕ} {C : CartanDatum (Fin (n + 3))}
    (h : C.cartan = CartanMatrix.D (n + 3)) : C.lacingNumber = 1 := by
  rw [(isIndecomposable_of_cartan_eq_D h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_D h]

/-- Type `E₆`: every Cartan datum on `CartanMatrix.E₆` has lacing number `1`. -/
theorem lacingNumber_of_cartan_eq_E₆ {C : CartanDatum (Fin 6)}
    (h : C.cartan = CartanMatrix.E₆) : C.lacingNumber = 1 := by
  rw [(isIndecomposable_of_cartan_eq_E₆ h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₆ h]

/-- Type `E₇`: every Cartan datum on `CartanMatrix.E₇` has lacing number `1`. -/
theorem lacingNumber_of_cartan_eq_E₇ {C : CartanDatum (Fin 7)}
    (h : C.cartan = CartanMatrix.E₇) : C.lacingNumber = 1 := by
  rw [(isIndecomposable_of_cartan_eq_E₇ h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₇ h]

/-- Type `E₈`: every Cartan datum on `CartanMatrix.E₈` has lacing number `1`. -/
theorem lacingNumber_of_cartan_eq_E₈ {C : CartanDatum (Fin 8)}
    (h : C.cartan = CartanMatrix.E₈) : C.lacingNumber = 1 := by
  rw [(isIndecomposable_of_cartan_eq_E₈ h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₈ h]

/-- Type `F₄`: every Cartan datum on `CartanMatrix.F₄` has lacing number `2`. -/
theorem lacingNumber_of_cartan_eq_F₄ {C : CartanDatum (Fin 4)}
    (h : C.cartan = CartanMatrix.F₄) : C.lacingNumber = 2 := by
  rw [(isIndecomposable_of_cartan_eq_F₄ h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_F₄ h]

/-- Type `G₂`: every Cartan datum on `CartanMatrix.G₂` has lacing number `3`. -/
theorem lacingNumber_of_cartan_eq_G₂ {C : CartanDatum (Fin 2)}
    (h : C.cartan = CartanMatrix.G₂) : C.lacingNumber = 3 := by
  rw [(isIndecomposable_of_cartan_eq_G₂ h).lacingNumber_eq,
    sSup_div_sInf_rootNorm_roots_of_cartan_eq_G₂ h]

/-! ### Type `A₁` -/

theorem typeA1_highestRoot : (typeA 1).highestRoot = ![1] :=
  highestRoot_eq_of_forall_mem mem_roots_typeA1 (by decide) (by decide)

theorem typeA1_highestShortRoot : (typeA 1).highestShortRoot = ![1] :=
  highestShortRoot_eq_of_forall_mem mem_roots_typeA1 (by decide) (by decide) (by decide)

theorem typeA1_coxeterNumber : (typeA 1).coxeterNumber = 2 := by
  rw [coxeterNumber, typeA1_highestShortRoot]
  decide

theorem typeA1_dualCoxeterNumber : (typeA 1).dualCoxeterNumber = 2 := by
  rw [dualCoxeterNumber, typeA1_highestRoot]
  decide

theorem typeA1_lacingNumber : (typeA 1).lacingNumber = 1 := by
  rw [lacingNumber_eq_of_forall_mem mem_roots_typeA1 (isIndecomposable_of_cartan_eq_A rfl)
    (β := ![1]) (γ := ![1]) (by decide) (by decide) (by decide) (by decide)]
  decide

/-! ### Type `A₂` -/

theorem typeA2_highestRoot : (typeA 2).highestRoot = ![1, 1] :=
  highestRoot_eq_of_forall_mem mem_roots_typeA2 (by decide) (by decide)

theorem typeA2_highestShortRoot : (typeA 2).highestShortRoot = ![1, 1] :=
  highestShortRoot_eq_of_forall_mem mem_roots_typeA2 (by decide) (by decide) (by decide)

theorem typeA2_coxeterNumber : (typeA 2).coxeterNumber = 3 := by
  rw [coxeterNumber, typeA2_highestShortRoot]
  decide

theorem typeA2_dualCoxeterNumber : (typeA 2).dualCoxeterNumber = 3 := by
  rw [dualCoxeterNumber, typeA2_highestRoot]
  decide

theorem typeA2_lacingNumber : (typeA 2).lacingNumber = 1 := by
  rw [lacingNumber_eq_of_forall_mem mem_roots_typeA2 (isIndecomposable_of_cartan_eq_A rfl)
    (β := ![1, 0]) (γ := ![1, 0]) (by decide) (by decide) (by decide) (by decide)]
  decide

/-! ### Type `B₂`, the first simple root being short -/

theorem typeB2_highestRoot : typeB2.highestRoot = ![2, 1] :=
  highestRoot_eq_of_forall_mem mem_roots_typeB2 (by decide) (by decide)

theorem typeB2_highestShortRoot : typeB2.highestShortRoot = ![1, 1] :=
  highestShortRoot_eq_of_forall_mem mem_roots_typeB2 (by decide) (by decide) (by decide)

theorem typeB2_coxeterNumber : typeB2.coxeterNumber = 4 := by
  rw [coxeterNumber, typeB2_highestShortRoot]
  decide

theorem typeB2_dualCoxeterNumber : typeB2.dualCoxeterNumber = 3 := by
  rw [dualCoxeterNumber, typeB2_highestRoot]
  decide

theorem typeB2_lacingNumber : typeB2.lacingNumber = 2 := by
  rw [lacingNumber_eq_of_forall_mem mem_roots_typeB2
    (isIndecomposable_of_cartan_eq_B (n := 0) rfl) (β := ![0, 1]) (γ := ![1, 0]) (by decide)
    (by decide) (by decide) (by decide)]
  decide

/-! ### Type `G₂`, the first simple root being short -/

theorem typeG2_highestRoot : typeG2.highestRoot = ![3, 2] :=
  highestRoot_eq_of_forall_mem mem_roots_typeG2 (by decide) (by decide)

theorem typeG2_highestShortRoot : typeG2.highestShortRoot = ![2, 1] :=
  highestShortRoot_eq_of_forall_mem mem_roots_typeG2 (by decide) (by decide) (by decide)

theorem typeG2_coxeterNumber : typeG2.coxeterNumber = 6 := by
  rw [coxeterNumber, typeG2_highestShortRoot]
  decide

theorem typeG2_dualCoxeterNumber : typeG2.dualCoxeterNumber = 4 := by
  rw [dualCoxeterNumber, typeG2_highestRoot]
  decide

theorem typeG2_lacingNumber : typeG2.lacingNumber = 3 := by
  rw [lacingNumber_eq_of_forall_mem mem_roots_typeG2 (isIndecomposable_of_cartan_eq_G₂ rfl)
    (β := ![0, 1]) (γ := ![1, 0]) (by decide) (by decide) (by decide) (by decide)]
  decide

end CartanDatum

end QuantumGroup
