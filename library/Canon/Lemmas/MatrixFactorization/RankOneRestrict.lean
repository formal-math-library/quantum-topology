/-
A factorization of rank one whose differential is a power of a variable, over the polynomial ring
in the other variables.
-/
import Canon.Lemmas.MatrixFactorization.ComplexEquiv
import Canon.Lemmas.MatrixFactorization.Substitution

/-!
# Elimination of a variable from a factorization of rank one

Let `x_t` be the only variable outside the image of `f : κ → ι`, and let `M` be a graded
factorization over the polynomial ring in the variables `ι` with two basis elements `g₀`, `g₁`
whose differential takes `g₀` to `q x_tᵏ g₁`, with `q ≠ 0` rational, and `g₁` to zero.  Over the
polynomial ring in the variables `κ` the factorization `M` has the basis `x_tⁱ g₀`, `x_tⁱ g₁`,
and the differential matches `x_tⁱ g₀` with `q x_tⁱ⁺ᵏ g₁`; what is left are the `k` elements
`g₁, x_t g₁, …, x_tᵏ⁻¹ g₁`, with zero differential.  The maps are written out:

* `x_tⁱ g₁ ↦ cᵢ` for `i < k` and all other basis elements to zero, onto a factorization with
  zero differential and basis `c₀, …, cₖ₋₁`;
* the section `cᵢ ↦ x_tⁱ g₁`;
* the homotopy `x_tⁱ⁺ᵏ g₁ ↦ q⁻¹ x_tⁱ g₀`, all other basis elements to zero.

## Main results

* `MatrixFactorization.GradedFactorization.nonempty_hmfIso_restrict_of_two`: the isomorphism in
  the homotopy category of graded factorizations.
* `MatrixFactorization.ComplexEquiv.single_of_hmfIso`: factorizations that are isomorphic in the
  homotopy category are equivalent as complexes concentrated in one degree.
-/

open CategoryTheory

namespace MatrixFactorization

section

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

instance : Limits.HasZeroObject (hmfAll ι n w) :=
  ⟨⟨_, (toHmfAll ι n w).map_isZero (Limits.isZero_zero _)⟩⟩

/-- Graded factorizations that are isomorphic in the homotopy category give equivalent complexes
when they are placed in cohomological degree `0`. -/
theorem ComplexEquiv.single_of_hmfIso {M N : GradedFactorization ι n w}
    (e : (toHmfAll ι n w).obj M ≅ (toHmfAll ι n w).obj N) :
    ComplexEquiv ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) :=
  ComplexEquiv.of_hmfIso
    ((HomologicalComplex.singleMapHomologicalComplex (toHmfAll ι n w) (ComplexShape.up ℤ) 0).app M
      ≪≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (toHmfAll ι n w) (ComplexShape.up ℤ)
        0).app N).symm)

/-- A linear map that takes every basis element to zero or to a rational multiple of a basis
element, of the parity shifted by `ε` and of the degree raised by `k`, is graded of parity shift
`ε` and degree `k`. -/
theorem isGradedMap_of_apply_basis_eq_smul {M N : Type} [AddCommGroup M]
    [Module (MvPolynomial ι ℚ) M] [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ}
    (hf : ∀ g, f (b g) = 0 ∨ ∃ (q : ℚ) (h : H),
      f (b g) = (MvPolynomial.C q : MvPolynomial ι ℚ) • c h ∧ pc h = pb g + ε ∧ dc h = db g + k) :
    IsGradedMap b pb db c pc dc f ε k := by
  classical
  intro g h
  rcases hf g with h0 | ⟨q, h', hq, hp, hd⟩
  · rw [h0]
    simp [HasDegree.zero]
  · rw [hq, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hh : h' = h
    · subst hh
      refine ⟨fun hne => absurd hp hne, ?_⟩
      rw [if_pos rfl, hd, sub_self, smul_eq_mul, mul_one]
      exact MvPolynomial.isWeightedHomogeneous_C _ q
    · rw [if_neg hh, smul_zero]
      exact ⟨fun _ => rfl, HasDegree.zero _⟩

end

namespace GradedFactorization

variable {ι κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ} {f : κ → ι} (hf : Function.Injective f)
  (M : GradedFactorization ι n (MvPolynomial.rename f w))

/-- An element of the basis of a restricted factorization is a monomial in the variables outside
the image of `f` times an element of the basis of the factorization. -/
theorem restrict_basis_apply (g : M.Gen) (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.restrict f hf).basis (g, m)
      = (MvPolynomial.monomial (m.mapDomain Subtype.val) 1 : MvPolynomial ι ℚ) • M.basis g := by
  rw [← splitVariables_symm_monomial_one f hf m]
  exact restrictBasis_apply hf M.basis g m

/-- The differential of a restricted factorization on a basis element, when the differential of
the factorization takes the underlying basis element to a rational multiple of a monomial in the
variables outside the image of `f` times a basis element. -/
theorem restrict_d_basis_of_eq {g g' : M.Gen} {q : ℚ} {a : {i // i ∉ Set.range f} →₀ ℕ}
    (hg : M.d (M.basis g)
      = (MvPolynomial.monomial (a.mapDomain Subtype.val) q : MvPolynomial ι ℚ) • M.basis g')
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.restrict f hf).d ((M.restrict f hf).basis (g, m))
      = (MvPolynomial.C q : MvPolynomial κ ℚ) • (M.restrict f hf).basis (g', m + a) := by
  rw [restrict_basis_apply, restrict_basis_apply]
  show M.d ((MvPolynomial.monomial (m.mapDomain Subtype.val) 1 : MvPolynomial ι ℚ) • M.basis g)
    = (MvPolynomial.rename f (MvPolynomial.C q) : MvPolynomial ι ℚ) •
      ((MvPolynomial.monomial ((m + a).mapDomain Subtype.val) 1 : MvPolynomial ι ℚ) • M.basis g')
  rw [map_smul, hg, smul_smul, smul_smul, MvPolynomial.rename_C, Finsupp.mapDomain_add,
    MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, one_mul, mul_one]

/-- The differential of a restricted factorization vanishes on the basis elements over a basis
element on which the differential of the factorization vanishes. -/
theorem restrict_d_basis_of_eq_zero {g : M.Gen} (hg : M.d (M.basis g) = 0)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.restrict f hf).d ((M.restrict f hf).basis (g, m)) = 0 := by
  rw [restrict_basis_apply]
  show M.d ((MvPolynomial.monomial (m.mapDomain Subtype.val) 1 : MvPolynomial ι ℚ) • M.basis g)
    = 0
  rw [map_smul, hg, smul_zero]

/-- **Elimination of a variable from a factorization of rank one.**  Let `x_t` be the only
variable outside the image of `f`, and let `T` be a factorization with two basis elements whose
differential takes the first to `q x_tᵏ` times the second, with `q ≠ 0`, and the second to zero.
Over the polynomial ring in the other variables, `T` is isomorphic in the homotopy category to
every factorization `C` with zero differential and with `k` basis elements that have the parity
of the second basis element of `T` and its degree raised by `0, 2, …, 2 (k - 1)`: the `i`-th
basis element of `C` corresponds to `x_tⁱ` times the second basis element of `T`. -/
theorem nonempty_hmfIso_restrict_of_two {t : ι} (ht : ∀ x, x ∉ Set.range f ↔ x = t)
    {g₀ g₁ : M.Gen} (hne : g₀ ≠ g₁) (hall : ∀ g, g = g₀ ∨ g = g₁) {q : ℚ} (hq : q ≠ 0) {k : ℕ}
    (h0 : M.d (M.basis g₀)
      = (MvPolynomial.monomial (Finsupp.single t k) q : MvPolynomial ι ℚ) • M.basis g₁)
    (h1 : M.d (M.basis g₁) = 0) (hp : M.parity g₀ = M.parity g₁ + 1)
    (hd : M.deg g₁ + 2 * k = M.deg g₀ + (n + 1))
    (C : GradedFactorization κ n w) (hC : C.d = 0) (c : Fin k ≃ C.Gen)
    (hCp : ∀ i, C.parity (c i) = M.parity g₁) (hCd : ∀ i, C.deg (c i) = M.deg g₁ + 2 * (i : ℕ)) :
    Nonempty ((toHmfAll κ n w).obj (M.restrict f hf) ≅ (toHmfAll κ n w).obj C) := by
  classical
  -- the variable outside the image of `f`, and the monomials in it
  obtain ⟨u, hu⟩ : ∃ u : {i // i ∉ Set.range f}, (u : ι) = t := ⟨⟨t, (ht t).2 rfl⟩, rfl⟩
  have hsingle : ∀ m : {i // i ∉ Set.range f} →₀ ℕ, m = Finsupp.single u (m u) := by
    intro m
    ext v
    have hv : v = u := Subtype.ext (((ht v).1 v.2).trans hu.symm)
    rw [hv, Finsupp.single_eq_same]
  have hdeg : ∀ m : {i // i ∉ Set.range f} →₀ ℕ, Finsupp.degree m = m u := by
    intro m
    conv_lhs => rw [hsingle m]
    exact Finsupp.degree_single u (m u)
  -- the differential on the basis of the restricted factorization
  have hd0 : ∀ m : {i // i ∉ Set.range f} →₀ ℕ,
      (M.restrict f hf).d ((M.restrict f hf).basis (g₀, m))
        = (MvPolynomial.C q : MvPolynomial κ ℚ) •
          (M.restrict f hf).basis (g₁, m + Finsupp.single u k) := by
    intro m
    refine restrict_d_basis_of_eq hf M ?_ m
    rw [Finsupp.mapDomain_single, hu]
    exact h0
  have hd1 : ∀ m : {i // i ∉ Set.range f} →₀ ℕ,
      (M.restrict f hf).d ((M.restrict f hf).basis (g₁, m)) = 0 :=
    fun m => restrict_d_basis_of_eq_zero hf M h1 m
  -- the three maps, on the bases
  obtain ⟨φ, hφ⟩ : ∃ φ : (M.restrict f hf).carrier →ₗ[MvPolynomial κ ℚ] C.carrier,
      ∀ x : M.Gen × ({i // i ∉ Set.range f} →₀ ℕ), φ ((M.restrict f hf).basis x)
        = if hx : x.1 = g₁ ∧ x.2 u < k then C.basis (c ⟨x.2 u, hx.2⟩) else 0 :=
    ⟨(M.restrict f hf).basis.constr ℕ _, fun x => (M.restrict f hf).basis.constr_basis ℕ _ x⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C.carrier →ₗ[MvPolynomial κ ℚ] (M.restrict f hf).carrier,
      ∀ y : C.Gen, ψ (C.basis y)
        = (M.restrict f hf).basis (g₁, Finsupp.single u ((c.symm y : Fin k) : ℕ)) :=
    ⟨C.basis.constr ℕ _, fun y => C.basis.constr_basis ℕ _ y⟩
  obtain ⟨η, hη⟩ : ∃ η : (M.restrict f hf).carrier →ₗ[MvPolynomial κ ℚ]
      (M.restrict f hf).carrier,
      ∀ x : M.Gen × ({i // i ∉ Set.range f} →₀ ℕ), η ((M.restrict f hf).basis x)
        = if x.1 = g₁ ∧ k ≤ x.2 u then (MvPolynomial.C q⁻¹ : MvPolynomial κ ℚ) •
            (M.restrict f hf).basis (g₀, x.2 - Finsupp.single u k) else 0 :=
    ⟨(M.restrict f hf).basis.constr ℕ _, fun x => (M.restrict f hf).basis.constr_basis ℕ _ x⟩
  have hφ0 : ∀ m, φ ((M.restrict f hf).basis (g₀, m)) = 0 := fun m => by
    rw [hφ, dif_neg fun hx => hne hx.1]
  have hφ1 : ∀ m (hm : m u < k), φ ((M.restrict f hf).basis (g₁, m)) = C.basis (c ⟨m u, hm⟩) :=
    fun m hm => by rw [hφ, dif_pos ⟨rfl, hm⟩]
  have hφ1' : ∀ m, k ≤ m u → φ ((M.restrict f hf).basis (g₁, m)) = 0 := fun m hm => by
    rw [hφ, dif_neg fun hx => absurd hx.2 (not_lt.2 hm)]
  have hη0 : ∀ m, η ((M.restrict f hf).basis (g₀, m)) = 0 := fun m => by
    rw [hη, if_neg fun hx => hne hx.1]
  have hη1 : ∀ m, k ≤ m u → η ((M.restrict f hf).basis (g₁, m))
      = (MvPolynomial.C q⁻¹ : MvPolynomial κ ℚ) •
        (M.restrict f hf).basis (g₀, m - Finsupp.single u k) := fun m hm => by
    rw [hη, if_pos ⟨rfl, hm⟩]
  have hη1' : ∀ m, m u < k → η ((M.restrict f hf).basis (g₁, m)) = 0 := fun m hm => by
    rw [hη, if_neg fun hx => absurd hx.2 (not_le.2 hm)]
  -- the maps are graded
  have hφg : IsGradedMap (M.restrict f hf).basis (M.restrict f hf).parity (M.restrict f hf).deg
      C.basis C.parity C.deg φ 0 0 := by
    refine isGradedMap_of_apply_basis_eq_smul ?_
    rintro ⟨g, m⟩
    rcases hall g with rfl | rfl
    · exact Or.inl (hφ0 m)
    · rcases lt_or_ge (m u) k with hm | hm
      · refine Or.inr ⟨1, c ⟨m u, hm⟩, by rw [hφ1 m hm, map_one, one_smul], ?_, ?_⟩
        · rw [hCp, add_zero]
          rfl
        · rw [hCd, add_zero]
          show _ = M.deg g + 2 * ((Finsupp.degree m : ℕ) : ℤ)
          rw [hdeg]
      · exact Or.inl (hφ1' m hm)
  have hψg : IsGradedMap C.basis C.parity C.deg (M.restrict f hf).basis
      (M.restrict f hf).parity (M.restrict f hf).deg ψ 0 0 := by
    refine isGradedMap_of_apply_basis_eq_smul fun y => Or.inr ⟨1,
      (g₁, Finsupp.single u ((c.symm y : Fin k) : ℕ)), by rw [hψ, map_one, one_smul], ?_, ?_⟩
    · rw [add_zero, ← c.apply_symm_apply y, hCp]
      rfl
    · rw [add_zero]
      show M.deg g₁ + 2 * ((Finsupp.degree (Finsupp.single u ((c.symm y : Fin k) : ℕ)) : ℕ) : ℤ)
        = C.deg y
      rw [Finsupp.degree_single]
      conv_rhs => rw [← c.apply_symm_apply y, hCd]
  have hηg : IsGradedMap (M.restrict f hf).basis (M.restrict f hf).parity (M.restrict f hf).deg
      (M.restrict f hf).basis (M.restrict f hf).parity (M.restrict f hf).deg η 1
      (-((n : ℤ) + 1)) := by
    refine isGradedMap_of_apply_basis_eq_smul ?_
    rintro ⟨g, m⟩
    rcases hall g with rfl | rfl
    · exact Or.inl (hη0 m)
    · rcases lt_or_ge (m u) k with hm | hm
      · exact Or.inl (hη1' m hm)
      · refine Or.inr ⟨q⁻¹, _, hη1 m hm, hp, ?_⟩
        show M.deg g₀ + 2 * ((Finsupp.degree (m - Finsupp.single u k) : ℕ) : ℤ)
          = M.deg g + 2 * ((Finsupp.degree m : ℕ) : ℤ) + -((n : ℤ) + 1)
        rw [hdeg, hdeg, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hm]
        linarith
  -- the maps commute with the differentials
  have hφd : φ ∘ₗ (M.restrict f hf).d = C.d ∘ₗ φ := by
    rw [hC, LinearMap.zero_comp]
    refine (M.restrict f hf).basis.ext ?_
    rintro ⟨g, m⟩
    rcases hall g with rfl | rfl
    · rw [LinearMap.comp_apply, hd0, map_smul, hφ1' _ (by simp), smul_zero, LinearMap.zero_apply]
    · rw [LinearMap.comp_apply, hd1, map_zero, LinearMap.zero_apply]
  have hψd : ψ ∘ₗ C.d = (M.restrict f hf).d ∘ₗ ψ := by
    rw [hC, LinearMap.comp_zero]
    refine (C.basis.ext fun y => ?_).symm
    rw [LinearMap.comp_apply, hψ, hd1, LinearMap.zero_apply]
  -- the two composites
  have hφψ : φ ∘ₗ ψ = LinearMap.id := by
    refine C.basis.ext fun y => ?_
    have hm : (Finsupp.single u ((c.symm y : Fin k) : ℕ)) u < k := by
      rw [Finsupp.single_eq_same]
      exact (c.symm y).2
    rw [LinearMap.comp_apply, hψ, hφ1 _ hm, LinearMap.id_apply]
    congr 1
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext Finsupp.single_eq_same
  have hψφ : LinearMap.id - ψ ∘ₗ φ = η ∘ₗ (M.restrict f hf).d + (M.restrict f hf).d ∘ₗ η := by
    refine (M.restrict f hf).basis.ext ?_
    rintro ⟨g, m⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    rcases hall g with rfl | rfl
    · rw [hφ0, map_zero, sub_zero, hd0, map_smul, hη1 _ (by simp), hη0, map_zero, add_zero,
        smul_smul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hq, MvPolynomial.C_1, one_smul,
        add_tsub_cancel_right]
    · rcases lt_or_ge (m u) k with hm | hm
      · rw [hφ1 m hm, hψ, c.symm_apply_apply, ← hsingle m, sub_self, hd1, map_zero,
          hη1' m hm, map_zero, add_zero]
      · rw [hφ1' m hm, map_zero, sub_zero, hd1, map_zero, zero_add, hη1 m hm, map_smul, hd0,
          smul_smul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hq, MvPolynomial.C_1, one_smul,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hm)]
  -- the isomorphism in the homotopy category
  let Φ : M.restrict f hf ⟶ C := ⟨φ, hφg, hφd⟩
  let Ψ : C ⟶ M.restrict f hf := ⟨ψ, hψg, hψd⟩
  refine ⟨⟨(toHmfAll κ n w).map Φ, (toHmfAll κ n w).map Ψ, ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id, toHmfAll_map_eq_iff]
    exact (show Homotopic (𝟙 (M.restrict f hf)) (Φ ≫ Ψ) from ⟨η, hηg, hψφ⟩).symm
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (Subtype.ext hφψ)

end GradedFactorization

end MatrixFactorization
