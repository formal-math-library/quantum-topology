/-
The even Cartan part and the even negative part of the integral form of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.EvenPart.Cartan
import Canon.Lemmas.QuantumGroup.EvenPart.Intersection

/-!
# Two even parts of the integral form

Let `U = U_q(𝔤)` be the quantum group over a field `k`, with `q` not a root of unity, and let `U_A`
be Lusztig's integral form over a coefficient ring `A` whose image in `k` contains `q` and `q⁻¹`.

* `mem_span_cartanHom_prod_evenBinom`: the elements of `U_A` that are linear combinations of the
  `K_(2 μ)` are spanned over `A` by the products of the elements
  `K_i^(n i mod 2) [K_i; ⌊n i / 2⌋ choose n i]`.
* `mem_adjoin_dividedPower_F_mul_K`: the elements of `U_A` that are polynomials in the `F_i K_i`
  over `k` are polynomials over `A` in the elements `F_i^(n) K_i ^ n`.

For the second result, the linear map `degreeTwist` multiplies every homogeneous element of degree
`γ` by `K_(m γ)`.  It preserves `U_A`, and for `m = 1` it takes the polynomials in the `F_i K_i` to
polynomials in the `F_i`; so the claim follows from the description of the elements of `U_A` that
are polynomials in the `F_i`.
-/

namespace Published3.EvenPart

open _root_.QuantumGroup _root_.QuantumGroup.Uq

open AddMonoidAlgebra KBinomial

section Cartan

variable {I : Type*} [Fintype I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {A : Type*} [CommRing A] [Algebra A k]

/-- **The even Cartan part of the integral form.**  An element of the integral form that is a linear
combination of the `K_(2 μ)` lies in the `A`-span of the products of the elements
`K_i^(n i mod 2) [K_i; ⌊n i / 2⌋ choose n i]`. -/
theorem mem_span_cartanHom_prod_evenBinom (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqA : (q : k) ∈ (algebraMap A k).range) (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range)
    {z : Uq k q (RootDatum.rootLattice C)}
    (hz : z ∈ lusztigFormOver A q (RootDatum.rootLattice C))
    (hz' : z ∈ Submodule.span k
      (Set.range fun μ : I →₀ ℤ => K k q (RootDatum.rootLattice C) (2 • μ))) :
    z ∈ Submodule.span A (Set.range fun n : I → ℕ => cartanHom k q (RootDatum.rootLattice C)
      (∏ i, evenBinom (q ^ C.d i) (var k i 1) (var k i (-1)) (n i))) := by
  have h1 : z ∈ Algebra.adjoin k (Set.range (K k q (RootDatum.rootLattice C))) :=
    Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin k _)).mpr (by
      rintro _ ⟨μ, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range_self (2 • μ))) hz'
  have h2 := mem_cartanFormOver_of_mem hq hqA hqA' hz h1
  rw [← map_cartanForm] at h2
  obtain ⟨f, hf, rfl⟩ := h2
  have h3 : f ∈ gradeBy k (parity I) 0 := by
    have h4 : Submodule.span k
        (Set.range fun μ : I →₀ ℤ => K k q (RootDatum.rootLattice C) (2 • μ)) ≤
        (gradeBy k (parity I) 0).map (cartanHom k q (RootDatum.rootLattice C)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨μ, rfl⟩
      refine ⟨single (2 • μ) 1, ?_, ?_⟩
      · rw [← parity_two_nsmul μ]
        exact single_mem_gradeBy _ _ _
      · rw [AlgHom.toLinearMap_apply, cartanHom_single, one_smul]
    obtain ⟨f', hf', h⟩ := h4 hz'
    rwa [← cartanHom_injective k q (RootDatum.rootLattice C) h]
  have h5 := mem_span_prod_evenBinom (fun i n hn => by
      rw [← pow_mul]
      exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hn))
    (fun i => by
      rw [Units.val_pow_eq_pow_val]
      exact pow_mem hqA _)
    (fun i => by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem hqA' _) hf h3
  have h6 := Submodule.mem_map_of_mem
    (f := ((cartanHom k q (RootDatum.rootLattice C)).restrictScalars A).toLinearMap) h5
  rw [Submodule.map_span, ← Set.range_comp] at h6
  exact h6

end Cartan

section Twist

variable {I Λ : Type*} [AddCommGroup Λ]

section

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The linear map of the quantum group to itself that multiplies every homogeneous element of
degree `γ` on the right by `K_(m γ)`. -/
noncomputable def degreeTwist (m : ℤ) : Uq k q R →ₗ[k] Uq k q R :=
  Finsupp.lsum k (fun γ => LinearMap.mulRight k (K k q R (m • γ))) ∘ₗ
    (coeffLinearEquiv k).toLinearMap ∘ₗ (degreeHom k q R).toLinearMap

variable {k q R}

/-- The twist of a homogeneous element. -/
theorem degreeTwist_of_mem (m : ℤ) {γ : Λ} {x : Uq k q R} (hx : x ∈ gradedPart k q R γ) :
    degreeTwist k q R m x = x * K k q R (m • γ) := by
  simp [degreeTwist, degreeHom_of_mem k q R hx]

/-- The twists with `m` and `-m` are inverse to each other. -/
theorem degreeTwist_neg_degreeTwist (m : ℤ) (x : Uq k q R) :
    degreeTwist k q R (-m) (degreeTwist k q R m x) = x := by
  have hx : x ∈ iSup (gradedPart k q R) := by
    rw [iSup_gradedPart_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem γ x hx =>
    have h := SetLike.mul_mem_graded hx (K_mem_gradedPart k q R (m • γ))
    rw [add_zero] at h
    rw [degreeTwist_of_mem m hx, degreeTwist_of_mem (-m) h, mul_assoc, K_mul_K, ← add_smul,
      add_neg_cancel, zero_smul, K_zero, mul_one]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

variable {A : Type*} [CommRing A] [Algebra A k]

/-- Let `G` be a set of homogeneous elements that commute with the `K_μ` up to scalars from `A`.
If the twists of the elements of `G` lie in an `A`-subalgebra, so do the twists of all elements of
the `A`-subalgebra generated by `G`. -/
theorem degreeTwist_mem_of_mem_adjoin {S : Subalgebra A (Uq k q R)} {G : Set (Uq k q R)} (m : ℤ)
    (hG : ∀ g ∈ G, ∃ γ, g ∈ gradedPart k q R γ ∧ g * K k q R (m • γ) ∈ S)
    (hGK : ∀ g ∈ G, ∀ μ, ∃ c ∈ (algebraMap A k).range, g * K k q R μ = c • (K k q R μ * g))
    {x : Uq k q R} (hx : x ∈ Algebra.adjoin A G) : degreeTwist k q R m x ∈ S := by
  have : IsScalarTower A k (Uq k q R) := isScalarTower A q R
  have h1 : ∀ g ∈ Submonoid.closure G,
      ∃ γ, g ∈ gradedPart k q R γ ∧ g * K k q R (m • γ) ∈ S := by
    intro g hg
    induction hg using Submonoid.closure_induction_right with
    | one =>
      refine ⟨0, SetLike.GradedOne.one_mem, ?_⟩
      rw [smul_zero, K_zero, mul_one]
      exact one_mem S
    | mul_right x _ g hg ih =>
      obtain ⟨γ', hx, hxS⟩ := ih
      obtain ⟨γ, hγ, hgS⟩ := hG g hg
      obtain ⟨c, hc, e⟩ := hGK g hg (m • γ')
      refine ⟨γ' + γ, SetLike.mul_mem_graded hx hγ, ?_⟩
      have e' : x * g * K k q R (m • (γ' + γ)) =
          c • (x * K k q R (m • γ') * (g * K k q R (m • γ))) := by
        rw [smul_add, ← K_mul_K, mul_assoc x, ← mul_assoc g, e, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_assoc]
      rw [e']
      exact smul_mem_of_mem_range _ hc (mul_mem hxS hgS)
  have h2 : Submodule.span A (Submonoid.closure G : Set (Uq k q R)) ≤
      (Subalgebra.toSubmodule S).comap ((degreeTwist k q R m).restrictScalars A) := by
    refine Submodule.span_le.mpr fun g hg => ?_
    obtain ⟨γ, hγ, hgS⟩ := h1 g hg
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply,
      degreeTwist_of_mem m hγ]
    exact hgS
  rw [← Algebra.adjoin_eq_span] at h2
  exact h2 hx

/-- A divided power of a homogeneous element is homogeneous. -/
theorem dividedPower_mem_gradedPart {γ : Λ} {x : Uq k q R} (hx : x ∈ gradedPart k q R γ) (v : kˣ)
    (n : ℕ) : dividedPowerB v x n ∈ gradedPart k q R (n • γ) :=
  Submodule.smul_mem _ _ (SetLike.pow_mem_graded n hx)

variable (hqA : (q : k) ∈ (algebraMap A k).range)
  (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range)

include hqA hqA'

/-- A divided power of `F_i` moves past `K_μ` at the cost of a scalar from `A`. -/
theorem exists_dividedPower_F_mul_K (v : kˣ) (i : I) (n : ℕ) (μ : Λ) :
    ∃ c ∈ (algebraMap A k).range, dividedPowerB v (F k q R i) n * K k q R μ =
      c • (K k q R μ * dividedPowerB v (F k q R i) n) := by
  refine ⟨_, zpow_mem_range_algebraMap hqA hqA' (R.pairing i μ * n), ?_⟩
  rw [K_mul_dividedPower_F, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- A divided power of `E_i` moves past `K_μ` at the cost of a scalar from `A`. -/
theorem exists_dividedPower_E_mul_K (v : kˣ) (i : I) (n : ℕ) (μ : Λ) :
    ∃ c ∈ (algebraMap A k).range, dividedPowerB v (E k q R i) n * K k q R μ =
      c • (K k q R μ * dividedPowerB v (E k q R i) n) := by
  refine ⟨_, zpow_mem_range_algebraMap hqA hqA' (-(R.pairing i μ * n)), ?_⟩
  rw [K_mul_dividedPower_E, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- The twists preserve the integral form. -/
theorem degreeTwist_mem_lusztigFormOver (m : ℤ) {x : Uq k q R} (hx : x ∈ lusztigFormOver A q R) :
    degreeTwist k q R m x ∈ lusztigFormOver A q R := by
  have hK {γ : Λ} {g : Uq k q R} (hg : g ∈ lusztigFormOver A q R) :
      g * K k q R (m • γ) ∈ lusztigFormOver A q R :=
    mul_mem hg (K_mem_lusztigForm _)
  refine degreeTwist_mem_of_mem_adjoin m ?_ ?_ hx
  · rintro _ ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨_, dividedPower_mem_gradedPart (E_mem_gradedPart k q R i) _ n,
        hK (dividedPower_E_mem_lusztigForm i n)⟩
    · exact ⟨_, dividedPower_mem_gradedPart (F_mem_gradedPart k q R i) _ n,
        hK (dividedPower_F_mem_lusztigForm i n)⟩
    · exact ⟨0, K_mem_gradedPart k q R μ, hK (K_mem_lusztigForm μ)⟩
  · rintro _ ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨ν, rfl⟩) μ
    · exact exists_dividedPower_E_mul_K hqA hqA' _ i n μ
    · exact exists_dividedPower_F_mul_K hqA hqA' _ i n μ
    · exact ⟨1, one_mem _, by rw [one_smul, K_mul_K, K_mul_K, add_comm]⟩

/-- **The even negative part of the integral form.**  An element of the integral form that is a
polynomial in the `F_i K_i` over the ground field is a polynomial over `A` in the elements
`F_i^(n) K_i ^ n`. -/
theorem mem_adjoin_dividedPower_F_mul_K (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {z : Uq k q R}
    (hz : z ∈ lusztigFormOver A q R)
    (hz' : z ∈ Algebra.adjoin k (Set.range fun i => F k q R i * K k q R (R.root i))) :
    z ∈ Algebra.adjoin A (Set.range fun p : I × ℕ =>
      dividedPowerB (q ^ C.d p.1) (F k q R p.1) p.2 * K k q R (R.root p.1) ^ p.2) := by
  have h1 : degreeTwist k q R 1 z ∈ Algebra.adjoin k (Set.range (F k q R)) := by
    refine degreeTwist_mem_of_mem_adjoin 1 ?_ ?_ hz'
    · rintro _ ⟨i, rfl⟩
      refine ⟨-R.root i + 0, SetLike.mul_mem_graded (F_mem_gradedPart k q R i)
        (K_mem_gradedPart k q R _), ?_⟩
      rw [add_zero, one_smul, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]
      exact Algebra.subset_adjoin (Set.mem_range_self i)
    · rintro _ ⟨i, rfl⟩ μ
      refine ⟨((q ^ R.pairing i μ : kˣ) : k), ⟨_, rfl⟩, ?_⟩
      rw [mul_assoc, K_mul_K, add_comm, ← K_mul_K, ← mul_assoc, ← mul_assoc, K_mul_F,
        smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul]
  have h2 := mem_lusztigFormNegOver_of_mem hq hqA hqA'
    (degreeTwist_mem_lusztigFormOver hqA hqA' 1 hz) h1
  rw [← degreeTwist_neg_degreeTwist 1 z]
  refine degreeTwist_mem_of_mem_adjoin (-1) ?_ ?_ h2
  · rintro _ ⟨i, n, rfl⟩
    refine ⟨_, dividedPower_mem_gradedPart (F_mem_gradedPart k q R i) _ n, ?_⟩
    rw [neg_smul, one_smul, smul_neg, neg_neg, K_nsmul]
    exact Algebra.subset_adjoin (Set.mem_range_self (i, n))
  · rintro _ ⟨i, n, rfl⟩ μ
    exact exists_dividedPower_F_mul_K hqA hqA' _ i n μ

end

end Twist

end Published3.EvenPart
