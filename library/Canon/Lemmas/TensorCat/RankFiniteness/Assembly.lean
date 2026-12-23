/-
Rank-finiteness for modular categories, from the finiteness of the unit equation.
-/
import Canon.Lemmas.FieldTheory.AlgebraicClosureTransfer
import Canon.Lemmas.ModularData.RealCharacter
import Canon.Lemmas.ModularData.UnitEquation
import Canon.Lemmas.Ocneanu.FusionTables
import Canon.Lemmas.TensorCat.CauchyTheorem
import Canon.Lemmas.TensorCat.LevelBound
import Canon.Lemmas.TensorCat.PremodularData
import Canon.Lemmas.TensorCat.RankFiniteness.Braidings
import Canon.Lemmas.TensorCat.RankFiniteness.Pigeonhole
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.RankFiniteness.Twists

/-!
# Rank-finiteness for modular categories, assembled

The proof of Bruillard, Ng, Rowell and Wang, with the finiteness theorem of Evertse for the
unit equation as its one hypothesis.  Let `n` be a rank and `N₀ = (8 (n²)!)!`.

* `N₀` kills every twist of a modular category of rank `n`
  (`IsModular.twistScalar_pow_factorial`), so that a power of `N₀` is divisible by the global
  dimension `D²` (`IsModular.exists_isIntegral_pow_div_premodularDim`, the Cauchy theorem).
* The numbers of a modular category over an algebraically closed field `k` of characteristic
  zero are algebraic (`IsRibbon.exists_algebraic_isPremodularData`); they are read in `ℂ`
  through an embedding of the field of the algebraic elements of `k`.  There the numbers
  `d_a² / D²` solve the unit equation `x_1 + ⋯ + x_n = 1` in the units of the ring
  `ℤ[ζ_{N₀}, 1 / N₀]`, without vanishing subsum (`ModularData.IsPremodularData.unitEquation`),
  and the Frobenius–Perron dimension is one of the numbers `D² / d_a²`
  (`ModularData.IsPremodularData.exists_sum_sq_eq_div`).  If the equation has finitely many
  solutions, the Frobenius–Perron dimension is bounded in terms of `n`
  (`IsModular.FPdimCat_le_of_finite_unitEquation`).
* Fusion categories of bounded rank and Frobenius–Perron dimension fall into finitely many
  classes of tensor equivalence (`Ocneanu.exists_bound_fusion_of_FPdimCat_le`, from Ocneanu
  rigidity), and a fusion category carries a bounded number of braidings
  (`finite_braidedCategory_and_card_le`) and of twists (`finite_setOf_isTwist_and_ncard_le`).
* Two pigeonhole arguments finish (`exists_injective_forall_rel_of_bound`,
  `exists_isRibbonEquivalent_of_card_le`).

## Main result

* `TensorCat.exists_bound_isRibbonEquivalent_of_finite_unitEquation`: rank-finiteness for
  modular categories of rank `n`, if the unit equation in `n` unknowns has finitely many
  solutions in the units of `ℤ[ζ_{N₀}, 1 / N₀]`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- **The Frobenius–Perron dimension of a modular category, from the unit equation.**  Let `n`
be a natural number and `N₀ = (8 (n²)!)!`, and suppose that the unit equation in `n` unknowns
has a finite set `E` of solutions without vanishing subsum in the units of `ℤ[ζ_{N₀}, 1 / N₀]`.
Then the Frobenius–Perron dimension of a modular category with `n` classes of simple objects,
over an algebraically closed field of characteristic zero, is at most the sum of the absolute
values of the inverses of the coordinates of the members of `E`. -/
theorem IsModular.FPdimCat_le_of_finite_unitEquation {n : ℕ}
    (hE : {x : Fin n → ℂ | (∀ i, x i ∈ IntermediateField.adjoin ℚ
          {z : ℂ | z ^ (8 * (n ^ 2).factorial).factorial = 1} ∧ x i ≠ 0 ∧
        (∃ e : ℕ, IsIntegral ℤ ((((8 * (n ^ 2).factorial).factorial : ℕ) : ℂ) ^ e * x i)) ∧
        ∃ e : ℕ, IsIntegral ℤ ((((8 * (n ^ 2).factorial).factorial : ℕ) : ℂ) ^ e * (x i)⁻¹)) ∧
      ∑ i, x i = 1 ∧ ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, x i ≠ 0}.Finite)
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hmod : IsModular k θ) (hrank : rank C = n) :
    FPdimCat k C ≤ ∑ x ∈ hE.toFinset, ∑ i, ‖(x i)⁻¹‖ := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hcard : Fintype.card (SimpleClass C) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact hrank
  have hN : ∀ a : SimpleClass C,
      twistScalar k θ a.out ^ (8 * (n ^ 2).factorial).factorial = 1 := fun a => by
    have h := hmod.twistScalar_pow_factorial k a
    rwa [hcard] at h
  -- the numbers of the category are algebraic; read them in `ℂ`
  obtain ⟨d, t, S, hd, ht, hS, hdata, hdet⟩ := hmod.1.2.exists_algebraic_isPremodularData k
  have hK : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  let φ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hdata' := hdata.map (φ : algebraicClosure ℚ k →+* ℂ)
  have hdet' : IsUnit (S.map (φ : algebraicClosure ℚ k →+* ℂ)).det := by
    have h1 := (hdet hmod).map (φ : algebraicClosure ℚ k →+* ℂ)
    rwa [RingHom.map_det] at h1
  -- the dimensions lie in the field of the roots of unity killed by the level
  have hfield : ∀ x, φ (d x) ∈ IntermediateField.adjoin ℚ
      {z : ℂ | z ^ (8 * (n ^ 2).factorial).factorial = 1} := fun x => by
    refine IntermediateField.algHom_mem_adjoin_of_mem_adjoin (algebraicClosure ℚ k) φ
      (S := {z : k | z ^ (8 * (n ^ 2).factorial).factorial = 1}) (fun z hz => ?_)
      (fun s hs => ?_) ?_
    · refine mem_algebraicClosure_of_isIntegral_int ?_
      exact ⟨Polynomial.X ^ (8 * (n ^ 2).factorial).factorial - 1,
        Polynomial.monic_X_pow_sub_C 1 (Nat.factorial_pos _).ne', by
          have hz' : z ^ (8 * (n ^ 2).factorial).factorial = 1 := hz
          simp [hz']⟩
    · have hs' : s ^ (8 * (n ^ 2).factorial).factorial = 1 := Subtype.ext (by
        have hs'' : (s : k) ^ (8 * (n ^ 2).factorial).factorial = 1 := hs
        simpa using hs'')
      change φ s ^ (8 * (n ^ 2).factorial).factorial = 1
      rw [← map_pow, hs', map_one]
    · rw [hd]
      have hord : orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out) ∣
          (8 * (n ^ 2).factorial).factorial :=
        orderOf_dvd_of_pow_eq_one ((twistMatrix_pow_eq_one_iff k θ _).mpr hN)
      refine (IntermediateField.adjoin.mono _ _ _ fun z hz => ?_)
        (hmod.ribbonScalarDim_mem_adjoin k x)
      obtain ⟨c, hc⟩ := hord
      change z ^ _ = 1 at hz
      change z ^ _ = 1
      rw [hc, pow_mul, hz, one_pow]
  -- the Cauchy theorem
  have hD : ∃ m : ℕ, IsIntegral ℤ ((((8 * (n ^ 2).factorial).factorial : ℕ) : ℂ) ^ m /
      ∑ x, φ (d x) ^ 2) := by
    obtain ⟨m, hm⟩ := hmod.exists_isIntegral_pow_div_premodularDim hN
    refine ⟨m, ?_⟩
    have h1 : (((8 * (n ^ 2).factorial).factorial : ℕ) : ℂ) ^ m / ∑ x, φ (d x) ^ 2 =
        φ ((((8 * (n ^ 2).factorial).factorial : ℕ) : algebraicClosure ℚ k) ^ m /
          ∑ x, d x ^ 2) := by
      rw [map_div₀, map_pow, map_natCast, map_sum]
      simp only [map_pow]
    rw [h1, IntermediateField.isIntegral_int_algHom_iff]
    have h2 : ((((((8 * (n ^ 2).factorial).factorial : ℕ) : algebraicClosure ℚ k) ^ m /
        ∑ x, d x ^ 2 : algebraicClosure ℚ k)) : k) =
        (((8 * (n ^ 2).factorial).factorial : ℕ) : k) ^ m / premodularDim k θ := by
      rw [hmod.1.premodularDim_eq_sum k]
      push_cast
      simp only [hd]
    rw [h2]
    exact hm
  obtain ⟨hK', hint, hint', hsum, hsub⟩ := hdata'.unitEquation hdet'
    (Fintype.equivFinOfCardEq hcard) hfield hD
  -- the Frobenius–Perron dimension is the inverse of one of the numbers
  obtain ⟨j, hj⟩ := hdata'.exists_sum_sq_eq_div hdet' (δ := fun x : SimpleClass C => FPdim x.out)
    (FrobeniusPerron.FPdim_out_mul_out k) (FrobeniusPerron.FPdim_unit_out k)
    (FrobeniusPerron.FPdim_dual_out k)
  have hmem : (fun i => φ (d ((Fintype.equivFinOfCardEq hcard).symm i)) ^ 2 /
      ∑ x, φ (d x) ^ 2) ∈ hE.toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun i => ⟨hK' i, fun h0 => ?_, hint i, hint' i⟩, hsum, hsub⟩
    exact hsub {i} (Finset.singleton_nonempty i) (by rw [Finset.sum_singleton]; exact h0)
  have h1 : (φ (d ((Fintype.equivFinOfCardEq hcard).symm (Fintype.equivFinOfCardEq hcard j)))
      ^ 2 / ∑ x, φ (d x) ^ 2)⁻¹ = ((FPdimCat k C : ℝ) : ℂ) := by
    rw [Equiv.symm_apply_apply, inv_div, FPdimCat, finsum_eq_sum_of_fintype]
    exact hj.symm
  have h2 : FPdimCat k C = ‖(φ (d ((Fintype.equivFinOfCardEq hcard).symm
      (Fintype.equivFinOfCardEq hcard j))) ^ 2 / ∑ x, φ (d x) ^ 2)⁻¹‖ := by
    rw [h1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (FrobeniusPerron.FPdimCat_nonneg k)]
  rw [h2]
  refine le_trans ?_ (Finset.single_le_sum (f := fun x : Fin n → ℂ => ∑ i, ‖(x i)⁻¹‖)
    (fun x _ => Finset.sum_nonneg fun i _ => norm_nonneg _) hmem)
  exact Finset.single_le_sum
    (f := fun i => ‖(φ (d ((Fintype.equivFinOfCardEq hcard).symm i)) ^ 2 /
      ∑ x, φ (d x) ^ 2)⁻¹‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ (Fintype.equivFinOfCardEq hcard j))

/-- **Rank-finiteness for modular categories, from the unit equation.**  Let `n` be a natural
number and `N₀ = (8 (n²)!)!`.  Suppose that only finitely many `n`-tuples of non-zero numbers of
the field generated by the `N₀`-th roots of unity, each of which, as well as its inverse,
becomes an algebraic integer after multiplication by a power of `N₀`, have sum `1` and no
vanishing subsum.  Then some bound `N` exists such that among any `N + 1` modular categories
over `ℂ` with exactly `n` classes of simple objects two are ribbon equivalent. -/
theorem exists_bound_isRibbonEquivalent_of_finite_unitEquation (n : ℕ)
    (hE : {x : Fin n → ℂ | (∀ i, x i ∈ IntermediateField.adjoin ℚ
          {z : ℂ | z ^ (8 * (n ^ 2).factorial).factorial = 1} ∧ x i ≠ 0 ∧
        (∃ e : ℕ, IsIntegral ℤ ((((8 * (n ^ 2).factorial).factorial : ℕ) : ℂ) ^ e * x i)) ∧
        ∃ e : ℕ, IsIntegral ℤ ((((8 * (n ^ 2).factorial).factorial : ℕ) : ℂ) ^ e * (x i)⁻¹)) ∧
      ∑ i, x i = 1 ∧ ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, x i ≠ 0}.Finite) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear ℂ (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)]
      (θ : ∀ i, 𝟭 (D i) ≅ 𝟭 (D i)),
      (∀ i, IsModular ℂ (θ i)) → (∀ i, rank (D i) = n) →
      ∃ i j, i ≠ j ∧ IsRibbonEquivalent ℂ (θ i) (θ j) := by
  classical
  obtain ⟨B, hB⟩ := Ocneanu.exists_bound_fusion_of_FPdimCat_le.{0, v, u} ℂ n
    (∑ x ∈ hE.toFinset, ∑ i, ‖(x i)⁻¹‖)
  refine ⟨B * (⌊(∑ x ∈ hE.toFinset, ∑ i, ‖(x i)⁻¹‖) ^ 2⌋₊ ^ n * n.factorial ^ n),
    fun D _ _ _ _ _ _ θ hmod hrank => ?_⟩
  have hfus : ∀ i, IsFusion ℂ (D i) := fun i => (hmod i).1.1
  -- the Frobenius–Perron dimensions are bounded
  have hFP : ∀ i, FPdimCat ℂ (D i) ≤ ∑ x ∈ hE.toFinset, ∑ i, ‖(x i)⁻¹‖ := fun i =>
    (hmod i).FPdimCat_le_of_finite_unitEquation hE (hrank i)
  -- a tensor equivalence class with many members
  obtain ⟨f, hf, hrel⟩ := exists_injective_forall_rel_of_bound
    (fun i j => IsTensorEquivalent ℂ (D i) (D j)) (fun _ _ h => h.symm)
    (fun _ _ _ h h' => h.trans h') B _
    (fun g => hB (fun i => D (g i)) (fun i => hrank (g i)) fun i => hFP (g i)) id
  -- finitely many braidings and twists on its first member
  have h₁ := finite_braidedCategory_and_card_le ℂ (D (f 0))
  have hK₁ : ⌊FPdimCat ℂ (D (f 0)) ^ 2⌋₊ ^ rank (D (f 0)) ≤
      ⌊(∑ x ∈ hE.toFinset, ∑ i, ‖(x i)⁻¹‖) ^ 2⌋₊ ^ n := by
    rw [hrank]
    exact Nat.pow_le_pow_left (Nat.floor_le_floor (pow_le_pow_left₀
      (FrobeniusPerron.FPdimCat_nonneg ℂ) (hFP _) 2)) n
  obtain ⟨i, j, hij, h⟩ := exists_isRibbonEquivalent_of_card_le ℂ _ _ (fun i => D (f i))
    (fun i => θ (f i)) (fun i => (hmod (f i)).1.2)
    (fun i => by
      by_cases hi : (0 : Fin _) = i
      · subst hi
        exact IsTensorEquivalent.refl ℂ _
      · exact hrel 0 i hi)
    ⟨h₁.1, h₁.2.trans hK₁⟩
    (fun b => by
      have h₂ := @finite_setOf_isTwist_and_ncard_le ℂ _ _ (D (f 0)) _ _ _ _ _ b
      rw [hrank] at h₂
      exact h₂)
  exact ⟨f i, f j, hf.ne hij, h⟩

end TensorCat
