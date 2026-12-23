import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FlipQuotientCharacters

/-!
# The clicks of the level two and the folds of the quotient with `k = 2`

A word on the level two of the row `1` folded through `e 3` and `e 4` is a projection that the
branches of that row cut away. Its two clicks are a product of shifted elements, and the branches
read off each of them by the click of the level two, which the cells at the base give.

## Main definitions

* `FarTopology.Subfactor.FlipQuotient.fold`: the folded word.

## Main results

* `FarTopology.Subfactor.FlipQuotient.click_two_facts`: the clicks of the level two.
* `FarTopology.Subfactor.FlipQuotient.tr_twoClick_fold`: the folds against the branches.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor.FlipQuotient

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (E : RowFrame L 1 flipQuotientGraded.bottomShape)

/-- A word on the level two of the row `1` folded through `e 3` and `e 4`. -/
def fold (k : Fin 8) : 𝔄 :=
  (((L.modulus : ℂ) ^ 2) ^ 2 / (1 + (twoDTwoInv : ℂ)) ^ 2) •
    (E.proj (.inl 2) 2 * L.e 3 * L.e 4 * (E.proj (.inl k) 2 * L.e 3 * E.proj (.inl 2) 2))

/-- The folds lie in the level. -/
theorem fold_mem {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 2) : fold E k ∈ L.alg 1 5 := by
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  have hm : ∀ {x}, x ∈ L.alg 1 3 → x ∈ L.alg 1 5 :=
    fun hx => L.alg_mono _ _ _ _ le_rfl (by omega) hx
  have he : ∀ j, 2 ≤ j → j ≤ 4 → L.e j ∈ L.alg 1 5 := fun j h h' =>
    L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem j (by omega))
  have hP := hm (E.proj_mem _ 2 (g2 2 (.inr (.inr rfl))).1)
  exact (L.alg 1 5).smul_mem (mul_mem (mul_mem (mul_mem hP (he 3 (by omega) (by omega)))
    (he 4 (by omega) le_rfl)) (mul_mem (mul_mem (hm (E.proj_mem _ 2 (g2 k hk).1))
    (he 3 (by omega) (by omega))) hP)) _

/-- The folds are self-adjoint. -/
theorem star_fold {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 2) : star (fold E k) = fold E k := by
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  have hc : L.e 4 * E.proj (.inl k) 2 = E.proj (.inl k) 2 * L.e 4 :=
    L.e_mul_comm_of_mem le_rfl (E.proj_mem _ 2 (g2 k hk).1)
  rw [fold, star_smul]
  simp only [star_mul, E.star_proj (g2 k hk).1, E.star_proj (g2 2 (.inr (.inr rfl))).1,
    (L.e_isStarProjection 3 (by omega)).isSelfAdjoint.star_eq,
    (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq]
  simp only [mul_assoc]
  rw [← mul_assoc (E.proj (.inl k) 2) (L.e 4), ← hc]
  simp [mul_assoc]

variable (hd : L.modulus = q4442Modulus)
include hd

/-- The Jones projection compresses the middle vertex to its trace. -/
theorem e_three_mul_middle :
    L.e 3 * E.proj (.inl 2) 2 * L.e 3 =
      ((1 + (twoDTwoInv : ℂ)) ^ 2 / (L.modulus : ℂ) ^ 2) • L.e 3 := by
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  have hv : flipQuotientGraded.bottomShape.adj flipQuotientGraded.bottomShape.base (.inr 0) := by
    decide
  have hbot := E.alg_one_eq_bot hv (by simp [hd])
  obtain ⟨y, hy, h⟩ := L.exists_mem_mul_e_eq (i := 1) (j := 3) (by omega)
    (show L.e 3 * E.proj (.inl 2) 2 ∈ L.alg 1 4 from
      mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 3 (by omega)))
        (L.alg_mono _ _ _ _ le_rfl (by omega) (E.proj_mem _ 2 (g2 2 (.inr (.inr rfl))).1)))
  have hm : E.proj (.inl 2) 2 ∈ L.alg 1 (1 + (1 + 1)) := E.proj_mem _ 2 (g2 2 (.inr (.inr rfl))).1
  rw [show L.e 3 * E.proj (.inl 2) 2 * L.e 3 =
    L.cond 1 (1 + 1) (E.proj (.inl 2) 2) * L.e 3 from e_mul_mul_e_row 1 hm]
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 (hbot ▸ L.cond_mem 1 (1 + 1) (E.proj (.inl 2) 2))
  have htr := L.tr_cond 1 (1 + 1) (E.proj (.inl 2) 2)
  rw [← hc, Algebra.algebraMap_eq_smul_one, map_smul, L.tr_one, smul_eq_mul, mul_one,
    E.tr_proj _ _ (g2 2 (.inr (.inr rfl))).1] at htr
  rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, htr]
  congr 1
  rw [golden_relations.1]
  simp
  ring

/-- Two folds multiply as projections. -/
theorem fold_mul_fold {k l : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 2) (hl : l = 0 ∨ l = 1 ∨ l = 2) :
    fold E k * fold E l = if k = l then fold E k else 0 := by
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  obtain ⟨-, -, hphi, -⟩ := golden_relations
  have hd0 : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  set P := E.proj (.inl 2) 2 with hP
  set A := E.proj (.inl k) 2
  set B := E.proj (.inl l) 2
  have hA : A * L.e 4 = L.e 4 * A := (L.e_mul_comm_of_mem le_rfl (E.proj_mem _ 2 (g2 k hk).1)).symm
  have hP2 : P * P = P := E.proj_mul_proj (g2 2 (.inr (.inr rfl))).1
  have h : P * L.e 3 * L.e 4 * (A * L.e 3 * P) * (P * L.e 3 * L.e 4 * (B * L.e 3 * P)) =
      ((1 + (twoDTwoInv : ℂ)) ^ 2 / (L.modulus : ℂ) ^ 2 * (L.modulus : ℂ)⁻¹ ^ 2) •
        (P * L.e 3 * L.e 4 * (A * B * L.e 3 * P)) := by
    calc _ = P * L.e 3 * L.e 4 * A * (L.e 3 * (P * P) * L.e 3) * L.e 4 * B * L.e 3 * P := by
          simp only [mul_assoc]
      _ = ((1 + (twoDTwoInv : ℂ)) ^ 2 / (L.modulus : ℂ) ^ 2) •
          (P * L.e 3 * (L.e 4 * (A * L.e 3) * L.e 4) * B * L.e 3 * P) := by
          rw [hP2, e_three_mul_middle E hd]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by
          rw [← mul_assoc (L.e 4), ← hA, mul_assoc A, mul_assoc A,
            show L.e 4 * L.e 3 * L.e 4 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 4 from
              L.e_succ_mul_e_mul_e_succ 3 (by omega), mul_smul_comm, hA]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  rw [fold, fold, smul_mul_smul_comm, h, smul_smul]
  rcases eq_or_ne k l with rfl | hkl
  · rw [if_pos rfl, show A * A = A from E.proj_mul_proj (g2 k hk).1]
    congr 1
    field_simp
  · have hAB := E.ortho (.inl k) (.inl l) 2 (fun e => hkl (Sum.inl.inj e)) (g2 k hk).1
      (g2 l hl).1 1 (one_mem _)
    rw [mul_one] at hAB
    rw [if_neg hkl, hAB, zero_mul, zero_mul, mul_zero, smul_zero]

/-- The trace of a fold. -/
theorem tr_fold {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    L.tr (fold E k) = (if k = 0 then 1 else if k = 1 then 1 + (twoDTwoInv : ℂ)
      else (1 + (twoDTwoInv : ℂ)) + 1) * ((L.modulus : ℂ)⁻¹ ^ 2) ^ 2 := by
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  obtain ⟨-, -, hphi, -⟩ := golden_relations
  have hd0 : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  set P := E.proj (.inl 2) 2
  set A := E.proj (.inl k) 2
  have hA : A ∈ L.alg 0 3 := L.alg_mono _ _ _ _ (by omega) le_rfl (E.proj_mem _ 2 (g2 k hk).1)
  have hAe : A * L.e 3 ∈ L.alg 0 4 :=
    mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) hA)
      (L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 3 (by omega)))
  have h : L.tr (P * L.e 3 * L.e 4 * (A * L.e 3 * P)) =
      (1 + (twoDTwoInv : ℂ)) ^ 2 / (L.modulus : ℂ) ^ 2 *
        ((L.modulus : ℂ)⁻¹ ^ 2 * ((L.modulus : ℂ)⁻¹ ^ 2 * L.tr A)) := by
    calc _ = L.tr ((L.e 3 * L.e 4 * A) * (L.e 3 * P * P)) := by
          rw [show P * L.e 3 * L.e 4 * (A * L.e 3 * P) =
            P * ((L.e 3 * L.e 4 * A) * (L.e 3 * P)) by simp only [mul_assoc], L.tr_mul_comm]
          simp only [mul_assoc]
      _ = L.tr (L.e 4 * A * (L.e 3 * P * L.e 3)) := by
          rw [mul_assoc (L.e 3) (L.e 4) A, mul_assoc (L.e 3) (L.e 4 * A), L.tr_mul_comm (L.e 3),
            mul_assoc (L.e 3) P P, E.proj_mul_proj (g2 2 (.inr (.inr rfl))).1]
          simp only [P, mul_assoc]
      _ = _ := by
          rw [e_three_mul_middle E hd, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc,
            L.tr_mul_comm, L.tr_mul_e (by omega) hAe, L.tr_mul_e (by omega) hA]
  rw [fold, map_smul, smul_eq_mul, h, E.tr_proj _ _ (g2 k hk).1]
  rcases hk with rfl | rfl | rfl <;> simp <;> field_simp; ring

/-- The folds are cut away by the branches. -/
theorem fold_mul_dualBranch {k : Fin 8} {b : Fin 8} (hb : b = 4 ∨ b = 5) :
    fold E k * E.proj (.inl b) 4 = 0 := by
  obtain ⟨hP, -, he⟩ := dualBranch_facts E hd hb
  rw [fold, smul_mul_assoc, mul_assoc _ _ (E.proj (.inl b) 4), mul_assoc _ _ (E.proj (.inl b) 4),
    hP, mul_assoc, mul_assoc (E.proj (.inl k) 2), he 3 (by omega) (by omega), mul_zero,
    mul_zero, mul_zero, smul_zero]

variable {E} {F : RowFrame L 0 flipQuotientGraded.topShape}
  (V : VertFrame F E flipQuotientGraded.sideShape)

omit hd in
/-- The phase-free product of four cells at the base. -/
theorem base_invariant :
    let W := flipQuotientGraded.values V
    W 0 1 0 0 * W 2 0 0 0 * conj (W 0 0 0 0) * conj (W 2 1 0 0) = -(twoDTwoInv : ℂ) := by
  intro W
  obtain ⟨N, ⟨g, hg⟩, -, -, hv⟩ :=
    exists_flipQuotient_normal (flipQuotientGraded.isBiunitary_values V)
  have a := hv ((0, 1, 0, 0), 1) (by simp [flipQuotientValues])
  have b := hv ((2, 0, 0, 0), 1) (by simp [flipQuotientValues])
  have c := hv ((0, 0, 0, 0), 1) (by simp [flipQuotientValues])
  have d := hv ((2, 1, 0, 0), -(twoDTwoInv : ℂ)) (by simp [flipQuotientValues])
  have h : N 0 1 0 0 * N 2 0 0 0 * conj (N 0 0 0 0) * conj (N 2 1 0 0) =
      -(twoDTwoInv : ℂ) := by
    rw [a, b, c, d]
    simp
  rw [← h, ← hg]
  simp only [act, phase, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp
  rfl

include V

/-- The middle coefficient of the click of the vertex one of the level two. -/
theorem tr_click_one_middle :
    L.tr (click L 0 2 (E.proj (.inl 1) 2) * F.proj (.inl 2) 2) =
      -((L.modulus : ℂ)⁻¹ ^ 2) * L.tr (F.proj (.inl 2) 2) := by
  obtain ⟨h1, h2, -, -⟩ := unique_top F
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  obtain ⟨s, β, c, hs, hc, hv0, hbase, -⟩ := exists_base_vert hd V
  obtain ⟨hphi, -, hphi0, -⟩ := golden_relations
  have hd0 : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  have es : ∀ j, 1 ≤ j → star (L.e j) = L.e j := fun j hj =>
    (L.e_isStarProjection j hj).isSelfAdjoint.star_eq
  set v := V.vert (.inr 0) (.inl 1) 2
  set k : Fin 5 → ℂ := fun x => conj (s 1) * base V x 0 1 * β x
  have hv : v = ∑ x ∈ ({0, 1, 2} : Finset (Fin 5)), k x • (F.proj (.inl x) 2 * L.e 2) :=
    hv0 1 (.inr (.inl rfl))
  set p₀ := F.proj (.inl 0) 2 with hp₀
  set p₂ := F.proj (.inl 2) 2
  have hp1 : p₀ = L.e 1 := (top_levels F hd).2.1
  have ho : ∀ x y : Fin 5, (x = 0 ∨ x = 1 ∨ x = 2) → (y = 0 ∨ y = 1 ∨ y = 2) → x ≠ y →
      F.proj (.inl x) 2 * F.proj (.inl y) 2 = 0 := fun x y hx hy hne => by
    have h := F.ortho (.inl x) (.inl y) 2 (fun e => hne (Sum.inl.inj e)) (h2 x hx).1 (h2 y hy).1
      1 (one_mem _)
    rwa [mul_one] at h
  have hl : star v * p₀ = conj (k 0) • (L.e 2 * p₀) := by
    rw [hv, star_sum, Finset.sum_mul, Finset.sum_eq_single (0 : Fin 5)]
    · rw [star_smul, star_mul (F.proj _ 2) (L.e 2), es 2 (by omega),
        F.star_proj (h2 0 (.inl rfl)).1, smul_mul_assoc,
        mul_assoc, F.proj_mul_proj (h2 0 (.inl rfl)).1]
      rfl
    · intro x hx hne
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using hx
      rw [star_smul, star_mul (F.proj _ 2) (L.e 2), F.star_proj (h2 x hx').1, smul_mul_assoc,
        mul_assoc,
        ho x 0 hx' (.inl rfl) hne, mul_zero, smul_zero]
    · simp
  have hr : p₂ * v = k 2 • (p₂ * L.e 2) := by
    rw [hv, Finset.mul_sum, Finset.sum_eq_single (2 : Fin 5)]
    · rw [mul_smul_comm, ← mul_assoc, F.proj_mul_proj (h2 2 (.inr (.inr rfl))).1]
    · intro x hx hne
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using hx
      rw [mul_smul_comm, ← mul_assoc, ho 2 x (.inr (.inr rfl)) hx' (Ne.symm hne), zero_mul,
        smul_zero]
    · simp
  have hcomp : E.proj (.inl 1) 2 * L.e 1 = v * star v * p₀ := by
    have hy1 : flipQuotientGraded.topShape.adj (.inl 2) (.inr 1) := by decide
    have hu1 : HasUniqueStrand F (.inr 1) 3 :=
      (h2 2 (.inr (.inr rfl))).succ hy1 (by decide)
    have hvy : flipQuotientGraded.sideShape.vadj (.inr 1) (.inl 1) := by decide
    obtain ⟨κ, -, hκ⟩ := exists_eq_smul_of_absorb hu1
      (V.vert_mem _ _ 2 hvy (g2 1 (.inr (.inl rfl))).1)
      (V.vert_mul_proj hvy (g2 1 (.inr (.inl rfl))).1)
      (V.star_vert_mul_vert _ _ 2 hvy (g2 1 (.inr (.inl rfl))).1)
    have h0 : F.proj (.inr 1) 3 * p₀ = 0 := by
      have h := congrArg star
        ((h2 2 (.inr (.inr rfl))).proj_mul_proj_succ hy1 (by decide))
      rw [star_mul, F.star_proj hu1.1, F.star_proj (h2 2 (.inr (.inr rfl))).1] at h
      rw [← h, mul_assoc, ho 2 0 (.inr (.inr rfl)) (.inl rfl) (by decide), mul_zero]
    rw [← hp1, ← V.sum_vert _ 2 (g2 1 (.inr (.inl rfl))).1, Fintype.sum_sum_type]
    simp +decide [Fin.sum_univ_four, GradedSquare.crossRel, add_mul]
    rw [hκ, star_smul, F.star_proj hu1.1]
    simp [mul_assoc, h0, v]
  have htr : L.tr (E.proj (.inl 1) 2 * L.asc 0 2 * p₂) =
      conj (k 0) * k 2 * (((L.modulus : ℂ)⁻¹ ^ 2) ^ 2 * L.tr p₂) := by
    rw [show L.asc 0 2 = L.e 1 * L.e 2 by simp [asc_succ], ← mul_assoc, hcomp,
      show v * star v * p₀ * L.e 2 * p₂ = v * (star v * p₀ * L.e 2 * p₂) by
        simp only [mul_assoc], L.tr_mul_comm,
      show star v * p₀ * L.e 2 * p₂ * v = star v * p₀ * L.e 2 * (p₂ * v) by
        simp only [mul_assoc], hl, hr, hp1, smul_mul_assoc, smul_mul_smul_comm, map_smul,
      smul_eq_mul, show L.e 2 * L.e 1 * L.e 2 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 2 from
        L.e_succ_mul_e_mul_e_succ 1 le_rfl, smul_mul_assoc, map_smul, smul_eq_mul,
      L.tr_mul_comm, mul_assoc p₂, (L.e_isStarProjection 2 (by omega)).isIdempotentElem.eq,
      L.tr_mul_e (by omega) (F.proj_mem _ 2 (h2 2 (.inr (.inr rfl))).1)]
    ring
  rw [tr_click_mul _ (F.proj_mem _ 2 (h2 2 (.inr (.inr rfl))).1), htr]
  -- the cells at the base
  obtain ⟨n00, n20, -⟩ := values_facts V
  have hbi := base_invariant V
  have b0 := hbase 0 (.inl rfl)
  have b2 := hbase 2 (.inr (.inr rfl))
  have pos : ∀ (G : GradedShape) (a b : G.V), ∃ r : ℝ, 0 < r ∧ G.foldRatio L.modulus a b = r :=
    fun G a b => ⟨_, Real.sqrt_pos.2 (div_pos (mul_pos L.modulus_pos (G.weight_pos a))
      (G.weight_pos b)), rfl⟩
  obtain ⟨f0, hf0, ef0⟩ := pos flipQuotientGraded.topShape (.inl 0) (.inr 0)
  obtain ⟨f2, hf2, ef2⟩ := pos flipQuotientGraded.topShape (.inl 2) (.inr 0)
  obtain ⟨a0, ha0, ea0⟩ := pos flipQuotientGraded.bottomShape (.inr 0) (.inl 0)
  obtain ⟨a1, ha1, ea1⟩ := pos flipQuotientGraded.bottomShape (.inr 0) (.inl 1)
  have hsq : (a0 : ℂ) ^ 2 = (1 + (twoDTwoInv : ℂ)) * (a1 : ℂ) ^ 2 := by
    rw [← ea0, ← ea1, GradedShape.foldRatio, GradedShape.foldRatio]
    obtain ⟨hi, -⟩ := twoDTwo_relations
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt, Real.sq_sqrt]
    · simp [← hd]
      field_simp
    all_goals
      exact div_nonneg (mul_nonneg L.modulus_pos.le
        (flipQuotientGraded.bottomShape.weight_pos _).le)
        (flipQuotientGraded.bottomShape.weight_pos _).le
  rw [show base V 0 0 0 = _ from top_cell V (by decide), ef0, ea0] at b0
  rw [show base V 2 0 0 = _ from top_cell V (by decide), ef2, ea0] at b2
  simp only [k]
  rw [show base V 0 0 1 = _ from top_cell V (by decide), ef0, ea1,
    show base V 2 0 1 = _ from top_cell V (by decide), ef2, ea1]
  set W := flipQuotientGraded.values V
  simp only [map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  set w00 := W 0 0 0 0
  set w20 := W 2 0 0 0
  have key : conj (β 0) * β 2 * ((f0 : ℂ) * f2) = conj w00 * w20 * (a0 : ℂ) ^ 2 := by
    have h : conj c * c = 1 := hc
    rw [← b0] at h
    nth_rw 2 [b0] at h
    rw [← b2] at h
    simp only [map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal] at h
    have : (a0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
    field_simp at h
    linear_combination (conj w00 * w20) * h -
      conj (β 0) * β 2 * ((f0 : ℂ) * f2) * (conj w20 * w20) * n00 -
      conj (β 0) * β 2 * ((f0 : ℂ) * f2) * n20 -
      conj (β 0) * β 2 * ((f0 : ℂ) * f2) * (conj w00 * w00) * (conj w20 * w20) * hs 0
  have ha1' : (a1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha1.ne'
  have hval : s 1 * (W 0 1 0 0 * (f0 / a1)) * conj (β 0) *
      (conj (s 1) * (conj (W 2 1 0 0) * (f2 / a1)) * β 2) = -1 := by
    calc _ = (conj (s 1) * s 1) * (W 0 1 0 0 * conj (W 2 1 0 0)) *
          (conj (β 0) * β 2 * ((f0 : ℂ) * f2)) / (a1 : ℂ) ^ 2 := by ring
      _ = (W 0 1 0 0 * w20 * conj w00 * conj (W 2 1 0 0)) * ((a0 : ℂ) ^ 2 / (a1 : ℂ) ^ 2) := by
          rw [hs 1, key]; ring
      _ = _ := by
          rw [hbi, hsq, mul_div_assoc, div_self (pow_ne_zero 2 ha1')]
          linear_combination -hphi
  rw [hval]
  field_simp

/-- **The clicks of the level two.** -/
theorem click_two_facts :
    click L 0 2 (E.proj (.inl 0) 2) = ((L.modulus : ℂ)⁻¹ ^ 2) • 1 ∧
      click L 0 2 (E.proj (.inl 1) 2) * F.proj (.inl 2) 2 =
        (-((L.modulus : ℂ)⁻¹ ^ 2)) • F.proj (.inl 2) 2 ∧
      L.tr (click L 0 2 (E.proj (.inl 2) 2) * click L 0 2 (E.proj (.inl 2) 2)) =
        ((L.modulus : ℂ)⁻¹ ^ 2) * L.tr (E.proj (.inl 2) 2) := by
  obtain ⟨h1, h2, -, -⟩ := unique_top F
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  obtain ⟨-, eE, sumE⟩ := bottom_levels E hd
  obtain ⟨-, eF, sumF⟩ := top_levels F hd
  obtain ⟨hphi, hd2, hphi0, -⟩ := golden_relations
  set q : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hq
  have hq2 : 2 * (1 + (twoDTwoInv : ℂ)) ^ 2 * q = 1 := by
    rw [hq, hd, ← hd2, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (hd ▸
      Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))]
  have ha02 : L.asc 0 2 = L.e 1 * L.e 2 := by simp [asc_succ]
  have c0 : click L 0 2 (E.proj (.inl 0) 2) = q • 1 := by
    refine click_eq (by omega) ((L.alg 0 2).smul_mem (one_mem _) _) ?_
    rw [smul_mul_assoc, one_mul, eE, ha02, ← mul_assoc,
      show L.e 2 * L.e 1 * L.e 2 = q • L.e 2 from L.e_succ_mul_e_mul_e_succ 1 le_rfl]
  have c1 : click L 0 2 (1 : 𝔄) = F.proj (.inl 0) 2 := by
    refine click_eq (by omega) (F.proj_mem _ 2 (h2 0 (.inl rfl)).1) ?_
    rw [eF, one_mul, ha02]
  set y := click L 0 2 (E.proj (.inl 1) 2) with hy
  have hym : y ∈ L.alg 0 2 := click_mem 0 2 _
  choose! c hc using fun (x : Fin 5) (hx : x = 0 ∨ x = 1 ∨ x = 2) => (h2 x hx).mul_proj hym
  have hct : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) →
      L.tr (y * F.proj (.inl x) 2) = c x * L.tr (F.proj (.inl x) 2) := fun x hx => by
    rw [hc x hx, map_smul, smul_eq_mul]
  have hc2 : c 2 = -q := mul_right_cancel₀ (F.tr_proj_ne_zero (h2 2 (.inr (.inr rfl))).1)
    ((hct 2 (.inr (.inr rfl))).symm.trans (tr_click_one_middle hd V))
  have h1e : L.e 2 * E.proj (.inl 1) 2 = 0 := by
    have h := E.ortho (.inl 0) (.inl 1) 2 (by decide) (g2 0 (.inl rfl)).1
      (g2 1 (.inr (.inl rfl))).1 1 (one_mem _)
    rwa [mul_one, eE] at h
  have hc0 : c 0 = q * (1 + (twoDTwoInv : ℂ)) := by
    refine mul_right_cancel₀ (F.tr_proj_ne_zero (h2 0 (.inl rfl)).1)
      ((hct 0 (.inl rfl)).symm.trans ?_)
    have hE1 : E.proj (.inl 1) 2 ∈ L.alg 1 3 := E.proj_mem _ 2 (g2 1 (.inr (.inl rfl))).1
    rw [hy, tr_click_mul _ (F.proj_mem _ 2 (h2 0 (.inl rfl)).1), eF, ha02, mul_assoc,
      show L.e 1 * L.e 2 * L.e 1 = q • L.e 1 from L.e_mul_e_succ_mul_e 1 le_rfl, mul_smul_comm,
      map_smul, smul_eq_mul, L.tr_mul_e_one (by omega) hE1,
      E.tr_proj _ _ (g2 1 (.inr (.inl rfl))).1, L.tr_e le_rfl, hq]
    simp
    field_simp
  have hc1 : c 1 = q * (1 + (twoDTwoInv : ℂ)) := by
    have h0 : L.tr y = 0 := by
      rw [hy, ← mul_one (click L 0 2 _), tr_click_mul _ (one_mem _), mul_one, ha02, ← mul_assoc,
        L.tr_mul_comm, ← mul_assoc, h1e, zero_mul, map_zero, mul_zero]
    have h : L.tr y = c 0 * L.tr (F.proj (.inl 0) 2) + c 1 * L.tr (F.proj (.inl 1) 2) +
        c 2 * L.tr (F.proj (.inl 2) 2) := by
      conv_lhs => rw [← mul_one y, ← sumF, mul_add, mul_add, map_add, map_add]
      rw [hct 0 (.inl rfl), hct 1 (.inr (.inl rfl)), hct 2 (.inr (.inr rfl))]
    rw [h0, hc0, hc2, F.tr_proj _ _ (h2 0 (.inl rfl)).1, F.tr_proj _ _ (h2 1 (.inr (.inl rfl))).1,
      F.tr_proj _ _ (h2 2 (.inr (.inr rfl))).1] at h
    simp at h
    have hd0 : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
    field_simp at h
    linear_combination -h
  refine ⟨c0, by rw [← hc2]; exact hc 2 (.inr (.inr rfl)), ?_⟩
  set a : ℂ := q * (1 + (twoDTwoInv : ℂ)) ^ 2
  have e2 : click L 0 2 (E.proj (.inl 2) 2) = a • (F.proj (.inl 0) 2 - F.proj (.inl 1) 2) := by
    rw [show E.proj (.inl 2) 2 = 1 - E.proj (.inl 0) 2 - E.proj (.inl 1) 2 by
      rw [← sumE]; abel, map_sub, map_sub, c0, c1, ← hy,
      show y = c 0 • F.proj (.inl 0) 2 + c 1 • F.proj (.inl 1) 2 + c 2 • F.proj (.inl 2) 2 by
        rw [← hc 0 (.inl rfl), ← hc 1 (.inr (.inl rfl)), ← hc 2 (.inr (.inr rfl)), ← mul_add,
          ← mul_add, sumF, mul_one], hc0, hc1, hc2]
    conv_lhs => rw [← sumF]
    match_scalars <;> simp [a] <;>
      first | linear_combination q * hphi | linear_combination -hq2 + q * hphi
  have ho : ∀ x z : Fin 5, (x = 0 ∨ x = 1) → (z = 0 ∨ z = 1) →
      F.proj (.inl x) 2 * F.proj (.inl z) 2 = if x = z then F.proj (.inl x) 2 else 0 :=
    fun x z hx hz => by
    split_ifs with h
    · rw [h, F.proj_mul_proj (h2 z (by tauto)).1]
    · have h' := F.ortho (.inl x) (.inl z) 2 (fun e => h (Sum.inl.inj e)) (h2 x (by tauto)).1
        (h2 z (by tauto)).1 1 (one_mem _)
      rwa [mul_one] at h'
  rw [e2, smul_mul_smul_comm, map_smul, smul_eq_mul, sub_mul, mul_sub, mul_sub,
    ho 0 0 (.inl rfl) (.inl rfl), ho 0 1 (.inl rfl) (.inr rfl), ho 1 0 (.inr rfl) (.inl rfl),
    ho 1 1 (.inr rfl) (.inr rfl)]
  simp [E.tr_proj _ _ (g2 2 (.inr (.inr rfl))).1, F.tr_proj _ _ (h2 0 (.inl rfl)).1,
    F.tr_proj _ _ (h2 1 (.inr (.inl rfl))).1, a]
  field_simp
  linear_combination (q * (1 + (twoDTwoInv : ℂ)) ^ 2 / (L.modulus : ℂ) ^ 2) * hq2 +
    (q / (L.modulus : ℂ) ^ 2) * hphi

/-- The branches of the row `1` read a shifted element off the branches of the row `0`. -/
theorem shift_mul_dualBranch {x : 𝔄} (hx : x ∈ L.alg 0 3) {c : ℂ}
    (hc : x * topDiff F = c • topDiff F) {b : Fin 8} (hb : b = 4 ∨ b = 5) :
    L.shift x * E.proj (.inl b) 4 = c • E.proj (.inl b) 4 := by
  obtain ⟨-, -, -, -, g4⟩ := unique_bottom E
  have hu := g4 b (by tauto)
  have hs : L.shift x ∈ L.alg 1 (1 + 4) :=
    L.alg_mono _ _ _ _ (by omega) (by omega) (shift_mem hx)
  obtain ⟨c', hc'⟩ := hu.mul_proj hs
  set S := topDiff F
  have hne : L.tr (E.proj (.inl b) 4 * L.asc 0 4 * S) ≠ 0 := by
    obtain ⟨K, hK, h⟩ := exists_click_diff hd V
    obtain ⟨N, -, -, hunit, -⟩ :=
      exists_flipQuotient_normal (flipQuotientGraded.isBiunitary_values V)
    obtain ⟨-, -, hphi0, -⟩ := golden_relations
    intro h0
    have h1 := tr_click_shift_mul (star_topDiff F).2 (E.proj_mem _ 4 hu.1)
    rw [h, tr_click_mul _ (star_topDiff F).2, h0, mul_zero, smul_mul_assoc, map_smul,
      smul_eq_mul, bottomDiff, sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul] at h1
    have ho : ∀ d : Fin 8, d = 4 ∨ d = 5 → d ≠ b →
        E.proj (.inl d) 4 * E.proj (.inl b) 4 = 0 := fun d hd' hne => by
      have h' := E.ortho (.inl d) (.inl b) 4 (fun e => hne (Sum.inl.inj e)) (g4 d (by tauto)).1
        hu.1 1 (one_mem _)
      rwa [mul_one] at h'
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hK.ne' (Complex.ofReal_eq_zero.1 h3)
      · simp [(map_eq_zero _).1 h3] at hunit
    · rcases hb with rfl | rfl
      · rw [ho 5 (.inr rfl) (by decide), E.proj_mul_proj hu.1, map_zero, sub_zero] at h2
        exact mul_ne_zero hphi0 (E.tr_proj_ne_zero hu.1) h2
      · rw [ho 4 (.inl rfl) (by decide), E.proj_mul_proj hu.1, map_zero, mul_zero, zero_sub,
          neg_eq_zero] at h2
        exact E.tr_proj_ne_zero hu.1 h2
  have h1 : L.tr (E.proj (.inl b) 4 * L.shift x * L.asc 0 4 * S) =
      c' * L.tr (E.proj (.inl b) 4 * L.asc 0 4 * S) := by
    rw [proj_mul_of_absorb hu hs hc', smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
  have h2 : L.tr (E.proj (.inl b) 4 * L.shift x * L.asc 0 4 * S) =
      c * L.tr (E.proj (.inl b) 4 * L.asc 0 4 * S) := by
    rw [mul_assoc (E.proj (.inl b) 4), (isShift_shift hx).2, ← mul_assoc, mul_assoc _ x, hc,
      mul_smul_comm, map_smul, smul_eq_mul]
  rw [hc', mul_right_cancel₀ hne (h1.symm.trans h2)]

omit V in
omit hd in
/-- Two clicks of a fold. -/
theorem twoClick_fold (hst : L.IsStandard) {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    twoClick L (fold E k) = (((L.modulus : ℂ)⁻¹ ^ 2) / (1 + (twoDTwoInv : ℂ)) ^ 2) •
      (L.shift (E.proj (.inl 2) 2) * (click L 1 2 (L.shift (click L 0 2 (E.proj (.inl 2) 2))) *
        L.shift (click L 0 2 (E.proj (.inl k) 2)))) := by
  obtain ⟨-, g2, -, -, -⟩ := unique_bottom E
  have hd0 : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  set q : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hq
  set P := E.proj (.inl 2) 2
  set A := E.proj (.inl k) 2
  have hP : P ∈ L.alg 1 3 := E.proj_mem _ 2 (g2 2 (.inr (.inr rfl))).1
  have hA : A ∈ L.alg 1 3 := E.proj_mem _ 2 (g2 k hk).1
  set η := click L 0 2 P
  have hη : η ∈ L.alg 0 2 := click_mem 0 2 P
  set θ := click L 0 2 A
  have hθ : θ ∈ L.alg 0 2 := click_mem 0 2 A
  have he3 : L.e 3 ∈ L.alg 1 4 := L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 3 (by omega))
  have m4 : ∀ {x}, x ∈ L.alg 1 3 → x ∈ L.alg 1 4 :=
    fun hx => L.alg_mono _ _ _ _ le_rfl (by omega) hx
  have hAη : A * η ∈ L.alg 0 3 :=
    mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl hA) (L.alg_mono _ _ _ _ le_rfl (by omega) hη)
  have hclick : click L 0 3 (A * L.e 3 * P) = q • (A * η) := by
    refine click_eq (by omega) ((L.alg 0 3).smul_mem hAη _) ?_
    rw [show L.asc 0 3 = L.asc 0 2 * L.e 3 from L.asc_succ 0 2, mul_assoc (A * L.e 3),
      ← mul_assoc P, ← click_mul_e (i := 0) (k := 2) (by omega) hP,
      show A * L.e 3 * (η * L.e 2 * L.e 3) = A * (L.e 3 * η) * (L.e 2 * L.e 3) by
        simp only [mul_assoc],
      show L.e 3 * η = η * L.e 3 from L.e_mul_comm_of_mem le_rfl hη,
      show A * (η * L.e 3) * (L.e 2 * L.e 3) = A * η * (L.e 3 * L.e 2 * L.e 3) by
        simp only [mul_assoc],
      show L.e 3 * L.e 2 * L.e 3 = q • L.e 3 from L.e_succ_mul_e_mul_e_succ 2 (by omega),
      mul_smul_comm, smul_mul_assoc]
  have hF : click L 0 4 (fold E k) =
      ((((L.modulus : ℂ) ^ 2) ^ 2 / (1 + (twoDTwoInv : ℂ)) ^ 2) * q ^ 2) •
        (P * L.e 3 * (A * η)) := by
    rw [fold, map_smul, click_four_through (mul_mem (m4 hP) he3)
      (mul_mem (mul_mem (m4 hA) he3) (m4 hP)), hclick, mul_smul_comm, smul_smul, smul_smul]
    congr 1
    ring
  set z := click L 1 2 (L.shift η) with hz
  have hzm : z ∈ L.alg 1 3 := click_mem 1 2 _
  have hsθ : L.shift θ ∈ L.alg 2 4 := shift_mem hθ
  have hm : z * L.shift θ ∈ L.alg 1 4 :=
    mul_mem (m4 hzm) (L.alg_mono _ _ _ _ (by omega) le_rfl hsθ)
  have hsA : L.shift A ∈ L.alg 3 5 := shift_mem hA
  have hz4 : z * L.shift θ * L.e 4 = L.shift (A * η) * L.asc 1 3 := by
    have h1 : L.shift A * z = z * L.shift A :=
      (hst 1 3 3 5 le_rfl (by omega) (by omega) z hzm _ hsA).symm
    have h2 : z * L.e 3 = L.shift η * L.asc 1 2 :=
      click_mul_e (i := 1) (k := 2) (by omega) (shift_mem hη)
    have h3 := congrArg (fun w => L.shift w) (click_mul_e (i := 0) (k := 2) (by omega) hA)
    simp only [shift_mul, asc_succ, show L.asc 0 0 = 1 from rfl, one_mul] at h3
    simp (disch := omega) only [shift_e, Nat.reduceAdd] at h3
    rw [mul_assoc, h3, show L.asc 1 3 = L.asc 1 2 * L.e 4 from L.asc_succ 1 2, shift_mul,
      mul_assoc (L.shift A), ← mul_assoc (L.shift η), ← h2, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, h1]
  have hG : click L 1 4 (L.shift (P * L.e 3 * (A * η))) =
      q • (L.shift P * (z * L.shift θ)) := by
    have hPm : L.shift P ∈ L.alg 1 5 := L.alg_mono _ _ _ _ (by omega) le_rfl (shift_mem hP)
    refine click_eq (by omega) ((L.alg 1 5).smul_mem
      (mul_mem hPm (L.alg_mono _ _ _ _ le_rfl (by omega) hm)) _) ?_
    rw [shift_mul (P * L.e 3), shift_mul P, shift_e (by omega),
      show L.asc 1 4 = L.asc 1 3 * L.e 5 from L.asc_succ 1 3, mul_assoc _ (L.shift (A * η)),
      ← mul_assoc (L.shift (A * η)), ← hz4, smul_mul_assoc,
      show L.shift P * L.e 5 * (z * L.shift θ * L.e 4 * L.e 5) =
        L.shift P * (L.e 5 * (z * L.shift θ)) * (L.e 4 * L.e 5) by simp only [mul_assoc],
      show L.e 5 * (z * L.shift θ) = z * L.shift θ * L.e 5 from L.e_mul_comm_of_mem le_rfl hm,
      show L.shift P * (z * L.shift θ * L.e 5) * (L.e 4 * L.e 5) =
        L.shift P * (z * L.shift θ) * (L.e 5 * L.e 4 * L.e 5) by simp only [mul_assoc],
      show L.e 5 * L.e 4 * L.e 5 = q • L.e 5 from L.e_succ_mul_e_mul_e_succ 4 (by omega),
      mul_smul_comm]
  rw [twoClick_apply, hF, shift_smul, map_smul, hG, smul_smul]
  congr 1
  rw [hq]
  field_simp

/-- **The folds against the branches** after two clicks. -/
theorem tr_twoClick_fold (hst : L.IsStandard) {k : Fin 8} (hk : k = 0 ∨ k = 1) :
    L.tr (twoClick L (fold E k) * (E.proj (.inl 4) 4 + E.proj (.inl 5) 4)) =
      (if k = 0 then 1 else -1) * (1 + (twoDTwoInv : ℂ)) *
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ 5 := by
  obtain ⟨c0, c1, ce⟩ := click_two_facts hd V
  obtain ⟨-, g2, -, -, g4⟩ := unique_bottom E
  obtain ⟨hphi, -, hphi0, -⟩ := golden_relations
  set q : ℂ := (L.modulus : ℂ)⁻¹ ^ 2
  set P := E.proj (.inl 2) 2
  have hP : P ∈ L.alg 1 3 := E.proj_mem _ 2 (g2 2 (.inr (.inr rfl))).1
  set η := click L 0 2 P
  set z := click L 1 2 (L.shift η)
  set θ := click L 0 2 (E.proj (.inl k) 2)
  obtain ⟨e, he⟩ := (g2 2 (.inr (.inr rfl))).mul_proj (click_mem 1 2 (L.shift η) : z ∈ _)
  have heq : e = q := by
    refine mul_right_cancel₀ (E.tr_proj_ne_zero (g2 2 (.inr (.inr rfl))).1) ?_
    rw [← ce, ← smul_eq_mul, ← map_smul, ← he]
    exact tr_click_shift_mul (click_mem 0 2 P) hP
  have hS : ∀ {x : 𝔄} {c : ℂ}, (∀ a : Fin 5, a = 3 ∨ a = 4 →
      x * F.proj (.inl a) 4 = c • F.proj (.inl a) 4) → x * topDiff F = c • topDiff F :=
    fun h => by rw [topDiff, mul_sub, h 3 (.inl rfl), h 4 (.inr rfl), smul_sub]
  set σ : ℂ := if k = 0 then 1 else -1
  have hθ : θ * topDiff F = (σ * q) • topDiff F := hS fun a ha => by
    rw [← (branch_facts F hd ha).1, ← mul_assoc]
    rcases hk with rfl | rfl
    · rw [show θ = _ from c0, smul_mul_assoc, one_mul, smul_mul_assoc]
      simp [σ]
    · rw [show θ * F.proj (.inl 2) 2 = _ from c1, smul_mul_assoc]
      simp [σ]
  have hPS : P * topDiff F = (1 : ℂ) • topDiff F := hS fun a ha => by
    rw [(proj_three_mul_branch V ha).2, one_smul]
  have h : ∀ b : Fin 8, b = 4 ∨ b = 5 →
      L.tr (twoClick L (fold E k) * E.proj (.inl b) 4) =
        q / (1 + (twoDTwoInv : ℂ)) ^ 2 * (σ * q * q) * L.tr (E.proj (.inl b) 4) := fun b hb => by
    have a1 : L.shift θ * E.proj (.inl b) 4 = (σ * q) • E.proj (.inl b) 4 :=
      shift_mul_dualBranch hd V (L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem 0 2 _)) hθ hb
    have a2 : z * E.proj (.inl b) 4 = q • E.proj (.inl b) 4 := by
      rw [← (dualBranch_facts E hd hb).1, ← mul_assoc, he, heq, smul_mul_assoc]
    have a3 : L.shift P * E.proj (.inl b) 4 = (1 : ℂ) • E.proj (.inl b) 4 :=
      shift_mul_dualBranch hd V (L.alg_mono _ _ _ _ (by omega) le_rfl hP) hPS hb
    rw [twoClick_fold hst (k := k) (by tauto), smul_mul_assoc, mul_assoc, mul_assoc z, a1,
      mul_smul_comm, a2, smul_smul, mul_smul_comm, a3, smul_smul, smul_smul, map_smul,
      smul_eq_mul]
    ring
  rw [mul_add, map_add, h 4 (.inl rfl), h 5 (.inr rfl), tr_proj_four E (b := 4) (by tauto),
    tr_proj_four E (b := 5) (by tauto)]
  simp
  field_simp
  linear_combination -(σ * q ^ 5) * hphi

end FarTopology.Subfactor.FlipQuotient

end
