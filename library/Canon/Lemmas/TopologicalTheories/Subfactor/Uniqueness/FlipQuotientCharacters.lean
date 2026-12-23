import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FlipQuotientPairing
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoClicks

/-!
# The level four of the row `1` of the quotient with `k = 2`

The level is the sum of the span of the four vertices of depth four and the products through
`e 4`, and the level before it acts on the two branches of either row by one character each. So
the click of the difference of the branches of the row `0` is a multiple of the difference of the
two branches of the row `1`, weighted by the inverse of their weights, and two clicks multiply the
latter by the square of the conjugate of the phase.

## Main results

* `FarTopology.Subfactor.FlipQuotient.eq_zero_of_pairings`: the decomposition of the level.
* `FarTopology.Subfactor.FlipQuotient.exists_click_diff`: the click of the difference.
* `FarTopology.Subfactor.FlipQuotient.twoClick_branchDiff`: two clicks of the difference.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor.FlipQuotient

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- The click of a product through `e 4`. -/
theorem click_four_through {a b : 𝔄} (ha : a ∈ L.alg 1 4) (hb : b ∈ L.alg 1 4) :
    click L 0 4 (a * L.e 4 * b) = ((L.modulus : ℂ)⁻¹ ^ 2) • (a * click L 0 3 b) := by
  set η := click L 0 3 b
  have hη : η ∈ L.alg 0 3 := click_mem 0 3 b
  have ha0 : a ∈ L.alg 0 4 := L.alg_mono _ _ _ _ (by omega) le_rfl ha
  have hη0 : η ∈ L.alg 0 4 := L.alg_mono _ _ _ _ le_rfl (by omega) hη
  refine click_eq (by omega) ((L.alg 0 4).smul_mem (mul_mem ha0 hη0) _) ?_
  have h : η * L.e 3 = b * L.asc 0 3 := click_mul_e (i := 0) (k := 3) (by omega) hb
  rw [show L.asc 0 4 = L.asc 0 3 * L.e 4 from L.asc_succ 0 3, mul_assoc (a * L.e 4),
    ← mul_assoc b, ← h, smul_mul_assoc,
    show a * L.e 4 * (η * L.e 3 * L.e 4) = a * (L.e 4 * η) * (L.e 3 * L.e 4) by
      simp only [mul_assoc],
    show L.e 4 * η = η * L.e 4 from L.e_mul_comm_of_mem le_rfl hη,
    show a * (η * L.e 4) * (L.e 3 * L.e 4) = a * η * (L.e 4 * L.e 3 * L.e 4) by
      simp only [mul_assoc],
    show L.e 4 * L.e 3 * L.e 4 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 4 from
      L.e_succ_mul_e_mul_e_succ 3 (by omega), mul_smul_comm]

variable (F : RowFrame L 0 flipQuotientGraded.topShape)
  (E : RowFrame L 1 flipQuotientGraded.bottomShape)

/-- The difference of the branches of the row `0`. -/
def topDiff : 𝔄 :=
  F.proj (.inl 3) 4 - F.proj (.inl 4) 4

/-- The difference of the branches of the row `1` with the inverse ratio of their weights, so that
the trace of it vanishes. -/
def bottomDiff : 𝔄 :=
  (1 + (twoDTwoInv : ℂ)) • E.proj (.inl 4) 4 - E.proj (.inl 5) 4

/-- The numbers of the square. -/
theorem golden_relations :
    (1 + (twoDTwoInv : ℂ)) ^ 2 = (1 + (twoDTwoInv : ℂ)) + 1 ∧
      (q4442Modulus : ℂ) ^ 2 = 2 * (1 + (twoDTwoInv : ℂ)) ^ 2 ∧
      (1 + (twoDTwoInv : ℂ)) ≠ 0 ∧ (q4442Modulus : ℂ) ≠ 0 := by
  obtain ⟨hi, hi2, -, hd2, -⟩ := twoDTwo_relations
  obtain ⟨-, hd, -⟩ := q4442_relations
  have h1 : (twoDTwoInv : ℂ) ^ 2 + twoDTwoInv = 1 := by exact_mod_cast hi2
  refine ⟨by linear_combination h1, by exact_mod_cast hd2, ?_,
    Complex.ofReal_ne_zero.2 hd.ne'⟩
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  linarith

variable (hd : L.modulus = q4442Modulus)
include hd

omit hd in
/-- The traces of the vertices of depth four of the row `1`. -/
theorem tr_proj_four {b : Fin 8} (hb : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) :
    L.tr (E.proj (.inl b) 4) =
      (if b = 5 then (1 + (twoDTwoInv : ℂ)) ^ 2 else 1 + (twoDTwoInv : ℂ)) *
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ 2 := by
  rw [E.tr_proj _ _ ((unique_bottom E).2.2.2.2 b hb).1]
  rcases hb with rfl | rfl | rfl | rfl <;>
    simp [golden_relations.1] <;> field_simp; ring

omit hd in
/-- The traces of the branches of the row `0` are equal. -/
theorem tr_topDiff : L.tr (topDiff F) = 0 := by
  rw [topDiff, map_sub, F.tr_proj _ _ ((unique_top F).2.2.2 3 (.inl rfl)).1,
    F.tr_proj _ _ ((unique_top F).2.2.2 4 (.inr rfl)).1]
  exact sub_self _

omit hd in
/-- The difference of the branches of the row `0` is self-adjoint and lies in the level. -/
theorem star_topDiff : star (topDiff F) = topDiff F ∧ topDiff F ∈ L.alg 0 4 := by
  obtain ⟨-, -, -, h4⟩ := unique_top F
  exact ⟨by rw [topDiff, star_sub, F.star_proj (h4 3 (.inl rfl)).1,
    F.star_proj (h4 4 (.inr rfl)).1],
    sub_mem (F.proj_mem _ 4 (h4 3 (.inl rfl)).1) (F.proj_mem _ 4 (h4 4 (.inr rfl)).1)⟩

omit hd in
/-- The difference of the branches of the row `1` is self-adjoint and lies in the level. -/
theorem star_bottomDiff : star (bottomDiff E) = bottomDiff E ∧ bottomDiff E ∈ L.alg 1 5 := by
  obtain ⟨-, -, -, -, g4⟩ := unique_bottom E
  refine ⟨?_, sub_mem ((L.alg 1 5).smul_mem (E.proj_mem _ 4 (g4 4 (by tauto)).1) _)
    (E.proj_mem _ 4 (g4 5 (by tauto)).1)⟩
  rw [bottomDiff, star_sub, star_smul, E.star_proj (g4 4 (by tauto)).1,
    E.star_proj (g4 5 (by tauto)).1]
  simp

/-- The Jones projection of the level vanishes on the vertices of depth four. -/
theorem e_four_mul_proj {b : Fin 8} (hb : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) :
    L.e 4 * E.proj (.inl b) 4 = 0 ∧ E.proj (.inl b) 4 * L.e 4 = 0 := by
  obtain ⟨-, g2, -, -, g4⟩ := unique_bottom E
  have h : ∀ u : Fin 8, u = 0 ∨ u = 1 ∨ u = 2 →
      E.proj (.inl u) 2 * L.e 4 * E.proj (.inl b) 4 = 0 := fun u hu => by
    have h := E.ortho (.inl u) (.inl b) 4 (by
      rcases hu with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide)
      (g2 u hu).1.add_two (g4 b hb).1 1 (one_mem _)
    rwa [mul_one, show E.proj (.inl u) 4 = E.proj (.inl u) 2 * L.e 4 from
      E.proj_succ_succ _ 2 (g2 u hu).1] at h
  have h0 : L.e 4 * E.proj (.inl b) 4 = 0 := by
    rw [← one_mul (L.e 4 * E.proj (.inl b) 4), ← (bottom_levels E hd).2.2]
    simp only [add_mul, ← mul_assoc, h 0 (.inl rfl), h 1 (.inr (.inl rfl)),
      h 2 (.inr (.inr rfl)), add_zero]
  refine ⟨h0, ?_⟩
  have h1 := congrArg star h0
  rwa [star_mul, E.star_proj (g4 b hb).1,
    (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq, star_zero] at h1

omit hd in
/-- **The decomposition of the level.** A linear form that vanishes on the products through
`e 4` and on the vertices of depth four vanishes on the level. -/
theorem eq_zero_of_pairings (φ : 𝔄 →ₗ[ℂ] ℂ)
    (h4 : ∀ a ∈ L.alg 1 4, ∀ b ∈ L.alg 1 4, φ (a * L.e 4 * b) = 0)
    (hQ : ∀ b : Fin 8, b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 → φ (E.proj (.inl b) 4) = 0)
    {w : 𝔄} (hw : w ∈ L.alg 1 5) : φ w = 0 := by
  obtain ⟨z, hz, rfl⟩ := exists_fst_pairSpan (F := E) (F' := E) (j := 4) hw
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, s, t, hs, ht, rfl⟩ := hz
    rw [Prod.fst_mul, Prod.fst_star]
    obtain ⟨b, rfl⟩ : ∃ b, v = Sum.inl b := by
      rcases v with b | y
      · exact ⟨b, rfl⟩
      · exact absurd hs.at_level
          ((by decide : ∀ y : Fin 4, ¬flipQuotientGraded.bottomShape.At (Sum.inr y) 4) y)
    by_cases hb : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6
    · have hu := (unique_bottom E).2.2.2.2 b hb
      have h : ∀ {r : 𝔄 × 𝔄}, IsStrand E E (.inl b) 4 r →
          ∃ c : ℂ, r.1 = c • E.proj (.inl b) 4 := fun {r} hr => by
        obtain ⟨c, hc⟩ := hu.mul_proj hr.mem.1
        rw [show r.1 * E.proj (.inl b) 4 = r.1 from congrArg Prod.fst hr.mul_proj] at hc
        exact ⟨c, hc⟩
      obtain ⟨c, hc⟩ := h hs
      obtain ⟨c', hc'⟩ := h ht
      rw [hc, hc', star_smul, E.star_proj hu.1, smul_mul_smul_comm, E.proj_mul_proj hu.1,
        map_smul, hQ b hb, smul_zero]
    · have hb2 : flipQuotientGraded.bottomShape.At (.inl b) 2 :=
        (by decide : ∀ b : Fin 8, flipQuotientGraded.bottomShape.At (.inl b) 4 →
          ¬(b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) → flipQuotientGraded.bottomShape.At (.inl b) 2)
          b hs.at_level hb
      have h : ∀ r : 𝔄 × 𝔄, IsStrand E E (.inl b) 4 r →
          ∃ a ∈ L.alg 1 4, r.1 = a * L.e 4 := by
        intro r hr
        obtain ⟨z, r', hr', hzb, rfl⟩ : ∃ z r', IsStrand E E z 3 r' ∧
            flipQuotientGraded.bottomShape.adj z (.inl b) ∧
            r = r' * (E.hop z (.inl b) 3, E.hop z (.inl b) 3) := exists_of_strand_succ hr
        have hbz := flipQuotientGraded.bottomShape.adj_symm hzb
        refine ⟨flipQuotientGraded.bottomShape.foldRatio L.modulus (.inl b) z •
          (r'.1 * star (E.hop (.inl b) z 2)), (L.alg 1 4).smul_mem (mul_mem hr'.mem.1
            (star_mem (E.hop_mem _ _ 2 hbz hb2))) _, ?_⟩
        rw [Prod.fst_mul, E.hop_down _ _ 2 hbz hb2, mul_smul_comm, smul_mul_assoc, mul_assoc]
      obtain ⟨a, ha, hsa⟩ := h _ hs
      obtain ⟨a', ha', hta⟩ := h _ ht
      rw [hsa, hta, star_mul, (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq,
        ← mul_assoc, mul_assoc a, (L.e_isStarProjection 4 (by omega)).isIdempotentElem.eq]
      exact h4 a ha _ (star_mem ha')
  | zero => simp
  | add u v hu' hv' hu hv =>
    rw [Prod.fst_add, map_add, hu (mem_of_mem_pairSpan hu').1, hv (mem_of_mem_pairSpan hv').1,
      add_zero]
  | smul c u hu' hu =>
    rw [Prod.smul_fst, map_smul, hu (mem_of_mem_pairSpan hu').1, smul_zero]

/-- A form that vanishes on the products through `e 4` takes at the unit the sum of its values
on the vertices of depth four. -/
theorem apply_one_of_pairings (φ : 𝔄 →ₗ[ℂ] ℂ)
    (h4 : ∀ a ∈ L.alg 1 4, ∀ b ∈ L.alg 1 4, φ (a * L.e 4 * b) = 0) :
    φ 1 = ∑ b ∈ ({3, 4, 5, 6} : Finset (Fin 8)), φ (E.proj (.inl b) 4) := by
  obtain ⟨-, -, -, -, g4⟩ := unique_bottom E
  set ψ : 𝔄 →ₗ[ℂ] ℂ := φ - ∑ b ∈ ({3, 4, 5, 6} : Finset (Fin 8)),
    (φ (E.proj (.inl b) 4) / L.tr (E.proj (.inl b) 4)) •
      L.tr.comp (LinearMap.mulLeft ℂ (E.proj (.inl b) 4)) with hψ
  have h := eq_zero_of_pairings E ψ (fun a ha b hb => ?_) (fun c hc => ?_) (one_mem (L.alg 1 5))
  · simp only [hψ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, smul_eq_mul] at h
    rw [sub_eq_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun b hb => div_mul_cancel₀ _ (E.tr_proj_ne_zero (g4 b ?_).1)
    simpa using hb
  · simp only [hψ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, h4 a ha b hb, smul_eq_mul]
    rw [Finset.sum_eq_zero, sub_zero]
    intro c hc
    have hc' : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by simpa using hc
    obtain ⟨r, hr⟩ := (g4 c hc').mul_proj (L.alg_mono _ _ _ _ le_rfl (by omega) hb)
    rw [L.tr_mul_comm, mul_assoc, hr, mul_smul_comm, mul_assoc a, (e_four_mul_proj E hd hc').1,
      mul_zero, smul_zero, map_zero, mul_zero]
  · simp only [hψ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c, E.proj_mul_proj (g4 c hc).1,
      div_mul_cancel₀ _ (E.tr_proj_ne_zero (g4 c hc).1), sub_self]
    · intro b hb hne
      have h := E.ortho (.inl b) (.inl c) 4 (fun e => hne (Sum.inl.inj e))
        (g4 b (by simpa using hb)).1 (g4 c hc).1 1 (one_mem _)
      rw [mul_one] at h
      rw [h, map_zero, mul_zero]
    · intro hc'
      exact absurd (by simpa using hc) hc'

/-- The level before acts on the two branches of the row `1` by one character. -/
theorem exists_mul_dualBranch {x : 𝔄} (hx : x ∈ L.alg 1 4) :
    ∃ c : ℂ, ∀ b : Fin 8, b = 4 ∨ b = 5 → x * E.proj (.inl b) 4 = c • E.proj (.inl b) 4 := by
  obtain ⟨c, hc⟩ := (unique_bottom E).2.2.2.1.mul_proj (j := 3) hx
  refine ⟨c, fun b hb => ?_⟩
  rw [← (dualBranch_facts E hd hb).2.1, ← mul_assoc, hc, smul_mul_assoc]

variable {F E} (V : VertFrame F E flipQuotientGraded.sideShape)
include V

omit hd in
/-- The vertex of depth three of the row `1` under the branches of the row `0`. -/
theorem proj_three_mul_branch {a : Fin 5} (ha : a = 3 ∨ a = 4) :
    E.proj (.inr 2) 3 * F.proj (.inl a) 4 = F.proj (.inl a) 4 ∧
      E.proj (.inl 2) 2 * F.proj (.inl a) 4 = F.proj (.inl a) 4 := by
  obtain ⟨-, g2, -, g3, -⟩ := unique_bottom E
  obtain ⟨-, -, -, h4⟩ := unique_top F
  have hva : flipQuotientGraded.sideShape.vadj (.inl a) (.inr 2) := by
    rcases ha with rfl | rfl <;> decide
  obtain ⟨κ, hκ, hκV⟩ := exists_eq_smul_of_absorb (h4 a ha) (V.vert_mem _ _ 3 hva g3.1)
    (V.vert_mul_proj hva g3.1) (V.star_vert_mul_vert _ _ 3 hva g3.1)
  have hz : E.proj (.inr 2) 3 * F.proj (.inl a) 4 = F.proj (.inl a) 4 := by
    have h := V.proj_mul_vert _ _ 3 hva g3.1
    rw [hκV, mul_smul_comm] at h
    exact smul_right_injective _ (fun h0 => by simp [h0] at hκ) h
  refine ⟨hz, ?_⟩
  rw [← hz, ← mul_assoc, (g2 2 (.inr (.inr rfl))).proj_mul_proj_succ
    (show flipQuotientGraded.bottomShape.adj (.inl 2) (.inr 2) by decide) (by decide)]

/-- The products through `e 4` pair to zero with the click of the difference of the branches. -/
theorem tr_click_mul_topDiff {a b : 𝔄} (ha : a ∈ L.alg 1 4) (hb : b ∈ L.alg 1 4) :
    L.tr (click L 0 4 (a * L.e 4 * b) * topDiff F) = 0 := by
  set η := click L 0 3 b
  have hη : η ∈ L.alg 0 3 := click_mem 0 3 b
  obtain ⟨-, -, h3, -⟩ := unique_top F
  obtain ⟨c, hc⟩ := h3.mul_proj (j := 3) hη
  obtain ⟨c', hc'⟩ := (unique_bottom E).2.2.2.1.mul_proj (j := 3) ha
  have h : ∀ x : Fin 5, x = 3 ∨ x = 4 →
      a * η * F.proj (.inl x) 4 = (c * c') • F.proj (.inl x) 4 := fun x hx => by
    rw [mul_assoc, ← (branch_facts F hd hx).2.1, ← mul_assoc η, hc, smul_mul_assoc,
      (branch_facts F hd hx).2.1, mul_smul_comm, ← (proj_three_mul_branch V hx).1,
      ← mul_assoc a, hc', smul_mul_assoc, smul_smul]
  rw [click_four_through ha hb, smul_mul_assoc, map_smul, topDiff, mul_sub,
    h 3 (.inl rfl), h 4 (.inr rfl),
    ← smul_sub, map_smul, ← topDiff, tr_topDiff F, smul_zero, smul_zero]

/-- **The click of the difference** is a positive number times the conjugate of the phase times
the difference of the branches of the row `1`. -/
theorem exists_click_diff :
    ∃ K : ℝ, 0 < K ∧ click L 1 4 (L.shift (topDiff F)) =
      (K * conj (flipQuotientPhase (flipQuotientGraded.values V))) • bottomDiff E := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_tr_asc_eq V hd
  obtain ⟨-, -, -, -, g4⟩ := unique_bottom E
  obtain ⟨hS, hSm⟩ := star_topDiff F
  obtain ⟨-, hB⟩ := star_bottomDiff E
  obtain ⟨hphi, -, hphi0, -⟩ := golden_relations
  obtain ⟨hi, -⟩ := twoDTwo_relations
  set W := flipQuotientGraded.values V
  obtain ⟨hW3, hW4⟩ := branchPhase_eq (flipQuotientGraded.isBiunitary_values V)
  set φ : ℂ := 1 + (twoDTwoInv : ℂ) with hφ
  set m : ℂ := ((L.modulus : ℂ)⁻¹ ^ 2) ^ 2 with hm
  have hm0 : m ≠ 0 := pow_ne_zero 2 L.inv_modulus_sq_ne_zero
  refine ⟨2 * L.modulus ^ 2 * K₀ / ((1 + twoDTwoInv) ^ 2 * (L.modulus⁻¹ ^ 2) ^ 2),
    div_pos (mul_pos (mul_pos two_pos (pow_pos L.modulus_pos 2)) hK₀)
      (mul_pos (pow_pos (by linarith) 2) (pow_pos (pow_pos (inv_pos.2 L.modulus_pos) 2) 2)), ?_⟩
  set κ : ℂ := ((2 * L.modulus ^ 2 * K₀ /
    ((1 + twoDTwoInv) ^ 2 * (L.modulus⁻¹ ^ 2) ^ 2) : ℝ) : ℂ) * conj (flipQuotientPhase W)
  set y := click L 1 4 (L.shift (topDiff F))
  have hy : y ∈ L.alg 1 5 := click_mem 1 4 _
  have hpair : ∀ x ∈ L.alg 1 5, L.tr (y * x) = L.tr (click L 0 4 x * topDiff F) :=
    fun x hx => tr_click_shift_mul hSm hx
  set ψ : 𝔄 →ₗ[ℂ] ℂ := L.tr.comp (LinearMap.mulLeft ℂ (y - κ • bottomDiff E)) with hψ
  have hψa : ∀ x, ψ x = L.tr (y * x) - κ * L.tr (bottomDiff E * x) := fun x => by
    simp [hψ, sub_mul]
  have h4 : ∀ a ∈ L.alg 1 4, ∀ b ∈ L.alg 1 4, ψ (a * L.e 4 * b) = 0 := fun a ha b hb => by
    have he : L.e 4 ∈ L.alg 1 5 := L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 4 (by omega))
    have h14 : ∀ {x}, x ∈ L.alg 1 4 → x ∈ L.alg 1 5 :=
      fun hx => L.alg_mono _ _ _ _ le_rfl (by omega) hx
    rw [hψa, hpair _ (mul_mem (mul_mem (h14 ha) he) (h14 hb)), tr_click_mul_topDiff hd V ha hb,
      zero_sub, neg_eq_zero, L.tr_mul_comm]
    obtain ⟨c, hc⟩ := exists_mul_dualBranch E hd hb
    have hbB : b * bottomDiff E = c • bottomDiff E := by
      rw [bottomDiff, mul_sub, mul_smul_comm, hc 4 (.inl rfl), hc 5 (.inr rfl), smul_sub,
        smul_comm]
    have heB : L.e 4 * bottomDiff E = 0 := by
      rw [bottomDiff, mul_sub, mul_smul_comm, (e_four_mul_proj E hd (b := 4) (by tauto)).1,
        (e_four_mul_proj E hd (b := 5) (by tauto)).1, smul_zero, sub_zero]
    rw [mul_assoc (a * L.e 4), hbB, mul_smul_comm, mul_assoc a, heB, mul_zero, smul_zero,
      map_zero, mul_zero]
  have hD : ∀ b : Fin 8, b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 →
      L.tr (bottomDiff E * E.proj (.inl b) 4) =
        if b = 4 then φ ^ 2 * m else if b = 5 then -(φ ^ 2 * m) else 0 := fun b hb => by
    have ho : ∀ c : Fin 8, c = 4 ∨ c = 5 → L.tr (E.proj (.inl c) 4 * E.proj (.inl b) 4) =
        if c = b then L.tr (E.proj (.inl b) 4) else 0 := fun c hc => by
      split_ifs with h
      · rw [h, E.proj_mul_proj (g4 b hb).1]
      · have h' := E.ortho (.inl c) (.inl b) 4 (fun e => h (Sum.inl.inj e)) (g4 c (by tauto)).1
          (g4 b hb).1 1 (one_mem _)
        rw [mul_one] at h'
        rw [h', map_zero]
    rw [bottomDiff, sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul, ho 4 (.inl rfl),
      ho 5 (.inr rfl), tr_proj_four E hb]
    rcases hb with rfl | rfl | rfl | rfl <;> simp <;> ring
  have h1 : ψ 1 = 0 := by
    rw [hψa, hpair 1 (one_mem _), mul_one,
      click_eq (η := L.asc 0 3) (by omega) (L.asc_mem 0 3) (by rw [one_mul, L.asc_succ 0 3]),
      topDiff, mul_sub, map_sub]
    have he3 : ∀ x : Fin 5, x = 3 ∨ x = 4 → L.asc 0 3 * F.proj (.inl x) 4 = 0 := fun x hx => by
      rw [show L.asc 0 3 = L.asc 0 2 * L.e 3 from L.asc_succ 0 2, mul_assoc,
        (branch_facts F hd hx).2.2.2 3 (by omega) le_rfl, mul_zero]
    rw [he3 3 (.inl rfl), he3 4 (.inr rfl), map_zero, bottomDiff, map_sub, map_smul,
      smul_eq_mul, tr_proj_four E (b := 4) (by tauto),
      tr_proj_four E (b := 5) (by tauto)]
    simp
    ring_nf
    simp
  have h346 : ∀ b : Fin 8, b = 3 ∨ b = 4 ∨ b = 6 → ψ (E.proj (.inl b) 4) = 0 := fun b hb => by
    have hb' : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by tauto
    rw [hψa, hpair _ (E.proj_mem _ 4 (g4 b hb').1),
      tr_click_mul _ hSm, topDiff, mul_sub, map_sub, hD b hb']
    rcases hb with rfl | rfl | rfl
    · simp [tr_asc_eq_zero V (a := 3) (.inl rfl) (b := 3) (.inl rfl),
        tr_asc_eq_zero V (a := 4) (.inr rfl) (b := 3) (.inl rfl)]
    · rw [hK 3 (.inl rfl), hK 4 (.inr rfl), hW3, hW4, if_pos rfl, hm]
      simp only [κ, map_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_inv, ← hφ]
      rw [← hm]
      field_simp
      ring
    · simp [tr_asc_eq_zero V (a := 3) (.inl rfl) (b := 6) (.inr rfl),
        tr_asc_eq_zero V (a := 4) (.inr rfl) (b := 6) (.inr rfl)]
  have h5 : ψ (E.proj (.inl 5) 4) = 0 := by
    have h := apply_one_of_pairings E hd ψ h4
    rw [h1] at h
    simpa [h346 3 (.inl rfl), h346 4 (.inr (.inl rfl)), h346 6 (.inr (.inr rfl))] using h.symm
  refine L.eq_of_tr_mul_eq hy ((L.alg 1 5).smul_mem hB _) fun z hz => ?_
  have h := eq_zero_of_pairings E ψ h4 (fun b hb => ?_) hz
  · rw [hψa, sub_eq_zero] at h
    rw [h, smul_mul_assoc, map_smul, smul_eq_mul]
  · rcases hb with rfl | rfl | rfl | rfl
    exacts [h346 3 (.inl rfl), h346 4 (.inr (.inl rfl)), h5, h346 6 (.inr (.inr rfl))]

/-- **Two clicks of the difference** multiply it by the square of the conjugate of the phase. -/
theorem twoClick_branchDiff :
    twoClick L (bottomDiff E) = (((L.modulus : ℂ)⁻¹ ^ 2) ^ 3 *
      conj (flipQuotientPhase (flipQuotientGraded.values V)) ^ 2) • bottomDiff E := by
  obtain ⟨K, hK, h⟩ := exists_click_diff hd V
  obtain ⟨hS, hSm⟩ := star_topDiff F
  obtain ⟨N, -, -, hunit, -⟩ :=
    exists_flipQuotient_normal (flipQuotientGraded.isBiunitary_values V)
  set p := flipQuotientPhase (flipQuotientGraded.values V)
  have h' := click_star_click_shift (L := L) (k := 4) (by omega) hSm
  rw [h, star_smul, (star_bottomDiff E).1, map_smul, hS] at h'
  have hc : (K : ℂ) * p ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hK.ne') (fun h0 => by simp [h0] at hunit)
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj] at h'
  have hF : click L 0 4 (bottomDiff E) =
      (((L.modulus : ℂ)⁻¹ ^ 2) ^ 3 / ((K : ℂ) * p)) • topDiff F := by
    rw [div_eq_inv_mul, ← smul_smul, show (3 : ℕ) = 4 - 1 from rfl, ← h', smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  rw [twoClick_apply, hF, shift_smul, map_smul, h, smul_smul]
  congr 1
  have hp : (p : ℂ) ≠ 0 := fun h0 => by simp [h0] at hunit
  have hK' : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK.ne'
  field_simp
  linear_combination -(((L.modulus : ℂ)⁻¹ ^ 2) ^ 3 * conj p) * hunit

end FarTopology.Subfactor.FlipQuotient

end
