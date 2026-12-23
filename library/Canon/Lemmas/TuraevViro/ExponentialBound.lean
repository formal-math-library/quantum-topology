/-
The Turaev–Viro invariants grow at most exponentially in the level and the tetrahedra.
-/
import Canon.Lemmas.TuraevViro.ExponentialBound.Factorial
import Canon.Lemmas.TuraevViro.OddLevels
import Canon.TuraevViro.GrowthRate

/-!
# The growth rate is at most a multiple of the number of tetrahedra

A triangulation with `t` tetrahedra has at most `6t` edges and `4t` vertices, there are at most
`r` colours, and every weight is at most `2^(29 r)`. So `|TV_r| ≤ 2^a · 2^(55 t r)`, where `a`
depends on the homology alone, and `LTV ≤ 110 π log 2 · t`.

## Main results

* `TuraevViro.GluedTetrahedra.norm_invariantOdd_le_two_pow`
* `TuraevViro.GluedTetrahedra.upperGrowthRate_le_card_tet`
-/

noncomputable section

open Finset QuantumGroup Filter
open scoped Real Topology ENNReal

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A triangulation has at most six edges for each tetrahedron. -/
theorem card_edge_le : Fintype.card T.Edge ≤ 6 * Fintype.card T.Tet := by
  refine (Fintype.card_le_of_surjective (β := T.Edge) (Quot.mk T.EdgeStep)
    Quot.mk_surjective).trans ?_
  rw [Fintype.card_prod, mul_comm, show Fintype.card TetEdge = 6 from rfl]

/-- A triangulation has at most four vertices for each tetrahedron. -/
theorem card_vertex_le : Nat.card T.Vertex ≤ 4 * Fintype.card T.Tet := by
  classical
  have hs : Function.Surjective
      (Quot.mk _ : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2} → T.Vertex) := Quot.mk_surjective
  refine (Nat.card_le_card_of_surjective _ hs).trans ((Nat.card_le_card_of_injective
    (Subtype.val : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2} → T.Tet × Fin 4)
      Subtype.val_injective).trans ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- The `6j`-symbol of a tetrahedron in an admissible colouring is at most `2^(29r)`. -/
theorem norm_sixJ_colour_le {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) {c : T.Edge → ℕ}
    (hc : c ∈ T.admissibleColourings r) (t : T.Tet) :
    ‖turaevViroSixJSymbol r (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
      (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
      (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))‖ ≤ 2 ^ (29 * r) := by
  classical
  rw [admissibleColourings, mem_filter, Fintype.mem_piFinset] at hc
  obtain ⟨hrange, hadm⟩ := hc
  have hlt : ∀ e, c e < r := fun e => by have := mem_range.1 (hrange e); omega
  have key : ∀ i : Fin 4, (T.sideColours c (t, i)).2.2 ≤
      (T.sideColours c (t, i)).1 + (T.sideColours c (t, i)).2.1 ∧
      (T.sideColours c (t, i)).1 ≤ (T.sideColours c (t, i)).2.1 + (T.sideColours c (t, i)).2.2 ∧
      (T.sideColours c (t, i)).2.1 ≤ (T.sideColours c (t, i)).1 + (T.sideColours c (t, i)).2.2 ∧
      Even ((T.sideColours c (t, i)).1 + (T.sideColours c (t, i)).2.1 +
        (T.sideColours c (t, i)).2.2) := fun i => by
    obtain ⟨-, -, -, h1, h2, h3, h4, -⟩ := hadm (t, i)
    exact ⟨h1, h2, by omega, h4⟩
  have h₁ := key 3
  have h₂ := key 1
  have h₃ := key 2
  have h₄ := key 0
  set a₁ := T.colour c t 0 1 (by decide)
  set a₂ := T.colour c t 0 2 (by decide)
  set a₃ := T.colour c t 1 2 (by decide)
  set a₄ := T.colour c t 2 3 (by decide)
  set a₅ := T.colour c t 1 3 (by decide)
  set a₆ := T.colour c t 0 3 (by decide)
  change a₃ ≤ a₁ + a₂ ∧ a₁ ≤ a₂ + a₃ ∧ a₂ ≤ a₁ + a₃ ∧ Even (a₁ + a₂ + a₃) at h₁
  change a₄ ≤ a₂ + a₆ ∧ a₂ ≤ a₆ + a₄ ∧ a₆ ≤ a₂ + a₄ ∧ Even (a₂ + a₆ + a₄) at h₂
  change a₅ ≤ a₁ + a₆ ∧ a₁ ≤ a₆ + a₅ ∧ a₆ ≤ a₁ + a₅ ∧ Even (a₁ + a₆ + a₅) at h₃
  change a₄ ≤ a₃ + a₅ ∧ a₃ ≤ a₅ + a₄ ∧ a₅ ≤ a₃ + a₄ ∧ Even (a₃ + a₅ + a₄) at h₄
  rw [add_comm a₆ a₄, add_right_comm a₂ a₆ a₄] at h₂
  rw [add_comm a₆ a₅, add_right_comm a₁ a₆ a₅] at h₃
  rw [add_comm a₅ a₄, add_right_comm a₃ a₅ a₄] at h₄
  exact ExponentialBound.norm_turaevViroSixJSymbol_le hodd hr (hlt _) (hlt _) (hlt _) (hlt _) h₁
    ⟨h₂.2.2.1, h₂.2.1, h₂.1, h₂.2.2.2⟩ ⟨h₃.2.2.1, h₃.2.1, h₃.1, h₃.2.2.2⟩
    ⟨h₄.2.2.1, h₄.2.1, h₄.1, h₄.2.2.2⟩

/-- `|TV_r| ≤ 2^a · 2^(55 t r)` at every odd level, `t` the number of tetrahedra. -/
theorem norm_invariantOdd_le_two_pow :
    ∃ a : ℕ, ∀ r : ℕ, Odd r → 3 ≤ r →
      ‖T.invariantOdd r‖ ≤ 2 ^ (a + 55 * Fintype.card T.Tet * r) := by
  classical
  set b : ℤ := (Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) : ℤ) -
        T.numClosedComponents with hb
  refine ⟨b.toNat, fun r hodd hr => ?_⟩
  set n := Fintype.card T.Tet
  have hη : ‖((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)‖ ≤ (2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt r :=
      Real.one_le_sqrt.2 (by exact_mod_cast le_trans (by norm_num) hr)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le one_pos h1),
      div_le_iff₀ (lt_of_lt_of_le one_pos h1), abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_le_one _).trans h1) two_pos.le
  set S := (T.admissibleColourings r).filter fun c => ∀ e, Even (c e) with hS
  have hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ (r * (6 * n)) := by
    have h : S.card ≤ (r - 1) ^ Fintype.card T.Edge := by
      refine (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans ?_
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ]
    have h2 : (r - 1) ^ Fintype.card T.Edge ≤ (2 ^ r) ^ (6 * n) :=
      (Nat.pow_le_pow_left ((Nat.sub_le r 1).trans Nat.lt_two_pow_self.le) _).trans
        (Nat.pow_le_pow_right (by positivity) T.card_edge_le)
    rw [pow_mul]
    exact_mod_cast h.trans h2
  unfold invariantOdd
  rw [← hb, norm_mul, norm_mul, norm_pow, norm_zpow, RCLike.norm_ofNat]
  calc _ ≤ (2 : ℝ) ^ b.toNat * (2 : ℝ) ^ (8 * n) *
        ((2 : ℝ) ^ (r * (6 * n)) * ((2 : ℝ) ^ (2 * r * (6 * n)) * (2 : ℝ) ^ (29 * r * n))) := by
        gcongr
        · rw [← zpow_natCast]
          exact zpow_le_zpow_right₀ one_le_two b.self_le_toNat
        · refine (pow_le_pow_left₀ (norm_nonneg _) hη _).trans (pow_le_pow_right₀ one_le_two ?_)
          have := T.card_vertex_le
          omega
        · refine (norm_sum_le_of_le _ fun c hc => ?_ : _ ≤ ∑ _c ∈ S,
            (2 : ℝ) ^ (2 * r * (6 * n)) * (2 : ℝ) ^ (29 * r * n)).trans ?_
          · rw [norm_mul, norm_prod, norm_prod]
            gcongr
            · refine (prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => ?_ :
                _ ≤ ∏ _e : T.Edge, (2 : ℝ) ^ (2 * r)).trans ?_
              · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                exact ExponentialBound.norm_balancedInt_le hodd hr (c e + 1)
              · rw [prod_const, card_univ, ← pow_mul]
                exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ T.card_edge_le)
            · refine (prod_le_prod (fun _ _ => norm_nonneg _)
                fun t _ => T.norm_sixJ_colour_le hodd hr (mem_filter.1 hc).1 t).trans ?_
              rw [prod_const, card_univ, ← pow_mul]
          · rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
        simp only [← pow_add]
        refine pow_le_pow_right₀ one_le_two ?_
        nlinarith

/-- **The growth rate is at most a universal multiple of the number of tetrahedra.** -/
theorem upperGrowthRate_le_card_tet :
    T.upperGrowthRate ≤ ((110 * π * Real.log 2 * Fintype.card T.Tet : ℝ) : EReal) := by
  obtain ⟨a, ha⟩ := T.norm_invariantOdd_le_two_pow
  have := OddLevels.neBot
  set l : Filter ℕ := atTop ⊓ 𝓟 {r : ℕ | Odd r}
  set n := Fintype.card T.Tet
  have hlim : Tendsto (fun r : ℕ => 2 * π / r * (a * Real.log 2) + 110 * π * Real.log 2 * n) l
      (𝓝 (110 * π * Real.log 2 * n)) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).mono_left
      (inf_le_left : l ≤ atTop)).mul_const ((a : ℝ) * Real.log 2)).add_const
        (110 * π * Real.log 2 * n)
  rw [upperGrowthRate, upperRate, ← (EReal.tendsto_coe.2 hlim).limsup_eq]
  refine limsup_le_limsup ((OddLevels.eventually_iff (p := fun r => 3 ≤ r ∧ Odd r)).2
    ⟨3, fun r h h' => ⟨h, h'⟩⟩ |>.mono fun r hr => ?_)
  obtain ⟨h3, hodd⟩ := hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  calc levelRate T.invariantOdd r
      ≤ ((2 * π / r : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal ((2 : ℝ) ^ (a + 55 * n * r))) := by
        refine mul_le_mul_of_nonneg_left (ENNReal.log_le_log ?_)
          (EReal.coe_nonneg.2 (by positivity))
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ha r hodd h3)
    _ = _ := by
        rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_pow, ← EReal.coe_mul]
        congr 1
        push_cast
        field_simp
        ring

end TuraevViro.GluedTetrahedra

end
