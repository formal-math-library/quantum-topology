/-
A module of a level, and the unknots coloured at a level of `sl₂`.
-/
import Canon.QuantumInvariant.WRT.Level
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.RootSystem.LevelWeightsRankOne
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.RootLengthRatio

/-!
# Levels of `sl₂`

A simple datum has a module of every level.  For `sl₂` the unknot with framing `f`, coloured by
the colour of level `k`, has the value `∑ j ≤ k, s ^ (f j (j + 2)) [j + 1] ^ 2`, which is
`1 + i ^ f` at level `1`.
-/

namespace WRT

namespace Lie

open scoped Manifold ContDiff

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum

/-- A simple datum has a module of every level: a sum of the modules of the finitely many
weights of level at most `k`. -/
theorem exists_isModule_of_isSimple {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) (k : ℕ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I), IsLevelValue.IsModule C k ρ col w₀ := by
  classical
  obtain ⟨w₀, hw₀⟩ := hC.1.exists_isLongestWord
  have hfin := C.finite_levelWeights ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ k
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C ratParam hC.1
    (fun n hn => pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX n hn)
    hfin.toFinset fun μ hμ => (hfin.mem_toFinset.1 hμ).2.2.1
  exact ⟨N, ρ, col, w₀, hρ, hw₀, fun μ hμ => (hcol μ).1 (hfin.mem_toFinset.2 hμ)⟩

variable {k N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- For `sl₂` the unknot with framing `f` coloured by the colour of level `k` has the value
`∑ j ≤ k, s ^ (f j (j + 2)) [j + 1] ^ 2`. -/
theorem linkValue_unknot_typeA_one (h : IsLevelValue.IsModule (typeA 1) k ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsLevelValue.linkValue (typeA 1) k ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      ∑ a ∈ Finset.range (k + 1),
        IsLevelValue.param (typeA 1) k ^ (f * ((a : ℤ) * (a + 2))) *
          (∑ j ∈ Finset.range (a + 1),
            IsLevelValue.param (typeA 1) k ^ (2 * (2 * (j : ℤ) - a))) ^ 2 := by
  classical
  set ζ := IsLevelValue.param (typeA 1) k with hζdef
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have hinj : Function.Injective fun a : ℕ => (fun _ => (a : ℤ) : Fin 1 → ℤ) := fun a b hab =>
    Int.ofNat_injective (congrFun hab 0)
  have hmem : ∀ a ∈ Finset.range (k + 1),
      (fun _ => (a : ℤ) : Fin 1 → ℤ) ∈ (typeA 1).levelWeights k := fun a ha =>
    (typeA1_mem_levelWeights_iff (K := k)).2 ⟨Int.natCast_nonneg a, by
      have := Finset.mem_range.1 ha
      exact_mod_cast Nat.lt_succ_iff.1 this⟩
  have hS : ∀ μ : Fin 1 → ℤ,
      μ ∉ (Finset.range (k + 1)).image (fun a : ℕ => (fun _ => (a : ℤ) : Fin 1 → ℤ)) →
        IsLevelValue.colour (typeA 1) k ⊤ ρ col μ = 0 := by
    intro μ hμ
    rw [IsLevelValue.colour, if_neg]
    intro hb
    obtain ⟨h0, h1⟩ := (typeA1_mem_levelWeights_iff (K := k) (x := μ)).1 hb.1
    refine hμ (Finset.mem_image.2 ⟨(μ 0).toNat, Finset.mem_range.2 (by omega), ?_⟩)
    funext i
    rw [Subsingleton.elim i 0]
    exact Int.toNat_of_nonneg h0
  unfold IsLevelValue.linkValue
  rw [braidValue_const_eq_sum (typeA 1) ratParam ρ col _ w (e 0) hw.component_eq_of_one _ _ hS,
    Finset.sum_image fun a _ b _ hab => hinj hab]
  have hterm : ∀ a ∈ Finset.range (k + 1),
      IsLevelValue.colour (typeA 1) k ⊤ ρ col (fun _ => (a : ℤ)) *
        braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w
          (fun _ ν => if (fun _ => (a : ℤ)) = ν then 1 else 0) =
      (∑ j ∈ Finset.range (a + 1),
          ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) *
        (((ratParam ^ (f * ((a : ℤ) * (a + 2))) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
          ∑ j ∈ Finset.range (a + 1),
            ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) := by
    intro a ha
    have ha' := h.2.2 (hmem a ha)
    rw [IsLevelValue.colour, if_pos (And.intro (hmem a ha) (AddSubgroup.mem_top _)),
      quantumDim_typeA_one ratParam hs h.1 a ha',
      braidValue_unknot_typeA_one ratParam hs h.1 h.2.1 hw a ha']
  rw [Finset.sum_congr rfl hterm]
  have hzmem : ∀ n : ℤ, ((ratParam ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun n => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing n
  have hE : (∑ a ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (a + 1),
          ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) *
        (((ratParam ^ (f * ((a : ℤ) * (a + 2))) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
          ∑ j ∈ Finset.range (a + 1),
            ((ratParam ^ (2 * (2 * (j : ℤ) - a)) : (RatFunc ℂ)ˣ) : RatFunc ℂ))) =
      ((∑ a ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (a + 1), (⟨_, hzmem (2 * (2 * (j : ℤ) - a))⟩ : ↥(laurentRing ℂ))) *
          ((⟨_, hzmem (f * ((a : ℤ) * (a + 2)))⟩ : ↥(laurentRing ℂ)) *
            ∑ j ∈ Finset.range (a + 1), (⟨_, hzmem (2 * (2 * (j : ℤ) - a))⟩ : ↥(laurentRing ℂ))) :
          ↥(laurentRing ℂ)) : RatFunc ℂ) := by
    push_cast
    rfl
  rw [hE, ← laurentEval_apply ζ hζ, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, map_sum, laurentEval_ratParam_zpow hζ]
  simp_rw [laurentEval_ratParam_zpow hζ]
  ring

/-- At level `1` of `sl₂` the cube of the root is `i` and the quantum integer `[2]` is `1`. -/
theorem param_typeA_one_level_one :
    IsLevelValue.param (typeA 1) 1 ^ (3 : ℤ) = Complex.I ∧
      IsLevelValue.param (typeA 1) 1 ^ (-2 : ℤ) + IsLevelValue.param (typeA 1) 1 ^ (2 : ℤ) = 1 := by
  have hs : IsLevelValue.param (typeA 1) 1 = Complex.exp (2 * Real.pi * Complex.I / 12) := by
    rw [IsLevelValue.param, show (typeA 1).rootLengthRatio = 1 from typeA1_rootLengthRatio,
      show (typeA 1).dualCoxeterNumber = 2 from typeA1_dualCoxeterNumber, index_typeA_one]
    norm_num
  constructor
  · rw [hs, ← Complex.exp_int_mul,
      show ((3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = (Real.pi / 2 : ℝ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
    simp
  · rw [hs, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      show ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = -((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      add_comm, ← Complex.two_cos, ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num

/-- At level `1` of `sl₂` the unknot with framing `f` has the value `1 + i ^ f`. -/
theorem linkValue_unknot_typeA_one_level_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      1 + Complex.I ^ f := by
  obtain ⟨h3, h2⟩ := param_typeA_one_level_one
  rw [linkValue_unknot_typeA_one h hw]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [zpow_neg, zpow_ofNat] at h2
  rw [h2, mul_comm f 3, zpow_mul, h3, one_pow, mul_one]

/-- At level `1` of `sl₂` the closures of one crossing have the values `1 + i` and `1 - i`. -/
theorem linkValue_kink_typeA_one_level_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀) :
    IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 + Complex.I ∧
      IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = 1 - Complex.I := by
  rw [linkValue_unknot_typeA_one_level_one h Braid.isFramedClosure_pos_kink,
    linkValue_unknot_typeA_one_level_one h Braid.isFramedClosure_neg_kink]
  simp [sub_eq_add_neg]

end Lie

end WRT
