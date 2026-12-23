/-
The Kirby colour of `sl₂` on the unknots, at any complex number.
-/
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.QuantumInvariant.WRT
import Canon.Lemmas.QuantumInvariant.ColourLinear
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.LinkValueLimit
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.RootSystem.LongestWords

/-!
# The Kirby colour of `sl₂` on the unknots

For quantum `sl₂` the unknot with the integer framing `f` coloured by the module `V_k` has the
invariant `s ^ (f k (k + 2)) [k + 1]`.  The invariant of a closed braid with one component is
linear in the colour, so the unknot with the framing `f` coloured by the Kirby colour `Ω(ζ)` has,
at `ζ`, the invariant `∑ ζ ^ (f k (k + 2)) [k + 1] ^ 2`, the sum over the weights
`k = 0, …, 4 r - 1` of the box, where `r` is the order of `ζ ^ 4` and the quantum integers are
taken at `v = ζ ^ 2`.  This gives values of the invariants coloured by `Ω` away from `ζ = 1`.

## Main results

* `QuantumInvariant.braidValue_const_eq_sum`: the state sum of a braid word whose closure has
  one component is the combination of the state sums for the modules of the colour.
* `QuantumInvariant.braidValue_unknot_typeA_one`: the state sum of a braid word whose closure is
  the unknot with the framing `f`, coloured by `V_k`.
* `WRT.Lie.kirbyValue_unknot_typeA_one`, `WRT.Lie.kirbyValue_kink_typeA_one`: the invariant of
  the unknot with the framing `f`, and of the closures of one crossing, coloured by `Ω(ζ)`.
* `WRT.Lie.surgeryValue_unknot_typeA_one`: the value of the surgery formula on the unknot with
  the framing `f`.
* `WRT.Lie.kirbyValue_unknot_typeA_one_I`: at `ζ = i` the unknot with the framing `f` has the
  invariant `10 + 20 (-i) ^ f`; for the framings `1` and `-1` these are `10 - 20 i` and
  `10 + 20 i` (`WRT.Lie.kirbyValue_pos_kink_typeA_one_I`,
  `WRT.Lie.kirbyValue_neg_kink_typeA_one_I`).
* `WRT.Lie.surgeryValue_unknot_two_typeA_one_I`: at `ζ = i` the surgery formula gives
  `-(1 + 2 i) / 5` on the unknot with the framing `2` and `-(1 - 2 i) / 5` on its mirror image.
* `WRT.Lie.not_isStrongKirbyLevel_typeA_one_of_isPrimitiveRoot_six`: a primitive sixth root of
  unity is not a strong Kirby level of `sl₂`, because the invariant of the unknot with the
  framing `1` coloured by `Ω` vanishes there.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum

namespace Braid

/-- The closure of a braid word that presents a framed knot has one component. -/
theorem IsFramedClosure.component_eq_of_one {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {e : Fin 1 → ReshetikhinTuraev.Component w} (hw : IsFramedClosure w L e)
    (k : ReshetikhinTuraev.Component w) : k = e 0 := by
  obtain ⟨f, L₀, hf, -, he, -⟩ := hw
  obtain ⟨a, rfl⟩ := Quotient.exists_rep k
  obtain ⟨c, hc, -⟩ := hf.1 a
  rw [Subsingleton.elim c 0] at hc
  exact ((he 0).trans (Quotient.sound hc)).symm

end Braid

namespace QuantumInvariant

section Linear

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)
  (c : Matrix (ι × ι) (ι × ι) K) {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The state sum of a braid word whose closure has one component, coloured by a combination
`κ` of modules that vanishes outside a finite set `S` of weights, is the combination of the
state sums for the single modules `V_μ`, `μ ∈ S`. -/
theorem braidValue_const_eq_sum (k₀ : ReshetikhinTuraev.Component w)
    (hw : ∀ k : ReshetikhinTuraev.Component w, k = k₀) (κ : (I → ℤ) → K) (S : Finset (I → ℤ))
    (hS : ∀ μ, μ ∉ S → κ μ = 0) :
    braidValue C s ρ col c w (fun _ => κ) =
      ∑ μ ∈ S, κ μ * braidValue C s ρ col c w fun _ ν => if μ = ν then 1 else 0 := by
  classical
  obtain ⟨j₀, A, hA⟩ := exists_braidValue_update_eq_sum C s ρ col c w (fun _ => κ) k₀
  have hupd : ∀ z : (I → ℤ) → K,
      Function.update (fun _ : ReshetikhinTuraev.Component w => κ) k₀ z = fun _ => z := by
    intro z
    funext k
    rw [hw k, Function.update_self]
  have hA' : ∀ z : (I → ℤ) → K, braidValue C s ρ col c w (fun _ => z) =
      ∑ f, z (col (f j₀)) * A f := fun z => by rw [← hupd z, hA z]
  rw [hA' κ]
  simp_rw [hA', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : col (f j₀) ∈ S
  · rw [Finset.sum_eq_single (col (f j₀))]
    · rw [if_pos rfl, one_mul]
    · intro μ _ hμ
      rw [if_neg hμ, zero_mul, mul_zero]
    · intro h
      exact absurd hf h
  · rw [hS _ hf, zero_mul]
    refine (Finset.sum_eq_zero fun μ hμ => ?_).symm
    rw [if_neg fun h : μ = col (f j₀) => hf (h ▸ hμ), zero_mul, mul_zero]

end Linear

section Sl2

variable {K : Type*} [Field K] (s : Kˣ) {N : ℕ}
  {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K] Matrix (Fin N) (Fin N) K}
  {col : Fin N → Fin 1 → ℤ}

/-- The unknot with the integer framing `f` coloured by the module `V_k` of quantum `sl₂` has
the value `s ^ (f k (k + 2))` times the quantum integer `[k + 1]`: the twist scalar
`s ^ (k (k + 2))` of the module for each unit of the framing. -/
theorem isLinkValue_unknot_typeA_one_framing (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin 1)}
    (hw₀ : (typeA 1).IsLongestWord w₀) (k : ℕ) (f : ℤ) :
    IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => (k : ℤ))
      (((s ^ (f * ((k : ℤ) * (k + 2))) : Kˣ) : K) *
        ∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K)) := by
  have h := (isLinkValue_unknot_typeA_one_colour s hs hw₀ k).of_framing fun _ => f
  have h1 : ∏ c : Fin 1, (s ^ IsKnotValue.scaledCasimir (typeA 1) (fun _ => (k : ℤ))) ^
      (f - (0 : ℤ)) = s ^ (f * ((k : ℤ) * (k + 2))) := by
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    rw [Fin.prod_univ_one, sub_zero, ← zpow_mul]
    congr 1
    simp [IsKnotValue.scaledCasimir, scaledWeightForm, hc, hd, Matrix.adjugate_fin_one,
      dotProduct, Matrix.mulVec, CartanDatum.rho]
    ring
  rw [h1] at h
  exact h

/-- In a sum of highest weight modules of quantum `sl₂` that contains `V_k`, the state sum of a
braid word whose closure is the unknot with the framing `f`, coloured by `V_k`, is
`s ^ (f k (k + 2))` times the quantum integer `[k + 1]`. -/
theorem braidValue_unknot_typeA_one (hs : ¬ IsOfFinOrder s)
    (hρ : IsLinkValue.IsHighestWeightSum (typeA 1) s ρ col) {w₀ : List (Fin 1)}
    (hw₀ : (typeA 1).IsLongestWord w₀) {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ}
    {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (k : ℕ) (hk : (fun _ => (k : ℤ) : Fin 1 → ℤ) ∈ Set.range col) :
    braidValue (typeA 1) s ρ col (braiding (typeA 1) s ρ ρ w₀) w
        (fun _ ν => if (fun _ => (k : ℤ)) = ν then 1 else 0) =
      ((s ^ (f * ((k : ℤ) * (k + 2))) : Kˣ) : K) *
        ∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K) := by
  have hval : IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => (k : ℤ))
      (braidValue (typeA 1) s ρ col (braiding (typeA 1) s ρ ρ w₀) w
        (fun _ ν => if (fun _ => (k : ℤ)) = ν then 1 else 0)) := by
    refine ⟨hs, n, w, e, hw, N, ρ, col, hρ, fun _ => hk, w₀, hw₀, ?_⟩
    congr 1
    funext k' ν
    exact if_congr ⟨fun h => ⟨0, (hw.component_eq_of_one k').symm, h⟩, fun ⟨_, _, h⟩ => h⟩ rfl rfl
  exact hval.unique (isLinkValue_unknot_typeA_one_framing s hs hw₀ k f)

end Sl2

end QuantumInvariant

namespace WRT

namespace Lie

open IsStrongKirbyLevel IsValue

/-- In a sum of highest weight modules of quantum `sl₂` that contains `V_k`, the quantum
dimension of `V_k` is the quantum integer `[k + 1]`. -/
theorem quantumDim_typeA_one {K : Type*} [Field K] (s : Kˣ) {N : ℕ}
    {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
      Matrix (Fin N) (Fin N) K}
    {col : Fin N → Fin 1 → ℤ} (hs : ¬ IsOfFinOrder s)
    (hρ : IsLinkValue.IsHighestWeightSum (typeA 1) s ρ col) (k : ℕ)
    (hk : (fun _ => (k : ℤ) : Fin 1 → ℤ) ∈ Set.range col) :
    quantumDim (typeA 1) s ρ col (fun _ => (k : ℤ)) =
      ∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K) := by
  obtain ⟨a, ha⟩ := hk
  have h1 := hρ.sum_K_neg_twoRho_sl2 hs a
  rw [ha] at h1
  simp only [Int.toNat_natCast] at h1
  exact h1

/-- The substitution of a complex number `ζ ≠ 0` for the variable sends the powers of the
variable, with integer exponents, to the powers of `ζ`. -/
theorem laurentEval_ratParam_zpow {ζ : ℂ} (hζ : ζ ≠ 0) (n : ℤ)
    (hn : ((ratParam ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ) :
    laurentEval ζ hζ ⟨((ratParam ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ), hn⟩ = ζ ^ n := by
  have hX : (RatFunc.X : RatFunc ℂ) ∈ laurentRing ℂ := by
    simpa using zpow_mem_laurentRing (F := ℂ) 1
  have h1 : laurentEval ζ hζ ⟨RatFunc.X, hX⟩ = ζ := by
    rw [laurentEval_apply]
    exact RatFunc.eval_X _ _
  have hnat : ∀ d : ℕ, ∀ hd : ((ratParam ^ (d : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ,
      laurentEval ζ hζ ⟨((ratParam ^ (d : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ), hd⟩ = ζ ^ d := by
    intro d hd
    have : (⟨((ratParam ^ (d : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ), hd⟩ : ↥(laurentRing ℂ)) =
        ⟨RatFunc.X, hX⟩ ^ d := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      show ((ratParam ^ (d : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) = (RatFunc.X : RatFunc ℂ) ^ d
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
    rw [this, map_pow, h1]
  obtain ⟨d, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [hnat d hn, zpow_natCast]
  · have hd : ((ratParam ^ (d : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := by
      rw [Units.val_zpow_eq_zpow_val]
      exact zpow_mem_laurentRing _
    have hmul : (⟨((ratParam ^ (-(d : ℤ)) : (RatFunc ℂ)ˣ) : RatFunc ℂ), hn⟩ : ↥(laurentRing ℂ)) *
        ⟨((ratParam ^ (d : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ), hd⟩ = 1 := by
      apply Subtype.ext
      rw [Subring.coe_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    have h2 := congrArg (laurentEval ζ hζ) hmul
    rw [map_mul, map_one, hnat d hd] at h2
    have h3 : ζ ^ (-(d : ℤ)) = (ζ ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [h3]
    exact eq_inv_of_mul_eq_one_left h2

/-- The box of the Kirby colour of `sl₂` at `ζ`: the weights `0 ≤ μ < 4 r`, where `r` is the
order of `ζ ^ 4`. -/
theorem mem_box_typeA_one_iff (ζ : ℂ) (μ : Fin 1 → ℤ) :
    μ ∈ box (typeA 1) ζ ↔ 0 ≤ μ 0 ∧ μ 0 < 4 * (orderOf (ζ ^ 4) : ℤ) := by
  have h : orderOf (ζ ^ (2 * (typeA 1).index)) = orderOf (ζ ^ 4) := by
    rw [index_typeA_one, show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
  constructor
  · intro hμ
    have := hμ 0
    rw [h, index_typeA_one] at this
    exact ⟨this.1, by linarith [this.2]⟩
  · intro hμ i
    rw [Subsingleton.elim i 0, h, index_typeA_one]
    exact ⟨hμ.1, by linarith [hμ.2]⟩

/-- For `sl₂` every complex number has a colour module: the sum of the modules `V_k` of the
box. -/
theorem exists_isColourModule_typeA_one (ζ : ℂ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
        →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → Fin 1 → ℤ), IsColourModule (typeA 1) ζ ρ col [0] := by
  obtain ⟨N, ρ, col, hρ, hrange, -⟩ :=
    exists_isHighestWeightSum_sl2_range ratParam (not_isOfFinOrder_ratFuncX (F := ℂ))
      (4 * orderOf (ζ ^ 4))
  refine ⟨N, ρ, col, hρ, CartanDatum.isLongestWord_typeA_one, fun μ hμ => ?_⟩
  rw [hrange]
  have := (mem_box_typeA_one_iff ζ μ).1 hμ
  exact ⟨this.1, by push_cast; exact this.2⟩

section Unknot

variable {ζ : ℂ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- **The Kirby colour of `sl₂` on the unknots.**  In every colour module of `sl₂` at a complex
number `ζ ≠ 0`, the invariant of a closed braid that is the unknot with the framing `f`,
coloured by `Ω(ζ)` and evaluated at `ζ`, is the sum over the weights `k = 0, …, 4 r - 1` of the
box, `r` the order of `ζ ^ 4`, of `ζ ^ (f k (k + 2)) [k + 1] ^ 2`: the twist of `V_k` to the
power `f` times the square of its quantum dimension `[k + 1] = ∑ j, ζ ^ (2 (2 j - k))`. -/
theorem kirbyValue_unknot_typeA_one (hζ : ζ ≠ 0) (h : IsColourModule (typeA 1) ζ ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      ∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        ζ ^ (f * ((k : ℤ) * (k + 2))) *
          (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2 := by
  classical
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have hinj : Function.Injective fun k : ℕ => (fun _ => (k : ℤ) : Fin 1 → ℤ) := fun a b hab =>
    Int.ofNat_injective (congrFun hab 0)
  have hmem : ∀ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
      (fun _ => (k : ℤ) : Fin 1 → ℤ) ∈ box (typeA 1) ζ := fun k hk =>
    (mem_box_typeA_one_iff ζ _).2 ⟨Int.natCast_nonneg k, by
      have := Finset.mem_range.1 hk
      exact_mod_cast this⟩
  have hS : ∀ μ : Fin 1 → ℤ,
      μ ∉ (Finset.range (4 * orderOf (ζ ^ 4))).image
          (fun k : ℕ => (fun _ => (k : ℤ) : Fin 1 → ℤ)) →
        kirbyColor (typeA 1) ζ ρ col μ = 0 := by
    intro μ hμ
    rw [kirbyColor, if_neg]
    intro hb
    obtain ⟨h0, h1⟩ := (mem_box_typeA_one_iff ζ μ).1 hb
    refine hμ (Finset.mem_image.2 ⟨(μ 0).toNat, Finset.mem_range.2 (by omega), ?_⟩)
    funext i
    rw [Subsingleton.elim i 0]
    exact Int.toNat_of_nonneg h0
  unfold kirbyValue IsStrongKirbyColor.value
  rw [braidValue_const_eq_sum (typeA 1) ratParam ρ col _ w (e 0) hw.component_eq_of_one _ _ hS,
    Finset.sum_image fun a _ b _ hab => hinj hab]
  have hterm : ∀ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
      kirbyColor (typeA 1) ζ ρ col (fun _ => (k : ℤ)) *
        braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w
          (fun _ ν => if (fun _ => (k : ℤ)) = ν then 1 else 0) =
      (∑ j ∈ Finset.range (k + 1),
          ((ratParam ^ (2 * (2 * (j : ℤ) - k)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) *
        (((ratParam ^ (f * ((k : ℤ) * (k + 2))) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
          ∑ j ∈ Finset.range (k + 1),
            ((ratParam ^ (2 * (2 * (j : ℤ) - k)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) := by
    intro k hk
    have hk' := h.2.2 (hmem k hk)
    rw [kirbyColor, if_pos (hmem k hk), quantumDim_typeA_one ratParam hs h.1 k hk',
      braidValue_unknot_typeA_one ratParam hs h.1 h.2.1 hw k hk']
  rw [Finset.sum_congr rfl hterm]
  have hzmem : ∀ n : ℤ, ((ratParam ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun n => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing n
  have hE : (∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
      (∑ j ∈ Finset.range (k + 1),
          ((ratParam ^ (2 * (2 * (j : ℤ) - k)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) *
        (((ratParam ^ (f * ((k : ℤ) * (k + 2))) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
          ∑ j ∈ Finset.range (k + 1),
            ((ratParam ^ (2 * (2 * (j : ℤ) - k)) : (RatFunc ℂ)ˣ) : RatFunc ℂ))) =
      ((∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        (∑ j ∈ Finset.range (k + 1), (⟨_, hzmem (2 * (2 * (j : ℤ) - k))⟩ : ↥(laurentRing ℂ))) *
          ((⟨_, hzmem (f * ((k : ℤ) * (k + 2)))⟩ : ↥(laurentRing ℂ)) *
            ∑ j ∈ Finset.range (k + 1), (⟨_, hzmem (2 * (2 * (j : ℤ) - k))⟩ : ↥(laurentRing ℂ))) :
          ↥(laurentRing ℂ)) : RatFunc ℂ) := by
    push_cast
    rfl
  rw [hE, ← laurentEval_apply ζ hζ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_sum, laurentEval_ratParam_zpow hζ]
  simp_rw [laurentEval_ratParam_zpow hζ]
  ring

/-- The Kirby colour of `sl₂` on the closures of one crossing of two strands, the unknots with
the framing `1` for a positive crossing and `-1` for a negative one: in every colour module at
`ζ ≠ 0` the invariant coloured by `Ω(ζ)` is `∑ ζ ^ (± k (k + 2)) [k + 1] ^ 2`, the sum over
`k = 0, …, 4 r - 1`, with `r` the order of `ζ ^ 4`. -/
theorem kirbyValue_kink_typeA_one (hζ : ζ ≠ 0) (h : IsColourModule (typeA 1) ζ ρ col w₀)
    (b : Bool) :
    kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) =
      ∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        ζ ^ ((if b then 1 else -1) * ((k : ℤ) * (k + 2))) *
          (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2 := by
  cases b
  · exact kirbyValue_unknot_typeA_one hζ h Braid.isFramedClosure_neg_kink
  · exact kirbyValue_unknot_typeA_one hζ h Braid.isFramedClosure_pos_kink

/-- The surgery formula of `sl₂` on the unknot with the framing `f`: in every colour module at
`ζ ≠ 0`, on every braid word whose closure is the unknot with the framing `f`, the value is
`G f / (G 1 ^ σ₊ * G (-1) ^ σ₋)`, where `G f = ∑ ζ ^ (f k (k + 2)) [k + 1] ^ 2` is the invariant
of the unknot with the framing `f` coloured by `Ω(ζ)`, and `σ₊ = 1` if `f > 0`, `σ₋ = 1` if
`f < 0`, and they are `0` otherwise. -/
theorem surgeryValue_unknot_typeA_one (hζ : ζ ≠ 0) (h : IsColourModule (typeA 1) ζ ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    surgeryValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      (∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        ζ ^ (f * ((k : ℤ) * (k + 2))) *
          (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) /
      ((∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
          ζ ^ ((k : ℤ) * (k + 2)) *
            (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) ^
            (if 0 < f then 1 else 0) *
        (∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
          ζ ^ (-((k : ℤ) * (k + 2))) *
            (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) ^
            (if f < 0 then 1 else 0)) := by
  have hsub : Subsingleton (ReshetikhinTuraev.Component w) :=
    ⟨fun a b => (hw.component_eq_of_one a).trans (hw.component_eq_of_one b).symm⟩
  have hfr : ReshetikhinTuraev.linkingMatrix w (e 0) (e 0) = f := by
    obtain ⟨-, -, -, -, -, hfr⟩ := hw
    exact (hfr 0).symm
  unfold surgeryValue
  rw [Matrix.posInertia_of_subsingleton _ (e 0), Matrix.negInertia_of_subsingleton _ (e 0),
    Matrix.map_apply, hfr, kirbyValue_unknot_typeA_one hζ h hw,
    kirbyValue_kink_typeA_one hζ h true, kirbyValue_kink_typeA_one hζ h false]
  simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, Int.cast_pos,
    Int.cast_lt_zero]

end Unknot

section Values

variable {ζ : ℂ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- For a complex number with `ζ ^ m = 1`, `m ≠ 0`, an integer power of `ζ` only depends on the
exponent modulo `m`. -/
private theorem zpow_eq_pow_emod_toNat {ζ : ℂ} {m : ℕ} (hm : m ≠ 0) (h : ζ ^ m = 1) (n : ℤ) :
    ζ ^ n = ζ ^ (n % (m : ℤ)).toNat := by
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0, zero_pow hm] at h
    exact zero_ne_one h
  have h1 : ζ ^ n = ζ ^ (n % (m : ℤ)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod n m]
    rw [zpow_add₀ hζ0, zpow_mul, zpow_natCast, h, one_zpow, one_mul]
  rw [h1, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm))]

/-- The sum `∑ i ^ (f k (k + 2)) [k + 1] ^ 2` over `k = 0, 1, 2, 3`, with the quantum integers
at `v = i ^ 2 = -1`, is `10 + 20 (-i) ^ f`. -/
private theorem sum_box_I (f : ℤ) :
    (∑ k ∈ Finset.range 4, Complex.I ^ (f * ((k : ℤ) * (k + 2))) *
      (∑ j ∈ Finset.range (k + 1), Complex.I ^ (2 * (2 * (j : ℤ) - k))) ^ 2) =
      10 + 20 * (-Complex.I) ^ f := by
  have hz := zpow_eq_pow_emod_toNat (ζ := Complex.I) (m := 4) (by norm_num) Complex.I_pow_four
  have ht : ∀ a : ℤ, Complex.I ^ (f * a) = (Complex.I ^ a) ^ f := fun a => by
    rw [mul_comm, zpow_mul]
  have h3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ht, hz]
  norm_num
  simp only [Int.reduceToNat]
  rw [h3, Complex.I_sq]
  ring

/-- At `ζ = i`, where the box of `sl₂` is `{0, 1, 2, 3}`, the invariant of the unknot with the
framing `f` coloured by `Ω` is `10 + 20 (-i) ^ f`, in every colour module and on every braid
word that presents this unknot. -/
theorem kirbyValue_unknot_typeA_one_I (h : IsColourModule (typeA 1) Complex.I ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    kirbyValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      10 + 20 * (-Complex.I) ^ f := by
  rw [kirbyValue_unknot_typeA_one Complex.I_ne_zero h hw, Complex.I_pow_four, orderOf_one]
  exact sum_box_I f

/-- At `ζ = i` the invariant of the unknot with the framing `1` coloured by `Ω` is `10 - 20 i`,
in every colour module. -/
theorem kirbyValue_pos_kink_typeA_one_I (h : IsColourModule (typeA 1) Complex.I ρ col w₀) :
    kirbyValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) = 10 - 20 * Complex.I := by
  rw [kirbyValue_unknot_typeA_one_I h Braid.isFramedClosure_pos_kink, zpow_one]
  ring

/-- At `ζ = i` the invariant of the unknot with the framing `-1` coloured by `Ω` is
`10 + 20 i`, the complex conjugate of the invariant of its mirror image, in every colour
module. -/
theorem kirbyValue_neg_kink_typeA_one_I (h : IsColourModule (typeA 1) Complex.I ρ col w₀) :
    kirbyValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = 10 + 20 * Complex.I := by
  rw [kirbyValue_unknot_typeA_one_I h Braid.isFramedClosure_neg_kink, zpow_neg_one, inv_neg,
    Complex.inv_I]
  ring

/-- At `ζ = i` the surgery formula of `sl₂` gives `-(1 + 2 i) / 5` on the unknot with the
framing `2` and `-(1 - 2 i) / 5` on the unknot with the framing `-2`, its mirror image, in every
colour module and on every braid word that presents these unknots: the invariants `-10` of
these unknots coloured by `Ω`, divided by the invariants `10 - 20 i` and `10 + 20 i` of the
unknots with the framings `1` and `-1`. -/
theorem surgeryValue_unknot_two_typeA_one_I (h : IsColourModule (typeA 1) Complex.I ρ col w₀)
    {n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {e : Fin 1 → ReshetikhinTuraev.Component w} {e' : Fin 1 → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => 2⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (hw' : Braid.IsFramedClosure w'
      (⟨Knot.unknot.toSphere, fun _ => -2⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e') :
    surgeryValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
        -(1 + 2 * Complex.I) / 5 ∧
      surgeryValue (typeA 1) Complex.I ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w' =
        -(1 - 2 * Complex.I) / 5 := by
  have e1 := sum_box_I 1
  have em := sum_box_I (-1)
  simp only [one_mul, neg_one_mul] at e1 em
  have hp : (10 : ℂ) + 20 * (-Complex.I) ^ (1 : ℤ) = 10 - 20 * Complex.I := by
    rw [zpow_one]
    ring
  have hm : (10 : ℂ) + 20 * (-Complex.I) ^ (-1 : ℤ) = 10 + 20 * Complex.I := by
    rw [zpow_neg_one, inv_neg, Complex.inv_I]
    ring
  have h2 : (10 : ℂ) + 20 * (-Complex.I) ^ (2 : ℤ) = -10 := by
    rw [zpow_ofNat, neg_sq, Complex.I_sq]
    ring
  have h2' : (10 : ℂ) + 20 * (-Complex.I) ^ (-2 : ℤ) = -10 := by
    rw [zpow_neg, zpow_ofNat, neg_sq, Complex.I_sq]
    norm_num
  have hne : (10 : ℂ) - 20 * Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    norm_num at this
  have hne' : (10 : ℂ) + 20 * Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    norm_num at this
  constructor
  · rw [surgeryValue_unknot_typeA_one Complex.I_ne_zero h hw, Complex.I_pow_four, orderOf_one,
      sum_box_I 2, e1, em, h2, hp, hm, if_pos (by norm_num), if_neg (by norm_num), pow_one,
      pow_zero, mul_one, div_eq_div_iff hne (by norm_num)]
    linear_combination (-40 : ℂ) * Complex.I_sq
  · rw [surgeryValue_unknot_typeA_one Complex.I_ne_zero h hw', Complex.I_pow_four, orderOf_one,
      sum_box_I (-2), e1, em, h2', hp, hm, if_neg (by norm_num), if_pos (by norm_num), pow_one,
      pow_zero, one_mul, div_eq_div_iff hne' (by norm_num)]
    linear_combination (-40 : ℂ) * Complex.I_sq

/-- At a primitive sixth root of unity `ζ`, where `ζ ^ 4` has the order `3` and the box of
`sl₂` is `{0, …, 11}`, the invariants of the unknots with the framings `1` and `-1` coloured by
`Ω` vanish, in every colour module: the sum `∑ ζ ^ (± k (k + 2)) [k + 1] ^ 2` is a multiple of
the quadratic Gauss sum of `ζ`, which is zero. -/
theorem kirbyValue_kink_typeA_one_of_isPrimitiveRoot_six (hζ : IsPrimitiveRoot ζ 6)
    (h : IsColourModule (typeA 1) ζ ρ col w₀) (b : Bool) :
    kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) = 0 := by
  have hz := zpow_eq_pow_emod_toNat (ζ := ζ) (m := 6) (by norm_num) hζ.pow_eq_one
  have hord : orderOf (ζ ^ 4) = 3 := by
    rw [orderOf_pow' ζ (by norm_num), ← hζ.eq_orderOf]
    norm_num
  have hΦ : ζ ^ 2 - ζ + 1 = 0 := by
    have h6 : ζ ^ 6 = 1 := hζ.pow_eq_one
    have h3 : ζ ^ 3 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hf : (ζ ^ 3 - 1) * ((ζ + 1) * (ζ ^ 2 - ζ + 1)) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 hf with h' | h'
    · exact absurd (sub_eq_zero.1 h') h3
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd (by linear_combination (ζ - 1) * h'') h2
      · exact h''
  rw [kirbyValue_kink_typeA_one (hζ.ne_zero (by norm_num)) h, hord]
  cases b
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz]
    norm_num
    simp only [Int.reduceToNat]
    linear_combination (20 + 40 * ζ + 60 * ζ ^ 2 + 84 * ζ ^ 3 + 98 * ζ ^ 4 + 114 * ζ ^ 5 +
      84 * ζ ^ 6 + 70 * ζ ^ 7 + 40 * ζ ^ 8 + 30 * ζ ^ 9 + 10 * ζ ^ 10) * hΦ
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz]
    norm_num
    simp only [Int.reduceToNat]
    linear_combination (20 + 20 * ζ + 50 * ζ ^ 2 + 54 * ζ ^ 3 + 88 * ζ ^ 4 + 94 * ζ ^ 5 +
      84 * ζ ^ 6 + 90 * ζ ^ 7 + 50 * ζ ^ 8 + 60 * ζ ^ 9 + 20 * ζ ^ 10 + 20 * ζ ^ 11) * hΦ

/-- **A root of unity that is not a strong Kirby level.**  A primitive sixth root of unity is
not a strong Kirby level of `sl₂`: the invariant of the unknot with the framing `1` coloured by
`Ω` vanishes there. -/
theorem not_isStrongKirbyLevel_typeA_one_of_isPrimitiveRoot_six (hζ : IsPrimitiveRoot ζ 6) :
    ¬ IsStrongKirbyLevel (typeA 1) ζ := fun hl => by
  obtain ⟨N, ρ, col, hρ⟩ := exists_isColourModule_typeA_one ζ
  exact ((isStrongKirbyLevel_iff.1 hl).2.2.2 N ρ col [0] hρ).1
    (kirbyValue_kink_typeA_one_of_isPrimitiveRoot_six hζ hρ true)

end Values

end Lie

end WRT
