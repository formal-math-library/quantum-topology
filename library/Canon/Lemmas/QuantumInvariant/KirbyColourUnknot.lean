/-
The Kirby colour of a simple Lie algebra, written with the invariants of the unknot.
-/
import Canon.QuantumInvariant.WRT
import Canon.RootSystem.Alcove
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Lemmas.QuantumInvariant.LevelOneSimple
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue

/-!
# The Kirby colour as a sum of invariants of the unknot

The coefficient of the Kirby colour `Ω(ζ)` at a weight `μ` of the box is the only value of the
quantum invariant of the unknot with framing zero coloured by `V_μ`.  So `ζ` is a strong Kirby
level exactly when the colour with these coefficients, and zero outside the box, is a strong
Kirby colour, and the invariant of Witten, Reshetikhin and Turaev is the surgery formula for
that colour.

## Main results

* `WRT.Lie.mem_box_iff_latticeIndex`: the box in terms of dominance and of the index of the root
  lattice in the weight lattice.
* `WRT.Lie.IsColourModule.isLinkValue_kirbyColor`: the coefficient at a weight of the box.
* `WRT.Lie.isStrongKirbyLevel_iff_unknotValues`, `WRT.Lie.isValue_iff_unknotValues`: the levels
  and the invariant in terms of the values of the unknot.
* `WRT.Lie.isStrongKirbyLevel_typeA_one_iff`: for `sl₂` the coefficients are the sums
  `v ^ (-μ) + v ^ (-μ + 2) + ⋯ + v ^ μ`.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant CartanDatum

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}

/-- In finite type the box consists of the dominant weights whose coordinates are less than
`2 * r * D`, where `D` is the index of the root lattice in the weight lattice and `r` the order
of `ζ ^ (2 * D)`. -/
theorem mem_box_iff_latticeIndex (hC : C.IsFiniteType) (μ : I → ℤ) :
    μ ∈ IsStrongKirbyLevel.box C ζ ↔ C.IsDominant μ ∧ ∀ i, μ i <
      2 * (orderOf (ζ ^ (2 * (AddSubgroup.closure (Set.range C.simpleRoot)).index)) : ℤ) *
        ((AddSubgroup.closure (Set.range C.simpleRoot)).index : ℤ) := by
  rw [C.index_closure_range_simpleRoot hC]
  have h : ζ ^ (2 * C.index) =
      ζ ^ (2 * (AddSubgroup.closure (Set.range C.simpleRoot)).index) := by
    rw [← C.index_closure_range_simpleRoot hC, ← zpow_natCast ζ
      (2 * (AddSubgroup.closure (Set.range C.simpleRoot)).index)]
    push_cast
    rfl
  rw [← h]
  exact ⟨fun hμ => ⟨fun i => (hμ i).1, fun i => (hμ i).2⟩, fun hμ i => ⟨hμ.1 i, hμ.2 i⟩⟩

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The coefficient of the Kirby colour at a weight `μ` of the box is a value of the quantum
invariant of the unknot with framing zero coloured by `V_μ`. -/
theorem IsColourModule.isLinkValue_kirbyColor (h : IsColourModule C ζ ρ col w₀) {μ : I → ℤ}
    (hμ : μ ∈ IsStrongKirbyLevel.box C ζ) :
    IsLinkValue C ratParam
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => μ) (IsStrongKirbyLevel.kirbyColor C ζ ρ col μ) := by
  refine ⟨fun hs => not_isOfFinOrder_ratFuncX hs, 1, [],
    fun _ => ReshetikhinTuraev.Component.mk [] 0, Braid.isFramedClosure_nil_unknot, N, ρ, col,
    h.1, fun _ => h.2.2 hμ, w₀, h.2.1, ?_⟩
  rw [IsStrongKirbyLevel.kirbyColor, if_pos hμ,
    quantumDim_eq_braidValue_nil C ratParam ρ (braiding C ratParam ρ ρ w₀) μ]
  congr 1
  funext k ν
  have hk : ReshetikhinTuraev.Component.mk ([] : List (Fin (1 - 1) × Bool)) 0 = k := by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep k
    rw [Subsingleton.elim i 0]
    rfl
  by_cases hν : μ = ν
  · rw [if_pos hν, if_pos ⟨0, hk, hν⟩]
  · rw [if_neg hν, if_neg fun ⟨_, _, h'⟩ => hν h']

/-- A colour whose coefficient at each weight of the box is a value of the unknot, and which is
zero outside the box, is the Kirby colour computed in any colour module. -/
theorem IsColourModule.eq_kirbyColor (h : IsColourModule C ζ ρ col w₀)
    {Ω : (I → ℤ) → RatFunc ℂ}
    (hΩ : ∀ μ, (μ ∈ IsStrongKirbyLevel.box C ζ → IsLinkValue C ratParam
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => μ) (Ω μ)) ∧ (μ ∉ IsStrongKirbyLevel.box C ζ → Ω μ = 0)) :
    Ω = IsStrongKirbyLevel.kirbyColor C ζ ρ col := by
  funext μ
  by_cases hμ : μ ∈ IsStrongKirbyLevel.box C ζ
  · exact IsLinkValue.unique ((hΩ μ).1 hμ) (h.isLinkValue_kirbyColor hμ)
  · rw [(hΩ μ).2 hμ, IsStrongKirbyLevel.kirbyColor, if_neg hμ]

/-- The number `ζ` is a strong Kirby level exactly when the colour whose coefficients on the box
are the invariants of the unknot, and zero outside, is a strong Kirby colour. -/
theorem isStrongKirbyLevel_iff_unknotValues :
    IsStrongKirbyLevel C ζ ↔ ∃ Ω : (I → ℤ) → RatFunc ℂ, IsStrongKirbyColor C ζ Ω ∧
      ∀ μ, (μ ∈ IsStrongKirbyLevel.box C ζ → IsLinkValue C ratParam
          (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (fun _ => μ) (Ω μ)) ∧ (μ ∉ IsStrongKirbyLevel.box C ζ → Ω μ = 0) := by
  constructor
  · rintro ⟨N, ρ, col, w₀, h, hK⟩
    exact ⟨_, hK, fun μ => ⟨h.isLinkValue_kirbyColor, fun hμ =>
      by rw [IsStrongKirbyLevel.kirbyColor, if_neg hμ]⟩⟩
  · rintro ⟨Ω, hK, hΩ⟩
    obtain ⟨N, ρ, col, w₀, h⟩ := exists_isColourModule C hK.1.1 ζ
    exact ⟨N, ρ, col, w₀, h, h.eq_kirbyColor hΩ ▸ hK⟩

/-- The invariant of Witten, Reshetikhin and Turaev at the level `ζ` is the surgery formula for
the colour whose coefficients on the box are the invariants of the unknot, and zero outside,
whenever this colour is a strong Kirby colour. -/
theorem isValue_iff_unknotValues {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} :
    IsValue C ζ M o z ↔ ∃ Ω : (I → ℤ) → RatFunc ℂ,
      (∀ μ, (μ ∈ IsStrongKirbyLevel.box C ζ → IsLinkValue C ratParam
          (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (fun _ => μ) (Ω μ)) ∧ (μ ∉ IsStrongKirbyLevel.box C ζ → Ω μ = 0)) ∧
      IsStrongKirbyColor C ζ Ω ∧
      ∃ (N : ℕ)
        (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
          Matrix (Fin N) (Fin N) (RatFunc ℂ))
        (col : Fin N → I → ℤ) (w₀ : List I) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsLinkValue.IsHighestWeightSum C ratParam ρ col ∧ C.IsLongestWord w₀ ∧
          Function.support Ω ⊆ Set.range col ∧ Braid.IsClosureSurgery w M o ∧
          z = IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w /
            (IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
                  ([(0, true)] : List (Fin (2 - 1) × Bool)) ^
                ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia *
              IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
                  ([(0, false)] : List (Fin (2 - 1) × Bool)) ^
                ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia) := by
  constructor
  · rintro ⟨hlev, N, ρ, col, w₀, n, w, h, hw, rfl⟩
    obtain ⟨Ω, hK, hΩ⟩ := isStrongKirbyLevel_iff_unknotValues.1 hlev
    obtain rfl := h.eq_kirbyColor hΩ
    exact ⟨_, hΩ, hK, N, ρ, col, w₀, n, w, h.1, h.2.1, h.support_kirbyColor.trans_subset h.2.2,
      hw, rfl⟩
  · rintro ⟨Ω, hΩ, hK, N, ρ, col, w₀, n, w, hρ, hw₀, hsub, hw, rfl⟩
    obtain ⟨N', ρ', col', w', h'⟩ := exists_isColourModule C hK.1.1 ζ
    have hbox : IsStrongKirbyLevel.box C ζ ⊆ Set.range col := by
      rw [← h'.support_kirbyColor, ← h'.eq_kirbyColor hΩ]
      exact hsub
    have h : IsColourModule C ζ ρ col w₀ := ⟨hρ, hw₀, hbox⟩
    refine ⟨isStrongKirbyLevel_iff_unknotValues.2 ⟨Ω, hK, hΩ⟩, N, ρ, col, w₀, n, w, h, hw, ?_⟩
    rw [h.eq_kirbyColor hΩ]
    rfl

/-- For `sl₂`, where `D = 2`: `ζ` is a strong Kirby level exactly when the colour with the
coefficient `v ^ (-μ) + v ^ (-μ + 2) + ⋯ + v ^ μ`, the quantum integer `[μ + 1]` in `v = s ^ 2`,
at the weights `0 ≤ μ < 4 r`, where `r` is the order of `ζ ^ 4`, and zero elsewhere, is a strong
Kirby colour. -/
theorem isStrongKirbyLevel_typeA_one_iff :
    IsStrongKirbyLevel (typeA 1) ζ ↔ IsStrongKirbyColor (typeA 1) ζ fun μ =>
      if 0 ≤ μ 0 ∧ μ 0 < 4 * (orderOf (ζ ^ 4) : ℤ) then
        ∑ k ∈ Finset.range ((μ 0).toNat + 1),
          ((ratParam ^ (2 * (2 * (k : ℤ) - μ 0)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)
      else 0 := by
  obtain ⟨N, ρ, col, w₀, h⟩ := exists_isColourModule (typeA 1) isSimple_typeA_one.1 ζ
  have hcol : IsStrongKirbyLevel.kirbyColor (typeA 1) ζ ρ col = fun μ =>
      if 0 ≤ μ 0 ∧ μ 0 < 4 * (orderOf (ζ ^ 4) : ℤ) then
        ∑ k ∈ Finset.range ((μ 0).toNat + 1),
          ((ratParam ^ (2 * (2 * (k : ℤ) - μ 0)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)
      else 0 := by
    funext μ
    have hiff : μ ∈ IsStrongKirbyLevel.box (typeA 1) ζ ↔
        0 ≤ μ 0 ∧ μ 0 < 4 * (orderOf (ζ ^ 4) : ℤ) := by
      have h4 : ζ ^ (2 * (typeA 1).index) = ζ ^ 4 := by
        rw [index_typeA_one]
        norm_num [zpow_ofNat]
      refine ⟨fun hμ => ?_, fun hμ i => ?_⟩
      · have := hμ 0
        rw [h4, index_typeA_one] at this
        exact ⟨this.1, by linarith [this.2]⟩
      · rw [Subsingleton.elim i 0, h4, index_typeA_one]
        exact ⟨hμ.1, by linarith [hμ.2]⟩
    by_cases hμ : μ ∈ IsStrongKirbyLevel.box (typeA 1) ζ
    · obtain ⟨a, rfl⟩ := h.2.2 hμ
      rw [IsStrongKirbyLevel.kirbyColor, if_pos hμ, if_pos (hiff.1 hμ)]
      exact h.1.sum_K_neg_twoRho_sl2 not_isOfFinOrder_ratFuncX a
    · rw [IsStrongKirbyLevel.kirbyColor, if_neg hμ, if_neg fun h' => hμ (hiff.2 h')]
  rw [← hcol]
  refine ⟨?_, fun hK => ⟨N, ρ, col, w₀, h, hK⟩⟩
  rintro ⟨N', ρ', col', w', h', hK⟩
  rw [h.kirbyColor_eq h']
  exact hK

end Lie

end WRT
