/-
Values of the quantum invariant of framed links for quantum `sl₂`, in the form in which the
invariant of coloured links is computed from them.
-/
import Canon.QuantumInvariant.Knot
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues
import Canon.Lemmas.QuantumInvariant.HighestWeightSum
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.QuantumInvariant.TwoColour
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Framed values for quantum `sl₂`

The values of `QuantumInvariant.IsLinkValue` for quantum `sl₂`, with `v = s ^ 2`, on three framed
links: the unknot with any framing, the left trefoil with the framing `-3`, and two unlinked
unknots with the framings `1` and `0` that carry different colours.

* `QuantumInvariant.isLinkValue_unknot_typeA_one_standard_framing`: the unknot with the framing
  `f`, coloured by the module of dimension `2`, has the value `s ^ (3 f) (v + v⁻¹)`.
* `QuantumInvariant.isKnotValue_unknot_typeA_one_standard_iff`: the quantum invariant of knots
  has the only value `v + v⁻¹` on the unknot.
* `QuantumInvariant.isLinkValue_leftTrefoil_typeA_one_standard`: the left trefoil with the
  framing `-3` has the value `s⁻⁷ + s⁻³ + s - s⁹`.
* `QuantumInvariant.isLinkValue_kink_three_trivial_standard`: two unlinked unknots with the
  framings `1` and `0`, the first coloured by the trivial module and the second by the module of
  dimension `2`, have the value `v + v⁻¹`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup QuantumGroup.CartanDatum IsLinkValue

/-- The rational number `2`, as a unit of `ℚ`, is not a root of unity. -/
theorem not_isOfFinOrder_two_rat : ¬ IsOfFinOrder (Units.mk0 (2 : ℚ) two_ne_zero) := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 : (2 : ℚ) ^ n = 1 := by
    have := congrArg Units.val h1
    simpa using this
  have := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2) hn.ne').1 h2
  norm_num at this

section Values

variable {K : Type*} [Field K] (s : Kˣ)

/-- The unknot with the integer framing `f`, coloured by the module of dimension `2` of quantum
`sl₂`, has the value `s ^ (3 f) (v + v⁻¹)` with `v = s ^ 2`, for a unit `s` that is not a root
of unity: the quantum dimension `v + v⁻¹` times the twist scalar `s³` for each unit of the
framing. -/
theorem isLinkValue_unknot_typeA_one_standard_framing (hs : ¬ IsOfFinOrder s) (f : ℤ) :
    IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => 1)
      (((s ^ (3 * f) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K))) := by
  have h := isLinkValue_unknot_typeA_one_framing s hs isLongestWord_typeA_one 1 f
  have e1 : f * (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) + 2)) = 3 * f := by
    push_cast
    ring
  have e2 : ∑ j ∈ Finset.range (1 + 1), ((s ^ (2 * (2 * (j : ℤ) - ((1 : ℕ) : ℤ))) : Kˣ) : K) =
      ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, add_comm]
    norm_num
  rw [e1, e2] at h
  exact_mod_cast h

/-- The quantum invariant of knots on the round unknot, for `sl₂` and its module of dimension
`2`: a scalar is a value if and only if it is `v + v⁻¹` with `v = s ^ 2`, for a unit `s` that is
not a root of unity. -/
theorem isKnotValue_unknot_typeA_one_standard_iff (hs : ¬ IsOfFinOrder s) (x : K) :
    IsKnotValue (typeA 1) s (fun _ => 1) Knot.unknot x ↔
      x = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) := by
  have h : IsKnotValue (typeA 1) s (fun _ => 1) Knot.unknot
      (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) :=
    ⟨_, _, Knot.Link.IsotopicB.refl _, isLinkValue_unknot_typeA_one_standard_framing s hs 0, by
      simp [IsKnotValue.deframe]⟩
  exact ⟨fun hx => IsKnotValue.unique (typeA 1) s _ hx h, fun hx => hx ▸ h⟩

/-- The left trefoil with the framing `-3`, coloured by the module of dimension `2` of quantum
`sl₂`, has the value `s⁻⁷ + s⁻³ + s - s⁹`, for a unit `s` that is not a root of unity: the
state sum of the word `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands. -/
theorem isLinkValue_leftTrefoil_typeA_one_standard (hs : ¬ IsOfFinOrder s) :
    IsLinkValue (typeA 1) s
      (⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => 1)
      (((s ^ (-7 : ℤ) : Kˣ) : K) + ((s ^ (-3 : ℤ) : Kˣ) : K) + (s : K) -
        ((s ^ (9 : ℤ) : Kˣ) : K)) := by
  have hs4 : (s : K) ^ 4 ≠ 1 := fun h =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext (by simpa using h)⟩)
  have hq := pow_index_pow_ne_one (typeA 1) s isLongestWord_typeA_one.isFiniteType hs
  exact ⟨hs, 2, [(0, false), (0, false), (0, false)],
    fun _ => ReshetikhinTuraev.Component.mk _ 0, Braid.isFramedClosure_leftTrefoil, 2,
    weylRep s 1 hs4, fun _ _ => 1, isHighestWeightSum_weylRep_one s hs4, fun c => ⟨0, rfl⟩, [0],
    isLongestWord_typeA_one,
    (braidValue_typeA_one_neg_cube (weylRep_one_E s hs4 0) (weylRep_one_F s hs4 0)
      (weylRep_one_K s hs4) hq _ (if_pos ⟨0, rfl, rfl⟩)).symm⟩

/-- Two unlinked unknots with the framings `1` and `0`, the closed braid of the word `σ₀` on
three strands, whose first component passes through the slots `0` and `1` and the second
through the slot `2`: with the trivial module of quantum `sl₂` on the first component and the
module of dimension `2` on the second, the value is `v + v⁻¹` with `v = s ^ 2`, for a unit `s`
that is not a root of unity. -/
theorem isLinkValue_kink_three_trivial_standard (hs : ¬ IsOfFinOrder s) :
    IsLinkValue (typeA 1) s
      (⟨(Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2]
          (Braid.existsUnique_sameCycle_kink_three true)).toSphere, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ![fun _ => 0, fun _ => 1]
      (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  have hs4 : (s : K) ^ 4 ≠ 1 := fun h =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext (by simpa using h)⟩)
  have hq := pow_index_pow_ne_one (typeA 1) s isLongestWord_typeA_one.isFiniteType hs
  have h10 : (fun _ => 1 : Fin 1 → ℤ) ≠ fun _ => 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨-, h20, -⟩ := Braid.component_mk_kink_three true
  refine isLinkValue_kink_three_twoColourRep s hs4 hs isLongestWord_typeA_one _ (fun c => ?_) _ ?_
  · fin_cases c
    · exact ⟨2, by funext j; simp [twoColour]⟩
    · exact ⟨0, by funext j; simp [twoColour]⟩
  · rw [braidValue_twoColourRep_kink_three s hs4 hq]
    simp [Fin.exists_fin_two, h20, Ne.symm h20, h10, Ne.symm h10]

end Values

end QuantumInvariant
