import Canon.Lemmas.Homfly.ColumnColoured.Framing
import Canon.Lemmas.Homfly.SymmetricColoured.Transpose
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.Soergel.Singular.Outer.CableEuler
import Canon.Braid.LabelledClosure

/-!
# The invariant of the unknot coloured by a column

The closure of the trivial braid on one strand coloured by the column of `r₀` cells has the value
`∏ (a q ^ (1 - r) - a⁻¹ q ^ (r - 1)) / (q ^ r - q ^ (-r))` over `1 ≤ r ≤ r₀`: it is the value at
`q ↦ -q⁻¹` of the row, for at `a = q ^ N`, `N` even, both are the value of the fundamental
representation of `sl_N`.

## Main results

* `Soergel.Singular.isColouredHomfly_unknot_column`.
-/

noncomputable section

open scoped Manifold

namespace Soergel.Singular

open Homfly Homfly.SymColour YoungDiagram

variable {U : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A closure of the trivial braid on one strand, with framing zero, is its framed closure. -/
theorem isFramedClosure_nil (hU : Braid.IsLabelledClosure (n := 1) [] id U) :
    Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨U.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk [] 0) := by
  obtain ⟨C, hC, hCU⟩ := hU
  refine ⟨id, C, hC, hCU.symm.toSphere, fun c => ?_, fun c => ?_⟩
  · rw [Subsingleton.elim c 0]
    rfl
  · simp [ReshetikhinTuraev.linkingMatrix, ReshetikhinTuraev.crossing,
      ReshetikhinTuraev.crossingAux]

/-- The value of the row at `q ↦ -q⁻¹` as the product of the column. -/
theorem flipQ_symmetricUnknotValue (r₀ : ℕ) :
    flipQ (symmetricUnknotValue r₀) =
      ∏ r ∈ Finset.Icc 1 r₀,
        ((AQField.a : AQField) * (AQField.q : AQField) ^ (1 - (r : ℤ)) -
            (AQField.a : AQField)⁻¹ * (AQField.q : AQField) ^ ((r : ℤ) - 1)) /
          ((AQField.q : AQField) ^ (r : ℤ) - (AQField.q : AQField) ^ (-(r : ℤ))) := by
  induction r₀ with
  | zero => simp [symmetricUnknotValue]
  | succ i ih =>
    rw [symmetricUnknotValue, Finset.prod_range_succ, map_mul, ← symmetricUnknotValue, ih,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 i)]
    congr 1
    simp only [map_div₀, map_sub, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, map_inv₀, map_mul, map_pow, flipQ_a, flipQ_q, Nat.cast_succ,
      sub_add_cancel_right, add_sub_cancel_right, zpow_neg, mul_inv]
    rw [zpow_natCast, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) from (Nat.cast_succ i).symm,
      zpow_natCast]
    rcases Nat.even_or_odd i with hi | hi
    · rw [hi.neg_pow, hi.add_one.neg_pow]
      simp only [inv_pow, inv_neg, inv_inv]
      congr 1; ring
    · rw [hi.neg_pow, hi.add_one.neg_pow]
      simp only [inv_pow, inv_neg, inv_inv, mul_neg]
      rw [← neg_div_neg_eq]
      congr 1 <;> ring

/-- **The unknot coloured by a column.** -/
theorem isColouredHomfly_unknot_column (r₀ : ℕ)
    (hU : Braid.IsLabelledClosure (n := 1) [] id U) {W : (Fin 1 → YoungDiagram) → AQField}
    (hW : IsColouredHomfly U W) :
    W (fun _ => YoungDiagram.ofRowLens (List.replicate r₀ 1)
        (List.pairwise_replicate_of_refl).sortedGE) =
      ∏ r ∈ Finset.Icc 1 r₀,
        ((AQField.a : AQField) * (AQField.q : AQField) ^ (1 - (r : ℤ)) -
            (AQField.a : AQField)⁻¹ * (AQField.q : AQField) ^ ((r : ℤ) - 1)) /
          ((AQField.q : AQField) ^ (r : ℤ) - (AQField.q : AQField) ^ (-(r : ℤ))) := by
  rw [← column_eq_ofRowLens_replicate, ← flipQ_symmetricUnknotValue]
  obtain ⟨P, hP⟩ := exists_isSymmetricColouredHomfly U
  obtain ⟨L', hL, hsl, hy⟩ := hP r₀
  have hfc := isFramedClosure_nil hU
  have hcyc : ∀ i j : Fin 1, (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))).SameCycle i j :=
    fun i j => by rw [Subsingleton.elim i j]
  have hPr : P r₀ = symmetricUnknotValue r₀ := by
    rw [isSatelliteValue_eq_colouredSum hL (hsl 0 L' rfl rfl) hfc hcyc
      (by simp [QuantumInvariant.wordWrithe, ← FreeGroup.one_eq_mk]) hy, colouredSum_nil,
      colourDim_eq_symmetricUnknotValue]
  rw [hPr] at hy
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.1 (hW fun _ => (Std.column r₀).shape)
  set n := 2 * (N₀ + B + r₀) + 1 with hn
  obtain ⟨y, hlink, hval⟩ := hN n (by omega)
  have hwt : (fun (_ : Fin 1) (i : Fin n) => ((Std.column r₀).shape.rowLen i : ℤ) -
        (Std.column r₀).shape.rowLen ((i : ℕ) + 1)) =
      fun (_ : Fin 1) (i : Fin n) => if (i : ℕ) + 1 = r₀ then (1 : ℤ) else 0 := by
    funext _ i
    simp only [ColumnColoured.rowLen_column]
    split_ifs <;> omega
  rw [hwt] at hlink
  have heven : Even ((n + 1 : ℕ) : ℤ) := by
    refine ⟨(N₀ + B + r₀ : ℕ) + 1, ?_⟩
    rw [hn]
    push_cast
    ring
  have hrow := specialises_row_of_column hL (hsl 0 L' rfl rfl) hy heven (by omega) hlink
  rw [← flipQ_flipQ (symmetricUnknotValue r₀)] at hrow
  have hcol := specialises_of_flipQ heven.neg hrow
  simp only [inv_neg, inv_inv, neg_neg] at hcol
  refine ⟨_, _, y, ?_, ?_, ?_, hcol⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow n.succ_pos
  · simp only [Int.natAbs_natCast]
    omega
  · have hW' := LMOV.Assembly.specialises_of_hasValueAtRank hval
    rwa [show linkingCorrection U (fun _ : Fin 1 => (Std.column r₀).shape) = 0 by
      simp [linkingCorrection], zpow_zero, one_mul] at hW'

end Soergel.Singular
