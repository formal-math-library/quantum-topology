/-
Fibre integrals of residual fields along another section.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FrameAverage

/-!
# Moving the zero section of a fibre integral

A hedgehog fibration of residual fields with a Lagrangian subspace `L` of the fibre has many zero
sections.  Two of them that differ by vectors of `L` have the same fibre integrals over `L`: the
integral only sees the coisotropic subspace spanned by the section and `L`.

## Main results

* `QuantisationTheory.BVBFV.isFibreIntegral_of_sub_mem`: the fibre integral along the moved section.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W : ResidualSpace P}

/-- The exponential of the residual action times a factor that is one at order zero on residual
fields has the action as its exponent. -/
theorem hasExponent_residualAction {X : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hXb : ∀ K C, ∃ m, VanishesBeyond K C m X)
    (hX₁ : ∀ res : List (W.gaugeData.variables ι).Point,
      (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
        PowerSeries.coeff 0 (X res) = if res = [] then 1 else 0) :
    HasExponent (IsResidual (n := n) (N := P.N) (aPart := P.aPart) (ι := ι) (deg := W.deg))
      W.residualAction (mul (exp W.residualAction) X) where
  mem := residualAction_mem W
  eq_zero := residualAction_eq_zero W
  hasDegree := hasDegree_residualAction W
  real := by
    rintro ⟨x | a, v⟩ ⟨y | b, w⟩
    · exact ⟨_, (residualAction_pair W x y v w).symm⟩
    all_goals exact ⟨0, (map_zero _).trans (by simp [ResidualSpace.residualAction])⟩
  unmarked := by
    rintro ⟨x | a, v⟩ y hx
    · exact absurd rfl hx
    · exact (residualAction_inr W a v y).1
  factor := by
    have hp : ∀ x : (W.gaugeData.variables ι).Point, IsResidual x →
        CompositeIndex.block? x.1 = none := by
      rintro ⟨x | a, v⟩ hx
      · rfl
      · cases hx
    refine ⟨X, hX, fun K l => ?_, fun l hl h => ?_, rfl⟩
    · obtain ⟨B, hB⟩ := hXb K (l.map variableWeight).sum
      exact ⟨B, fun res hres h => (hB res l (fun x hx => hp x (hres x hx)) le_rfl h.le K
        le_rfl).trans (map_zero _)⟩
    · rw [hX₁ l fun x hx => hp x (h x hx), if_neg hl]

/-- The exponential of the residual action. -/
theorem hasExponent_exp_residualAction :
    HasExponent (IsResidual (n := n) (N := P.N) (aPart := P.aPart) (ι := ι) (deg := W.deg))
      W.residualAction (exp W.residualAction) :=
  mul_one' (exp (W.residualAction (ι := ι))) ▸ hasExponent_residualAction one_mem
    (fun K C => ⟨1, fun res k _ _ hlen j _ => congrArg _ (if_neg fun h0 => by
      rw [List.length_append] at h0
      omega)⟩) fun res _ => by by_cases h : res = [] <;> simp [one, h]

variable [Fintype ι] {ρ' : Type} [Fintype ρ'] {deg' : ρ' → ℕ}
  {M M₀ : Bool × ι × ρ' → Bool × ι × W.Res → ℝ} {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}

/-- **The fibre integral over a Lagrangian subspace does not change when the zero section moves
along the subspace.** -/
theorem isFibreIntegral_of_sub_mem (hM : IsSymplecticEmbedding n W.deg deg' M)
    (hM₀ : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree deg' x → M₀ x y = 0)
    (hL : ∀ x, M₀ x - M x ∈ L) {X : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hXb : ∀ K C, ∃ m, VanishesBeyond K C m X)
    (hX₁ : ∀ res : List (W.gaugeData.variables ι).Point,
      (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
        PowerSeries.coeff 0 (X res) = if res = [] then 1 else 0)
    {Ψ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (h : IsFibreIntegral n P.aPart W.deg deg' M L (mul (exp W.residualAction) X) Ψ κ) :
    IsFibreIntegral n P.aPart W.deg deg' M₀ L (mul (exp W.residualAction) X) Ψ κ :=
  h.of_sub_mem (mul_mem (exp_mem (residualAction_mem W)) hX) hM
    (hasExponent_residualAction hX hXb hX₁)
    (by rw [mul_nil, exp_nil, one_mul, hX₁ [] (by simp)]; simp) hM₀ hL

/-- The same for the exponential of the action. -/
theorem isFibreIntegral_exp_of_sub_mem (hM : IsSymplecticEmbedding n W.deg deg' M)
    (hM₀ : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree deg' x → M₀ x y = 0)
    (hL : ∀ x, M₀ x - M x ∈ L)
    {Ψ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (h : IsFibreIntegral n P.aPart W.deg deg' M L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing)) Ψ κ) :
    IsFibreIntegral n P.aPart W.deg deg' M₀ L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing)) Ψ κ :=
  h.of_sub_mem (exp_mem (residualAction_mem W)) hM hasExponent_exp_residualAction
    (by rw [exp_nil]; simp) hM₀ hL

omit [Fintype ρ'] in
/-- The exponent of a fibre integral along any matrix is the residual action on the lines. -/
theorem actionValue_eq_exponent_of_matrix {m : ℕ} {de : Fin m → ℤ}
    {e : Fin m → Bool × ι × W.Res → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    {g : List ((compositeSpace n P.N ι ρ' P.aPart deg').prod (lineSpace de)).Point → StateRing}
    (hg₂ : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    (hFg : comap (fibreMap n P.aPart W.deg deg' de e M) (exp W.residualAction) =
      mul (exp (seriesQuadratic de q _)) g) (r s : Fin m) :
    actionValue W (e r) (e s) = q r s := by
  have h := (hasExponent_exp_residualAction (W := W)).restrict.apply_lines
    (fun _ => isMarked_of_isLine) (by rw [comap_nil, exp_nil]; simp) hg₂ hFg r s
  rw [comap_pair] at h
  simp only [GradedMap.apply, FieldTheoryResults.BVBFV.fibreMap, List.map_map, Function.comp_def,
    Finset.sum_map_toList] at h
  have h' := (sum_residualAction (e r) (e s) (he r) (he s) 1 1).symm.trans h
  simpa using actionCoeff_injective h'

end QuantisationTheory.BVBFV
