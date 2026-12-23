/-
Properties of the canonical generators of the cohomology of Euclidean spaces relative to the
complement of the origin.
-/
import Canon.AlgebraicTopology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.CrossProduct
import Canon.Lemmas.RelativeCohomology.LineGenerator

/-!
# Properties of the canonical generators

* `AlgebraicTopology.relativeCohomology.lineGenerator_eq_neg_stepClass`: the class `e` of
  `H^1(ℝ, ℝ ∖ 0)` is the opposite of the class of the coboundary `c ∘ ∂` of the cochain `c` with
  value `1` at the positive numbers and `0` at the others.
* `AlgebraicTopology.relativeCohomology.evalPath_lineGenerator`: it takes the value `-1` on the
  paths from negative to positive numbers.
* `AlgebraicTopology.relativeCohomology.existsUnique_eq_smul_lineGenerator`: `H^1(ℝ, ℝ ∖ 0; R)` is
  free on `e`.
* `AlgebraicTopology.relativeCohomology.euclideanGenerator_one`: `e_1` is the pull-back of `e`
  along the coordinate of `ℝ^1`.
* `AlgebraicTopology.relativeCohomology.evalChain_euclideanGenerator_two`: `e_2` takes the value
  `-1` on the square with vertices `(±1, ±1)`: the two signs of `e` cancel, and the sign of the
  product remains.
-/

universe w

namespace AlgebraicTopology

namespace relativeCohomology

variable (R : Type w) [CommRing R]

/-! ### The class of the line -/

/-- The class `e` of `H^1(ℝ, ℝ ∖ 0)` is the opposite of the step class of the line, the class of
the coboundary `c ∘ ∂` of the `0`-cochain `c` with value `1` at the positive numbers and `0` at
the others: it is the class of the signed coboundary `-(c ∘ ∂)` of this cochain. -/
theorem lineGenerator_eq_neg_stepClass :
    lineGenerator R = -stepClass R continuous_id id_ne_zero_of_mem_compl_zero :=
  congrArg Neg.neg (connecting_symm_unitClass_eq_stepClass R)

/-- The class `e` takes the value `-1` on every path from a negative number to a positive
number. -/
theorem evalPath_lineGenerator {x y : ℝ} (hx : x < 0) (hy : 0 < y) (γ : Path x y) :
    evalPath R R ({0}ᶜ : Set ℝ) (ne_of_lt hx) (ne_of_gt hy) γ (lineGenerator R) = -1 := by
  have h := evalPath_stepClass R continuous_id id_ne_zero_of_mem_compl_zero (ne_of_lt hx)
    (ne_of_gt hy) γ
  rw [lineGenerator_eq_neg_stepClass, map_neg, h]
  simp [hy, not_lt.2 hx.le]

/-- `H^0(ℝ ∖ 0, (-∞, 0); R)` is free on the class `u`. -/
theorem existsUnique_eq_smul_puncturedLineUnit
    (c : relativeCohomology R ↥({0}ᶜ : Set ℝ) R negativeHalfLine 0) :
    ∃! r : R, c = r • puncturedLineUnit R := by
  have := pathConnectedSpace_Ioi_zero
  exact existsUnique_eq_smul_map_of_bijective R
    (LinearEquiv.ofBijective _ (bijective_map_positiveHalfLineInclusion R 0)).symm.toLinearMap
    (LinearEquiv.ofBijective _ (bijective_map_positiveHalfLineInclusion R 0)).symm.bijective
    (existsUnique_eq_smul_unitClass R positiveHalfLineInclusion_preimage) c

/-- **`H^1(ℝ, ℝ ∖ 0; R)` is free on `e`**: every class is a multiple of `e`, with a unique
multiplier. -/
theorem existsUnique_eq_smul_lineGenerator (c : relativeCohomology R ℝ R ({0}ᶜ : Set ℝ) 1) :
    ∃! r : R, c = r • lineGenerator R := by
  obtain ⟨r, hr, huniq⟩ := existsUnique_eq_smul_map_of_bijective R _ (bijective_connecting_line R)
    (existsUnique_eq_smul_puncturedLineUnit R) c
  refine ⟨-r, ?_, fun s hs => ?_⟩
  · change c = -r • -connecting R R ({0}ᶜ : Set ℝ) negativeHalfLine 0 (puncturedLineUnit R)
    rw [neg_smul_neg]
    exact hr
  · have hs' : c = -s • connecting R R ({0}ᶜ : Set ℝ) negativeHalfLine 0 (puncturedLineUnit R) := by
      rw [neg_smul, ← smul_neg]
      exact hs
    rw [← huniq (-s) hs', neg_neg]

/-! ### The generators in low dimensions -/

/-- The generator `e_0` is the unit class of the one-point space. -/
theorem euclideanGenerator_zero :
    euclideanGenerator R 0 = unitClass R compl_zero_eq_empty_of_fin_zero :=
  rfl

/-- The generator `e_(n+1)` is `(-1)^n` times the cross product, without sign, of `e_n` and `e`,
read on `ℝ^(n+1)`. -/
theorem euclideanGenerator_succ (n : ℕ) :
    euclideanGenerator R (n + 1) =
      (-1 : R) ^ n • map R R (n + 1) (euclideanSplitLast n) (mapsTo_euclideanSplitLast n)
        (crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
          (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
          (euclideanGenerator R n) (lineGenerator R)) :=
  map_smul _ _ _

/-- The generator `e_1` is the class `e`, read on `ℝ^1` through its coordinate. -/
theorem euclideanGenerator_one :
    euclideanGenerator R 1 =
      map R R 1 (⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ : C(Fin 1 → ℝ, ℝ))
        mapsTo_apply_zero_compl (lineGenerator R) := by
  rw [euclideanGenerator_succ, euclideanGenerator_zero, pow_zero, one_smul,
    crossProduct_unitClass_left R _ _ compl_zero_eq_empty_of_fin_zero,
    map_map R R 1 _ _ _ _ _ mapsTo_apply_zero_compl]
  rfl

/-- The generator `e_1` is the opposite of the step class of the coordinate of `ℝ^1`. -/
theorem euclideanGenerator_one_eq_neg_stepClass :
    euclideanGenerator R 1 =
      -stepClass R (continuous_apply 0) apply_zero_ne_zero_of_mem_compl := by
  rw [euclideanGenerator_one, lineGenerator_eq_neg_stepClass, map_neg]
  exact congrArg Neg.neg (map_stepClass R _ _ continuous_id id_ne_zero_of_mem_compl_zero _ _)

/-- The step class of the coordinate of `ℝ^1` is the opposite of the generator `e_1`. -/
theorem stepClass_apply_zero_eq_neg_euclideanGenerator_one :
    stepClass R (continuous_apply 0) apply_zero_ne_zero_of_mem_compl =
      -euclideanGenerator R 1 := by
  rw [euclideanGenerator_one_eq_neg_stepClass, neg_neg]

/-- **`H^1(ℝ^1, ℝ^1 ∖ 0; R)` is free on `e_1`.** -/
theorem existsUnique_eq_smul_euclideanGenerator_one
    (c : relativeCohomology R (Fin 1 → ℝ) R ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    ∃! r : R, c = r • euclideanGenerator R 1 := by
  rw [euclideanGenerator_one]
  exact existsUnique_eq_smul_map_of_bijective R _ (bijective_map_apply_zero R 1)
    (existsUnique_eq_smul_lineGenerator R) c

/-- **The generator `e_2` takes the value `-1` on the square** with vertices `(±1, ±1)`. -/
theorem evalChain_euclideanGenerator_two :
    evalChain R R (squareChain planeToEuclidean)
      singularChainBoundary_squareChain_planeToEuclidean_mem (euclideanGenerator R (1 + 1)) =
        -1 := by
  have hf' : Continuous ((fun x : Fin 1 → ℝ => x 0) ∘ (Prod.fst : (Fin 1 → ℝ) × ℝ → Fin 1 → ℝ)) :=
    (continuous_apply 0).comp continuous_fst
  have hfA' : ∀ p ∈ (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℝ)) : Set ((Fin 1 → ℝ) × ℝ)),
      ((fun x : Fin 1 → ℝ => x 0) ∘ Prod.fst) p ≠ 0 := fun p hp =>
    apply_zero_ne_zero_of_mem_compl p.1 hp
  have hg' : Continuous (id ∘ (Prod.snd : (Fin 1 → ℝ) × ℝ → ℝ)) := continuous_snd
  have hgB' : ∀ p ∈ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set ((Fin 1 → ℝ) × ℝ)),
      (id ∘ Prod.snd) p ≠ 0 := fun _ hp => hp
  have hz' : singularChainBoundary ((Fin 1 → ℝ) × ℝ) (1 + 1)
      (squareChain ((euclideanSplitLast 1).comp planeToEuclidean)) ∈
      singularChainsIn ((Fin 1 → ℝ) × ℝ) (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℝ))) (1 + 1 - 1) ⊔
        singularChainsIn ((Fin 1 → ℝ) × ℝ) (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (1 + 1 - 1) :=
    singularChainBoundary_squareChain_mem _ (fun p hp h0 => hp (congrFun h0 0)) fun p hp => hp
  rw [euclideanGenerator_succ, euclideanGenerator_one_eq_neg_stepClass,
    lineGenerator_eq_neg_stepClass, pow_one, neg_one_smul, map_neg (evalChain R R _ _), neg_inj]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [crossProduct_stepClass R _ _ (continuous_apply 0) apply_zero_ne_zero_of_mem_compl
      continuous_id id_ne_zero_of_mem_compl_zero hf' hfA' hg' hgB']
  exact (evalChain_map_triadCupProduct_mk (LinearMap.mul R R) _ _ (euclideanSplitLast 1) _ _ _ _
      _ _ hz' fun χ => linearCombination_singularCochainMap_squareChain R _ _ χ).trans
    (linearCombination_cochainCup_stepCochain_squareChain R _ _ _ (fun _ => rfl) fun _ => rfl)

end relativeCohomology

end AlgebraicTopology
