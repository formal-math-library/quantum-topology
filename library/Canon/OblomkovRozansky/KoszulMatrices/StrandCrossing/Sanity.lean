/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KoszulWeights
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord
import Canon.OblomkovRozansky.BraidComplex.Sanity
import Canon.OblomkovRozansky.KoszulMatrices.Sanity
import Canon.OblomkovRozansky.KoszulMatrices.StrandCrossing

/-!
# Tests of the crossings of a braid

* On two strands `C_+` is the value of the Knörrer functor on the matrix printed on p. 67.
* `C_-^(i)` is the twist of `C_+^(i)` by `(-χ_i, χ_{i+1})`, as on p. 68.
* `C_∥` is the unit, and it is `Ind_{i,i+1}(C_∥)` for every `i`.
* `C_-` is the inverse of `C_+`, and any inverse of `C_+` is `C_-`.  This determines the common
  factor with which `T_sc` acts on the two.
* The products of the crossings in two words of the same braid are the same.  Concatenation of words
  is convolution, in this order, and the order matters.
* The closures of `C_+` and `C_-` on two strands are the Koszul complexes `[x₁₁ - x₂₂, 0]^±` of
  p. 20, up to a common character of `T_sc`.  So neither crossing is the other, or the unit.
* The crossings given by their Koszul matrices on `𝒳_2`, or by the predicates of the generators, are
  the same, and so are their products for words.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky
open FurtherNotions.KnorrerMatrix FurtherNotions.OblomkovRozansky

namespace FurtherTheory.StrandCrossingSanity

variable {n : ℕ}

/-- **Two strands.**  The crossing is the value of the Knörrer functor on the factorization of the
matrix printed on p. 67, where `1` has the degree `q³ t`. -/
theorem crossing_two_strands : Nonempty ((homotopyClass 2).obj (strandCrossing (n := 2) 0 true) ≅
    (homotopyClass 2).obj ((degreeShift 3 1).obj
      ((knorrerFunctor 2).obj ((Quotient.functor _).obj reducedCrossing)).as)) := by
  obtain ⟨e⟩ := nonempty_inclusion_all (n := 2) le_rfl
  have f := twistIso (-3) (-1)
    ((knorrerFunctor 2).mapIso (e.app ((Quotient.functor _).obj reducedCrossing)))
  rw [degreeShift_obj]
  rw [strandCrossing, if_pos rfl, degreeShift_obj]
  exact ⟨f⟩

/-- **The matrices.**  The crossing of a letter is the one given by its Koszul matrix on `𝒳_2`. -/
theorem crossing_matrix : ∀ (i : Fin (n - 1)),
    Nonempty ((homotopyClass n).obj (strandCrossing i true) ≅
      (homotopyClass n).obj (positiveCrossingFactorization i)) ∧
    Nonempty ((homotopyClass n).obj (strandCrossing i false) ≅
      (homotopyClass n).obj (negativeCrossingFactorization i)) := fun i =>
  ⟨nonempty_strandCrossing_iso (i, true), nonempty_strandCrossing_iso (i, false)⟩

/-- **The predicates.**  All factorizations with the predicate `IsPositiveCrossing i` are the
crossing of `σ_i`, and those with `IsNegativeCrossing i` the one of its inverse. -/
theorem crossing_predicate : ∀ (i : Fin (n - 1))
    (X : MixedFactorization (configurationSpace n 2) (potential n)),
    (IsPositiveCrossing i X → Nonempty ((homotopyClass n).obj X ≅
      (homotopyClass n).obj (strandCrossing i true))) ∧
    (IsNegativeCrossing i X → Nonempty ((homotopyClass n).obj X ≅
      (homotopyClass n).obj (strandCrossing i false))) := fun i _ =>
  ⟨fun h => (GeneratorsSanity.positive_unique i h
      (isPositiveCrossing_positiveCrossingFactorization i)).elim fun e =>
        (crossing_matrix i).1.map (e ≪≫ ·.symm),
    fun h => (GeneratorsSanity.negative_unique i h
      (isNegativeCrossing_negativeCrossingFactorization i)).elim fun e =>
        (crossing_matrix i).2.map (e ≪≫ ·.symm)⟩

/-- A crossing is the image of a factorization for two strands, where the action of `(λ, μ)` is
multiplied by `(λ μ)⁻¹`. -/
theorem strandCrossing_eq (i : Fin (n - 1)) (s : Bool) : strandCrossing i s =
    (strandImage i (if s then reducedCrossing else (characterTwist
      ((copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1)
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj reducedCrossing)).twist
        (scalingCharacter _ n 2 (-1) (-1)) := by
  rw [strandCrossing, strandImage, degreeShift_obj, degreeShift_obj, twist_twist, neg_zero,
    add_zero, neg_add_rev]

/-- **The twist.**  The crossing of `σ_i⁻¹` is that of `σ_i`, twisted by `(-χ_i, χ_{i+1})`: the
first copy of `B` acts by `χ_i⁻¹` times its action, and the second by `χ_{i+1}` times its action. -/
theorem crossing_twist : ∀ i : Fin (n - 1),
    Nonempty ((homotopyClass n).obj (strandCrossing i false) ≅ (homotopyClass n).obj
      ((characterTwist ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
        (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj (strandCrossing i true))) := by
  intro i
  let ξ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := twistCharacter
    ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))
  have hχ : (fun g => (((copyEntry Unit 0 0)⁻¹ * copyEntry Unit 1 1 :
      EquivGroup Unit 2 2 →* ℂˣ) g : ℂ)) ∈ equivGroupRing unitFunctions 2 2 :=
    mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _)
  obtain ⟨a⟩ := nonempty_strandImage_twist i reducedCrossing hχ (ξ := ξ) fun _ => rfl
  have h := twist_comm (strandImage i reducedCrossing) ξ (scalingCharacter _ n 2 (-1) (-1))
  rw [strandCrossing_eq, strandCrossing_eq]
  exact ⟨twistIso (-1) (-1) a ≪≫ eqToIso (congrArg (homotopyClass n).obj h)⟩

/-- **The unit.**  The empty product `C_∥` is the unit, and with the same action of `T_sc` so is
`Ind_{i,i+1}(C_∥)` for every `i`. -/
theorem crossing_unit :
    Nonempty ((homotopyClass n).obj (crossingProduct (n := n) []) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) ∧
    ∀ (i : Fin (n - 1)) K (β : Root 2 1 → ReducedPoint 2 → ℂ) w,
      KoszulPresentation (fun _ (z : ReducedPoint 2) => z.g.val 1 0) β (weightAction w) K →
      Nonempty ((homotopyClass n).obj ((degreeShift (n * (n - 1)) 0).obj ((knorrerFunctor n).obj
        ((inclusionFunctor (strands_le i)).obj ((Quotient.functor _).obj K))).as) ≅
        (homotopyClass n).obj (crossingProduct (n := n) [])) := by
  have h₀ : Nonempty ((homotopyClass n).obj (crossingProduct (n := n) []) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) := nonempty_crossingProduct_iso []
  refine ⟨h₀, fun i K β w P => ?_⟩
  have h := strands_le i
  let k₀ : Root 2 1 := ⟨0, 0, 1, Fin.zero_lt_one⟩
  have hk₀ (k : Root 2 1) : k = k₀ := Root.ext (Subsingleton.elim _ _)
    ((by decide : ∀ b : Root 2 1, b.row = 0) k) ((by decide : ∀ b : Root 2 1, b.col = 1) k)
  let l := blockRoot h k₀
  have hb := monotone_blockLabel (n := n) i 2
  obtain ⟨z, hz⟩ := exists_lowerG_ne_zero (isWideClosed_outerRoots hb) (a := l) fun hl =>
    mem_outerRoots_blockLabel.1 hl ⟨le_rfl, Nat.lt_succ_self _⟩
  have hz' : z.1 ∈ blockLocus i 2 n := (lowerLocus_outerRoots hb).le z.2
  obtain ⟨K', A, B, w', ⟨e⟩, ⟨P'⟩, h₁, h₂, -⟩ := exists_inclusion_value h P
    (fun _ : Unit => ⟨lowerG l, g_mem_reducedRing _ _⟩) (fun _ => ⟨_, hasWeight_lowerG l⟩)
    (linearIndependent_unique_iff.2 fun hl => hz (congrFun hl ⟨z.1, hz'⟩))
  obtain rfl : A = fun k z => z.g.val k.col k.row := funext fun k => by
    by_cases hk : k ∈ Set.range (blockRoot h)
    · obtain ⟨b, rfl⟩ := hk
      rw [hk₀ b]
      exact h₂ () k₀ fun z => rfl
    · exact h₁ k hk
  obtain ⟨f⟩ := nonempty_unit_value_iso P'
  rw [characterTwist_eq (ξ := scalingCharacter _ n 2 (n * (n - 1)) 0) _ _ fun g => by
    rw [scalingCharacter_char, zpow_zero, mul_one, ← cast_mul_pred, zpow_natCast]
    rfl] at f
  have a := twistIso (-(n * (n - 1))) (-0) ((knorrerFunctor n).mapIso e ≪≫ f)
  rw [twist_twist, neg_add_cancel, neg_zero, zero_add] at a
  rw [degreeShift_obj, neg_zero]
  exact h₀.map fun u => a ≪≫ ((homotopyClass n).mapIso (twistZero _).iso).symm ≪≫ u.symm

/-- The product with `C_∥` changes no factorization. -/
theorem crossing_straightStrands :
    ∀ X : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty ((homotopyClass n).obj (convolutionObj X (crossingProduct [])) ≅
        (homotopyClass n).obj X) ∧
      Nonempty ((homotopyClass n).obj (convolutionObj (crossingProduct []) X) ≅
        (homotopyClass n).obj X) := by
  intro X
  obtain ⟨⟨e⟩, -⟩ := crossing_unit (n := n)
  obtain ⟨l⟩ := (isUnitFactorization_unitMatrixFactorization n).nonempty_leftUnitor
  obtain ⟨r⟩ := (isUnitFactorization_unitMatrixFactorization n).nonempty_rightUnitor
  exact ⟨⟨(convolution n).mapIso ((Iso.refl _).prod e) ≪≫ r.app ((homotopyClass n).obj X)⟩,
    ⟨(convolution n).mapIso (e.prod (Iso.refl _)) ≪≫ l.app ((homotopyClass n).obj X)⟩⟩

/-- **Inverses.**  The two crossings are inverse to each other. -/
theorem crossing_inverse : ∀ (i : Fin (n - 1)) (s : Bool),
    Nonempty ((homotopyClass n).obj (convolutionObj (strandCrossing i s)
      (strandCrossing i (!s))) ≅ (homotopyClass n).obj (unitMatrixFactorization n)) := by
  intro i s
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := crossing_matrix i
  have hU := isUnitFactorization_unitMatrixFactorization n
  have hP := isPositiveCrossing_positiveCrossingFactorization i
  have hN := isNegativeCrossing_negativeCrossingFactorization i
  cases s
  · obtain ⟨u⟩ := nonempty_iso_convolutionObj_negative_positive hU hP hN
    exact ⟨(convolution n).mapIso (b.prod a) ≪≫ u⟩
  · obtain ⟨u⟩ := nonempty_iso_convolutionObj_positive_negative hU hP hN
    exact ⟨(convolution n).mapIso (a.prod b) ≪≫ u⟩

/-- Any inverse of the crossing of a generator is the crossing of its inverse. -/
theorem inverse_any_choice : ∀ (i : Fin (n - 1))
    (Y : MixedFactorization (configurationSpace n 2) (potential n)),
    Nonempty ((homotopyClass n).obj (convolutionObj (strandCrossing i true) Y) ≅
        (homotopyClass n).obj (unitMatrixFactorization n)) →
      Nonempty ((homotopyClass n).obj Y ≅ (homotopyClass n).obj (strandCrossing i false)) := by
  rintro i Y ⟨e⟩
  have hU := isUnitFactorization_unitMatrixFactorization n
  obtain ⟨l⟩ := hU.nonempty_leftUnitor
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  obtain ⟨c⟩ := crossing_inverse i false
  let N := (homotopyClass n).obj (strandCrossing i false)
  exact ⟨(l.app ((homotopyClass n).obj Y)).symm ≪≫
    (convolution n).mapIso (c.symm.prod (Iso.refl _)) ≪≫
    convolutionAssociator N ((homotopyClass n).obj (strandCrossing i true)) _ ≪≫
    (convolution n).mapIso ((Iso.refl N).prod e) ≪≫ r.app N⟩

/-- **Relations.**  The products of the crossings in two words of the same braid are the same. -/
theorem crossing_relations : ∀ v w : List (Fin (n - 1) × Bool),
    BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk w) →
      Nonempty ((homotopyClass n).obj (crossingProduct v) ≅
        (homotopyClass n).obj (crossingProduct w)) := by
  intro v w h
  obtain ⟨a⟩ := nonempty_crossingProduct_iso v
  obtain ⟨b⟩ := nonempty_crossingProduct_iso w
  obtain ⟨c⟩ := nonempty_wordFactorization_congr h
  exact ⟨a ≪≫ c ≪≫ b.symm⟩

/-- **Words.**  The product of the crossings of a word is that of their Koszul matrices on `𝒳_2`.
It is also the product of `braidFactorization`, which ends in a unit. -/
theorem crossing_word : ∀ w : List (Fin (n - 1) × Bool),
    Nonempty ((homotopyClass n).obj (crossingProduct w) ≅
      (homotopyClass n).obj (wordFactorization w)) ∧
    Nonempty ((homotopyClass n).obj (crossingProduct w) ≅
      (homotopyClass n).obj (braidFactorization (crossingProduct []) (strandCrossing · true)
        (strandCrossing · false) w)) := by
  refine fun w => ⟨nonempty_crossingProduct_iso w, ?_⟩
  have h (a : Fin (n - 1) × Bool) : (if a.2 then strandCrossing a.1 true
      else strandCrossing a.1 false) = strandCrossing a.1 a.2 := by
    obtain ⟨i, s⟩ := a
    cases s <;> rfl
  induction w with
  | nil => exact ⟨Iso.refl _⟩
  | cons a w ih =>
    obtain ⟨e⟩ := ih
    have f := (convolution n).mapIso
      ((Iso.refl ((homotopyClass n).obj (strandCrossing a.1 a.2))).prod e)
    rw [braidFactorization, List.foldr_cons, h]
    cases w with
    | nil => exact ⟨(crossing_straightStrands _).1.some.symm ≪≫ f⟩
    | cons b w => exact ⟨f⟩

/-- The product of two words, one after the other, is the product of the two. -/
theorem crossing_append : ∀ v w : List (Fin (n - 1) × Bool),
    Nonempty ((homotopyClass n).obj (crossingProduct (v ++ w)) ≅
      (homotopyClass n).obj (convolutionObj (crossingProduct v) (crossingProduct w))) := by
  intro v w
  obtain ⟨a⟩ := nonempty_crossingProduct_iso (v ++ w)
  obtain ⟨b⟩ := nonempty_wordFactorization_append v w
  obtain ⟨c⟩ := nonempty_crossingProduct_iso v
  obtain ⟨d⟩ := nonempty_crossingProduct_iso w
  exact ⟨a ≪≫ b ≪≫ (convolution n).mapIso (c.symm.prod d.symm)⟩

/-- **Order.**  The crossings of neighbouring strands do not commute. -/
theorem crossing_order :
    IsEmpty ((homotopyClass 3).obj (crossingProduct (n := 3) [(0, true), (1, true)]) ≅
      (homotopyClass 3).obj (crossingProduct (n := 3) [(1, true), (0, true)])) := by
  obtain ⟨a⟩ := nonempty_crossingProduct_iso (n := 3) [(0, true), (1, true)]
  obtain ⟨b⟩ := nonempty_crossingProduct_iso (n := 3) [(1, true), (0, true)]
  exact ⟨fun e => BraidComplexSanity.crossing_order.false (a.symm ≪≫ e ≪≫ b)⟩

/-- The unit is no twist of itself by a character of `T_sc`. -/
theorem unit_scaling {p r : ℤ} (e : (homotopyClass n).obj ((unitMatrixFactorization n).twist
      (scalingCharacter _ n 2 p r)) ≅ (homotopyClass n).obj (unitMatrixFactorization n)) :
    p = 0 ∧ r = 0 := by
  obtain ⟨β, K, w, P, ⟨f⟩⟩ := (Exists.choose_spec (exists_hasUnitMatrix n)).1
  let χ := scalingCharacter unitFunctions n 2 p r
  let ψ := scalingCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 p r
  obtain ⟨g⟩ := nonempty_knorrer_twist χ.regular ψ.regular (fun _ => rfl)
    ((Quotient.functor _).obj ((degreeShift (n * (n - 1)) 0).obj K))
  have h : ((degreeShift (n * (n - 1)) 0).obj K).twist χ =
      (degreeShift (n * (n - 1) - p) (-r)).obj K := by
    rw [degreeShift_obj, degreeShift_obj, twist_twist]
    congr 2 <;> ring
  have h' := OblomkovRozansky.KoszulMatricesSanity.unit_degree (n := n) (β := β)
    (i := n * (n - 1) - p) (j := -r)
    ⟨K, w, P, ⟨eqToIso (by rw [← h]; rfl) ≪≫ g ≪≫ twistIso p r f ≪≫ e⟩⟩
  omega

/-- **The action of `T_sc`.**  The crossings are inverse to each other with no other factor that is
the same for both. -/
theorem crossing_factor : ∀ (i : Fin (n - 1)) (p r : ℤ),
    Nonempty ((homotopyClass n).obj (convolutionObj ((degreeShift p r).obj (strandCrossing i true))
        ((degreeShift p r).obj (strandCrossing i false))) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) → p = 0 ∧ r = 0 := by
  rintro i p r ⟨e⟩
  obtain ⟨c⟩ := crossing_inverse i true
  rw [degreeShift_obj, degreeShift_obj] at e
  have h := unit_scaling ((twistIso _ _ c).symm ≪≫
    ((homotopyClass n).mapIso (convolutionTwist _ _ _ _ _ _).iso).symm ≪≫ e)
  omega

/-- **The closures.**  On two strands the closure of the crossing of `σ` is the Koszul complex
`[x₁₁ - x₂₂, 0]`, and that of `σ⁻¹` is its product with a character of `B`.  Here `(λ, μ)` acts on
both by `λ⁻³ μ⁻¹` times its action there. -/
theorem crossing_closure : ∀ s : Bool,
    Nonempty ((closureFunctor 2).obj ((homotopyClass 2).obj (strandCrossing (n := 2) 0 s)) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueKoszul (-3) (-1) (if s then 0 else 1))) := by
  intro s
  obtain ⟨e⟩ := nonempty_strandCrossing_iso (n := 2) (0, s)
  obtain ⟨f⟩ := nonempty_twist_letter s 0 0
  rw [zero_sub, zero_sub] at f
  exact ⟨(closureFunctor 2).mapIso (e ≪≫ (homotopyClass 2).mapIso (twistZero _).iso) ≪≫ f⟩

/-- On two strands neither crossing is the other, or the unit. -/
theorem crossing_distinct : ∀ s : Bool,
    IsEmpty ((homotopyClass 2).obj (strandCrossing (n := 2) 0 true) ≅
      (homotopyClass 2).obj (strandCrossing (n := 2) 0 false)) ∧
    IsEmpty ((homotopyClass 2).obj (strandCrossing (n := 2) 0 s) ≅
      (homotopyClass 2).obj (unitMatrixFactorization 2)) := by
  refine fun s => ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · obtain ⟨a⟩ := crossing_closure true
    obtain ⟨b⟩ := crossing_closure false
    have h := eigenvalueKoszul_injective (a.symm ≪≫ (closureFunctor 2).mapIso e ≪≫ b)
    norm_num at h
  · obtain ⟨a⟩ := crossing_closure s
    obtain ⟨c⟩ := nonempty_twist_unit 0 0
    have f := c.symm ≪≫ (closureFunctor 2).mapIso
      (e ≪≫ (homotopyClass 2).mapIso (twistZero _).iso).symm ≪≫ a
    have h := (TwoStrands.weight_eq_of_iso TwoStrands.eigenvalueDifference_ne_zero f
      TwoStrands.diagonalTriple_mem (zero_mul _)).1
    rw [TwoStrands.evalAt_diagonalTriple] at h
    exact one_ne_zero h

end FurtherTheory.StrandCrossingSanity

end
