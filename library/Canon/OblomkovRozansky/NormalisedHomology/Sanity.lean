/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Module.GradedModule.DegreeShift
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.UnshiftedCrossings
import Canon.Lemmas.OblomkovRozansky.BraidConjugation
import Canon.Lemmas.OblomkovRozansky.BraidHomologyFinite
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.ReducedWord
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.TwoStrandUnlink
import Canon.OblomkovRozansky.BraidComplex.Sanity
import Canon.OblomkovRozansky.NormalisedHomology

/-!
# Tests of the normalised homology of a braid

* **The shift.**  If the action of a two-dimensional torus is multiplied by a character, its weight
  spaces are shifted by that character; so are the weights in the homology of the closure of a
  factorization.  The shift is that of graded objects.
* **The complex.**  All words of a braid give the same complex.  It is `braidComplex` with another
  action of `T_sc`, and its homology lives on the commuting locus.  On one strand it is the
  structure sheaf.  On two strands those of `1`, `σ` and `σ⁻¹` are Koszul complexes: that of `σ` is
  `[x₁₁ - x₂₂, 0]`, and that of `σ⁻¹` is its product with a character.
* **The reduced space.**  The Knörrer functor takes the product on the reduced space to the
  convolution, and the kernel of this product is `π̄₁₂^* E ⊗ π̄₂₃^* E'` with an action of `B³`.  The
  crossings there satisfy the braid relations, and the complex of a braid is the pullback `j_e^*` of
  their product.
* **The hypercohomology.**  Its parts have finite dimension.  They are those of
  `braidHypercohomology`, and those of the product of the crossings on framed configurations.  A
  class of weight `q^i t^j` is given by sections, on which the torus acts by `λ^i μ^j` if `ℬ` has
  the weight `t`.
* **Its values.**  Straight strands have a class of weight zero, and the unknot has the Poincaré
  series `(1 + a² t) / (1 - q²)`.  Conjugate braids have the same spaces.  A kink of `σ` changes
  nothing; one of `σ⁻¹` raises the exterior power by one and takes two from the weight of `q`.
* **The printed formula** gives the parts of the normalised homology.
* **Isotopy invariance.**  Markov equivalent braids, whose closures are isotopic, have the same
  spaces `𝓗^k` with the action of the torus, and so the same Euler characteristic.
* The unknot, as the braid of one strand, has the Poincaré series `(1 + a² t) / (q⁻¹ - q)`.  The
  braids `σ_1^±1 ⋯ σ_m^±1`, which close to it too, have the same series.
* The class of the straight strands gets the weight `q^n` in the lowest part `𝓗^(1 - n)`.
* The upper index has the parity of `w + n + 1` and lies between `w + 1 - n` and `w + 1 + n`, for
  writhe `w`.
-/

noncomputable section

open Braid OblomkovRozansky CategoryTheory MatrixFactorization DirectSum

namespace FurtherTheory.NormalisedHomologySanity

/-! ### The shift of an action -/

section Action

variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The vectors of weight `λ^i μ^j` of an action of the torus. -/
def weightVectors (ρ : Representation ℂ (ℂˣ × ℂˣ) W) (i : ℤ × ℤ) : Submodule ℂ W :=
  ⨅ g : ℂˣ × ℂˣ, Module.End.eigenspace (ρ g) ((g.1 ^ i.1 * g.2 ^ i.2 : ℂˣ) : ℂ)

/-- The action multiplied by the character `λ^i μ^j`. -/
def shiftedAction (s : ℤ × ℤ) (ρ : Representation ℂ (ℂˣ × ℂˣ) W) :
    Representation ℂ (ℂˣ × ℂˣ) W where
  toFun g := ((g.1 ^ s.1 * g.2 ^ s.2 : ℂˣ) : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, smul_mul_smul_comm, ← Units.val_mul, Prod.fst_mul, Prod.snd_mul, mul_zpow,
      mul_zpow, mul_mul_mul_comm]

end Action

/-- **The shift of an action.**  If the action of a two-dimensional torus is multiplied by a
character, its weight spaces are shifted by that character. -/
theorem characterShift_action : ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (ℂˣ × ℂˣ) W) (s i : ℤ × ℤ),
    characterShift s (fun i => ModuleCat.of ℂ (weightVectors ρ i)) i =
      ModuleCat.of ℂ (weightVectors (shiftedAction s ρ) i) := by
  intro W _ _ ρ s i
  have h : weightVectors ρ (i - s) = weightVectors (shiftedAction s ρ) i := by
    ext v
    simp only [weightVectors, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    refine forall_congr' fun g => ?_
    have e : g.1 ^ i.1 * g.2 ^ i.2 =
        (g.1 ^ s.1 * g.2 ^ s.2) * (g.1 ^ (i - s).1 * g.2 ^ (i - s).2) := by
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, Prod.fst_sub, Prod.snd_sub, add_sub_cancel,
        add_sub_cancel]
    rw [e, Units.val_mul (_ * _) (_ * _), mul_smul]
    exact ⟨fun h => congrArg (((g.1 ^ s.1 * g.2 ^ s.2 : ℂˣ) : ℂ) • ·) h,
      fun h => smul_right_injective W (r := ((g.1 ^ s.1 * g.2 ^ s.2 : ℂˣ) : ℂ)) (Units.ne_zero _) h⟩
  rw [← h]
  rfl

/-- Polynomials in two variables have a monomial in each weight from zero on; shifted by `s`, they
have one in each weight from `s` on. -/
theorem characterShift_monomials : ∀ s i : ℤ × ℤ,
    Nontrivial (characterShift s
      (fun j => if 0 ≤ j then ModuleCat.of ℂ ℂ else ModuleCat.of ℂ PUnit) i) ↔ s ≤ i := by
  intro s i
  refine Iff.trans ?_ (and_congr sub_nonneg sub_nonneg : 0 ≤ i - s ↔ s ≤ i)
  dsimp only [characterShift]
  split_ifs with h
  · exact iff_of_true (inferInstanceAs (Nontrivial ℂ)) h
  · exact iff_of_false (not_nontrivial_iff_subsingleton.2 (inferInstanceAs (Subsingleton PUnit))) h

/-- Shifts add up. -/
theorem characterShift_add : ∀ {M : Type} [AddCommGroup M] (s s' : M) (V : M → ModuleCat.{0} ℂ),
    characterShift s (characterShift s' V) = characterShift (s + s') V ∧
      characterShift 0 V = V := by
  intro M _ s s' V
  exact ⟨funext fun i => congrArg V (sub_sub i s s'), funext fun i => congrArg V (sub_zero i)⟩

open CategoryTheory in
/-- The shift of integral weights is the shift of graded objects, and that of a graded vector
space. -/
theorem characterShift_eq_shift : ∀ (s : ℤ),
    (∀ V : GradedObjectWithShift (1 : ℤ) (ModuleCat.{0} ℂ),
      characterShift s V = (shiftFunctor _ (-s)).obj V) ∧
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (𝒜 : ℤ → Submodule ℂ W),
      characterShift s (fun i => ModuleCat.of ℂ (𝒜 i)) =
        fun i => ModuleCat.of ℂ (Submodule.degreeShift 𝒜 s i) := by
  refine fun s => ⟨fun V => funext fun i => ?_, fun 𝒜 => rfl⟩
  rw [GradedObject.shiftFunctor_obj_apply, smul_eq_mul, mul_one, ← sub_eq_add_neg]
  rfl

/-- **The shift of a factorization.**  If the action of the two scalings on a factorization is
multiplied by the character `λ^p μ^r`, the weights in the homology of its closure are shifted by it;
a weight is the negative of a degree. -/
theorem characterShift_factorization : ∀ {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n))
    (p r : ℤ) (m : ℕ) (i : ℤ × ℤ) (ε : ZMod 2),
    Nonempty (characterShift (p, r) (fun i => ModuleCat.of ℂ
        (((closureComplex X).tensorExteriorDual m).Hypercohomology (-i.1) (-i.2) ε)) i ≃ₗ[ℂ]
      ((closureComplex (X.twist (scalingCharacter _ n 2 p r))).tensorExteriorDual
        m).Hypercohomology (-i.1) (-i.2) ε) := by
  intro n X p r m i ε
  obtain ⟨e⟩ := nonempty_closureHomology_twist X p r m (-(i.1 - p)) (-(i.2 - r)) ε
  rw [show -(i.1 - p) - p = -i.1 by ring, show -(i.2 - r) - r = -i.2 by ring] at e
  exact ⟨e⟩

/-! ### The complex -/

/-- The product of the crossings given by their Koszul matrices, where the scalings act as for
`braidSheafComplex`. -/
abbrev weightedWord {n : ℕ} (v : List (Fin (n - 1) × Bool)) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  (wordFactorization v).twist
    (scalingCharacter _ n 2 (n * (n - 1) + wordExponent v) (wordExponent v))

/-- The complex of a braid is given by the Koszul matrices of its letters too. -/
theorem braidSheafComplex_weighted {n : ℕ} (v : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk v))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj (weightedWord v))) :=
  FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_wordFactorization v

/-- **Any word.**  All words of a braid give the same complex, up to isomorphism in the derived
category. -/
theorem braidSheafComplex_any_word : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)),
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk v))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj ((crossingProduct v).twist
        (scalingCharacter _ n 2 (n * (n - 1) + wordExponent v) (wordExponent v))))) :=
  FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_mk

/-- **The other action.**  In the derived category the complex is `braidComplex`, where the action
of `(λ, μ)` is multiplied by a character. -/
theorem braidSheafComplex_braidComplex : ∀ {n : ℕ} (β : BraidGroup n),
    let w := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    ∃ S P : PeriodicComplex n,
      Nonempty ((stableQuasiIsos n).Q.obj S ≅
        (stableQuasiIsos n).Q.obj (braidComplex β)) ∧
      Nonempty ((stableQuasiIsos n).Q.obj P ≅ (stableQuasiIsos n).Q.obj (braidSheafComplex β)) ∧
      ∃ f : S.carrier ≃ₗ[FreeTriple.functions n] P.carrier,
        (∀ x, f (S.differential x) = P.differential (f x)) ∧
        (∀ x, f (S.sign x) = P.sign (f x)) ∧
        ∀ h x, P.rep h (f x) =
          ((h.2.2.1 ^ (n * (n - 1) + w) * h.2.2.2 ^ w : ℂˣ) : ℂ) • f (S.rep h x) :=
  FurtherNotions.OblomkovRozansky.exists_braidComplex_equiv

/-- **Crossings without a factor.**  The letters are the printed matrices of the crossings, without
their factors `(q t)^∓1`. -/
theorem braidSheafComplex_crossings : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)),
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk v))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj
        ((unshiftedWord 1 1 v).twist (scalingCharacter _ n 2 (n * (n - 1)) 0)))) := by
  intro n v
  obtain ⟨a⟩ := braidSheafComplex_weighted v
  obtain ⟨b⟩ := nonempty_unshiftedWord_iso 1 1 v
  rw [one_mul] at b
  have c := FurtherNotions.OblomkovRozansky.twist_twist (wordFactorization v)
    (wordExponent v) (wordExponent v) (n * (n - 1)) 0
  rw [zero_add] at c
  exact ⟨a ≪≫ (closureFunctor n).mapIso (eqToIso (congrArg _ c.symm) ≪≫
    ((EquivariantFactorization.twistHomotopyFunctor
      (scalingCharacter _ n 2 (n * (n - 1)) 0)).mapIso ((homotopyClass n).mapIso b.iso)).symm)⟩

/-- **The support.**  The homology of the complex lives where `X` and `Y` commute. -/
theorem braidSheafComplex_support : ∀ {n : ℕ} (β : BraidGroup n),
    (braidSheafComplex β).IsSupportedOnCommutingLocus :=
  FurtherNotions.OblomkovRozansky.isSupportedOnCommutingLocus_braidSheafComplex

/-- **One strand.**  The complex of the braid on one strand is the structure sheaf, where the
function `1` has the weight zero. -/
theorem braidSheafComplex_one_strand :
    Nonempty ((stableQuasiIsos 1).Q.obj (braidSheafComplex (1 : BraidGroup 1)) ≅
      (stableQuasiIsos 1).Q.obj (FreeHilbertComplexSanity.structureSheaf 1)) := by
  obtain ⟨a⟩ := braidSheafComplex_weighted ([] : List (Fin (1 - 1) × Bool))
  obtain ⟨b⟩ := BraidComplexSanity.braidComplex_any_word ([] : List (Fin (1 - 1) × Bool))
  obtain ⟨c⟩ := BraidComplexSanity.braidComplex_one_strand
  rw [← map_one (BraidGroup.mk 1)] at c ⊢
  exact ⟨a ≪≫ (closureFunctor 1).mapIso ((homotopyClass 1).mapIso
    (twistZero (unitMatrixFactorization 1)).symm.iso) ≪≫ b.symm ≪≫ c⟩

open FurtherNotions.OblomkovRozansky in
/-- **Two crossing strands.**  The complex of a crossing is `[x₁₁ - x₂₂, 0]`: pairs `(f, g)` of an
even and an odd function, with the differential `((x₁₁ - x₂₂) g, 0)`.  For `σ` the even function `1`
is fixed by the diagonal matrices `d` in `B` and by `T_sc`.  For `σ⁻¹` it is multiplied by the
character `d₂ / d₁ (λ μ)^(-2)`. -/
theorem braidSheafComplex_two_strands :
    let σ : BraidGroup 2 := BraidGroup.σ (0 : Fin 1)
    let Q := (stableQuasiIsos 2).Q
    (Nonempty (Q.obj (braidSheafComplex σ) ≅ Q.obj (eigenvalueKoszul 0 0 0)) ∧
      Nonempty (Q.obj (braidSheafComplex σ⁻¹) ≅ Q.obj (eigenvalueKoszul (-2) (-2) 1))) ∧
      ∀ (a b k : ℤ) (f g : FreeTriple.functions 2) (d : Fin 2 → ℂˣ) (l m : ℂˣ),
        (eigenvalueKoszul a b k).sign (f, g) = (f, -g) ∧
        (∃ e : FreeTriple.functions 2, (∀ p, e.1 p = p.X 0 0 - p.X 1 1) ∧
          (eigenvalueKoszul a b k).differential (f, g) = (e * g, 0)) ∧
        (eigenvalueKoszul a b k).rep (1, fun _ => borelDiag d, l, m) (1, 0) =
          ((l ^ a * m ^ b * (d 1 / d 0) ^ k : ℂˣ) : ℂ) • (1, 0) := by
  obtain ⟨a⟩ := braidSheafComplex_weighted (n := 2) [((0 : Fin 1), false)]
  obtain ⟨b⟩ := nonempty_twist_letter false 1 (-1)
  refine ⟨⟨nonempty_braidSheafComplex_σ, ⟨a ≪≫ b⟩⟩, fun a b k f g d l m =>
    ⟨rfl, ⟨TwoStrands.eigenvalueDifference, fun p => rfl, rfl⟩, ?_⟩⟩
  have hd : ∀ i, OblomkovRozansky.borelEntry i (borelDiag d) = d i := fun i =>
    Units.ext (Matrix.diagonal_apply_eq _ i)
  refine Prod.ext (Subtype.ext (funext fun p => ?_)) ?_
  · show ((TwoStrands.weightCharacter a b k (1, fun _ => borelDiag d, l, m) : ℂˣ) : ℂ) * 1 = _ * 1
    rw [TwoStrands.weightCharacter_apply]
    simp only [hd, div_eq_mul_inv]
  · show (_ : ℂ) • functionRep 2 _ (0 : FreeTriple.functions 2) =
      (_ : ℂ) • (0 : FreeTriple.functions 2)
    rw [map_zero, smul_zero, smul_zero]

open FurtherNotions.OblomkovRozansky in
/-- **Two straight strands.**  Their complex is `[[X, Y]₁₂, 0]`, for the one entry of the commutator
that need not vanish, and `T_sc` fixes the even function `1`. -/
theorem braidSheafComplex_straight_strands :
    Nonempty ((stableQuasiIsos 2).Q.obj (braidSheafComplex (1 : BraidGroup 2)) ≅
        (stableQuasiIsos 2).Q.obj (commutatorKoszul 0 0)) ∧
      ∀ (f g : FreeTriple.functions 2) (l m : ℂˣ),
        (commutatorKoszul 0 0).sign (f, g) = (f, -g) ∧
        (∃ d : FreeTriple.functions 2, (∀ p, d.1 p = (p.X * p.Y - p.Y * p.X) 0 1) ∧
          (commutatorKoszul 0 0).differential (f, g) = (d * g, 0)) ∧
        (commutatorKoszul 0 0).rep (1, 1, l, m) (1, 0) = (1, 0) := by
  obtain ⟨c⟩ := braidSheafComplex_weighted (n := 2) []
  obtain ⟨d⟩ := nonempty_twist_unit 2 0
  rw [← map_one (BraidGroup.mk 2)]
  refine ⟨⟨c ≪≫ d⟩, fun f g l m =>
    ⟨rfl, ⟨TwoStrands.commutatorEntry, TwoStrands.commutatorEntry_apply, rfl⟩, ?_⟩⟩
  refine Prod.ext (Subtype.ext (funext fun p => ?_)) ?_
  · show ((TwoStrands.weightCharacter 0 0 0 (1, 1, l, m) : ℂˣ) : ℂ) * 1 = 1
    rw [TwoStrands.weightCharacter_apply]
    simp
  · show (_ : ℂ) • functionRep 2 _ (0 : FreeTriple.functions 2) = 0
    rw [map_zero, smul_zero]

/-! ### The product of the crossings on the reduced space -/

section Reduced

open FurtherNotions.OblomkovRozansky

/-- The straight strands on the reduced space are a unit of the product. -/
theorem reducedProduct_unit : ∀ {n : ℕ} (E : ReducedCategory n),
    Nonempty (reducedProduct (reducedWord []) E ≅ E) ∧
      Nonempty (reducedProduct E (reducedWord []) ≅ E) :=
  nonempty_reducedProduct_nil

/-- The product of the crossings depends on the braid only: the crossings satisfy the braid
relations, and those of `σ_i` and `σ_i⁻¹` are inverse to each other. -/
theorem reducedWord_congr : ∀ {n : ℕ} (v v' : List (Fin (n - 1) × Bool)),
    BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk v') →
      Nonempty (reducedWord v ≅ reducedWord v') :=
  fun _ _ => nonempty_reducedWord_congr

/-- **The reduced space.**  The complex is `j_e^* (C̄_β)`, the pullback of the product `C̄_β` of the
crossings on the reduced space. -/
theorem braidSheafComplex_reduced : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)),
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk v))) ≅
      (unitRestriction n).obj (reducedWord v)) :=
  nonempty_braidSheafComplex_reducedWord

/-- **Products of braids.**  The complex of `β γ` is `j_e^*` of the product of `C̄_β` and `C̄_γ`,
whose kernel on `𝒳̄_3` is `π̄₁₂^* C̄_β ⊗ π̄₂₃^* C̄_γ` with an action of `B³`. -/
theorem braidSheafComplex_mul : ∀ {n : ℕ} (v w : List (Fin (n - 1) × Bool)),
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex
        (BraidGroup.mk n (FreeGroup.mk v) * BraidGroup.mk n (FreeGroup.mk w))) ≅
      (unitRestriction n).obj (reducedProduct (reducedWord v) (reducedWord w))) ∧
    IsProductOfPullbacks (productKernel (reducedWord v) (reducedWord w)) (reducedWord v).as
      (reducedWord w).as :=
  nonempty_braidSheafComplex_mul

/-- **The hypercohomology of the source.**  The parts of `ℍ^m(β)` are those of the hypercohomology
of `S ⊗ Λ^m ℬ`, for any complex `S` that is `j_e^* (C̄_β)` in the derived category. -/
theorem unshifted_reduced : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)) (S : PeriodicComplex n),
    Nonempty ((stableQuasiIsos n).Q.obj S ≅ (unitRestriction n).obj (reducedWord v)) →
      ∀ (m : ℕ) (ε : ZMod 2) (i : ℤ × ℤ),
        Nonempty (unshiftedHypercohomology (BraidGroup.mk n (FreeGroup.mk v)) m ε i ≃ₗ[ℂ]
          (S.tensorExteriorDual m).Hypercohomology (-i.1) (m - i.2) ε) :=
  fun v _ ⟨s⟩ => nonempty_unshiftedHypercohomology_reducedWord v s

end Reduced

/-! ### The weights of the hypercohomology -/

/-- **The degrees.**  The parts are those of `braidHypercohomology`.  If the writhe is `w`, the
weight `q^i t^j` is the degree `q^(n (n - 1) + w - i) t^(m + w - j)`. -/
theorem unshifted_degrees : ∀ {n : ℕ} (β : BraidGroup n) (m : ℕ) (ε : ZMod 2) (i j : ℤ),
    let w := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    Nonempty (unshiftedHypercohomology β m ε (i, j) ≃ₗ[ℂ]
      braidHypercohomology β m (n * (n - 1) + w - i) (m + w - j) ε) :=
  FurtherNotions.OblomkovRozansky.nonempty_weight_equiv

/-- The part of a given weight is one of a given degree. -/
def toDegree {n : ℕ} {β : BraidGroup n} {m : ℕ} {ε : ZMod 2} {i j a b w : ℤ}
    (hw : Multiplicative.toAdd (BraidGroup.exponentSum n β) = w)
    (ha : n * (n - 1) + w - i = a) (hb : m + w - j = b) :
    unshiftedHypercohomology β m ε (i, j) ≃ₗ[ℂ] braidHypercohomology β m a b ε :=
  Nonempty.some <| by
    subst hw ha hb
    exact unshifted_degrees β m ε i j

/-- The exponent sum of the straight strands is zero. -/
theorem exponentSum_one (n : ℕ) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (1 : BraidGroup n)) = 0 := by
  rw [map_one]; rfl

/-- A kink changes the exponent sum by its sign. -/
theorem exponentSum_kink {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    Multiplicative.toAdd
        (BraidGroup.exponentSum (m + 1 + 1) (BraidComplexSanity.kinkBraid w s)) =
      Multiplicative.toAdd
        (BraidGroup.exponentSum (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk w))) +
        if s then 1 else -1 := by
  unfold BraidComplexSanity.kinkBraid
  rw [BraidGroup.toAdd_exponentSum_mk w]
  refine (BraidGroup.toAdd_exponentSum_mk (n := m + 1 + 1)
    (BraidComplexSanity.kinkWord w s)).trans ?_
  unfold BraidComplexSanity.kinkWord
  cases s <;> simp [List.countP_map, Function.comp_def] <;> ring

/-- **The weight of a section.**  Take a closed even section of `S_β ⊗ Λ^m ℬ` on which `B` acts
trivially, and `T_sc` by the character `λ^p μ^r`.  If it is no boundary near some stable triple, it
is a class of the weight `q^p t^(r + m)`, as `ℬ` has the weight `t`. -/
theorem unshifted_of_section : ∀ {n : ℕ} (β : BraidGroup n) (m : ℕ) (p r : ℤ),
    let P := (braidSheafComplex β).tensorExteriorDual m
    ∀ x : P.carrier, P.differential x = 0 → P.sign x = x →
      (∀ h : EquivGroup Unit n 1, P.rep h x = ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ) • x) →
      (∃ z ∈ stableLocus n, ∀ (f : FreeTriple.functions n) (y : P.carrier),
        (f : FreeTriple n → ℂ) z ≠ 0 → P.differential y ≠ f • x) →
      Nontrivial (unshiftedHypercohomology β m 0 (p, r + m)) := by
  intro n β m p r P x hd hs hrep hp
  refine BraidComplexSanity.nontrivial_of_cycle P hd hs (fun h => ?_) hp
  rw [hrep, neg_neg, show -((m : ℤ) - (r + m)) = r by ring]
  push_cast
  rfl

/-- **The action.**  A class of weight `q^i t^j` is given by sections over the intersections of
charts that are fixed by the unipotent part of `B`.  On those over a single chart the torus of `B`
acts trivially, and `T_sc` by the character `λ^i μ^(j - m)`, or `λ^i μ^j` if `ℬ` has the weight
`t`. -/
theorem unshifted_action : ∀ {n : ℕ} (β : BraidGroup n) (m : ℕ) (ε : ZMod 2) (i j : ℤ)
    (z : unshiftedHypercohomology β m ε (i, j)),
    let P := (braidSheafComplex β).tensorExteriorDual m
    ∃ c : P.hyperCycles (-i) (m - j) ε, Submodule.Quotient.mk c = z ∧
      (∀ J a s, P.localRep J (rootSubgroup a s) ((c : P.Cochain) J ∅) = (c : P.Cochain) J ∅) ∧
      ∀ w (s : StrongGroup Unit n 1),
        ((s.2.2.2 ^ (m : ℤ) : ℂˣ) : ℂ) •
            P.localRep {w} (strongIncl Unit n 1 s) ((c : P.Cochain) {w} ∅) =
          ((s.2.2.1 ^ i * s.2.2.2 ^ j : ℂˣ) : ℂ) • (c : P.Cochain) {w} ∅ := by
  intro n β m ε i j z P
  obtain ⟨c, hc, -, hr⟩ := FreeHilbertCohomologySanity.classes_invariant n P _ _ ε z
  refine ⟨c, hc, hr, fun w s => ?_⟩
  have h := (c.2.1 {w} ∅).2.2 s
  rw [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul,
    Finset.card_singleton, neg_neg, Nat.cast_one, sub_self, zero_sub] at h
  rw [h, smul_smul]
  refine congrArg (· • _) ?_
  push_cast
  rw [mul_left_comm, ← zpow_add₀ (Units.ne_zero _)]
  exact congrArg (fun b => (s.2.2.1 : ℂ) ^ i * (s.2.2.2 : ℂ) ^ b) (by ring)

/-- **Straight strands** have a class of weight zero. -/
theorem straight_strands : ∀ n : ℕ,
    Nontrivial (unshiftedHypercohomology (1 : BraidGroup n) 0 0 0) := by
  intro n
  have h : (n : ℤ) * (n - 1) = 2 * (lowerCount n : ℤ) := by
    have h2 : 2 * lowerCount n = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rcases n with _ | n
    · simp [lowerCount]
    · have h3 : (2 * lowerCount (n + 1) : ℤ) = ((n + 1 : ℕ) : ℤ) * n := by exact_mod_cast h2
      rw [h3]; push_cast; ring
  have := BraidComplexSanity.trivial_braid_class n
  exact (toDegree (exponentSum_one n) (by rw [h]; ring : _ = 2 * (lowerCount n : ℤ))
    (by norm_num : _ = (0 : ℤ))).toEquiv.nontrivial

/-- The unknot has only even classes, of even weights of `q` from zero on, in `ℍ^0` and `ℍ^1`. -/
theorem nontrivial_unshifted_unknot (m : ℕ) (ε : ZMod 2) (i j : ℤ)
    (h : Nontrivial (unshiftedHypercohomology (1 : BraidGroup 1) m ε (i, j))) :
    m ≤ 1 ∧ ε = 0 ∧ (Even i ∧ 0 ≤ i) ∧ j = m := by
  by_contra hc
  have f := toDegree (m := m) (ε := ε) (i := i) (j := j) (exponentSum_one 1)
    (by norm_num : _ = -i) (by ring : _ = m - j)
  refine not_nontrivial_iff_subsingleton.2
    (BraidComplexSanity.unknot_other_degrees m (-i) (m - j) ε ?_) f.symm.toEquiv.nontrivial
  by_contra hn
  push Not at hn
  obtain ⟨hm, hj, hε, hi, hi'⟩ := hn
  rw [Int.not_odd_iff_even, even_neg] at hi
  exact hc ⟨hm, (by decide : ∀ ε : ZMod 2, ε ≠ 1 → ε = 0) ε hε, ⟨hi, by omega⟩, by omega⟩

/-- **The unknot** has one class in each of these weights. -/
theorem unshifted_unknot : ∀ (m : ℕ) (ε : ZMod 2) (i j : ℤ),
    Module.finrank ℂ (unshiftedHypercohomology (1 : BraidGroup 1) m ε (i, j)) =
      if m ≤ 1 ∧ ε = 0 ∧ (Even i ∧ 0 ≤ i) ∧ j = m then 1 else 0 := by
  intro m ε i j
  split_ifs with hc
  · obtain ⟨hm, rfl, ⟨⟨r, rfl⟩, hr⟩, rfl⟩ := hc
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
    exact (toDegree (exponentSum_one 1) (by omega : _ = -2 * (r : ℤ))
      (by ring : _ = (0 : ℤ))).finrank_eq.trans (BraidComplexSanity.unknot_line hm r)
  · have := not_nontrivial_iff_subsingleton.1 fun h => hc (nontrivial_unshifted_unknot m ε i j h)
    exact Module.finrank_zero_of_subsingleton

/-- **The unlink of two circles** has in the weight `q^(2 d) t^m` of `ℍ^m` the dimension
`(2 choose m) (d + 1)`, and no other classes. -/
theorem unshifted_unlink : ∀ (m : ℕ) (ε : ZMod 2) (i j : ℤ),
    Module.finrank ℂ (unshiftedHypercohomology (1 : BraidGroup 2) m ε (i, j)) =
      if ε = 0 ∧ j = m ∧ Even i ∧ 0 ≤ i then Nat.choose 2 m * (i.toNat / 2 + 1) else 0 := by
  intro m ε i j
  split_ifs with h
  · obtain ⟨rfl, rfl, ⟨d, rfl⟩, hd⟩ := h
    lift d to ℕ using by omega
    rw [← two_mul, FurtherNotions.OblomkovRozansky.finrank_unlink]
    congr 2
    omega
  · have := FurtherNotions.OblomkovRozansky.subsingleton_unlink (m := m) (ε := ε) (i := i) (j := j)
      fun ⟨h1, h2, d, h3⟩ => h ⟨h1, h2, ⟨d, by omega⟩, by omega⟩
    exact Module.finrank_zero_of_subsingleton

/-- **The Markov move.**  A kink of `σ_i` changes nothing.  A kink of `σ_i⁻¹` raises the exterior
power by one, takes two from the weight of `q` and moves the parity. -/
theorem unshifted_markov : ∀ {m : ℕ} (v : List (Fin (m + 1 - 1) × Bool)) (ε : ZMod 2) (i j : ℤ),
    let β := BraidGroup.mk (m + 1) (FreeGroup.mk v)
    (∀ k, Nonempty (unshiftedHypercohomology (BraidComplexSanity.kinkBraid v true) k ε (i, j) ≃ₗ[ℂ]
      unshiftedHypercohomology β k ε (i, j))) ∧
    (∀ k, Nonempty (unshiftedHypercohomology (BraidComplexSanity.kinkBraid v false) (k + 1) (ε + 1)
      (i - 2, j) ≃ₗ[ℂ] unshiftedHypercohomology β k ε (i, j))) ∧
    Subsingleton (unshiftedHypercohomology (BraidComplexSanity.kinkBraid v false) 0 ε (i, j)) := by
  intro m v ε i j β
  have h1 := exponentSum_kink v true
  have h2 := exponentSum_kink v false
  generalize hw : Multiplicative.toAdd
    (BraidGroup.exponentSum (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk v))) = w at h1 h2
  rw [if_pos rfl] at h1
  rw [if_neg Bool.false_ne_true] at h2
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · obtain ⟨f⟩ := BraidComplexSanity.positive_kink v k
      ((m + 1 : ℕ) * (((m + 1 : ℕ) : ℤ) - 1) + w - i) (k + w - j) ε
    exact ⟨((toDegree h1 (by push_cast; ring) (by ring)).trans f).trans (toDegree hw rfl rfl).symm⟩
  · obtain ⟨f⟩ := BraidComplexSanity.negative_kink v k
      ((m + 1 : ℕ) * (((m + 1 : ℕ) : ℤ) - 1) + w - i) (k + w - j) ε
    exact ⟨((toDegree h2 (by push_cast; ring) (by push_cast; ring)).trans f).trans
      (toDegree hw rfl rfl).symm⟩
  · have := BraidComplexSanity.negative_kink_zero v
      (((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) + (w + -1) - i)
      ((0 : ℕ) + (w + -1) - j) ε
    exact (toDegree h2 rfl rfl).toEquiv.subsingleton

/-- The braids `σ_1 ⋯ σ_m` and `σ_1⁻¹ ⋯ σ_m⁻¹` close to the unknot too.  The first one has its
classes, and the second one has them in `ℍ^m` and `ℍ^(m + 1)`, with `2 m` taken from the weight of
`q`. -/
theorem unshifted_torus : ∀ (m k : ℕ) (ε : ZMod 2) (i j : ℤ),
    Nonempty (unshiftedHypercohomology (BraidComplexSanity.torusBraid true m) k ε (i, j) ≃ₗ[ℂ]
      unshiftedHypercohomology (1 : BraidGroup 1) k ε (i, j)) ∧
    Nonempty (unshiftedHypercohomology (BraidComplexSanity.torusBraid false m) (k + m) (ε + m)
      (i - 2 * m, j) ≃ₗ[ℂ] unshiftedHypercohomology (1 : BraidGroup 1) k ε (i, j)) ∧
    ∀ l < m, Subsingleton
      (unshiftedHypercohomology (BraidComplexSanity.torusBraid false m) l ε (i, j)) := by
  intro m
  induction m with
  | zero =>
    intro k ε i j
    refine ⟨⟨LinearEquiv.refl ℂ _⟩, ?_, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    rw [Nat.cast_zero, Nat.cast_zero, add_zero ε, mul_zero, sub_zero]
    exact ⟨LinearEquiv.refl ℂ _⟩
  | succ m ih =>
    intro k ε i j
    refine ⟨⟨((unshifted_markov (BraidComplexSanity.torusWord true m) ε i j).1 k).some.trans
      (ih k ε i j).1.some⟩, ?_, fun l hl => ?_⟩
    · rw [BraidComplexSanity.torusBraid_succ, ← add_assoc, Nat.cast_succ, Nat.cast_succ,
        ← add_assoc, mul_add, mul_one, ← sub_sub]
      exact ⟨((unshifted_markov (BraidComplexSanity.torusWord false m) (ε + m) (i - 2 * m) j).2.1
        (k + m)).some.trans (ih k ε i j).2.1.some⟩
    · rcases l with _ | l
      · exact (unshifted_markov (BraidComplexSanity.torusWord false m) ε i j).2.2
      · have e := ((unshifted_markov (BraidComplexSanity.torusWord false m) (ε - 1) (i + 2) j).2.1
          l).some
        rw [sub_add_cancel, add_sub_cancel_right] at e
        exact @Equiv.subsingleton _ _ e.toEquiv
          ((ih 0 (ε - 1) (i + 2) j).2.2 l (Nat.lt_of_succ_lt_succ hl))

/-- The lowest weights of `q` on two strands, and the next one for `σ`. -/
theorem crossing_lines :
    let σ : BraidGroup 2 := BraidGroup.σ (0 : Fin 1)
    Nontrivial (unshiftedHypercohomology σ⁻¹ 1 1 (-2, 0)) ∧
      Nontrivial (unshiftedHypercohomology σ 0 0 (0, 0)) ∧
        Nontrivial (unshiftedHypercohomology σ 0 0 (2, 0)) := by
  have h : Nontrivial (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹ 1 3 0 1) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0)
      (by simpa using BraidComplexSanity.inverse_generator_line 0 0)
  have h' : ∀ j : ℕ, Nontrivial
      (braidHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1)) 0 (3 - 2 * j) 1 0) := fun j =>
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0)
      (by simpa using BraidComplexSanity.generator_line 0 j)
  have h'' : ∀ j : ℕ, Nontrivial
      (unshiftedHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1)) 0 0 (2 * j, 0)) := fun j =>
    have := h' j
    (toDegree (a := 3 - 2 * j) (b := 1) (BraidGroup.toAdd_exponentSum_σ _)
      (by push_cast; ring) rfl).toEquiv.nontrivial
  exact ⟨(toDegree (a := 3) (b := 0) (BraidGroup.toAdd_exponentSum_σ_inv _)
    rfl rfl).toEquiv.nontrivial, by simpa using h'' 0, by simpa using h'' 1⟩

/-- On two strands `S_σ⁻¹ ⊗ ℬ` has a class of degree `q^2 t`, and `S_σ` one of degree `q^(-2)`.  The
weights of `q` are even, from `-2` on for `σ⁻¹` and from zero on for `σ`, and those of `t` are given
by the exterior power. -/
theorem unshifted_crossing :
    let σ : BraidGroup 2 := BraidGroup.σ (0 : Fin 1)
    (Nontrivial (((braidSheafComplex σ⁻¹).tensorExteriorDual 1).Hypercohomology 2 1 1) ∧
      Nontrivial (((braidSheafComplex σ).tensorExteriorDual 0).Hypercohomology (-2) 0 0)) ∧
    ∀ (m : ℕ) (ε : ZMod 2) (i j : ℤ),
      (Nontrivial (unshiftedHypercohomology σ⁻¹ m ε (i, j)) →
        (m = 1 ∨ m = 2) ∧ ε = 1 ∧ (Even i ∧ -2 ≤ i) ∧ j + 1 = m) ∧
      (Nontrivial (unshiftedHypercohomology σ m ε (i, j)) →
        m ≤ 1 ∧ ε = 0 ∧ (Even i ∧ 0 ≤ i) ∧ j = m) := by
  refine ⟨⟨crossing_lines.1, crossing_lines.2.2⟩, fun m ε i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases m with _ | m
    · exact absurd ((unshifted_torus 1 0 ε i j).2.2 0 one_pos) (not_subsingleton_iff_nontrivial.2 h)
    · have e := (unshifted_torus 1 m (ε - (1 : ℕ)) (i + 2) j).2.1.some
      rw [sub_add_cancel, show i + 2 - 2 * (1 : ℕ) = i by push_cast; ring] at e
      obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ :=
        nontrivial_unshifted_unknot _ _ _ _ (@Equiv.nontrivial _ _ e.symm.toEquiv h)
      exact ⟨by omega, by simpa [sub_eq_zero] using h2,
        ⟨by simpa using h3.sub even_two, by omega⟩, by omega⟩
  · exact nontrivial_unshifted_unknot _ _ _ _
      (@Equiv.nontrivial _ _ (unshifted_torus 1 m ε i j).1.some.symm.toEquiv h)

/-- The spaces are zero above the number of strands. -/
theorem unshifted_above_rank : ∀ {n : ℕ} (β : BraidGroup n) (m : ℕ) (ε : ZMod 2) (i : ℤ × ℤ),
    n < m → Subsingleton (unshiftedHypercohomology β m ε i) :=
  fun β _ ε _ h => BraidComplexSanity.subsingleton_above_rank (braidSheafComplex β) h _ _ ε

/-- Conjugate braids have the same spaces. -/
theorem unshifted_conj : ∀ {n : ℕ} (β γ : BraidGroup n) (m : ℕ) (ε : ZMod 2) (i : ℤ × ℤ),
    Nonempty (unshiftedHypercohomology β m ε i ≃ₗ[ℂ]
      unshiftedHypercohomology (γ * β * γ⁻¹) m ε i) := by
  intro n β γ m ε i
  rcases Nat.lt_or_ge n m with hm | hm
  · have := unshifted_above_rank β m ε i hm
    have := unshifted_above_rank (γ * β * γ⁻¹) m ε i hm
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have he := congrArg Multiplicative.toAdd (OblomkovRozansky.exponentSum_conj β γ)
    obtain ⟨f⟩ := BraidComplexSanity.homology_conjugate β γ m hm
      (n * (n - 1) + Multiplicative.toAdd (BraidGroup.exponentSum n β) - i.1)
      (m + Multiplicative.toAdd (BraidGroup.exponentSum n β) - i.2) ε
    exact ⟨((toDegree rfl rfl rfl).trans f).trans (toDegree he rfl rfl).symm⟩

/-- Conjugation by the half twist turns the strands of a word around. -/
theorem garside_conj (n : ℕ) (v : List (Fin (n - 1) × Bool)) :
    (garside n)⁻¹ * BraidGroup.mk n (FreeGroup.mk v) * garside n =
      BraidGroup.mk n (FreeGroup.mk (v.map fun x => (x.1.rev, x.2))) := by
  have h : (MulAut.conj (garside n)⁻¹).toMonoidHom.comp (BraidGroup.mk n) =
      (BraidGroup.mk n).comp (FreeGroup.map Fin.rev) := by
    ext i
    simpa [MulAut.conj_apply] using garside_inv_mul_σ_mul_garside i
  simpa [MulAut.conj_apply, FreeGroup.map.mk] using DFunLike.congr_fun h (FreeGroup.mk v)

/-- **The Markov move, as it is printed.**  A braid `β'` is put on the last strands, next to a new
first one, and followed by a crossing of the first two strands. -/
theorem unshifted_markov_first : ∀ {m : ℕ} (v : List (Fin m × Bool)) (ε : ZMod 2) (i j : ℤ),
    let β' : BraidGroup (m + 1) := BraidGroup.mk (m + 1) (FreeGroup.mk v)
    let β : BraidGroup (m + 2) :=
      BraidGroup.mk (m + 2) (FreeGroup.mk (v.map fun x => (x.1.succ, x.2)))
    let σ : BraidGroup (m + 2) := BraidGroup.σ (0 : Fin (m + 1))
    (∀ k, Nonempty (unshiftedHypercohomology (β * σ) k ε (i, j) ≃ₗ[ℂ]
      unshiftedHypercohomology β' k ε (i, j))) ∧
    (∀ k, Nonempty (unshiftedHypercohomology (β * σ⁻¹) (k + 1) (ε + 1) (i - 2, j) ≃ₗ[ℂ]
      unshiftedHypercohomology β' k ε (i, j))) ∧
    Subsingleton (unshiftedHypercohomology (β * σ⁻¹) 0 ε (i, j)) := by
  intro m v ε i j β' β σ
  let u : List (Fin (m + 1 - 1) × Bool) := v.map fun x => (x.1.rev, x.2)
  have hu : BraidGroup.mk (m + 1) (FreeGroup.mk u) =
      (garside (m + 1))⁻¹ * β' * (garside (m + 1))⁻¹⁻¹ := by
    rw [inv_inv]
    exact (garside_conj (m + 1) v).symm
  have hk : ∀ s : Bool, BraidComplexSanity.kinkBraid u s =
      (garside (m + 2))⁻¹ * (β * if s then σ else σ⁻¹) * (garside (m + 2))⁻¹⁻¹ := fun s => by
    have e : (β * if s then σ else σ⁻¹) = BraidGroup.mk (m + 2)
        (FreeGroup.mk (v.map (fun x => (x.1.succ, x.2)) ++ [((0 : Fin (m + 1)), s)])) := by
      rw [← FreeGroup.mul_mk, map_mul]
      cases s <;> rfl
    rw [inv_inv, e]
    refine Eq.trans ?_ (garside_conj (m + 2) _).symm
    refine congrArg (fun l => BraidGroup.mk (m + 2) (FreeGroup.mk l)) ?_
    simp only [BraidComplexSanity.kinkWord, u, List.map_append, List.map_map, List.map_cons,
      List.map_nil]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => Prod.ext (Fin.ext ?_) rfl) ?_
    · simp [Fin.rev]
    · simp [Fin.ext_iff]
  obtain ⟨h1, h2, h3⟩ := unshifted_markov u ε i j
  have c := fun k => (unshifted_conj β' (garside (m + 1))⁻¹ k ε (i, j)).some
  have d := fun (s : Bool) k ε i =>
    (unshifted_conj (β * if s then σ else σ⁻¹) (garside (m + 2))⁻¹ k ε i).some
  rw [hk] at h1 h2 h3
  rw [hu] at h1 h2
  exact ⟨fun k => ⟨((d true k ε _).trans (h1 k).some).trans (c k).symm⟩,
    fun k => ⟨((d false (k + 1) (ε + 1) _).trans (h2 k).some).trans (c k).symm⟩,
    (d false 0 ε _).toEquiv.subsingleton⟩

/-- **Framed configurations.**  The spaces are those of the product of the crossings, with the
exterior powers of `ℬ`, on the framed points with `g₁ = g₂ = 1` and `Y₁ = Y₂`, where `X` is any
matrix. -/
theorem unshifted_on_configurations : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)) (m : ℕ) (ε : ZMod 2)
    (i j : ℤ),
    Nonempty (unshiftedHypercohomology (BraidGroup.mk n (FreeGroup.mk v)) m ε (i, j) ≃ₗ[ℂ]
      ((gaugeObj (exteriorTwist m (wordFactorization v)) isNarrowClosed_univ
        isWideClosed_empty).cechModule (diagonalCover n)).Homology Finset.univ
          (cochainDegree n 1 (n * (n - 1) + wordExponent v - i) (m + wordExponent v - j) ε)) := by
  intro n v m ε i j
  obtain ⟨e⟩ := BraidComplexSanity.homology_on_diagonal_section v m
    (n * (n - 1) + wordExponent v - i) (m + wordExponent v - j) ε
  exact ⟨(toDegree rfl rfl rfl).trans e⟩

/-- **Crossings without a factor.**  The spaces are those of the closure of the printed matrices of
the crossings, without their factors `(q t)^∓1`, in the degrees counted down from `n (n - 1)` for
`q` and from `m` for `t`. -/
theorem unshifted_crossings : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)) (m : ℕ) (ε : ZMod 2)
    (i j : ℤ),
    Nonempty (unshiftedHypercohomology (BraidGroup.mk n (FreeGroup.mk v)) m ε (i, j) ≃ₗ[ℂ]
      ((closureComplex (unshiftedWord 1 1 v)).tensorExteriorDual m).Hypercohomology
        (n * (n - 1) - i) (m - j) ε) := by
  intro n v m ε i j
  obtain ⟨e⟩ := nonempty_unshiftedWord 1 1 v m (n * (n - 1) - i + wordExponent v)
    (m - j + wordExponent v) ε
  rw [one_mul, add_sub_cancel_right, add_sub_cancel_right] at e
  exact ⟨(toDegree rfl (by ring) (by ring)).trans e.symm⟩

/-- **Finiteness.**  The vectors of one weight form a space of finite dimension. -/
theorem unshifted_finite : ∀ {n : ℕ} (β : BraidGroup n) (m : ℕ) (ε : ZMod 2) (i : ℤ × ℤ),
    FiniteDimensional ℂ (unshiftedHypercohomology β m ε i) := by
  intro n β m ε i
  obtain ⟨v, rfl⟩ := exists_braidWord β
  have hU := isUnitFactorization_unitMatrixFactorization n
  have hP := isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := isNegativeCrossing_negativeCrossingFactorization (n := n)
  have := finiteDimensional_braidHomology _ _ _ hU hP hN v m
  obtain ⟨a⟩ := BraidComplexSanity.homology_of_word hU hP hN v m
    (n * (n - 1) + wordExponent v - i.1) (m + wordExponent v - i.2) ε
  exact ((toDegree rfl rfl rfl).trans a).symm.finiteDimensional

/-! ### The normalised homology -/

/-- **The printed formula.**  For writhe `w`, the part of upper index `2 m + w - n + 1` is that of
`ℍ^m`, with the weight of `q` raised by `n - w`. -/
theorem eq_power {n : ℕ} {β : BraidGroup n} {k i j a w : ℤ} {ε : ZMod 2} (m : ℕ)
    (hw : Multiplicative.toAdd (BraidGroup.exponentSum n β) = w)
    (hk : k - w + n - 1 = 2 * m) (ha : i - (-w + n) = a) :
    normalisedBraidHomology β k i j ε = weightRep i j (unshiftedHypercohomology β m ε (a, j)) := by
  subst hw ha
  unfold normalisedBraidHomology
  dsimp only
  rw [if_pos ⟨⟨m, by omega⟩, by omega⟩,
    show ((k - Multiplicative.toAdd (BraidGroup.exponentSum n β) + n - 1) / 2).toNat = m by omega]
  exact congrArg (fun x => weightRep i j (unshiftedHypercohomology β m ε x))
    (Prod.ext rfl (sub_zero j))

/-- A part outside those of `ℍ^0, …, ℍ^n` is zero. -/
theorem subsingleton_of_outside {n : ℕ} {β : BraidGroup n} {k i j w : ℤ} {ε : ZMod 2}
    (hw : Multiplicative.toAdd (BraidGroup.exponentSum n β) = w)
    (h : ∀ m : ℕ, m ≤ n → k - w + n - 1 ≠ 2 * m) :
    Subsingleton (normalisedBraidHomology β k i j ε) := by
  subst hw
  by_cases hm : ∃ m : ℕ, k - Multiplicative.toAdd (BraidGroup.exponentSum n β) + n - 1 = 2 * m
  · obtain ⟨m, hm⟩ := hm
    rw [eq_power m rfl hm rfl]
    exact unshifted_above_rank β m ε _ (lt_of_not_ge fun hn => h m hn hm)
  · unfold normalisedBraidHomology
    dsimp only
    rw [if_neg fun hc => hm ?_]
    · exact inferInstanceAs (Subsingleton PUnit)
    · obtain ⟨⟨r, hr⟩, h₀⟩ := hc
      exact ⟨r.toNat, by omega⟩

/-- For writhe `w` the upper index has the parity of `w + n + 1` and lies between `w + 1 - n` and
`w + 1 + n`. -/
theorem index_range : ∀ (n : ℕ) (β : BraidGroup n) (k i j : ℤ) (ε : ZMod 2),
    let w := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    (Even (k + w + n) ∨ k < w + 1 - n ∨ w + 1 + n < k) →
      Subsingleton (normalisedBraidHomology β k i j ε) := by
  intro n β k i j ε w h
  refine subsingleton_of_outside rfl fun m hm => ?_
  rcases h with ⟨s, hs⟩ | h | h <;> omega

/-- The torus of the two scalings. -/
abbrev Torus : Type := ℂˣ × ℂˣ

/-- The action on the part of weight `q^i t^j`. -/
theorem normalised_apply {n : ℕ} {β : BraidGroup n} {k i j : ℤ} {ε : ZMod 2} (g : Torus)
    (v : normalisedBraidHomology β k i j ε) :
    (normalisedBraidHomology β k i j ε).ρ g v = (g.1 ^ i * g.2 ^ j) • v :=
  rfl

/-- The action of the torus on `𝓗^k(β)`, the sum of its parts. -/
def normalisedAction {n : ℕ} (β : BraidGroup n) (k : ℤ) :
    Representation ℂ Torus
      (⨁ x : ℤ × ℤ × ZMod 2, normalisedBraidHomology β k x.1 x.2.1 x.2.2) :=
  .directSum fun x => (normalisedBraidHomology β k x.1 x.2.1 x.2.2).ρ

/-! ### Isotopy invariance -/

/-- Isomorphic spaces of the same weight are isomorphic representations. -/
theorem nonempty_equiv_of_weight {a b : ℤ} {V V' : ModuleCat.{0} ℂ} (h : Nonempty (V ≃ₗ[ℂ] V')) :
    Nonempty ((weightRep a b V).ρ.Equiv (weightRep a b V').ρ) :=
  ⟨.mk h.some fun g => LinearMap.ext fun v =>
    h.some.toLinearMap.map_smul_of_tower (g.1 ^ a * g.2 ^ b) v⟩

/-- Sums of representations are isomorphic if their parts are, in another order. -/
theorem nonempty_equiv_directSum {ι : Type} {V W : ι → Rep.{0} ℂ Torus} (σ : ι ≃ ι)
    (h : ∀ x, Nonempty ((V (σ x)).ρ.Equiv (W x).ρ)) :
    Nonempty ((Representation.directSum fun x => (V x).ρ).Equiv
      (Representation.directSum fun x => (W x).ρ)) := by
  let f := fun x => (h x).some
  refine ⟨.mk ((lequivCongrLeft ℂ σ.symm).trans
    (DFinsupp.mapRange.linearEquiv fun x => (f x).toLinearEquiv)) fun g => ?_⟩
  refine LinearMap.ext fun v => DFinsupp.ext fun x => ?_
  exact LinearMap.congr_fun ((f x).isIntertwining' g) (v (σ x))

/-- Conjugate braids have isomorphic parts. -/
theorem conj_part {n : ℕ} (β γ : BraidGroup n) (k i j : ℤ) (ε : ZMod 2) :
    Nonempty ((normalisedBraidHomology β k i j ε).ρ.Equiv
      (normalisedBraidHomology (γ * β * γ⁻¹) k i j ε).ρ) := by
  have hw := congrArg Multiplicative.toAdd (OblomkovRozansky.exponentSum_conj β γ)
  by_cases h : ∃ m : ℕ,
      k - Multiplicative.toAdd (BraidGroup.exponentSum n β) + n - 1 = 2 * m
  · obtain ⟨m, hm⟩ := h
    rw [eq_power m rfl hm rfl, eq_power m hw hm rfl]
    exact nonempty_equiv_of_weight (unshifted_conj β γ m ε _)
  · have h1 : Subsingleton (normalisedBraidHomology β k i j ε) :=
      subsingleton_of_outside rfl fun m _ hm => h ⟨m, hm⟩
    have h2 : Subsingleton (normalisedBraidHomology (γ * β * γ⁻¹) k i j ε) :=
      subsingleton_of_outside hw fun m _ hm => h ⟨m, hm⟩
    exact ⟨.mk (LinearEquiv.ofSubsingleton _ _) fun g => LinearMap.ext fun v => h2.elim _ _⟩

/-- A kink keeps the index and the action; that of `σ⁻¹` moves the parity. -/
theorem kink_part {m : ℕ} (v : List (Fin (m + 1 - 1) × Bool)) (s : Bool) (k i j : ℤ) (ε : ZMod 2) :
    Nonempty ((normalisedBraidHomology (BraidComplexSanity.kinkBraid v s) k i j
        (ε + if s then 0 else 1)).ρ.Equiv
      (normalisedBraidHomology (BraidGroup.mk (m + 1) (FreeGroup.mk v)) k i j ε).ρ) := by
  have hk := exponentSum_kink v s
  generalize hw : Multiplicative.toAdd
    (BraidGroup.exponentSum (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk v))) = w at hk
  by_cases hM : ∃ r : ℕ, k - w + (m + 1 : ℕ) - 1 = 2 * r
  · obtain ⟨r, hr⟩ := hM
    rw [eq_power r hw hr rfl]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk
      rw [eq_power (r + 1) hk (by omega) (by push_cast; ring : _ = i - (-w + (m + 1 : ℕ)) - 2),
        if_neg Bool.false_ne_true]
      exact nonempty_equiv_of_weight ((unshifted_markov v ε _ j).2.1 r)
    · simp only [↓reduceIte] at hk
      rw [eq_power r hk (by omega) (by push_cast; ring : _ = i - (-w + (m + 1 : ℕ))),
        if_pos rfl, add_zero]
      exact nonempty_equiv_of_weight ((unshifted_markov v ε _ j).1 r)
  · have hempty : ∀ r : ℕ, k - w + (m + 1 : ℕ) - 1 ≠ 2 * r := fun r hr => hM ⟨r, hr⟩
    have h1 : Subsingleton (normalisedBraidHomology (BraidGroup.mk (m + 1) (FreeGroup.mk v))
      k i j ε) := subsingleton_of_outside hw fun r _ => hempty r
    have h2 : Subsingleton (normalisedBraidHomology (BraidComplexSanity.kinkBraid v s) k i j
        (ε + if s then 0 else 1)) := by
      cases s
      · by_cases h0 : k - w + (m + 1 : ℕ) - 1 = -2
        · rw [eq_power 0 hk (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) rfl]
          exact (unshifted_markov v _ _ j).2.2
        · refine subsingleton_of_outside hk fun r _ => ?_
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases r with _ | r
          · omega
          · have := hempty r; omega
      · refine subsingleton_of_outside hk fun r _ => ?_
        have := hempty r
        simp only [↓reduceIte]
        omega
    exact ⟨.mk (LinearEquiv.ofSubsingleton _ _) fun g => LinearMap.ext fun v => h1.elim _ _⟩

/-- A kink of either sign changes nothing. -/
theorem kink_invariant {m : ℕ} (v : List (Fin (m + 1 - 1) × Bool)) (s : Bool) (k : ℤ) :
    Nonempty ((normalisedAction (BraidComplexSanity.kinkBraid v s) k).Equiv
      (normalisedAction (BraidGroup.mk (m + 1) (FreeGroup.mk v)) k)) :=
  nonempty_equiv_directSum
    ((Equiv.refl ℤ).prodCongr ((Equiv.refl ℤ).prodCongr (Equiv.addRight (if s then 0 else 1))))
    fun x => kink_part v s k x.1 x.2.1 x.2.2

/-- **Isotopy invariance.**  Markov equivalent braids, that is braids whose closures are isotopic
links, have the same spaces `𝓗^k`, with the action of the torus. -/
theorem isotopy_invariant : ∀ {n n' : ℕ} (β : BraidGroup n) (β' : BraidGroup n'),
    MarkovEquiv ⟨n, β⟩ ⟨n', β'⟩ → ∀ k : ℤ,
      Nonempty ((normalisedAction β k).Equiv (normalisedAction β' k)) := by
  intro n n' β β' h
  let R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop :=
    fun x y => ∀ k : ℤ,
      Nonempty ((normalisedAction (BraidGroup.mk x.1 (FreeGroup.mk x.2)) k).Equiv
        (normalisedAction (BraidGroup.mk y.1 (FreeGroup.mk y.2)) k))
  have hR : Equivalence R := ⟨fun _ _ => ⟨.refl _⟩, fun H k => ⟨(H k).some.symm⟩,
    fun H K k => ⟨(H k).some.trans (K k).some⟩⟩
  have hmk : ∀ (n : ℕ) (w w' : List (Fin (n - 1) × Bool)),
      BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
        R ⟨n, w⟩ ⟨n, w'⟩ := fun n w w' hw k => by
    dsimp only
    rw [hw]
    exact ⟨.refl _⟩
  have hcomm : ∀ (n : ℕ) (w₁ w₂ : List (Fin (n - 1) × Bool)),
      R ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩ := fun n w₁ w₂ k => by
    have hc : BraidGroup.mk n (FreeGroup.mk (w₂ ++ w₁)) =
        BraidGroup.mk n (FreeGroup.mk w₂) * BraidGroup.mk n (FreeGroup.mk (w₁ ++ w₂)) *
          (BraidGroup.mk n (FreeGroup.mk w₂))⁻¹ := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul]; group
    dsimp only
    rw [hc]
    exact nonempty_equiv_directSum (.refl _) fun x => conj_part _ _ k x.1 x.2.1 x.2.2
  have hstab : ∀ (n : ℕ) (_ : 0 < n) (w : List (Fin (n - 1) × Bool)) (s : Bool),
      R ⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), s) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)⟩ ⟨n, w⟩ := by
    intro n hn w s
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hR.trans (hcomm (m + 1 + 1) [_] _) fun k => kink_invariant w s k
  obtain ⟨w, rfl⟩ := exists_braidWord β
  obtain ⟨w', rfl⟩ := exists_braidWord β'
  exact rel_of_markovEquiv R hR hmk hcomm hstab w w' h

/-! ### Weight spaces -/

theorem mem_weightVectors {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ Torus W}
    {i : ℤ × ℤ} {v : W} :
    v ∈ weightVectors ρ i ↔ ∀ g : Torus, ρ g v = (g.1 ^ i.1 * g.2 ^ i.2) • v := by
  simp only [weightVectors, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  rfl

/-- Different characters act differently on a nonzero vector. -/
theorem weight_unique {W : Type} [AddCommGroup W] [Module ℂ W] {v : W} (hv : v ≠ 0) {i j : ℤ × ℤ}
    (h : ∀ g : Torus, (g.1 ^ i.1 * g.2 ^ i.2) • v = (g.1 ^ j.1 * g.2 ^ j.2) • v) : i = j := by
  have key : ∀ a b : ℤ, (Units.mk0 (2 : ℂ) two_ne_zero) ^ a • v =
      (Units.mk0 (2 : ℂ) two_ne_zero) ^ b • v → a = b := fun a b h => by
    have h1 : (2 : ℂ) ^ a = 2 ^ b := smul_left_injective ℂ hv (by simpa [Units.smul_def] using h)
    refine zpow_right_injective₀ (two_pos : (0 : ℝ) < 2) (by norm_num) ?_
    exact Complex.ofReal_injective (by simpa using h1)
  refine Prod.ext (key _ _ ?_) (key _ _ ?_)
  · simpa using h (Units.mk0 2 two_ne_zero, 1)
  · simpa using h (1, Units.mk0 2 two_ne_zero)

/-- The space `𝓗^{i,j,k}(β)` of the vectors of weight `q^i t^j` consists of two parts of
`𝓗^k(β)`, one of each parity. -/
theorem nonempty_weightVectors {n : ℕ} (β : BraidGroup n) (i j k : ℤ) :
    Nonempty (weightVectors (normalisedAction β k) (i, j) ≃ₗ[ℂ]
      ∀ ε, normalisedBraidHomology β k i j ε) := by
  let V := fun x : ℤ × ℤ × ZMod 2 => normalisedBraidHomology β k x.1 x.2.1 x.2.2
  let f : weightVectors (normalisedAction β k) (i, j) →ₗ[ℂ]
      ∀ ε, normalisedBraidHomology β k i j ε :=
    LinearMap.pi fun ε => (DirectSum.component ℂ _ (fun x => V x) (i, j, ε)).comp
      (Submodule.subtype _)
  refine ⟨LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v hv => ?_, fun y => ?_⟩⟩
  · refine Subtype.ext (DFinsupp.ext fun x => by_contra fun hx => hx ?_)
    have h := weight_unique hx (i := (x.1, x.2.1)) (j := (i, j))
      fun g => (normalised_apply g _).symm.trans (DFunLike.congr_fun (mem_weightVectors.1 v.2 g) x)
    obtain ⟨a, b, ε⟩ := x
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact congrFun hv ε
  · let x := fun ε : ZMod 2 => (i, j, ε)
    have hx : ∀ ε ε', x ε = x ε' → ε = ε' := fun ε ε' h => congrArg (fun z => z.2.2) h
    refine ⟨⟨∑ ε, DirectSum.lof ℂ _ (fun x => V x) (x ε) (y ε), mem_weightVectors.2 fun g => ?_⟩,
      funext fun ε => ?_⟩
    · rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      refine (DirectSum.lmap_lof _ _ _).trans ?_
      rw [normalised_apply, LinearMap.map_smul_of_tower]
    · refine (DFinsupp.finsetSum_apply (β := fun x => V x) Finset.univ
        (fun ε => DirectSum.lof ℂ _ (fun x => V x) (x ε) (y ε)) (x ε)).trans ?_
      refine (Finset.sum_eq_single ε (fun ε' _ h => ?_) fun h => absurd (Finset.mem_univ ε) h).trans
        ?_
      · exact DirectSum.of_eq_of_ne _ _ _ fun h' => h (hx _ _ h').symm
      · exact DirectSum.of_eq_same _ _

/-- Isomorphic representations have isomorphic spaces of vectors of each weight. -/
theorem nonempty_weightVectors_equiv {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ Torus V} {σ : Representation ℂ Torus W} (e : ρ.Equiv σ)
    (i : ℤ × ℤ) : Nonempty (weightVectors ρ i ≃ₗ[ℂ] weightVectors σ i) := by
  refine ⟨e.toLinearEquiv.ofSubmodules _ _ (le_antisymm ?_ fun w hw => ?_)⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine mem_weightVectors.2 fun g => ?_
    refine (LinearMap.congr_fun (e.isIntertwining' g) v).symm.trans ?_
    refine (congrArg e.toLinearEquiv (mem_weightVectors.1 hv g)).trans ?_
    exact e.toLinearEquiv.toLinearMap.map_smul_of_tower _ _
  · refine ⟨e.toLinearEquiv.symm w, mem_weightVectors.2 fun g => e.toLinearEquiv.injective ?_,
      e.toLinearEquiv.apply_symm_apply w⟩
    refine (LinearMap.congr_fun (e.isIntertwining' g) _).trans ?_
    refine Eq.trans ?_ (e.toLinearEquiv.toLinearMap.map_smul_of_tower _ _).symm
    have h := e.toLinearEquiv.apply_symm_apply w
    refine (congrArg (σ g) h).trans ((mem_weightVectors.1 hw g).trans ?_)
    exact congrArg (_ • ·) h.symm

/-- **Crossings without a factor.**  For a word of writhe `w`, the spaces of index `2 m + w - n + 1`
are those of the closure of the crossings without a factor, for the exterior power `m`, with the
weights of `q` raised by `n - w`.  The weights are counted downwards, from the degree of the
straight strands for `q` and from `m` for `t`. -/
theorem normalised_crossings : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)) (m : ℕ) (i j : ℤ),
    Nonempty (weightVectors (normalisedAction (BraidGroup.mk n (FreeGroup.mk v))
        (2 * m + wordExponent v - n + 1)) (i + (-wordExponent v + n), j) ≃ₗ[ℂ]
      ∀ ε, ((closureComplex (unshiftedWord 1 1 v)).tensorExteriorDual m).Hypercohomology
        (n * (n - 1) - i) (m - j) ε) := by
  intro n v m i j
  obtain ⟨f⟩ := nonempty_weightVectors (BraidGroup.mk n (FreeGroup.mk v))
    (i + (-wordExponent v + n)) j (2 * m + wordExponent v - n + 1)
  refine ⟨f.trans (LinearEquiv.piCongrRight fun ε => ?_)⟩
  rw [eq_power m rfl (by ring) (by unfold wordExponent; ring : _ = i)]
  exact (unshifted_crossings v m ε i j).some

/-! ### Values -/

/-- The unknot has only even parts, of odd positive weights in `q`: in `𝓗^0` for the weight `0` in
`t`, and in `𝓗^2` for the weight `1`. -/
theorem unknot_vanishes {k i j : ℤ} {ε : ZMod 2}
    (h : ¬ (((k = 0 ∧ j = 0) ∨ (k = 2 ∧ j = 1)) ∧ (Odd i ∧ 0 < i) ∧ ε = 0)) :
    Subsingleton (normalisedBraidHomology (1 : BraidGroup 1) k i j ε) := by
  by_cases hk : ∃ m : ℕ, k - 0 + (1 : ℕ) - 1 = 2 * m
  · obtain ⟨m, hm⟩ := hk
    rw [eq_power m (exponentSum_one 1) hm (by norm_num : _ = i - 1)]
    refine not_nontrivial_iff_subsingleton.1 fun hn => h ?_
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := nontrivial_unshifted_unknot m ε (i - 1) j hn
    exact ⟨by omega, ⟨by simpa using h3.add_odd odd_one, by omega⟩, h2⟩
  · exact subsingleton_of_outside (exponentSum_one 1) fun m _ hm => hk ⟨m, hm⟩

/-- These parts are lines. -/
theorem unknot_line {k i j : ℤ} (hk : (k = 0 ∧ j = 0) ∨ (k = 2 ∧ j = 1)) (hi : Odd i)
    (h0 : 0 < i) : Module.finrank ℂ (normalisedBraidHomology (1 : BraidGroup 1) k i j 0) = 1 := by
  obtain ⟨m, hm, rfl, rfl⟩ : ∃ m : ℕ, m ≤ 1 ∧ k = 2 * m ∧ j = m :=
    hk.elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  rw [eq_power m (exponentSum_one 1) (by push_cast; ring) (by norm_num : _ = i - 1)]
  exact (unshifted_unknot m 0 (i - 1) m).trans
    (if_pos ⟨hm, rfl, ⟨hi.sub_odd odd_one, by omega⟩, rfl⟩)

/-- **The unknot.**  Its Poincaré series is `(1 + a² t) / (q⁻¹ - q)`. -/
theorem unknot_poincare : ∀ i j k : ℤ,
    Module.finrank ℂ (weightVectors (normalisedAction (1 : BraidGroup 1) k) (i, j)) =
      if ((k = 0 ∧ j = 0) ∨ (k = 2 ∧ j = 1)) ∧ Odd i ∧ 0 < i then 1 else 0 := by
  intro i j k
  obtain ⟨f⟩ := nonempty_weightVectors (1 : BraidGroup 1) i j k
  have e : (∀ ε, normalisedBraidHomology (1 : BraidGroup 1) k i j ε) ≃ₗ[ℂ]
      normalisedBraidHomology (1 : BraidGroup 1) k i j 0 :=
    LinearEquiv.ofBijective (LinearMap.proj 0) ⟨fun x y h => funext fun ε => by
      fin_cases ε
      · exact h
      · exact (unknot_vanishes fun h => one_ne_zero h.2.2).elim _ _,
      LinearMap.proj_surjective 0⟩
  refine (f.trans e).finrank_eq.trans ?_
  split_ifs with h
  · exact unknot_line h.1 h.2.1 h.2.2
  · have := unknot_vanishes (k := k) (i := i) (j := j) (ε := 0) fun hn => h ⟨hn.1, hn.2.1⟩
    exact Module.finrank_zero_of_subsingleton

/-- **The unlink of two circles.**  Its Poincaré series is `a⁻¹ ((1 + a² t) / (q⁻¹ - q))²`. -/
theorem unlink_poincare : ∀ i j k : ℤ,
    Module.finrank ℂ (weightVectors (normalisedAction (1 : BraidGroup 2) k) (i, j)) =
      if k = 2 * j - 1 ∧ 0 ≤ j ∧ Even i ∧ 0 < i then Nat.choose 2 j.toNat * (i.toNat / 2)
      else 0 := by
  intro i j k
  obtain ⟨f⟩ := nonempty_weightVectors (1 : BraidGroup 2) i j k
  by_cases hk : ∃ m : ℕ, k - 0 + (2 : ℕ) - 1 = 2 * m
  · obtain ⟨m, hm⟩ := hk
    have e ε : normalisedBraidHomology (1 : BraidGroup 2) k i j ε = _ :=
      eq_power m (exponentSum_one 2) hm (by norm_num : _ = i - 2)
    have : Subsingleton (normalisedBraidHomology (1 : BraidGroup 2) k i j 1) := by
      rw [e]
      exact FurtherNotions.OblomkovRozansky.subsingleton_unlink fun h => one_ne_zero h.1
    have g : (∀ ε, normalisedBraidHomology (1 : BraidGroup 2) k i j ε) ≃ₗ[ℂ]
        normalisedBraidHomology (1 : BraidGroup 2) k i j 0 :=
      LinearEquiv.ofBijective (LinearMap.proj 0) ⟨fun x y h => funext fun ε => by
        fin_cases ε
        · exact h
        · exact Subsingleton.elim (α := normalisedBraidHomology (1 : BraidGroup 2) k i j 1) _ _,
        LinearMap.proj_surjective 0⟩
    refine (f.trans g).finrank_eq.trans ?_
    rw [e]
    refine (unshifted_unlink m 0 (i - 2) j).trans ?_
    have h1 : Even (i - 2) ↔ Even i := by simp
    by_cases h : j = m ∧ Even i ∧ 0 < i
    · obtain ⟨rfl, h2, h3⟩ := h
      obtain ⟨c, rfl⟩ := h2
      rw [if_pos ⟨rfl, rfl, h1.2 ⟨c, rfl⟩, by omega⟩, if_pos ⟨by omega, by omega, ⟨c, rfl⟩, h3⟩]
      congr 1
      omega
    · rw [if_neg fun h2 => h ⟨h2.2.1, h1.1 h2.2.2.1, by omega⟩,
        if_neg fun h2 => h ⟨by omega, h2.2.2.1, h2.2.2.2⟩]
  · have h ε : Subsingleton (normalisedBraidHomology (1 : BraidGroup 2) k i j ε) :=
      subsingleton_of_outside (exponentSum_one 2) fun m _ hm => hk ⟨m, hm⟩
    rw [f.finrank_eq, if_neg fun h2 => hk ⟨j.toNat, by omega⟩]
    exact Module.finrank_zero_of_subsingleton

/-- The braids `σ_1^±1 ⋯ σ_m^±1` close to the unknot, and have its series. -/
theorem torus_poincare (s : Bool) : ∀ (m : ℕ) (i j k : ℤ),
    Module.finrank ℂ
        (weightVectors (normalisedAction (BraidComplexSanity.torusBraid s m) k) (i, j)) =
      if ((k = 0 ∧ j = 0) ∨ (k = 2 ∧ j = 1)) ∧ Odd i ∧ 0 < i then 1 else 0
  | 0, i, j, k => by
    rw [BraidComplexSanity.torusBraid_zero]
    exact unknot_poincare i j k
  | m + 1, i, j, k =>
    (nonempty_weightVectors_equiv (kink_invariant (BraidComplexSanity.torusWord s m) s k).some
      (i, j)).some.finrank_eq.trans (torus_poincare s m i j k)

/-- The class of `n` straight strands gets the weight `q^n` in the lowest part. -/
theorem generator_class : ∀ n : ℕ,
    Nontrivial (weightVectors (normalisedAction (1 : BraidGroup n) (1 - n)) (n, 0)) := by
  intro n
  obtain ⟨f⟩ := nonempty_weightVectors (1 : BraidGroup n) n 0 (1 - n)
  have h : Nontrivial (normalisedBraidHomology (1 : BraidGroup n) (1 - n) n 0 0) := by
    rw [eq_power 0 (exponentSum_one n) (by push_cast; ring) (by ring : _ = (0 : ℤ))]
    exact straight_strands n
  have h1 := (Function.surjective_eval (β := fun ε =>
    normalisedBraidHomology (1 : BraidGroup n) (1 - n) n 0 ε) 0).nontrivial
  exact f.toEquiv.nontrivial

/-- The unknot has classes of weight zero in `ℍ^0` and of weight `t` in `ℍ^1`.  The normalised
classes are even and have odd positive weights in `q`; they lie in `𝓗^0` with the weight `0` in `t`,
and in `𝓗^2` with the weight `1`. -/
theorem unknot_classes :
    Nontrivial (unshiftedHypercohomology (1 : BraidGroup 1) 0 0 (0, 0)) ∧
      Nontrivial (unshiftedHypercohomology (1 : BraidGroup 1) 1 0 (0, 1)) ∧
        ∀ (k i j : ℤ) (ε : ZMod 2),
          Nontrivial (normalisedBraidHomology (1 : BraidGroup 1) k i j ε) →
            ((k = 0 ∧ j = 0) ∨ (k = 2 ∧ j = 1)) ∧ (Odd i ∧ 0 < i) ∧ ε = 0 :=
  ⟨Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) (unshifted_unknot 0 0 0 0),
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) (unshifted_unknot 1 0 0 1),
    fun _ _ _ _ h => by_contra fun hn =>
      not_nontrivial_iff_subsingleton.2 (unknot_vanishes hn) h⟩

/-- The braid `σ` has a class of weight zero in `ℍ^0`.  Its normalised classes are even, and lie in
the degrees of those of the unknot. -/
theorem crossing_classes :
    Nontrivial (unshiftedHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1)) 0 0 (0, 0)) ∧
      ∀ (k i j : ℤ) (ε : ZMod 2),
        Nontrivial (normalisedBraidHomology (BraidGroup.σ (n := 2) (0 : Fin 1)) k i j ε) →
          ((k = 0 ∧ j = 0) ∨ (k = 2 ∧ j = 1)) ∧ (Odd i ∧ 0 < i) ∧ ε = 0 := by
  refine ⟨crossing_lines.2.1, fun k i j ε h => ?_⟩
  have e := (kink_part (m := 0) [] true k i j ε).some.toLinearEquiv.symm.toEquiv
  rw [if_pos rfl, add_zero] at e
  exact unknot_classes.2.2 k i j _ (@Equiv.nontrivial _ _ e h)

/-- The braid `σ⁻¹` has a class of weight `q^(-2)` in `ℍ^1`.  Its normalised classes are odd, and
lie in the degrees of those of the unknot. -/
theorem inverse_crossing_classes :
    Nontrivial (unshiftedHypercohomology (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹ 1 1 (-2, 0)) ∧
      ∀ (k i j : ℤ) (ε : ZMod 2),
        Nontrivial (normalisedBraidHomology (BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹ k i j ε) →
          ((k = 0 ∧ j = 0) ∨ (k = 2 ∧ j = 1)) ∧ (Odd i ∧ 0 < i) ∧ ε = 1 := by
  refine ⟨crossing_lines.1, fun k i j ε h => ?_⟩
  have e := (kink_part (m := 0) [] false k i j (ε - 1)).some.toLinearEquiv.symm.toEquiv
  rw [if_neg Bool.false_ne_true, sub_add_cancel] at e
  obtain ⟨h1, h2, h3⟩ := unknot_classes.2.2 k i j _ (@Equiv.nontrivial _ _ e h)
  exact ⟨h1, h2, sub_eq_zero.1 h3⟩

/-- The torus acts on the lowest classes of the unknot by `q` in `𝓗^0` and by `q t` in `𝓗^2`. -/
theorem unknot_action :
    (Nontrivial (normalisedBraidHomology (1 : BraidGroup 1) 0 1 0 0) ∧ ∀ (g : ℂˣ × ℂˣ) v,
      (normalisedBraidHomology (1 : BraidGroup 1) 0 1 0 0).ρ g v = g.1 • v) ∧
    Nontrivial (normalisedBraidHomology (1 : BraidGroup 1) 2 1 1 0) ∧ ∀ (g : ℂˣ × ℂˣ) v,
      (normalisedBraidHomology (1 : BraidGroup 1) 2 1 1 0).ρ g v = (g.1 * g.2) • v := by
  refine ⟨⟨Module.nontrivial_of_finrank_eq_succ (unknot_line (by simp) odd_one one_pos),
    fun g v => (normalised_apply g v).trans ?_⟩,
    Module.nontrivial_of_finrank_eq_succ (unknot_line (by simp) odd_one one_pos),
    fun g v => (normalised_apply g v).trans ?_⟩ <;> norm_num

/-- The Euler characteristic of index `k` and weight `q^i`: a vector of weight `t^j` counts with the
sign of `j`. -/
def euler {n : ℕ} (β : BraidGroup n) (i k : ℤ) : ℤ :=
  ∑ᶠ j : ℤ, (j.negOnePow : ℤ) * Module.finrank ℂ (weightVectors (normalisedAction β k) (i, j))

/-- It is the same for all braids of a link. -/
theorem euler_invariant : ∀ {n n' : ℕ} (β : BraidGroup n) (β' : BraidGroup n'),
    MarkovEquiv ⟨n, β⟩ ⟨n', β'⟩ → ∀ i k : ℤ, euler β i k = euler β' i k :=
  fun β β' h i k => finsum_congr fun j => by
    rw [(nonempty_weightVectors_equiv (isotopy_invariant β β' h k).some (i, j)).some.finrank_eq]

/-- For the unknot it gives `(1 - a²) / (q⁻¹ - q)`, the HOMFLY-PT polynomial times `a`. -/
theorem unknot_euler : ∀ r : ℕ, euler (1 : BraidGroup 1) (2 * (r : ℤ) + 1) 0 = 1 ∧
    euler (1 : BraidGroup 1) (2 * (r : ℤ) + 1) 2 = -1 := by
  intro r
  have hr : Odd (2 * (r : ℤ) + 1) ∧ 0 < 2 * (r : ℤ) + 1 := ⟨⟨r, rfl⟩, by omega⟩
  unfold euler
  simp only [unknot_poincare, hr, and_true]
  constructor
  · rw [finsum_eq_single _ (0 : ℤ) fun j hj => by simp [hj]]
    simp
  · rw [finsum_eq_single _ (1 : ℤ) fun j hj => by simp [hj]]
    simp

end FurtherTheory.NormalisedHomologySanity

end
