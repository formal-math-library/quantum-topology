import Canon.NumberTheory.DirichletCharacter.Conductor
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

namespace DirichletCharacter

variable {K : Type*} [Field K] {N : ℕ}

/-- The field of values `F(χ)` of a Dirichlet character `χ` with values in a field `K`. It is the
intermediate field of `K / F` generated over `F` by the values `χ(a)`, `a ∈ ℤ/Nℤ`. With
`F = ℚ` this is the source's `ℚ(ε)`: for `ε` of order `n` over `K = ℂ` it is the cyclotomic field
`ℚ(ζₙ)`. A quadratic `ε` gives `ℚ`, and an `ε` of order `4` gives `ℚ(i)`. The value `0 = χ(a)` at
non-units and the value `1` lie in every intermediate field, so they do not matter.

See more: stein-modular-forms-computational, §5.2.1, p. 84, unnumbered.
Catalogue: nt-def-field-of-values-of-a-dirichlet-character. -/
def valueField (F : Type*) [Field F] [Algebra F K] (χ : DirichletCharacter K N) :
    IntermediateField F K :=
  IntermediateField.adjoin F (Set.range χ)

/-- The Galois action on Dirichlet characters: an automorphism `σ` of `K` over `F` sends `χ` to
`σχ`, where `(σχ)(n) = σ(χ(n))` (Mathlib's `MulChar.ringHomComp`). The action is by group
automorphisms of the character group. The source takes `F` to be the prime field and lets
`Gal(F̄/F)` act, where `F̄` is a separable closure containing the values; that is the case
`K = F̄`. A character with values in a subring `R ⊆ F̄` is acted on as an `F̄`-valued one, since
`σ` need not preserve `R`.

See more: stein-modular-forms-computational, §4.6, unnumbered, p. 76.
Catalogue: nt-def-galois-action-on-dirichlet-characters. -/
instance instMulDistribMulActionAlgEquiv (F : Type*) [Field F] [Algebra F K] :
    MulDistribMulAction (K ≃ₐ[F] K) (DirichletCharacter K N) where
  smul σ χ := χ.ringHomComp (σ : K →+* K)
  one_smul _ := MulChar.ext' fun _ => rfl
  mul_smul _ _ _ := MulChar.ext' fun _ => rfl
  smul_mul _ _ _ := MulChar.ringHomComp_mul _ _ _
  smul_one _ := MulChar.ringHomComp_one _

variable {R : Type*} [CommRing R]

open scoped Classical in
/-- Algorithm 4.30: the Galois orbit of `χ ∈ D(N, R)`, the characters whose values on units lie
in `⟨ζ⟩`, computed as a set of powers of `χ`. Let `n` be the order of `ζ`. If `R` has
characteristic `0`, the output is `χ` together with the `χ ^ a` for `2 ≤ a < n` coprime to `n`.
If `R` has characteristic `p > 0`, let `r` be the multiplicative order of `p` modulo `n`. The
output is then `χ` together with the `χ ^ (p ^ m)` for `1 ≤ m < r`.

The source's step (3) lists only the `χ ^ a` for `a ∈ A`. `χ` itself (`a = 1`) is ⸢implicit⸣,
and it is included here: without it the output would be empty when `n ≤ 2` or `r = 1`, and it
would not be the orbit. When `ζ` has infinite order (`n = 0`) both ranges are empty and the
output is `{χ}`. The correctness statement (the output is the orbit of `Aut(F̄/F)`) needs `χ` to
take its unit values in `⟨ζ⟩`, and `R` to be a domain inside `F̄`. These are hypotheses of that
statement, not of this construction.

See more: stein-modular-forms-computational, Algorithm 4.30.
Catalogue: nt-con-algorithm-to-compute-the-galois-orbit-of-a-dirichlet-charact. -/
noncomputable def galoisOrbitByPowers (ζ : Rˣ) (χ : DirichletCharacter R N) :
    Finset (DirichletCharacter R N) :=
  insert χ <|
    if ringChar R = 0 then
      ((Finset.Ico 2 (orderOf ζ)).filter (fun a => a.Coprime (orderOf ζ))).image (χ ^ ·)
    else
      (Finset.Ico 1 (orderOf (ringChar R : ZMod (orderOf ζ)))).image
        (fun m => χ ^ ringChar R ^ m)

end DirichletCharacter
