import Canon.NumberTheory.ClassFieldTheory.IdeleNorm

noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField

namespace IntermediateField

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- The radical extension `K(B^{1/n})` of `K` inside `Ω`, for a subgroup `B` of `K^×`: the
intermediate field generated over `K` by every `x ∈ Ω` with `x ^ n ∈ B`. Under Kummer theory
(`μ_n ⊆ K`) it is the extension corresponding to `B K^{×n} / K^{×n}`. For `n = 0` it is `K`.
Original citation: Milne (2020), Class Field Theory, §6.
See more: Kedlaya, Notes on class field theory, §7.4, 'An algebraic approach to the Second
Inequality'; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843; Sharifi,
Abstract Algebra.
Catalogue: nt-con-the-kummer-extension-m-k-u-s-1-p. -/
def radicalAdjoin (n : ℕ) (B : Subgroup Kˣ) : IntermediateField K Ω :=
  adjoin K {x : Ω | n ≠ 0 ∧ ∃ b ∈ B, x ^ n = algebraMap K Ω (b : K)}

end IntermediateField

namespace NumberField

variable (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

/-- The Kummer extension `M = K[U(S)^{1/p}]` of a number field `K` inside `Ω`: `K` with all
`p`-th roots of the `S`-units adjoined. Here `S ⊇ S_∞` is given by its finite part, and
`U(S) = Set.unit K` is the group of `x ∈ K^×` with `|x|_v = 1` at every finite `v ∉ S`.
Original citation: Milne (2020), Class Field Theory, §6.
See more: Kedlaya, Notes on class field theory, §7.4, 'An algebraic approach to the Second
Inequality'; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843; Sharifi,
Abstract Algebra.
Catalogue: nt-con-the-kummer-extension-m-k-u-s-1-p. -/
def sUnitKummerExtension (p : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K Ω :=
  IntermediateField.radicalAdjoin K Ω p ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)

end NumberField

namespace NumberField.IdeleGroup

variable (K : Type*) [Field K] [NumberField K]

/-- The subgroup `E = ∏_{v ∈ S} K_v^{×p} × ∏_{v ∈ T} K_v^× × ∏_{v ∉ S ∪ T} U_v` of `I_K`: the
idèles whose component is a `p`-th power at every infinite place and every finite `v ∈ S`, and a
unit at every finite `v ∉ S ∪ T`; the components at `v ∈ T \ S` are arbitrary.
Original citation: Milne (2020), Class Field Theory, Lemma 6.4.
See more: Sharifi, Algebraic Number Theory, §13.8, display before Lemma 13.8.1; Sutherland, 18.785
Number Theory I (Fall 2021), Lecture 28.
Catalogue: nt-con-the-subgroup-e-i-k-of-local-power-full-unit-conditions-at-s. -/
def localConditionSubgroup (p : ℕ) (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup K) where
  carrier := {a |
    (∀ w : InfinitePlace K, a.1 w ∈ (powMonoidHom p : (w.Completion)ˣ →* _).range) ∧
    (∀ v ∈ S, a.2.1 v ∈ (powMonoidHom p : (v.adicCompletion K)ˣ →* _).range) ∧
    ∀ v ∉ S, v ∉ T → a.2.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units}
  one_mem' := ⟨fun _ => one_mem _, fun _ _ => one_mem _, fun _ _ _ => one_mem _⟩
  mul_mem' ha hb := ⟨fun w => mul_mem (ha.1 w) (hb.1 w),
    fun v hv => mul_mem (ha.2.1 v hv) (hb.2.1 v hv),
    fun v hS hT => mul_mem (ha.2.2 v hS hT) (hb.2.2 v hS hT)⟩
  inv_mem' ha := ⟨fun w => inv_mem (ha.1 w), fun v hv => inv_mem (ha.2.1 v hv),
    fun v hS hT => inv_mem (ha.2.2 v hS hT)⟩

end NumberField.IdeleGroup

end
