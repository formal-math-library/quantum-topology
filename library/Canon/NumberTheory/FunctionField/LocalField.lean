import Canon.NumberTheory.AbsoluteValue.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Defs

universe u

open IsLocalRing
open scoped TensorProduct

namespace AddValuation

variable {K : Type*} [Field K]

/-- The non-archimedean norm `|x| = α^{v(x)}` attached to a `ℤ`-valued valuation `v` (the order
`N` of `x = Σ_{n ≥ N} a_n t^n`, `a_N ≠ 0`, for `HahnSeries.addVal ℤ F_q` on `F_q((t))`;
`Padic.addValuation` on `ℚ_p`) and a real `0 < α < 1`, with `|0| = 0`.
See more: Frenkel, Langlands correspondence for loop groups, §1.1.1, unnumbered.
Catalogue: rt-def-non-archimedean-norm-absolute-value. -/
noncomputable def toAbsoluteValueInt (v : AddValuation K (WithTop ℤ)) (α : ℝ) (hα₀ : 0 < α)
    (hα₁ : α < 1) : AbsoluteValue K ℝ :=
  (v.map (Int.castAddHom ℝ).withTopMap rfl fun _ _ h =>
    (WithTop.map_le_iff _ fun {_ _} => Int.cast_le).2 h).toAbsoluteValue α hα₀ hα₁

end AddValuation

namespace AlgebraicGeometry

/-- A smooth projective curve `Σ` over the field `F`: a connected scheme with a smooth proper
morphism `Σ → Spec F` of relative dimension one (proper and projective agree for such curves).
Connectedness is required, geometric connectedness is not (the field of constants may be a
finite extension of `F`); the empty scheme is not a curve.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2, unnumbered.
Catalogue: rt-con-fixed-curve. -/
structure SmoothProjectiveCurve (F : Type u) [Field F] where
  /-- The underlying scheme `Σ`. -/
  toScheme : Scheme.{u}
  /-- The structure morphism `Σ → Spec F`. -/
  hom : toScheme ⟶ Spec (CommRingCat.of F)
  /-- `Σ → Spec F` is smooth of relative dimension one. -/
  smoothOfRelativeDimension : SmoothOfRelativeDimension 1 hom
  /-- `Σ → Spec F` is proper. -/
  isProper : IsProper hom
  /-- `Σ` is connected (in particular nonempty). -/
  connectedSpace : ConnectedSpace toScheme

/-- `S` is a trait: it is isomorphic to the spectrum of a discrete valuation ring `V`.
Its closed point `s` is the maximal ideal of `V`, and its generic point `η` the zero ideal.
See more: Deligne, La conjecture de Weil II, (0.6).
Catalogue: rt-def-trait. -/
def Scheme.IsTrait (S : Scheme.{u}) : Prop :=
  ∃ (V : CommRingCat.{u}) (_ : IsDomain V), IsDiscreteValuationRing V ∧ Nonempty (S ≅ Spec V)

/-- `S` is a henselian trait: the spectrum of a henselian discrete valuation ring.
See more: Deligne, La conjecture de Weil II, (0.6).
Catalogue: rt-def-trait. -/
def Scheme.IsHenselianTrait (S : Scheme.{u}) : Prop :=
  ∃ (V : CommRingCat.{u}) (_ : IsDomain V),
    IsDiscreteValuationRing V ∧ HenselianLocalRing V ∧ Nonempty (S ≅ Spec V)

/-- `S` is a strictly local trait: `S` is isomorphic to the spectrum of a henselian discrete
valuation ring `V` whose residue field is separably closed.
See more: Deligne, La conjecture de Weil II, (0.6).
Catalogue: rt-def-trait. -/
def Scheme.IsStrictlyLocalTrait (S : Scheme.{u}) : Prop :=
  ∃ (V : CommRingCat.{u}) (_ : IsDomain V) (_ : IsDiscreteValuationRing V),
    HenselianLocalRing V ∧ IsSepClosed (ResidueField V) ∧ Nonempty (S ≅ Spec V)

end AlgebraicGeometry

namespace RingEquiv

/-- The square root `q^{1/2} ∈ k` fixed by an isomorphism `ι : k ≅ ℂ` (`k = \bar{ℚ}_ℓ` in the
source): the element corresponding to the positive real square root of `q`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §9.1, unnumbered.
Catalogue: rt-not-standing-notation-9-f-q-f-o-g-choice-q. -/
noncomputable def positiveSqrt {k : Type*} [Field k] (ι : k ≃+* ℂ) (q : ℕ) : k :=
  ι.symm (Real.sqrt q : ℂ)

end RingEquiv

/-- Zhu's local field over `k` with ring of integers `O`: `F = Frac O`, `O` a discrete valuation
ring complete for its maximal ideal (so `F` is complete for a discrete valuation, trivial on `k`
since `k^×` maps into `O^×`), with residue field `k` (the map `k → O/𝔪` is bijective). Choosing a
uniformiser `t` gives `O ≅ k[[t]]`, `F ≅ k((t))`. No finiteness or perfectness of `k`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §0.3.4,
prose.
Catalogue: rt-def-equal-characteristic-local-field. -/
class IsEqualCharLocalField (k O F : Type*) [Field k] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra k O] [Field F] [Algebra O F] : Prop where
  /-- `O` is complete (and separated) for its maximal ideal `𝔪`. -/
  isAdicComplete : IsAdicComplete (maximalIdeal O) O
  /-- The residue field of `O` is `k`: the map `k → O/𝔪` is bijective. -/
  bijective_residue : Function.Bijective (algebraMap k (ResidueField O))
  /-- `F` is the fraction field of `O`. -/
  isFractionRing : IsFractionRing O F

namespace IsEqualCharLocalField

variable (k O R : Type*) [Field k] [CommRing O] [IsLocalRing O] [Algebra k O] [CommRing R]
  [Algebra k R]

/-- `Ô⊗R = lim_n (O/𝔪^n ⊗_k R)`: the completion of `O ⊗_k R` for the ideal generated by `𝔪`
(`≅ R[[t]]` once a uniformiser `t` is chosen); `D_{F,R} = Spec (Ô⊗R)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §0.3.4,
prose.
Catalogue: rt-def-equal-characteristic-local-field. -/
abbrev completedTensor : Type _ :=
  AdicCompletion ((maximalIdeal O).map (algebraMap O (O ⊗[k] R))) (O ⊗[k] R)

/-- `F̂⊗R = (Ô⊗R)[1/t]`, obtained by inverting the images of the nonzero elements of `O` (each is
a unit times a power of `t`); `≅ R((t))`, and `D*_{F,R} = Spec (F̂⊗R)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §0.3.4,
prose.
Catalogue: rt-def-equal-characteristic-local-field. -/
abbrev puncturedCompletedTensor : Type _ :=
  Localization ((nonZeroDivisors O).map (algebraMap O (completedTensor k O R)))

end IsEqualCharLocalField
