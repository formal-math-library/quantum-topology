/-
The elements of `U_h(𝔤)` that lift an element of `𝔤` are primitive modulo `h`.
-/
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.EnvelopingLimit
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalIso

/-!
# The classical limit of `U_h(𝔤)` as a Hopf algebra

Let `𝔤` be a finite-dimensional Lie algebra over a field `K` of characteristic zero with
Chevalley generators `h i`, `e i`, `f i` whose matrix is that of a Cartan datum `C` of finite
type with a longest reduced word.  The quotient of `U_h(𝔤)` by the multiples of `h` is the
enveloping algebra of `𝔤` (`QuantumGroup.UhB.exists_algHom_enveloping`).  This file shows that
the isomorphism respects the Hopf structures: an element of `U_h(𝔤)` whose class is an element
of `𝔤` is primitive modulo `h` (`QuantumGroup.UhB.exists_algHom_enveloping_isPrimitiveModH`).

The generators `E i` and `F i` are primitive modulo `h` because the group-like elements `K i`
are `1` modulo `h`; the elements that are primitive modulo `h` are closed under sums, multiples
and commutators, and `𝔤` is generated as a Lie algebra by the `e i` and the `f i`.

In positive rank not every such element is a multiple of `h`, whatever the Lie algebra and the
reduction map are (`QuantumGroup.UhB.exists_ι_eq_and_ne_X_smul`).
-/

open PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace UhB

section Generators

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The generator `E i` of `U_h(𝔤)` is primitive modulo `h`. -/
theorem isPrimitiveModH_E (i : I) :
    Hadic.IsPrimitiveModH k (comul k C t) (counit k C t) (antipode k C t) (E k C t i) := by
  obtain ⟨u, hu⟩ := toModH_eq_iff.mp ((toModH_K (k := k) (C := C) (t := t) i).trans
    (map_one (toModH k C t)).symm)
  obtain ⟨v, hv⟩ := toModH_eq_iff.mp ((toModH_K_inv (k := k) (C := C) (t := t) i).trans
    (map_one (toModH k C t)).symm)
  rw [sub_eq_iff_eq_add] at hu hv
  refine ⟨⟨Hadic.tmul k u (E k C t i), ?_⟩, ⟨0, ?_⟩, ⟨-(v * E k C t i), ?_⟩⟩
  · rw [comul_E, hu, Hadic.add_tmul, Hadic.smul_tmul]
    abel
  · rw [counit_E, mul_zero]
  · rw [antipode_E, hv, add_mul, smul_mul_assoc, one_mul, smul_neg]
    abel

/-- The generator `F i` of `U_h(𝔤)` is primitive modulo `h`. -/
theorem isPrimitiveModH_F (i : I) :
    Hadic.IsPrimitiveModH k (comul k C t) (counit k C t) (antipode k C t) (F k C t i) := by
  obtain ⟨u, hu⟩ := toModH_eq_iff.mp ((toModH_K (k := k) (C := C) (t := t) i).trans
    (map_one (toModH k C t)).symm)
  obtain ⟨v, hv⟩ := toModH_eq_iff.mp ((toModH_K_inv (k := k) (C := C) (t := t) i).trans
    (map_one (toModH k C t)).symm)
  rw [sub_eq_iff_eq_add] at hu hv
  refine ⟨⟨Hadic.tmul k (F k C t i) v, ?_⟩, ⟨0, ?_⟩, ⟨-(F k C t i * u), ?_⟩⟩
  · rw [comul_F, hv, Hadic.tmul_add, Hadic.tmul_smul]
    abel
  · rw [counit_F, mul_zero]
  · rw [antipode_F, hu, mul_add, mul_smul_comm, mul_one, smul_neg]
    abel

end Generators

variable {I : Type*} [DecidableEq I] [Fintype I] (K : Type*) [Field K] [CharZero K]
  [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) {g : Type*} [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥)

/-- **The classical limit of `U_h(𝔤)` as a Hopf algebra.**  For a finite-dimensional Lie
algebra `𝔤` over a field of characteristic zero with Chevalley generators of the matrix of a
Cartan datum `C` of finite type with a longest reduced word, there is a surjective homomorphism
of `K`-algebras from `U_h(𝔤)` to the enveloping algebra of `𝔤` that carries `E i`, `F i`, `H i`
to `e i`, `f i`, `h i`, whose kernel consists of the multiples of `h`, and under which every
element over an element of `𝔤` is primitive modulo `h`. -/
theorem exists_algHom_enveloping_isPrimitiveModH (hC : C.IsFiniteType) (w : List I)
    (hw : C.IsLongestWord w) (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ π : UhB K C t →ₐ[K] UniversalEnvelopingAlgebra K g,
      (∀ i, π (E K C t i) = UniversalEnvelopingAlgebra.ι K (b.e i)) ∧
      (∀ i, π (F K C t i) = UniversalEnvelopingAlgebra.ι K (b.f i)) ∧
      (∀ i, π (H K C t i) = UniversalEnvelopingAlgebra.ι K (b.h i)) ∧
      Function.Surjective π ∧ (∀ u, π u = 0 ↔ ∃ v, u = (X : K⟦X⟧) • v) ∧
      ∀ (x : g) (a : UhB K C t), π a = UniversalEnvelopingAlgebra.ι K x →
        Hadic.IsPrimitiveModH K (comul K C t) (counit K C t) (antipode K C t) a := by
  obtain ⟨π, hπE, hπF, hπH, hπ, hker⟩ := exists_algHom_enveloping K C t b hC w hw hb
  refine ⟨π, hπE, hπF, hπH, hπ, hker, fun x a ha => ?_⟩
  -- every element of `𝔤` has a lift that is primitive modulo `h`
  have hlift : ∀ x : g, ∃ a₀ : UhB K C t, π a₀ = UniversalEnvelopingAlgebra.ι K x ∧
      Hadic.IsPrimitiveModH K (comul K C t) (counit K C t) (antipode K C t) a₀ := by
    intro x
    have hx : x ∈ LieSubalgebra.lieSpan K g (Set.range b.e ∪ Set.range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨E K C t i, hπE i, isPrimitiveModH_E K C t i⟩
      · exact ⟨F K C t i, hπF i, isPrimitiveModH_F K C t i⟩
    | zero => exact ⟨0, by rw [map_zero, map_zero], Hadic.isPrimitiveModH_zero⟩
    | add x y _ _ hx hy =>
      obtain ⟨a₁, h₁, p₁⟩ := hx
      obtain ⟨a₂, h₂, p₂⟩ := hy
      exact ⟨a₁ + a₂, by rw [map_add, map_add, h₁, h₂], p₁.add p₂⟩
    | smul c x _ hx =>
      obtain ⟨a₁, h₁, p₁⟩ := hx
      refine ⟨(PowerSeries.C c : K⟦X⟧) • a₁, ?_, p₁.smul _⟩
      have h2 : (PowerSeries.C c : K⟦X⟧) • a₁ = c • a₁ := rfl
      rw [h2, map_smul, map_smul, h₁]
    | lie x y _ _ hx hy =>
      obtain ⟨a₁, h₁, p₁⟩ := hx
      obtain ⟨a₂, h₂, p₂⟩ := hy
      refine ⟨a₁ * a₂ - a₂ * a₁, ?_, p₁.commutator (antipode_mul K C t) p₂⟩
      rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul, h₁, h₂]
  obtain ⟨a₀, h₀, p₀⟩ := hlift x
  obtain ⟨v, hv⟩ := (hker (a - a₀)).mp (by rw [map_sub, ha, h₀, sub_self])
  rw [sub_eq_iff_eq_add'] at hv
  rw [hv]
  exact p₀.add_X_smul v

omit [DecidableEq I] in
/-- In `U_h(𝔤)`, with `𝔤` of positive rank, the reduction modulo `h` is not the ground field: for
every surjective ring homomorphism from `U_h(𝔤)` onto the enveloping algebra of a Lie algebra
`𝔤'` that is compatible with the scalars of `K` and whose kernel consists of the multiples of
`h`, some element over an element of `𝔤'` is not a multiple of `h`. -/
theorem exists_ι_eq_and_ne_X_smul [Nonempty I] (hb : ∀ i j, b.A i j = C.cartan j i)
    {g' : Type*} [LieRing g'] [LieAlgebra K g']
    (π : UhB K C t →+* UniversalEnvelopingAlgebra K g')
    (hlin : ∀ (c : K) (a : UhB K C t), π ((PowerSeries.C c : K⟦X⟧) • a) = c • π a)
    (hsurj : Function.Surjective π)
    (hker : ∀ a : UhB K C t, π a = 0 ↔ ∃ v : UhB K C t, a = (X : K⟦X⟧) • v) :
    ∃ (x : g') (a : UhB K C t), π a = UniversalEnvelopingAlgebra.ι K x ∧
      ¬ ∃ v : UhB K C t, a = (X : K⟦X⟧) • v := by
  by_contra hcon
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨c, v, hcv⟩ := Hadic.exists_eq_C_smul_one_add_X_smul π hlin hsurj hker
    (fun x a ha => by_contra fun hne => hcon ⟨x, a, ha, hne⟩) (H K C t i)
  have h1 := congrArg (counit K C t) hcv
  rw [counit_H, map_add, map_smul, map_smul, map_one, smul_eq_mul, mul_one, smul_eq_mul] at h1
  have h2 : c = 0 := by
    have h3 := congrArg constantCoeff h1
    rw [map_zero, map_add, constantCoeff_C, map_mul, constantCoeff_X, zero_mul, add_zero] at h3
    exact h3.symm
  have h4 : toModH K C t (H K C t i) = 0 := by
    rw [hcv, h2, map_zero, zero_smul, zero_add, toModH_X_smul]
  exact (linearIndependent_toModH_H K C t b hb).ne_zero i h4

end UhB

end QuantumGroup
