import Canon.AlgebraicTopology.StableHomotopy.Preadditive
import Canon.Lemmas.CategoryTheory.PositivitySpanSquares
import Canon.Lemmas.StableHomotopy.ComparisonClass
import Canon.Lemmas.StableHomotopy.EquivariantFiberExact
import Canon.Lemmas.StableHomotopy.SignLoopAdditive
import Canon.Lemmas.StableHomotopy.SpanTheories

/-!
# Torsion classes give deformation classes of discrete theories

A stable class of finite order gives a class of finite order on the bulk, and this one vanishes in
`Σᵈ Hℂ`, whose homotopy is uniquely divisible: so it comes from a discrete theory.

## Main statements

* `GSpectrum.RealExponentialSequence.exists_inclusion_iff`: exactness of an exponential
  sequence.
* `GSpectrum.RealExponentialSequence.exists_comp_toContinuous_eq`: classes of finite order lift.
* `SymmetryType.Stabilization.ReflectionLift.mem_spanDeformationClasses_of_isOfFinAddOrder`: the
  image of a class of finite order is a deformation class of discrete theories.
-/

noncomputable section

open CategoryTheory

namespace GSpectrum

namespace IsRealExponentialInclusion

variable {J : SequentialSpectrum.{0}} {d : ℕ} {C : GSpectrum.{0} ℤˣ}
  {i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C}

/-- The homotopy groups of the target of a real exponential inclusion are uniquely divisible. -/
theorem bijective_pow (h : IsRealExponentialInclusion J d i) (k : ℕ) (hk : 0 < k) (n : ℤ) :
    Function.Bijective fun z : C.toSequentialSpectrum.homotopyGroup n => z ^ k := by
  by_cases hn : n = d
  · subst hn
    obtain ⟨-, -, ι, hι, -⟩ := h
    refine ⟨fun z w hzw => hι.1 ?_, fun w => ?_⟩
    · have e := congrArg (fun v => Multiplicative.toAdd (ι v)) hzw
      simp only [map_pow, toAdd_pow] at e
      exact Multiplicative.toAdd.injective (smul_right_injective ℂ hk.ne' e)
    · obtain ⟨z, hz⟩ := hι.2 (Multiplicative.ofAdd ((k : ℂ)⁻¹ * Multiplicative.toAdd (ι w)))
      refine ⟨z, hι.1 (Multiplicative.toAdd.injective ?_)⟩
      show Multiplicative.toAdd (ι (z ^ k)) = _
      rw [map_pow, toAdd_pow, hz, toAdd_ofAdd, nsmul_eq_mul,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hk.ne')]
  · have := h.2.1 n hn
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun w => ⟨w, Subsingleton.elim _ _⟩⟩

end IsRealExponentialInclusion

/-- Exactness of an exponential sequence: a class into `Σᵈ I_{ℤ(1)}^γ` lifts to `Σᵈ⁻¹ I_{ℂˣ}`
exactly when it vanishes after the inclusion into `Σᵈ Hℂ`. -/
theorem RealExponentialSequence.exists_inclusion_iff {J : SequentialSpectrum.{0}} {d : ℕ}
    (E : RealExponentialSequence J d) :
    ∃ (C : GSpectrum.{0} ℤˣ)
      (i : gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)) ⟶ C),
      IsRealExponentialInclusion J d i ∧ ∀ (A : GSpectrum.{0} ℤˣ)
        (φ : BorelHomotopyClasses A
          (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)))),
        (∃ F : BorelHomotopyClasses A E.unitsDual, F ≫ E.toContinuous = φ) ↔
          φ ≫ (toBorelHomotopyCategory ℤˣ).map i = 0 := by
  obtain ⟨C, i, hi, e, he⟩ := E.exists_inclusion
  refine ⟨C, i, hi, fun A φ => Iff.trans ⟨?_, ?_⟩ (exists_comp_fiberProjection_eq_iff i φ)⟩
  · rintro ⟨F, hF⟩
    exact ⟨F ≫ e.hom, by rw [Category.assoc, ← he, hF]⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ ≫ e.inv, by rw [he, Category.assoc, e.inv_hom_id_assoc, hψ]⟩

end GSpectrum

namespace CategoryTheory.Preadditive

variable {A : Type*} [Category A] [Preadditive A] {X Y Z : A}

/-- A composite with a morphism of finite order has finite order. -/
theorem isOfFinAddOrder_comp_left (f : X ⟶ Y) {g : Y ⟶ Z} (hg : IsOfFinAddOrder g) :
    IsOfFinAddOrder (f ≫ g) :=
  (leftComp _ f).isOfFinAddOrder hg

/-- A composite with a morphism of finite order has finite order. -/
theorem isOfFinAddOrder_comp_right {f : X ⟶ Y} (g : Y ⟶ Z) (hf : IsOfFinAddOrder f) :
    IsOfFinAddOrder (f ≫ g) :=
  (rightComp _ g).isOfFinAddOrder hf

/-- A morphism has finite order when its composite with an isomorphism before it has. -/
theorem isOfFinAddOrder_of_comp_left {f : X ⟶ Y} [IsIso f] {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) (hk : IsOfFinAddOrder k) : IsOfFinAddOrder g := by
  rw [(IsIso.eq_inv_comp f).2 h]
  exact isOfFinAddOrder_comp_left _ hk

/-- A morphism has finite order when its composite with an isomorphism after it has. -/
theorem isOfFinAddOrder_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} [IsIso g] {k : X ⟶ Z}
    (h : f ≫ g = k) (hk : IsOfFinAddOrder k) : IsOfFinAddOrder f := by
  rw [(IsIso.eq_comp_inv g).2 h]
  exact isOfFinAddOrder_comp_right _ hk

end CategoryTheory.Preadditive

/-- A class of finite order into `Σᵈ I_{ℤ(1)}^γ` lifts to `Σᵈ⁻¹ I_{ℂˣ}` along an exponential
sequence. -/
theorem GSpectrum.RealExponentialSequence.exists_comp_toContinuous_eq {J : SequentialSpectrum.{0}}
    {d : ℕ} (E : RealExponentialSequence J d) {A : GSpectrum.{0} ℤˣ}
    {φ : BorelHomotopyClasses A
      (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)))}
    (hφ : IsOfFinAddOrder φ) :
    ∃ F : BorelHomotopyClasses A E.unitsDual, F ≫ E.toContinuous = φ := by
  obtain ⟨C, i, hi, hE⟩ := E.exists_inclusion_iff
  exact (hE A φ).2 (eq_zero_of_isOfFinAddOrder hi.bijective_pow
    (Preadditive.isOfFinAddOrder_comp_right _ hφ))

namespace SymmetryType.Stabilization

/-- On a span whose leg to the bulk is a weak equivalence, a class of maps to the span of a target
has a bulk part of finite order when its positive part has finite order. -/
theorem isOfFinAddOrder_toBulk {S : PositivitySpan GSpectrum.signLoopFunctor}
    (hS : GSpectrum.borelWeakEquivalences ℤˣ S.incl) {X : SequentialSpectrum.{0}}
    {y : PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences S (targetSpan X)}
    (hy : IsOfFinAddOrder (PositivitySpan.toPositive y)) :
    IsOfFinAddOrder (PositivitySpan.toBulk y) := by
  obtain ⟨b, h₁, h₂⟩ := PositivitySpan.exists_boundary (WC := GSpectrum.borelWeakEquivalences ℤˣ)
    (F := GSpectrum.signLoopFunctor) (fun _ _ f hf =>
      (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts (GSpectrum.signLoopFunctor.map f)
        ((SequentialSpectrum.weakEquivalences_loopMap_iff f).2 hf)) y
  have := (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts S.incl hS
  have hproj := (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts _
    (borelWeakEquivalences_gammaTwistToSignLoop X)
  have hb : IsOfFinAddOrder b :=
    @Preadditive.isOfFinAddOrder_of_comp_right _ _ _ _ _ _ _ _ hproj _ h₂
      (Preadditive.isOfFinAddOrder_comp_left _ (GSpectrum.hoSignLoop.mapAddHom.isOfFinAddOrder hy))
  exact Preadditive.isOfFinAddOrder_of_comp_left h₁ (Preadditive.isOfFinAddOrder_comp_right _ hb)

namespace ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}

/-- A stable class of finite order gives a deformation class of discrete theories. -/
theorem mem_spanDeformationClasses_of_isOfFinAddOrder
    (hincl : GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.incl)
    (hshift : SequentialSpectrum.weakEquivalences T.madsenTillmannShift)
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann
      (SequentialSpectrum.suspension^[m + 1 + 1] J)}
    {x : L.SpanTheoryClasses J} (hx : L.IsSpanComparisonClass u x)
    (hu : IsOfFinAddOrder u) (E : GSpectrum.RealExponentialSequence J (m + 1 + 1)) :
    x ∈ L.SpanDeformationClasses E := by
  obtain ⟨y, hy, rfl⟩ := L.isSpanComparisonClass_iff.1 hx
  have : SequentialSpectrum.hoSuspension.{0}.Additive :=
    Functor.additive_of_preserves_binary_products _
  have hp : IsOfFinAddOrder (PositivitySpan.toPositive y) :=
    @Preadditive.isOfFinAddOrder_of_comp_left _ _ _ _ _ _ _
      (SequentialSpectrum.weakEquivalences.Q_inverts _ hshift) _ _ hy
      (SequentialSpectrum.hoSuspension.mapAddHom.isOfFinAddOrder hu)
  refine E.exists_comp_toContinuous_eq ?_
  rw [PositivitySpan.toBulk_restrict]
  exact Preadditive.isOfFinAddOrder_comp_left _ (isOfFinAddOrder_toBulk hincl hp)

end ReflectionLift

end SymmetryType.Stabilization
