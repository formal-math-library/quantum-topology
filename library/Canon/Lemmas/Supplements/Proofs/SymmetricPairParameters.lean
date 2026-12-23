import Canon.Lemmas.Checks.Proofs.TransposedParameters
import Canon.QuantumGroup.CoOpposite
import Canon.RingTheory.Bialgebra.RightCoideal

/-!
# The printed set of parameters of a quantum symmetric pair

Kolb, *Quantum symmetric Kac–Moody pairs*, (5.11), allows the parameter `s i` to be non-zero when
`a i j` is even for the other indices `j` of `I_ns`. Read with this condition, and as we formalise it, the claim that the coideal subalgebras with
these parameters specialise to the enveloping algebra of the fixed points fails in Lean.

**The witness.** The split pair of type `B₂`: no index in `X`, and `τ` the identity. Let `α_0` be
the short and `α_1` the long root, so `a_01 = -2` and `a_10 = -1`. The parameters `c = (1, 1)` and
`s = (q - 1, 0)` satisfy this condition. The subalgebra contains `K_1⁻² K_0⁻¹`, and its image at `q = 1`
contains `h_0 + 4 h_1`, which the involution of the pair does not fix.

With the column of `i` in place of its row, as Balagović and Kolb print the condition, the theorem
is true: `QuantumGroup.quantumSymmetricPair_isRightCoideal_and_specialises_proved`.

## Main results

* `Supplements.not_quantumSymmetricPair_isRightCoideal_and_specialises`: the claim with the
  row condition, as we read and formalise it, fails in Lean.
-/

open QuantumGroup QuantumGroup.CartanDatum
open FurtherTheory (classicalRing classicalEval)

namespace Supplements

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Homomorphisms from the Lie algebra of type `B₂` that agree on the generators are equal. -/
private theorem lieHom_ext {A : Type*} [LieRing A] [LieAlgebra ℂ A]
    {f g : Matrix.ToLieAlgebra ℂ typeB2.cartan →ₗ⁅ℂ⁆ A}
    (h : ∀ x, f (typeB2.serreGenerator x) = g (typeB2.serreGenerator x)) : f = g := by
  let π : FreeLieAlgebra ℂ _ →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ typeB2.cartan :=
    { toLinearMap := (LieSubmodule.Quotient.mk'
        (CartanMatrix.Relations.toIdeal ℂ typeB2.cartan)).toLinearMap
      map_lie' := rfl }
  have hπ : f.comp π = g.comp π := by
    apply FreeLieAlgebra.hom_ext
    exact fun z => h z
  refine LieHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, π y = x := Quot.exists_rep x
  exact LieHom.congr_fun hπ y

/-- The specialisation is determined by its values on the generators. -/
private theorem algEquiv_eq {φ φ' : Uq.ClassicalSpecialisation typeB2 ≃ₐ[ℂ] typeB2.Enveloping}
    (h : ∀ x, φ (Uq.specialise typeB2 (Uq.classicalGenerator typeB2 x)) =
      (UniversalEnvelopingAlgebra.ι ℂ (typeB2.serreGenerator x) : typeB2.Enveloping))
    (h' : ∀ x, φ' (Uq.specialise typeB2 (Uq.classicalGenerator typeB2 x)) =
      (UniversalEnvelopingAlgebra.ι ℂ (typeB2.serreGenerator x) : typeB2.Enveloping)) :
    φ' = φ := by
  have e : (φ'.symm : typeB2.Enveloping →ₐ[ℂ] Uq.ClassicalSpecialisation typeB2) = φ.symm := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine @lieHom_ext _ (_) (_) _ _ ?_
    exact fun z => (φ'.symm_apply_eq.2 (h' z).symm).trans (φ.symm_apply_eq.2 (h z).symm).symm
  exact AlgEquiv.ext fun x => (φ'.symm_apply_eq.1
    ((DFunLike.congr_fun e (φ x)).trans (φ.symm_apply_apply x))).symm

/-- **The specialisation of Letzter's coideal subalgebras with the parameters allowed by the row condition,
as we formalise it, fails in Lean**: the statement is `quantumSymmetricPair_isRightCoideal_and_specialises` with the condition
on the row of `i` in the Cartan matrix, for `s i ≠ 0`, in place of that on its column. -/
theorem not_quantumSymmetricPair_isRightCoideal_and_specialises :
    ¬ ∀ {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I), C.IsFiniteType →
      ∀ (X : Set I) (τ : Equiv.Perm I), C.IsAdmissiblePair X τ →
      (∃ σ : I → ℂ, C.IsTwistingCharacter X τ σ) ∧
      (∃ σ : I → RatFunc ℂ, C.IsTwistingCharacter X τ σ) ∧
      ∀ σ' : {σ : I → RatFunc ℂ // C.IsTwistingCharacter X τ σ},
      (∀ c s : {i // i ∉ X} → RatFunc ℂ, @Bialgebra.IsRightCoideal (RatFunc ℂ) _ _ _
        (Uq.bialgebraCop (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C))
        (Uq.symmetricPairSubalgebra (RatFunc ℂ)
          (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          C X τ σ' (fun i => (σ'.1 (τ i))⁻¹ * c i) s)) ∧
      ∃ φ : Uq.ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping,
        (∀ i, φ (Uq.specialise C (Uq.classicalGenerator C (.E i))) =
            (UniversalEnvelopingAlgebra.ι ℂ (C.serreGenerator (.E i)) : C.Enveloping) ∧
          φ (Uq.specialise C (Uq.classicalGenerator C (.F i))) =
            (UniversalEnvelopingAlgebra.ι ℂ (C.serreGenerator (.F i)) : C.Enveloping) ∧
          ∀ x : Uq.classicalForm C,
            (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C)) = ((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
              (Uq.K (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) (Finsupp.single i 1) - 1) →
            φ (Uq.specialise C x) =
              (UniversalEnvelopingAlgebra.ι ℂ (C.serreGenerator (.H i)) : C.Enveloping)) ∧
        ∀ σ : I → ℂ, C.IsTwistingCharacter X τ σ →
          (∃! θ, C.IsSymmetricPairInvolution X τ σ θ) ∧
          ∀ θ, C.IsSymmetricPairInvolution X τ σ θ → (∀ i, C.d (τ i) = C.d i) →
              ∀ c s : {i // i ∉ X} → RatFunc ℂ, (∀ i, c i ≠ 0) →
              (∀ i j : {i // i ∉ X}, τ i = j → (j : I) ≠ i →
                (RootDatum.rootLattice C).pairing i
                  (C.satakeTheta X τ (Finsupp.single (i : I) 1)) = 0 → c i = c j) →
              (∀ i : {i // i ∉ X}, s i ≠ 0 → (τ i = i ∧ ∀ l ∈ X, C.cartan i l = 0) ∧
                ∀ j : {i // i ∉ X}, τ j = j → (∀ l ∈ X, C.cartan j l = 0) → j ≠ i →
                  Even (C.cartan i j)) →
              (∀ i, ∃ a : classicalRing, (a : RatFunc ℂ) = c i ∧
                  classicalEval a = σ (τ i)) →
              (∀ i, ∃ a : classicalRing, (a : RatFunc ℂ) = s i ∧ classicalEval a = 0) →
              (fun x => φ (Uq.specialise C x)) '' {x |
                  (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                    (RootDatum.rootLattice C)) ∈
                  Uq.symmetricPairSubalgebra (RatFunc ℂ)
                    (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ σ'
                    (fun i => (σ'.1 (τ i))⁻¹ * c i) s} =
                (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧
                  z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)} : Set C.Enveloping) := by
  intro h
  obtain ⟨hC, hadm, hpar, hreg, H⟩ := Checks.TransposedParameters.exists_image_ne_adjoin
  have hσ (k : Type) [Field k] : typeB2.IsTwistingCharacter ∅ 1 (1 : Fin 2 → k) :=
    Checks.TransposedParameters.isTwistingCharacter k
  obtain ⟨-, φ, hφ, hθ⟩ := (h typeB2 hC ∅ 1 hadm).2.2 ⟨1, hσ _⟩
  obtain ⟨⟨θ, hθ1, hθ2⟩, himage⟩ := hθ 1 (hσ ℂ)
  have hφ' (x) : φ (Uq.specialise typeB2 (Uq.classicalGenerator typeB2 x)) =
      (UniversalEnvelopingAlgebra.ι ℂ (typeB2.serreGenerator x) : typeB2.Enveloping) := by
    rcases x with i | i | i
    · rw [FurtherTheory.ClassicalLimit.Uq.specialise_classicalGenerator_H]
      exact (hφ i).2.2 _ rfl
    · exact (hφ i).1
    · exact (hφ i).2.1
  have e : (fun i : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} =>
      ((1 : Fin 2 → RatFunc ℂ) ((1 : Equiv.Perm (Fin 2)) i))⁻¹ *
        (1 : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} → RatFunc ℂ) i) = 1 :=
    funext fun i => by simp
  have E := himage θ hθ1 (fun _ => rfl) 1 Checks.TransposedParameters.parameter
    (fun _ => one_ne_zero) (fun _ _ _ _ _ => rfl)
    (fun i hi => ⟨⟨rfl, fun l hl => absurd hl (Set.notMem_empty l)⟩,
      fun j _ _ hj => hpar i hi j fun h0 => hj (Subtype.ext h0)⟩)
    (fun _ => ⟨1, rfl, map_one _⟩) hreg
  rw [e] at E
  first
  | obtain ⟨φ₀, hφ₀, θ₀, hθ₀, hne⟩ := H
    obtain rfl := algEquiv_eq hφ' hφ₀
    obtain rfl := hθ2 θ₀ hθ₀
    exact hne E
  | obtain ⟨φ₀, θ₀, hφ₀, hθ₀, hne⟩ := H
    obtain rfl := algEquiv_eq hφ' hφ₀
    obtain rfl := hθ2 θ₀ hθ₀
    exact hne E
  | exact H ⟨1, hσ _⟩ hφ' hθ1 E

end Supplements
